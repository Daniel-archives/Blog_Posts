This post will be on the formalisation of Euclidean domains in Coq and the friction introduced by termination checking for operations like GCD. Since the recursive division step decreases through a Euclidean norm rather than through a syntactic subterm, the guardedness checker rejects the naïve structural implementation. Resolving this requires well founded recursion over an accessibility argument. This will look at a way of encoding the Euclidean norm and using elaboration plugins such as Equations to separate the computational content from the logical boilerplate of WF relations so that the resulting definitions remain ergonomic for extraction and more predictable under internal reduction.

### Defining the Euclidean Norm and Carrier Domains

The core of a Euclidean domain formalisation rests on the division algorithm and the strictly decreasing remainder norm. The full algebraic structure still has to come from an ambient ring or integral domain hierarchy; otherwise constants/operations like `0`, `1`, `+`, `-`, `*` and equality decision are unbound. The termination relevant fragment can be exposed through a class like this:

```coq
Class EuclideanDomain (A : Type) `{Ring A} := {
  eq_dec : forall x y : A, {x = y} + {x <> y};

  norm : A -> nat;
  divMod : A -> A -> A * A;

  divMod_correct :
    forall a b, b <> 0 ->
      let '(q, r) := divMod a b in
      a = b * q + r /\ norm r < norm b
}.

Definition normRemLt {A} `{EuclideanDomain A}
  (a b : A) (Hb : b <> 0)
  : norm (snd (divMod a b)) < norm b :=
  proj2 (divMod_correct a b Hb).
```

The important point is that the norm doesn't make the recursive call smaller. It gives a measure into `nat` and from that measure we obtain the inverse image relation

```coq
Definition norm_lt {A} `{EuclideanDomain A} : A -> A -> Prop :=
  fun x y => norm x < norm y.

Definition norm_lt_wf {A} `{EuclideanDomain A}
  : well_founded norm_lt :=
  wf_inverse_image A nat lt norm lt_wf.
```

So the kernel isn't being convinced by a subterm argument. It's being given a well founded relation on the carrier induced by the `nat` measure.

For`Z` the norm is the absolute value mapped into `nat` and the division operation can be taken from `Z.div_eucl`. The proof obligation isn't just the positiv -divisor lemma `Z_mod_lt`; for arbitrary nonzero divisors one uses the general remainder specification and then derives the absolute value bound.

```coq
Program Instance Z_Euclidean : EuclideanDomain Z := {
  norm z := Z.to_nat (Z.abs z);
  divMod := Z.div_eucl;
  eq_dec := Z.eq_dec
}.
Next Obligation.
  (* uses Z_div_mod_full / remainder and the positive/negative
     divisor cases to prove |r| < |b| for b <> 0. *)
Admitted.
```

For univariate polynomials `K[X]` over a field `K` the norm should not be the bare natural valued degree if the library maps `degree 0` to `0`. That makes constants and zero collide at the same measure. The usual termination compatible norm is the polynomial size or equivalently a shifted degree with zero placed strictly below every nonzero polynomial:

```coq
Definition poly_norm {K} `{Field K} (p : poly K) : nat :=
  if eq_dec p 0 then 0 else S (degree_nat p).

Instance Poly_Euclidean {K} `{Field K}
  : EuclideanDomain (poly K) := {
  norm := poly_norm;
  divMod := poly_divMod;
  eq_dec := poly_eq_dec;
  divMod_correct := poly_divMod_correct
}.
```

This is the norm that gives the required strict inequality for the remainder, including the case where the divisor is a nonzero constant and the remainder is zero.

### Accessibility and Acc

Implementing GCD needs WF recursion because the recursive call is made on the remainder and the remainder isn't a syntactic subterm of the divisor. Coq handles this through the `Acc` predicate:

```coq
Inductive Acc {A : Type} (R : A -> A -> Prop) (x : A) : Prop :=
| Acc_intro :
    (forall y : A, R y x -> Acc R y) -> Acc R x.
```

`Acc R x` states that every immediate predecessor of `x` is accessible, recursively excluding infinite descending `R`-chains from `x`. A WF recursive definition is therefore recursive on the accessibility proof and not structurally recursive on the carrier value itself. The computational branch still inspects the data but the guard condition is justified by destructing an `Acc` witness.

A direct `Fix` definition has to expose this shape. The recursive argument must range over smaller divisors and the non-decreasing first argument of Euclids algorithm has to be carried in the motive. The motive is therefore `fun _ => A -> A`, not just `fun _ => A`.

```coq
Definition gcd_step {A} `{EuclideanDomain A}
  (b : A)
  (rec : forall b' : A, norm_lt b' b -> A -> A)
  (a : A) : A :=
  match eq_dec b 0 with
  | left _ => a
  | right Hb =>
      let r := snd (divMod a b) in
      rec r (normRemLt a b Hb) b
  end.

Definition gcd {A} `{EuclideanDomain A} (a b : A) : A :=
  Fix norm_lt_wf
      (fun _ => A -> A)
      gcd_step
      b a.
```

The subtlety is the recursive call:

```coq
rec r (normRemLt a b Hb) b
```

The new decreasing divisor is `r` and the new first argument is the old divisor `b`. A version that fixes `a` outside the `Fix` step computes the wrong recurrence: it recurses on the remainder but loses the Euclidean state transition `(a, b) ↦ (b, r)`.

The result is the algorithmic gcd. In a general Euclidean domain it's only canonical up to multiplication by a unit; normalising signs in `Z` or making polynomial gcds monic is a separate post processing layer.

### Isolating Content

Mixing `Acc` proofs directly with computation degrades ergonomics. The kernel term contains a proof indexed eliminator and reduction of closed terms can become sensitive to the transparency of the well foundedness proof. Direct usage of `Fix` is useful for exposing what's actually happening but it's not the definition style one usually wants to maintain.

Equations gives a direct presentation and compiles the WF definition into ordinary Coq terms while producing the decrease proof as an obligation:

```coq
Equations? gcdE {A} `{EuclideanDomain A}
  (a b : A) : A
  by wf (norm b) lt :=
gcdE a b with eq_dec b 0 := {
  | left _ => a;
  | right Hb => gcdE b (snd (divMod a b))
}.
Proof.
  apply normRemLt; assumption.
Qed.
```

Here the measure of the call `gcdE b (snd (divMod a b))` is

```coq
norm (snd (divMod a b))
```

and the current measure is

```
norm b
```

so the generated obligation is exactly the `normRemLt` field. The fact that the first argument changes from `a` to `b` is harmless because the WF measure is the projection onto the second argument.

The same pattern extends to the extended Euclidean algorithm. The arithmetic needs the ambient ring operations while the WF proof remains the same remainder bound obligation:

```coq
Equations? xgcd {A} `{EuclideanDomain A}
  (a b : A) : A * A * A
  by wf (norm b) lt :=
xgcd a b with eq_dec b 0 := {
  | left _ => (a, 1, 0);
  | right Hb =>
      let '(q, r) := divMod a b in
      let '(g, s, t) := xgcd b r in
      (g, t, s - q * t)
}.
Proof.
  destruct (divMod a b) as [q r] eqn:Hqr; cbn.
  change (norm (snd (q, r)) < norm b).
  rewrite <- Hqr.
  apply normRemLt; assumption.
Qed.
```

The coefficient update is the standard one. If

```
a = b * q + r
```

and the recursive call gives

```
g = s * b + t * r
```

then substituting `r = a - b * q` gives

```
g = t * a + (s - q * t) * b
```

up to the commutativity conventions of the domain. The obligation is still only the norm decrease of `r`.

### Extraction and Reduction Predictability

Scaling dependent type theory formalisations means keeping proof arguments at the boundary of computational definitions. For Euclidean domains mapping the decreasing argument to `nat` is often enough but the pattern extends to arbitrary WF relations. Equations and similar plugins reduce the syntactic noise of explicit `Acc` manipulation while preserving the underlying kernel discipline.

For extraction the important distinction is proof erasure versus pretty extracted code. The `Prop` components including accessibility witnesses and inequality proofs are erased. However getting a clean extracted recursive function can still means inlining the WF combinators or relying on the plugin generated extraction behaviour. Schematically the extracted OCaml skeleton is:

```ocaml
let rec xgcd a b =  match eq_dec b zero with  | Left -> (a, one, zero)  | Right ->      let (q, r) = divMod a b in      let (g, s, t) = xgcd b r in      (g, t, sub s (mul q t))
```

The proof of `norm r < norm b` isn't runtime data but that the equality decision remains runtime data because branching on whether `b = 0` is computationally relevant; the proof payloads inside the decision are erased.

For internal Coq reduction, he situation is stricter than extraction since `cbv`, `vm_compute`, and reflective proof scripts still interact with the actual Gallina term before extraction and if the WF proof or obligation terms are opaque, reduction can get stuck behind the proof indexed eliminator. 

Keeping obligations transparent where computation matters since using the equation lemmas generated by Equations rather than unfolding the raw `Fix` gives more predictable reduction behaviour so that the design principle isn't that WF recursion magically reduces like structural recursion; it's that the logical artefacts should be isolated, transparent only where needed and then prevented from contaminating the algorithmic interface
