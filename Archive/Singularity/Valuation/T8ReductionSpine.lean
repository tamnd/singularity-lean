/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8RegularLocalUFD
import Singularity.Statements.PrincipalizationQP

/-!
# The reduction spine of Target T8 to the local problem

This file is a part of the Lean work on Target T8 (milestone S16, issue #686). It records the
current reduction of Target T8 to the local statement `RelPrinc_{4, closed}` of Definition 12.32.20
of Volume 9 of the handbook, as a chain of named propositions and implications. The chain is this.

* `T8(k) ⇐ Fund_4(k) ⇐ K1(k) + K2(k)`: Theorems 12.13.16, 12.7.13 and 12.13.17. These links are
  proved in Lean (`targetEightOver_of_fundFourOver`, `fundFourOver_of_kernels`), from the faithful
  forms of the kernels in `Singularity.T8KernelsQP` and the projective bridge
  `Singularity.T8RegularLocalUFD.weakPrincipalizationProjBridge`.
* `RelPrinc_{4, closed}(k) ⇒ K1(k)` over every field: Theorem 12.32.22 and Theorem 12.42.2,
  part 1. Proved in the handbook, given Theorem 12.32.17. Here it is the named hypothesis
  `kernelOne_of_relPrinc`.
* `RelPrinc_{4, closed}(k) ⇒ K2(k)` over every field: Theorem 12.36.16 and Corollary 12.36.17,
  stated for any field, with the audit of Proposition 12.42.1 and Theorem 12.42.2, part 2. Proved
  in the handbook as an implication. Here it is the named hypothesis
  `kernelTwo_of_relPrinc_anyField`. The older hypothesis `kernelTwo_of_relPrinc`, for `k`
  algebraically closed, follows from it (`kernelTwo_of_relPrinc_of_anyField`).
* Theorem 12.42.2, parts 3 and 4 (`RelPrinc_{4, closed}(k)` gives `Fund_4(k)` and `T8(k)` for
  every field `k`) is proved in Lean from these two hypotheses
  (`fundFourOver_of_relPrinc_anyField`, `targetEightOver_of_relPrinc_anyField`). Corollary 12.36.18
  is the case of an algebraically closed field (`fundFourOver_of_relPrinc`,
  `targetEightOver_of_relPrinc`).
* Corollary 12.42.3, part 1 (`RelPrinc_{4, closed}` over every field of characteristic `p` gives
  `PatchFour p`, with no descent) is proved in Lean from the same two hypotheses
  (`patchFour_of_relPrinc_anyField`, `RelPrincRouteAnyField.patchFour`).
* The kernel K5 (Conjecture 12.13.2) stays open. It starts from `T8(k̄)`, and nothing above passes
  from `k̄` to `k` (Remark 12.36.19, part 2, and Remark 12.42.4, part 1). Theorem 12.13.14 reduces
  it to the open steps K5.1' and K5.2. Here K5 is `KFiveOver k` for one field and
  `Singularity.T8AnyField.PatchFourOfAlgClosed p` for all fields of characteristic `p`. The route
  through `RelPrinc_{4, closed}` over the algebraically closed fields alone still needs it
  (`patchFour_of_relPrinc_of_kFive`, `RelPrincRoute.patchFour`).

The statement `RelPrinc_{4, closed}(k)` itself is open in characteristic `p`. It is
`RelPrincFourClosed k` here, stated in the language of schemes.

| Link | Handbook | Status in the handbook | Lean |
| --- | --- | --- | --- |
| `Fund_4(k) ⇒ T8(k)` | Theorem 12.13.16 | proved | proved |
| `K1(k) + K2(k) ⇒ Fund_4(k)` | Theorems 12.7.13 and 12.13.17 | proved | proved |
| `RelPrinc(k) ⇒ K1(k)`, every field | Theorems 12.32.22 and 12.42.2 | proved | hypothesis |
| `RelPrinc(k) ⇒ K2(k)`, every field | Corollary 12.36.17, Theorem 12.42.2 | proved | hypothesis |
| `RelPrinc(k) ⇒ Fund_4(k), T8(k)`, every field | Theorem 12.42.2 | proved | proved from the hypotheses |
| `RelPrinc` over every field `⇒ PatchFour p` | Corollary 12.42.3 | proved | proved from the hypotheses |
| `T8(k̄) ⇒ T8(k)` (K5) | Conjecture 12.13.2 | open | open |
| `RelPrinc(k)` | Definition 12.32.20 | open | open |

## The local cases proved in the handbook

The handbook proves `RelPrinc_{4, closed}` for several classes of inputs. None of them is stated in
Lean here: their classes of inputs use toroidal data, log regular structures, Abhyankar valuations
or explicit equations, which Mathlib cannot state today. The predicate `RelPrincFourClosedOn k P`
is the form such a result takes in Lean, for a class `P` of inputs, and
`relPrincFourClosed_of_cover` assembles such results.

| Case | Handbook | Status in the handbook |
| --- | --- | --- |
| Item 9 germs at `q` and `q'` | Theorems 12.39.7, 12.39.23, 12.39.24, Corollary 12.39.25 | proved |
| Toroidal repairs | Theorem 12.34.10 | proved, given [KKMS] and [CLS] |
| Log regular repairs | Theorem 12.40.11 | proved, given [Kat94] and [Niz06] |
| Toroidal repairs in blowup form | Theorem 12.40.20 | proved, given [KKMS], [CLS], [HS], [EGA2] |
| Relative uniformization along Abhyankar valuations | Theorem 12.38.16, Corollary 12.38.17 | proved, given Theorem 12.38.4 |
| Degenerate faces | Corollary 12.37.11 | proved, given Theorems 12.25.7 and 12.16.14 |

Theorem 12.38.16 gives a local form `LU^rel(v, Y)` at the center of one valuation, not a repair.
Corollary 12.37.11 gives K1 for one family of ideals on `𝔸^4`, in the strong form `Princ_4`.

## Main definitions

* `IsQuasiProjectiveOverRing`: quasi-projectivity over the spectrum of a ring.
* `RelPrincInput`: an input of Definition 12.32.20.
* `RelPrincInput.IsRepair`, `RelPrincInput.HasRepair`: a repair of an input.
* `RelPrincFourClosed`: the statement `RelPrinc_{4, closed}(k)` (open).
* `RelPrincFourClosedOn`: the same statement for a class of inputs.
* `TargetEightOver`, `FundFourOver`, `KernelTwoOver`: `T8(k)`, `Fund_4(k)` and `K2(k)` over one
  field. `K1(k)` is `Singularity.WeakPrincipalizationFourQP k`.
* `kernelOne_of_relPrinc`, `kernelTwo_of_relPrinc_anyField`, `kernelTwo_of_relPrinc`: the cited
  handbook implications, as propositions.
* `KFiveOver`: the kernel K5 for one field (open).
* `RelPrincRouteAnyField`: the hypotheses of the route over every field, with no K5, as a
  structure in `Prop`.
* `RelPrincRoute`: the hypotheses of the route over the algebraically closed fields with K5, as a
  structure in `Prop`.

## Main results

* `targetEightOver_of_fundFourOver`, `fundFourOver_of_kernels`, `targetEightOver_of_kernels`,
  `kernelTwoOver_iff_fundFourOver`: the proved part of the spine.
* `kernelTwo_of_relPrinc_of_anyField`: the hypothesis over every field gives the one over the
  algebraically closed fields.
* `fundFourOver_of_relPrinc_anyField`, `targetEightOver_of_relPrinc_anyField`: Theorem 12.42.2
  from the cited implications.
* `targetEightOver_of_relPrinc`: Corollary 12.36.18 from the cited implications.
* `patchFour_of_relPrinc_anyField`, `RelPrincRouteAnyField.patchFour`: Corollary 12.42.3, part 1,
  Target T8 over every field of characteristic `p` from `RelPrinc_{4, closed}` over every field of
  characteristic `p`, with no K5.
* `patchFour_of_relPrinc_of_kFive`, `RelPrincRoute.patchFour`: Target T8 over every field of
  characteristic `p` from `RelPrinc_{4, closed}` over the algebraically closed fields and K5.

## References

* The handbook, Volume 9, Sections 12.7, 12.13, 12.32, 12.34 to 12.40 and 12.42.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.T8ReductionSpine

open T8Statements T8Reductions T8KernelsQP T8AnyField

/-! ### Quasi-projectivity over a ring -/

section Proj

variable (R : CommRingCat.{u}) {A : Type u} [CommRing A] [Algebra R A]

/-- The structure morphism `Proj 𝒜 ⟶ Spec R` of an ℕ-graded `R`-algebra `𝒜`. This is
`Singularity.projStructureMap` with the ring `R` in place of the field `k`. -/
noncomputable def projStructureMapOver (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    Proj 𝒜 ⟶ Spec R :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))

/-- The scheme `Y` with the morphism `g : Y ⟶ Spec R` is quasi-projective over `R`: there is an
ℕ-graded `R`-algebra `𝒜` of finite type and an immersion `i : Y ⟶ Proj 𝒜` over `R`. This is
`Singularity.IsQuasiProjectiveOver` with the ring `R` in place of the field `k`. A proper morphism
that is quasi-projective over the affine scheme `Spec R` is projective [EGA2, 5.5]. -/
def IsQuasiProjectiveOverRing (Y : Scheme.{u}) (g : Y ⟶ Spec R) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (𝒜 : ℕ → Submodule R A)
    (_ : GradedAlgebra 𝒜) (i : Y ⟶ Proj 𝒜),
    Algebra.FiniteType R A ∧ IsImmersion i ∧ i ≫ projStructureMapOver R 𝒜 = g

end Proj

/-! ### The local problem `RelPrinc_{4, closed}` -/

section RelPrinc

variable (k : Type u) [Field k]

/-- **An input of `RelPrinc_{4, closed}` (Definition 12.32.20 of Volume 9) over the field `k`.**
The data are these.
* An integral regular 4-fold `X`, separated and of finite type over `k` and quasi-projective over
  `k`, with an ideal sheaf `I` whose zero locus has no interior (so `I` is nonzero).
* A closed point `s` of the non-invertible locus `Z` of `I`. The local scheme
  `X_s = Spec 𝒪_{X, s}` maps to `X` by `X.fromSpecStalk s`. This map is injective, and it sends the
  closed point to `s`, so the punctured spectrum `X_s^*` is the set of points whose image is not
  `s`.
* An integral scheme `Y` with a proper morphism `f : Y ⟶ X_s` that is quasi-projective over
  `𝒪_{X, s}`, so `f` is projective. (H1) `f` is an isomorphism over `X_s \ Z`, the preimage of the
  invertible locus of `I`. (H2) at each point of `Y^* = f⁻¹(X_s^*)` the local ring of `Y` is
  regular and `I 𝒪_Y` is invertible.

Definition 12.32.20 asks that `f` is birational. This follows from (H1), because `X_s \ Z` is a
nonempty open set of the integral scheme `X_s` and `Y` is integral. -/
structure RelPrincInput where
  /-- The 4-fold `X`. -/
  X : Scheme.{u}
  /-- The structure morphism of `X`. -/
  π : X ⟶ Spec (.of k)
  [locallyOfFiniteType : LocallyOfFiniteType π]
  [quasiCompact : QuasiCompact π]
  [isSeparated : IsSeparated π]
  quasiProjective : IsQuasiProjectiveOver k X π
  regular : IsRegularScheme X
  integral : AlgebraicGeometry.IsIntegral X
  dim_eq : topologicalKrullDim X = 4
  /-- The ideal sheaf `I`. -/
  I : X.IdealSheafData
  interior_support : interior (I.support : Set X) = ∅
  /-- The closed point `s` of the non-invertible locus. -/
  s : X
  isClosed_s : IsClosed ({s} : Set X)
  s_not_mem : s ∉ invertibleLocus I
  /-- The model `Y` over the local scheme `X_s`. -/
  Y : Scheme.{u}
  /-- The projective morphism `f : Y ⟶ X_s`. -/
  f : Y ⟶ Spec (X.presheaf.stalk s)
  integral_Y : AlgebraicGeometry.IsIntegral Y
  proper : IsProper f
  quasiProjective_f : IsQuasiProjectiveOverRing (X.presheaf.stalk s) Y f
  /-- (H1): `f` is an isomorphism over `X_s \ Z`. -/
  h1 : ∃ O : (Spec (X.presheaf.stalk s)).Opens,
    (O : Set (Spec (X.presheaf.stalk s))) = (X.fromSpecStalk s).base ⁻¹' invertibleLocus I ∧
      IsIso (f ∣_ O)
  /-- (H2): `Y^*` is regular and `I 𝒪_{Y^*}` is invertible. -/
  h2 : ∀ y : Y, (X.fromSpecStalk s).base (f.base y) ≠ s →
    IsRegularLocalRing (Y.presheaf.stalk y) ∧
      IsInvertibleAt (pullbackStalkIdeal I (f ≫ X.fromSpecStalk s) y)

variable {k}

/-- **A repair of an input (Definition 12.32.20).** The morphism `g : Y' ⟶ Y` is a repair of the
input `D`: `Y'` is integral and regular, `g` is proper and `Y'` is quasi-projective over
`𝒪_{X, s}`, so `g` is projective, `g` is an isomorphism over `Y^*`, and `I 𝒪_{Y'}` is invertible.
The map `g` is birational because it is an isomorphism over the nonempty open set `Y^*`. The
blowup form of a repair is not stated, because Mathlib has no blowups. -/
structure RelPrincInput.IsRepair (D : RelPrincInput k) {Y' : Scheme.{u}} (g : Y' ⟶ D.Y) :
    Prop where
  integral : AlgebraicGeometry.IsIntegral Y'
  regular : IsRegularScheme Y'
  proper : IsProper g
  quasiProjective : IsQuasiProjectiveOverRing (D.X.presheaf.stalk D.s) Y' (g ≫ D.f)
  isIso_over : ∃ O : D.Y.Opens,
    (O : Set D.Y) = {y | (D.X.fromSpecStalk D.s).base (D.f.base y) ≠ D.s} ∧ IsIso (g ∣_ O)
  invertible : ∀ y : Y',
    IsInvertibleAt (pullbackStalkIdeal D.I (g ≫ D.f ≫ D.X.fromSpecStalk D.s) y)

/-- The input `D` has a repair. -/
def RelPrincInput.HasRepair (D : RelPrincInput k) : Prop :=
  ∃ (Y' : Scheme.{u}) (g : Y' ⟶ D.Y), D.IsRepair g

variable (k)

/-- **`RelPrinc_{4, closed}(k)` (Definition 12.32.20 of Volume 9).** Every input over `k` has a
repair. This statement is open in characteristic `p`. -/
def RelPrincFourClosed : Prop :=
  ∀ D : RelPrincInput k, D.HasRepair

/-- `RelPrinc_{4, closed}(k)` for the class `P` of inputs: every input in `P` has a repair. The
local cases of Sections 12.34 and 12.37 to 12.40 of Volume 9 are statements of this form, for
classes `P` that are not stated in Lean. -/
def RelPrincFourClosedOn (P : RelPrincInput k → Prop) : Prop :=
  ∀ D : RelPrincInput k, P D → D.HasRepair

variable {k}

theorem relPrincFourClosed_iff_on_true :
    RelPrincFourClosed k ↔ RelPrincFourClosedOn k fun _ => True :=
  ⟨fun h D _ => h D, fun h D => h D trivial⟩

theorem RelPrincFourClosedOn.mono {P Q : RelPrincInput k → Prop}
    (hQP : ∀ D, Q D → P D) (h : RelPrincFourClosedOn k P) : RelPrincFourClosedOn k Q :=
  fun D hD => h D (hQP D hD)

theorem RelPrincFourClosedOn.sup {P Q : RelPrincInput k → Prop}
    (hP : RelPrincFourClosedOn k P) (hQ : RelPrincFourClosedOn k Q) :
    RelPrincFourClosedOn k fun D => P D ∨ Q D :=
  fun D hD => hD.elim (hP D) (hQ D)

/-- Local cases that cover all inputs give `RelPrinc_{4, closed}(k)`. -/
theorem relPrincFourClosed_of_cover {P Q : RelPrincInput k → Prop}
    (hP : RelPrincFourClosedOn k P) (hQ : RelPrincFourClosedOn k Q) (hPQ : ∀ D, P D ∨ Q D) :
    RelPrincFourClosed k :=
  fun D => (hP.sup hQ) D (hPQ D)

/-- A local case and its complement give `RelPrinc_{4, closed}(k)`. -/
theorem relPrincFourClosed_of_on_compl {P : RelPrincInput k → Prop}
    (hP : RelPrincFourClosedOn k P) (hP' : RelPrincFourClosedOn k fun D => ¬ P D) :
    RelPrincFourClosed k :=
  relPrincFourClosed_of_cover hP hP' fun D => em (P D)

end RelPrinc

/-! ### Target T8, `Fund_4` and K2 over one field -/

section Field

variable (k : Type u) [Field k]

/-- **`T8(k)` (Definition 12.13.1 of Volume 9) for the models of Zariski.** For each function
field `K` of dimension 4 over `k`, each model of `K/k` whose valuations have local uniformization
has a proper birational regular model. This is the statement `PatchFour` for the one field `k`. -/
def TargetEightOver : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K = 4 →
    ∀ M : Set (Subalgebra k K), IsModel k M →
      (∀ V : ValuationSubring K, HasCenterOn V M → HasLocalUniformization k V) →
        ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W

/-- **`Fund_4(k)` (Definition 12.6.1 of Volume 9).** The statement `FundamentalPairProjective k K`
for each function field `K` of dimension 4 over `k`. -/
def FundFourOver : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K = 4 →
    FundamentalPairProjective k K

/-- **The kernel K2 over `k` (Conjecture 12.8.19 of Volume 9).** The statement
`KernelTwoProjective k K` for each function field `K` of dimension 4 over `k`. Open. -/
def KernelTwoOver : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K = 4 →
    KernelTwoProjective k K

variable {k}

/-- **Theorem 12.13.16 of Volume 9: `Fund_4(k)` gives `T8(k)`.** Proved in Lean, over every field,
by `Singularity.T8KernelsQP.patchFour_conclusion_of_fundamentalPairProjective`. -/
theorem targetEightOver_of_fundFourOver (h : FundFourOver k) : TargetEightOver k :=
  fun K _ _ hK htr _ hM hLU => patchFour_conclusion_of_fundamentalPairProjective (h K hK htr) hM
    fun V hV => by simpa using hLU V hV ∅ (by simp)

/-- **Theorems 12.7.13 and 12.13.17 of Volume 9: K1 and K2 give `Fund_4(k)`.** Proved in Lean,
over every field, with the projective bridge
`Singularity.T8RegularLocalUFD.weakPrincipalizationProjBridge`. -/
theorem fundFourOver_of_kernels (hK1 : WeakPrincipalizationFourQP k) (hK2 : KernelTwoOver k) :
    FundFourOver k :=
  fun K _ _ hK htr => fundamentalPairProjective_of_kernelTwoProjective
    (removalStepProjective_of_kernelOne hK1 (T8RegularLocalUFD.weakPrincipalizationProjBridge htr))
    (hK2 K hK htr)

/-- K1 and K2 over `k` give `T8(k)`. Proved in Lean. -/
theorem targetEightOver_of_kernels (hK1 : WeakPrincipalizationFourQP k)
    (hK2 : KernelTwoOver k) : TargetEightOver k :=
  targetEightOver_of_fundFourOver (fundFourOver_of_kernels hK1 hK2)

/-- Under K1, K2 over `k` is equivalent to `Fund_4(k)`. Proved in Lean, by
`Singularity.T8KernelsQP.kernelTwoProjective_iff`. -/
theorem kernelTwoOver_iff_fundFourOver (hK1 : WeakPrincipalizationFourQP k) :
    KernelTwoOver k ↔ FundFourOver k :=
  ⟨fundFourOver_of_kernels hK1, fun h K _ _ hK htr =>
    (kernelTwoProjective_iff (removalStepProjective_of_kernelOne hK1
      (T8RegularLocalUFD.weakPrincipalizationProjBridge htr))).2 (h K hK htr)⟩

/-- `PatchFour p` is `T8(k)` for every field `k` of characteristic `p`. -/
theorem patchFour_iff_forall_targetEightOver (p : ℕ) :
    PatchFour.{u} p ↔ ∀ (k : Type u) [Field k] [CharP k p], TargetEightOver k :=
  ⟨fun h k _ _ K _ _ => h k K, fun h k K _ _ _ _ => h k K⟩

/-- `PatchFourAlgClosed p` is `T8(k)` for every algebraically closed field `k` of
characteristic `p`. -/
theorem patchFourAlgClosed_iff_forall_targetEightOver (p : ℕ) :
    PatchFourAlgClosed.{u} p ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], TargetEightOver k :=
  ⟨fun h k _ _ _ K _ _ => h k K, fun h k K _ _ _ _ _ => h k K⟩

end Field

/-! ### The cited implications from the local problem -/

/-- **Theorem 12.32.22 of Volume 9 (Theorem C), with Theorem 12.42.2, part 1.** Over every field
`k`, `RelPrinc_{4, closed}(k)` gives the kernel K1 over `k`. Proved in the handbook, given
Theorem 12.32.17. The handbook states the conclusion for an integral 4-fold. The Lean form of K1
allows a scheme that is not connected, which is a finite disjoint union of integral regular
4-folds, so the general case follows component by component. This is a definition of a
proposition. The package does not prove it. -/
def kernelOne_of_relPrinc : Prop :=
  ∀ (k : Type u) [Field k], RelPrincFourClosed k → WeakPrincipalizationFourQP k

/-- **Corollary 12.36.17 and Theorem 12.42.2, part 2, of Volume 9.** Over every field `k`,
`RelPrinc_{4, closed}(k)` gives the kernel K2 over `k` for every triple and every choice in
Step 2. Theorem 12.36.16 and Corollary 12.36.17 are stated for any field, and the audit of
Proposition 12.42.1 checks that their proofs do not use that the field is algebraically closed.
Proved in the handbook as an implication, given Theorems 12.21.2, 12.5.7 and 12.35.1 and
[Stacks, Tag 0C5R]. This is a definition of a proposition. The package does not prove it. -/
def kernelTwo_of_relPrinc_anyField : Prop :=
  ∀ (k : Type u) [Field k], RelPrincFourClosed k → KernelTwoOver k

/-- **Theorem 12.36.16 and Corollary 12.36.17 of Volume 9, for `k` algebraically closed.**
`RelPrinc_{4, closed}(k)` gives the kernel K2 over `k` for every triple and every choice in
Step 2. Proved in the handbook as an implication, given Theorems 12.21.2, 12.5.7 and 12.35.1 and
[Stacks, Tag 0C5R]. It is the special case of `kernelTwo_of_relPrinc_anyField`, by
`kernelTwo_of_relPrinc_of_anyField`, and is kept for the route `RelPrincRoute`. This is a
definition of a proposition. The package does not prove it. -/
def kernelTwo_of_relPrinc : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k], RelPrincFourClosed k → KernelTwoOver k

/-- The hypothesis over every field gives the hypothesis over the algebraically closed fields. -/
theorem kernelTwo_of_relPrinc_of_anyField (h : kernelTwo_of_relPrinc_anyField.{u}) :
    kernelTwo_of_relPrinc.{u} :=
  fun k _ _ hR => h k hR

/-- **The kernel K5 (Conjecture 12.13.2 of Volume 9) for the field `k`.** `T8(k̄)` gives `T8(k)`,
for the algebraic closure `k̄` of `k`. Open. Theorem 12.13.14 reduces it to Galois descent (K5.1',
part 1 of Conjecture 12.13.13) and to the separably closed fields (K5.2). Both are open in
dimension 4 and are not stated in Lean. -/
def KFiveOver (k : Type u) [Field k] : Prop :=
  TargetEightOver (AlgebraicClosure k) → TargetEightOver k

/-! ### The assembly -/

section Assembly

variable {k : Type u} [Field k]

/-- **Corollary 12.36.18 of Volume 9, first part.** For `k` algebraically closed, the cited
Theorems 12.32.22 and 12.36.16 and `RelPrinc_{4, closed}(k)` give `Fund_4(k)`. -/
theorem fundFourOver_of_relPrinc [IsAlgClosed k] (h1 : kernelOne_of_relPrinc.{u})
    (h2 : kernelTwo_of_relPrinc.{u}) (hR : RelPrincFourClosed k) : FundFourOver k :=
  fundFourOver_of_kernels (h1 k hR) (h2 k hR)

/-- **Corollary 12.36.18 of Volume 9.** For `k` algebraically closed, the cited Theorems 12.32.22
and 12.36.16 and `RelPrinc_{4, closed}(k)` give `T8(k)`. -/
theorem targetEightOver_of_relPrinc [IsAlgClosed k] (h1 : kernelOne_of_relPrinc.{u})
    (h2 : kernelTwo_of_relPrinc.{u}) (hR : RelPrincFourClosed k) : TargetEightOver k :=
  targetEightOver_of_fundFourOver (fundFourOver_of_relPrinc h1 h2 hR)

/-- **Theorem 12.42.2, part 3, of Volume 9.** Over every field `k`, the cited Theorem 12.32.22,
the cited Corollary 12.36.17 over any field and `RelPrinc_{4, closed}(k)` give `Fund_4(k)`. -/
theorem fundFourOver_of_relPrinc_anyField (h1 : kernelOne_of_relPrinc.{u})
    (h2 : kernelTwo_of_relPrinc_anyField.{u}) (hR : RelPrincFourClosed k) : FundFourOver k :=
  fundFourOver_of_kernels (h1 k hR) (h2 k hR)

/-- **Theorem 12.42.2, part 4, of Volume 9, and Remark 12.36.19, part 3.** Over every field `k`,
the cited Theorem 12.32.22, the cited Corollary 12.36.17 over any field and
`RelPrinc_{4, closed}(k)` give `T8(k)`. This is not K5: the hypothesis is `RelPrinc_{4, closed}`
over `k` itself, not over its algebraic closure (Remark 12.42.4, part 1). -/
theorem targetEightOver_of_relPrinc_anyField (h1 : kernelOne_of_relPrinc.{u})
    (h2 : kernelTwo_of_relPrinc_anyField.{u}) (hR : RelPrincFourClosed k) :
    TargetEightOver k :=
  targetEightOver_of_fundFourOver (fundFourOver_of_relPrinc_anyField h1 h2 hR)

/-- **Remark 12.36.19, part 2, of Volume 9.** The cited Theorems 12.32.22 and 12.36.16,
`RelPrinc_{4, closed}(k̄)` for the algebraic closure `k̄` of `k`, and K5 for `k` give `T8(k)`. -/
theorem targetEightOver_of_relPrinc_of_kFive (h1 : kernelOne_of_relPrinc.{u})
    (h2 : kernelTwo_of_relPrinc.{u}) (hR : RelPrincFourClosed (AlgebraicClosure k))
    (h5 : KFiveOver k) : TargetEightOver k :=
  h5 (targetEightOver_of_relPrinc h1 h2 hR)

end Assembly

section AllFields

variable {p : ℕ}

/-- The cited Theorems 12.32.22 and 12.36.16 and `RelPrinc_{4, closed}` over every algebraically
closed field of characteristic `p` give `PatchFourAlgClosed p`. -/
theorem patchFourAlgClosed_of_relPrinc (h1 : kernelOne_of_relPrinc.{u})
    (h2 : kernelTwo_of_relPrinc.{u})
    (hR : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], RelPrincFourClosed k) :
    PatchFourAlgClosed.{u} p :=
  (patchFourAlgClosed_iff_forall_targetEightOver p).2 fun k _ _ _ =>
    targetEightOver_of_relPrinc h1 h2 (hR k)

/-- K5 for each field of characteristic `p` gives the box K5 `PatchFourOfAlgClosed p`. -/
theorem patchFourOfAlgClosed_of_kFiveOver
    (h5 : ∀ (k : Type u) [Field k] [CharP k p], KFiveOver k) : PatchFourOfAlgClosed.{u} p :=
  fun hA => (patchFour_iff_forall_targetEightOver p).2 fun k _ _ =>
    h5 k ((patchFourAlgClosed_iff_forall_targetEightOver p).1 hA (AlgebraicClosure k))

/-- **Target T8 from the local problem and K5.** The cited Theorems 12.32.22 and 12.36.16,
`RelPrinc_{4, closed}` over every algebraically closed field of characteristic `p`, and the box K5
give `PatchFour p`. -/
theorem patchFour_of_relPrinc_of_kFive (h1 : kernelOne_of_relPrinc.{u})
    (h2 : kernelTwo_of_relPrinc.{u})
    (hR : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], RelPrincFourClosed k)
    (h5 : PatchFourOfAlgClosed.{u} p) : PatchFour.{u} p :=
  h5 (patchFourAlgClosed_of_relPrinc h1 h2 hR)

/-- **The route of #686 through the local problem.** The hypotheses of
`patchFour_of_relPrinc_of_kFive`. This is a structure in `Prop`, not an axiom.
* `kernelOne`: Theorem 12.32.22, proved in the handbook.
* `kernelTwo`: Theorem 12.36.16 and Corollary 12.36.17, proved in the handbook.
* `relPrinc`: `RelPrinc_{4, closed}(k)` for the algebraically closed fields of characteristic `p`,
  open.
* `kFive`: the box K5 (Conjecture 12.13.2), open. -/
structure RelPrincRoute (p : ℕ) : Prop where
  kernelOne : kernelOne_of_relPrinc.{u}
  kernelTwo : kernelTwo_of_relPrinc.{u}
  relPrinc : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], RelPrincFourClosed k
  kFive : PatchFourOfAlgClosed.{u} p

/-- The route of #686 through the local problem gives `PatchFour p`. -/
theorem RelPrincRoute.patchFour (h : RelPrincRoute.{u} p) : PatchFour.{u} p :=
  patchFour_of_relPrinc_of_kFive h.kernelOne h.kernelTwo h.relPrinc h.kFive

/-- **Corollary 12.42.3, part 1, of Volume 9: no descent on the local route.** The cited
Theorem 12.32.22, the cited Corollary 12.36.17 over any field and `RelPrinc_{4, closed}` over every
field of characteristic `p` give `PatchFour p`. K5 is not a hypothesis. This is not a proof of K5:
`RelPrinc_{4, closed}` is assumed over every field of characteristic `p`, not only over the
algebraically closed ones (Remark 12.42.4, part 1). -/
theorem patchFour_of_relPrinc_anyField (h1 : kernelOne_of_relPrinc.{u})
    (h2 : kernelTwo_of_relPrinc_anyField.{u})
    (hR : ∀ (k : Type u) [Field k] [CharP k p], RelPrincFourClosed k) : PatchFour.{u} p :=
  (patchFour_iff_forall_targetEightOver p).2 fun k _ _ =>
    targetEightOver_of_relPrinc_anyField h1 h2 (hR k)

/-- **The route of #686 through the local problem over every field, with no K5.** The hypotheses
of `patchFour_of_relPrinc_anyField`. This is a structure in `Prop`, not an axiom.
* `kernelOne`: Theorem 12.32.22, proved in the handbook.
* `kernelTwo`: Corollary 12.36.17 over any field, with Theorem 12.42.2, part 2, proved in the
  handbook.
* `relPrinc`: `RelPrinc_{4, closed}(k)` for every field of characteristic `p`, open. -/
structure RelPrincRouteAnyField (p : ℕ) : Prop where
  kernelOne : kernelOne_of_relPrinc.{u}
  kernelTwo : kernelTwo_of_relPrinc_anyField.{u}
  relPrinc : ∀ (k : Type u) [Field k] [CharP k p], RelPrincFourClosed k

/-- The route of #686 through the local problem over every field gives `PatchFour p`
(Corollary 12.42.3, part 1). -/
theorem RelPrincRouteAnyField.patchFour (h : RelPrincRouteAnyField.{u} p) : PatchFour.{u} p :=
  patchFour_of_relPrinc_anyField h.kernelOne h.kernelTwo h.relPrinc

/-- The route over every field gives the hypotheses of the route over the algebraically closed
fields. Its field `kFive` holds only because its conclusion `PatchFour p` holds: no descent from
`k̄` to `k` is proved (Remark 12.36.19, part 2, and Remark 12.42.4, part 1). -/
theorem RelPrincRouteAnyField.toRelPrincRoute (h : RelPrincRouteAnyField.{u} p) :
    RelPrincRoute.{u} p where
  kernelOne := h.kernelOne
  kernelTwo := kernelTwo_of_relPrinc_of_anyField h.kernelTwo
  relPrinc := fun k _ _ _ => h.relPrinc k
  kFive := fun _ => h.patchFour

end AllFields

end Singularity.T8ReductionSpine
