/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.KrullDimension.LocalRing
import Singularity.Valuation.T3TameClosureDescent
import Singularity.Valuation.T3SplitDiscOfTypeFour

/-!
# The theorem of Temkin on fields of type 4

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K4 of the proof tree, module 9 of the route C plan. It proves the field form `T3QuotedInputs.TemkinTypeFourSplit` of [Tem13, Theorem 3.2.3] from Theorem B (`T3TameClosureDescent.exists_generator`, Theorem 7.13.35 of Volume 9 of the handbook). The five named hypotheses of Theorem B stay named hypotheses. The proof is the proof of Theorem 7.13.36 of the handbook.

## Main results

* `Singularity.T3TypeFourSplit.KummerRegularStatement`, `TypeFourGeneratorStatement`, `TameClosedStatement`, `TameTypeFourStatement` and `TameKummerDescentStatement`: the hypotheses `hreg`, `hA`, `htame`, `htype` and `hdesc` of `T3TameClosureDescent.exists_generator`, for each base and each field. They are Lemma 7.13.33, part 1, Theorem 7.13.29 (Theorem A), Lemma 7.13.32, part 1, Lemma 7.13.33, part 3, and Theorem 7.4.41, part 1, in the Kummer case.
* `Singularity.T3TypeFourSplit.TypeFourSplitStatement`: Theorem 7.13.36 (Theorem C) for a valued field `Ω` with values in `ℝ≥0`.
* `Singularity.T3TypeFourSplit.residueAlgClosed_limitField` and `isOneDimTypeFour_limitField`: Step 2 of the proof of Theorem 7.13.36. Let `L` be the closure of `A = K ∩ k^a`. The residue field of `L` is algebraically closed, and `K` is one-dimensional of type 4 over `L`.
* `Singularity.T3TypeFourSplit.exists_finset_of_subset_closure`: Step 3 of the proof of Theorem 7.13.36, the stabilisation of the degrees. If `K` is the closure of `A(T)` for a subfield `A ≤ K`, then `K` is the closure of `k(B)(T)` for a finite set `B ⊆ A`.
* `Singularity.T3TypeFourSplit.typeFourSplitStatement_of_parts`: Theorem 7.13.36 from the five named hypotheses.
* `Singularity.T3TypeFourSplit.mulArchimedean_of_ringKrullDim_eq_one` and `exists_valuation_le_iff`: a valuation ring `W` of dimension one has an archimedean value group, and it is the valuation ring of a valuation with values in `ℝ≥0`.
* `Singularity.T3TypeFourSplit.temkinTypeFourSplit_of_typeFourSplit`: `TemkinTypeFourSplit p` from Theorem 7.13.36 for valued fields.
* `Singularity.T3TypeFourSplit.temkinTypeFourSplit_of_parts`: `TemkinTypeFourSplit p` from the five named hypotheses.

## The proof

Step 1 (`k` algebraically closed in `K`). Theorem B (`T3TameClosureDescent.exists_generator`) gives `T ∈ K` with `K = cl k(T)`.

Step 2 (the reduction). Let `A = K ∩ k^a` and let `L` be the closure of `A`. The field `L` is perfect, because a `p`-th root of `a ∈ A` lies in `k(a)`, which is perfect. An element that is algebraic over `L` is a limit of elements of `k^a` (Krasner, `T3SplitDisc.isLimit_of_isIntegral`). This gives the residue field of `L` and the coordinate of `K` over `L`. The field `L` is algebraically closed in `K` by `T3SplitCriterion.mem_limitField_of_isAlgebraic`. Step 1 over `L` gives `T ∈ K` with `K = cl L(T)`, so `K` is the closure of `A(T)`.

Step 3 (the stabilisation, which does not use [Tem3, Corollary 6.3.4]). Let `z` be the coordinate of `K` over `k`, with `dist(z, k^a) ≥ r`. The field `K` is finite over `cl k(z)`, because the finite set `G` of the coordinate is algebraic over `cl k(z)`. Choose `z' ∈ A(T)` with `v (z' - z) < r`. Lemmas 7.13.27 and 7.13.28 (`T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist`) show that `K` is finite over `M = cl k(z')`. The element `z'` lies in `k(B₀)(T)` for a finite set `B₀ ⊆ A`. For a finite set `B` with `B₀ ⊆ B ⊆ A`, let `N_B = cl k(B)(T)`. Then `M ≤ N_B ≤ K`. The `M`-subspaces `N_B` of `K` have a maximal element `N_{B₁}`, because `K` has a finite dimension over `M`. For `a ∈ A`, the field `N_{B₁ ∪ {a}}` contains `N_{B₁}`, so it is equal to `N_{B₁}`, and `a ∈ N_{B₁}`. So `A(T) ⊆ N_{B₁}` and `K = N_{B₁}`. The handbook chooses `B₁` with a minimal degree `[K : N_{B₁}]`. A maximal subspace is the same choice.

Step 4 (the valuation ring). In `TemkinTypeFourSplit` the field `Ω` has a valuation ring `W` of dimension one. The value group of `W` is archimedean: for `v a > 1` and `v b > 1` the element `b⁻¹` is in the radical of the ideal `(a⁻¹)`, so `v a ≤ v b ^ n` for some `n`. So there is a strictly monotone map from the value group to `ℝ≥0` (`Singularity.exists_strictMono_nnreal`), and `W` is the valuation ring of a valuation `v` with values in `ℝ≥0`. With `v`, the field `Ω` is a valued field, and the sequential completeness of `W` makes `Ω` complete.

## The scope

* The five hypotheses of Theorem B (`hreg`, `hA`, `htame`, `htype` and `hdesc`) are named hypotheses of `temkinTypeFourSplit_of_parts`. Boxes K2 and K3 of #673 prove them. Each one can be removed when its proof is in the library.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.13: Lemmas 7.13.27 and 7.13.28, Theorem 7.13.29, Lemmas 7.13.32 and 7.13.33, Theorem 7.13.35 and Theorem 7.13.36. Section 7.4: Lemma 7.4.39 and Theorem 7.4.41.
* The route C report, Sections 5 and 7.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), 65-119, Section 3.2, Theorem 3.2.3.
* [Tem3] M. Temkin, Stable modification of relative curves, J. Algebraic Geom. 19 (2010), Section 6.3.
-/

open scoped NNReal Polynomial Topology

open Polynomial IntermediateField

namespace Singularity

namespace T3TypeFourSplit

open T3QuotedInputs T3PDegreeAtMostM T3SplitDisc T3SplitCriterion T3AxSenTate T3OrthogonalPerturb
  T3TameClosureDescent

universe u

/-! ### The three parts -/

section Statements

/-- **Lemma 7.13.33, part 1** (Volume 9 of the handbook, with Lemma 7.4.39, parts 1 and 2). Let `k` be closed and perfect, with a valuation that is not trivial on `k` and an algebraically closed residue field. Let `K` be closed and one-dimensional of type 4 over `k`, with `k` algebraically closed in `K`. Then each Kummer field `M` over `k` is algebraically closed in `K ⊔ M`.

This is the hypothesis `hreg` of `T3TameClosureDescent.exists_generator`, for each base `k` and each field `K`. -/
def KummerRegularStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (Ω : Type u) [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] [CharP Ω p] (k K : Subfield Ω),
    IsClosed (k : Set Ω) → (∀ a ∈ k, ∃ b ∈ k, b ^ p = a) →
    (∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) →
    ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k → IsClosed (K : Set Ω) →
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K →
    (∀ x ∈ K, IsAlgebraic k x → x ∈ k) →
    ∀ M, IsKummerField p k M → ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M

/-- **Theorem A** (Volume 9, Theorem 7.13.29 of the handbook, [Tem3, Theorem 6.3.1(i)] in the type 4 case, Theorem A of the route C report). Let `k'` be closed, perfect and tame-closed. Let `L` be one-dimensional of type 4 over `k'` and split over `k'`. Then each element of `L` is a limit of elements of `k'(t)` for some `t ∈ L`.

This is the hypothesis `hA` of `T3TameClosureDescent.exists_generator`, the statement of `exists_generator_of_isSplitOver` of box K3, chain A. -/
def TypeFourGeneratorStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (Ω : Type u) [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] [CharP Ω p] (k' L : Subfield Ω),
    IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
    (∀ a ∈ k', ∃ b ∈ k', b ^ p = a) →
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
    IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
    ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert t (k' : Set Ω))) y

/-- **Lemma 7.13.32, part 1, the first claim** (Volume 9 of the handbook). Let `k` be closed and perfect, with a valuation that is not trivial on `k` and an algebraically closed residue field. Then the closure `k_m` of the tame closure of `k` is tame-closed.

This is the hypothesis `htame` of `T3TameClosureDescent.exists_generator`, for each base `k`. -/
def TameClosedStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (Ω : Type u) [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] [CharP Ω p] (k : Subfield Ω),
    IsClosed (k : Set Ω) → (∀ a ∈ k, ∃ b ∈ k, b ^ p = a) →
    (∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) →
    ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k →
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring (tameClosure p k).topologicalClosure

/-- **Lemma 7.13.33, part 3** (Volume 9 of the handbook). Let `k` be closed and perfect, with a valuation that is not trivial on `k` and an algebraically closed residue field. Let `K` be closed and one-dimensional of type 4 over `k`, with `k` algebraically closed in `K`. Then `K_m`, the closure of `K k_t`, is one-dimensional of type 4 over `k_m`.

This is the hypothesis `htype` of `T3TameClosureDescent.exists_generator`, for each base `k` and each field `K`. -/
def TameTypeFourStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (Ω : Type u) [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] [CharP Ω p] (k K : Subfield Ω),
    IsClosed (k : Set Ω) → (∀ a ∈ k, ∃ b ∈ k, b ^ p = a) →
    (∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) →
    ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k → IsClosed (K : Set Ω) →
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K →
    (∀ x ∈ K, IsAlgebraic k x → x ∈ k) →
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure (K ⊔ tameClosure p k).topologicalClosure

/-- **The tame descent in the Kummer case** (Volume 9, Theorem 7.4.41, part 1, of the handbook, with Lemma 7.4.39, Step 4 of the proof of Theorem 7.13.35). Let `k` be closed and perfect, with a valuation that is not trivial on `k` and an algebraically closed residue field. Let `K` be closed and one-dimensional of type 4 over `k`, with `k` algebraically closed in `K`. If `K ⊔ M` is the closure of `M(Y)` for a Kummer field `M` over `k` and some `Y ∈ K ⊔ M`, then `K` is the closure of `k(T)` for some `T ∈ K`.

This is the hypothesis `hdesc` of `T3TameClosureDescent.exists_generator`, for each base `k` and each field `K`. Box K2 proves it as `tameGeneratorDescent_of_kummer`. -/
def TameKummerDescentStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (Ω : Type u) [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] [CharP Ω p] (k K : Subfield Ω),
    IsClosed (k : Set Ω) → (∀ a ∈ k, ∃ b ∈ k, b ^ p = a) →
    (∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) →
    ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k → IsClosed (K : Set Ω) →
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K →
    (∀ x ∈ K, IsAlgebraic k x → x ∈ k) →
    ∀ M, IsKummerField p k M → ∀ Y ∈ K ⊔ M, K ⊔ M = adjoinClosure M Y →
      ∃ T ∈ K, K = adjoinClosure k T

/-- **Theorem C** (Volume 9, Theorem 7.13.36 of the handbook, Theorem C of the route C report). Let `k` be closed and perfect, with a valuation that is not trivial on `k` and an algebraically closed residue field. Let `K` be closed and one-dimensional of type 4 over `k`. Then there are a finite set `B ⊆ K` of elements that are algebraic over `k` and an element `T ∈ K` such that `K` is the closure of `k(B)(T)`.

This is `T3QuotedInputs.TemkinTypeFourSplit` for a valued field `Ω` with values in `ℝ≥0`. -/
def TypeFourSplitStatement (p : ℕ) : Prop :=
  p.Prime → ∀ (Ω : Type u) [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] [CharP Ω p] (k K : Subfield Ω),
    IsClosed (k : Set Ω) → (∀ a ∈ k, ∃ b ∈ k, b ^ p = a) →
    (∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) →
    ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k → IsClosed (K : Set Ω) →
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K →
    ∃ (B : Finset Ω) (T : Ω), (∀ b ∈ B, b ∈ K ∧ IsAlgebraic k b) ∧ T ∈ K ∧
      (K : Set Ω) ⊆ closure (Subfield.closure (insert T ((k : Set Ω) ∪ B)) : Set Ω)

end Statements

/-! ### Values and limits -/

section Values

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-- The valuation of the valuation ring of `v` has the same order as `v`. -/
theorem valuationSubring_lt_iff {x y : Ω} :
    (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation x <
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation y ↔
      Valued.v x < Valued.v y :=
  (Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)).lt_iff_lt.symm

/-- The valuation of the valuation ring of `v` has the same order as `v`. -/
theorem valuationSubring_le_iff {x y : Ω} :
    (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation x ≤
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation y ↔
      Valued.v x ≤ Valued.v y :=
  (Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)).le_iff_le.symm

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- The points of `limitField A` are the points of the closure of `A`. -/
theorem coe_limitField (A : Subfield Ω) :
    (limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring A : Set Ω) = closure (A : Set Ω) := by
  ext y
  rw [SetLike.mem_coe, mem_limitField, T3BaseChangeHR.isLimit_iff_mem_closure]

omit [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- A perfect field in the plain form is a perfect field. -/
theorem perfectField_of_forall (p : ℕ) [Fact p.Prime] [CharP Ω p] {k : Subfield Ω}
    (hk : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) : PerfectField k := by
  have : CharP k p := (RingHom.charP_iff_charP (algebraMap k Ω) p).2 inferInstance
  have : PerfectRing k p := PerfectRing.ofSurjective k p fun a => by
    obtain ⟨b, hb, hba⟩ := hk a a.2
    exact ⟨⟨b, hb⟩, Subtype.ext (by simp [frobenius_def, hba])⟩
  exact PerfectRing.toPerfectField k p

end Values

/-! ### Step 2: the closure of `K ∩ k^a` -/

section Reduction

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **Elements that are algebraic over the closure of `K ∩ k^a` are limits of elements of `k^a`.** This is Krasner's lemma in the form `T3SplitDisc.isLimit_of_isIntegral`. -/
theorem isLimit_algClosure_of_isAlgebraic {k K : Subfield Ω} {x : Ω}
    (hx : IsAlgebraic (limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K)) x) :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k) x := by
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have hrange : Set.range (algebraMap (algebraicClosure k Ω) Ω) = (algClosure k : Set Ω) := by
    ext y
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have hL : ∀ b ∈ limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K),
      IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Set.range (algebraMap (algebraicClosure k Ω) Ω)) b := fun b hb =>
    hrange ▸ IsLimit.mono ((mem_limitField _).1 hb) (fun y hy => (Subfield.mem_inf.1 hy).1)
  have hxa := isLimit_of_isIntegral (Valued.v : Valuation Ω ℝ≥0).valuationSubring hL hx.isIntegral
  rwa [hrange] at hxa

variable (p : ℕ) [Fact p.Prime] [CharP Ω p]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **The field `K ∩ k^a` is perfect** if `k` is perfect. A `p`-th root of `c ∈ K ∩ k^a` lies in `k(c)`, which is algebraic over the perfect field `k`. -/
theorem exists_pow_eq_of_mem_inf {k K : Subfield Ω} (hk : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a)
    (hkK : k ≤ K) {c : Ω} (hc : c ∈ algClosure k ⊓ K) :
    ∃ d ∈ algClosure k ⊓ K, d ^ p = c := by
  have : PerfectField k := perfectField_of_forall p hk
  have hcalg : IsIntegral k c := (mem_algebraicClosure_iff.1 (Subfield.mem_inf.1 hc).1).isIntegral
  set F : IntermediateField k Ω := k⟮c⟯ with hF
  have : FiniteDimensional k F := IntermediateField.adjoin.finiteDimensional hcalg
  have : Algebra.IsAlgebraic k F := Algebra.IsAlgebraic.of_finite k F
  have : PerfectField F := Algebra.IsAlgebraic.perfectField k
  have : CharP F p := (RingHom.charP_iff_charP (algebraMap F Ω) p).2 inferInstance
  have : PerfectRing F p := PerfectField.toPerfectRing p
  obtain ⟨e, he⟩ := surjective_frobenius F p ⟨c, IntermediateField.mem_adjoin_simple_self k c⟩
  have he' : (e : Ω) ^ p = c := by
    have := congrArg (fun x : F => (x : Ω)) he
    simpa [frobenius_def] using this
  refine ⟨e, Subfield.mem_inf.2 ⟨?_, ?_⟩, he'⟩
  · exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic e).algHom F.val)
  · have hFK : F.toSubfield ≤ K := by
      rw [hF, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro x (⟨a, rfl⟩ | hx)
      · exact hkK a.2
      · rw [Set.mem_singleton_iff.mp hx]
        exact (Subfield.mem_inf.1 hc).2
    exact hFK e.2

/-- **The closure of `K ∩ k^a` is perfect** if `k` is perfect (Step 2 of the proof of Theorem 7.13.36). The `p`-th power map keeps limits: `v (b - d) ^ p = v (b ^ p - d ^ p)`. -/
theorem exists_pow_eq_of_mem_limitField {k K : Subfield Ω} (hk : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a)
    (hkK : k ≤ K) {a : Ω}
    (ha : a ∈ limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K)) :
    ∃ b ∈ limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K), b ^ p = a := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
  refine ⟨b, ?_, hb⟩
  rw [← SetLike.mem_coe, coe_limitField, mem_closure_iff_valuation] at ha ⊢
  intro ε hε
  obtain ⟨c, hc, hac⟩ := ha (ε ^ p) (pow_pos hε p)
  obtain ⟨d, hd, hdc⟩ := exists_pow_eq_of_mem_inf p hk hkK hc
  refine ⟨d, hd, ?_⟩
  have h1 : (b - d) ^ p = a - c := by rw [sub_pow_char, hb, hdc]
  have h2 : Valued.v (b - d) ^ p < ε ^ p := by rw [← map_pow, h1]; exact hac
  exact lt_of_pow_lt_pow_left₀ p hε.le h2

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [Fact p.Prime] [CharP Ω p] in
/-- An element of `k` is algebraic over `k`. -/
theorem mem_algClosure_of_mem {k : Subfield Ω} {x : Ω} (hx : x ∈ k) : x ∈ algClosure k :=
  mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : k))

omit [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [Fact p.Prime] [CharP Ω p] in
/-- The field `k` lies in the closure of `K ∩ k^a`. -/
theorem le_limitField {k K : Subfield Ω} (hkK : k ≤ K) :
    k ≤ limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K) := fun _ hx =>
  (mem_limitField _).2 (isLimit_of_mem _ (Subfield.mem_inf.2 ⟨mem_algClosure_of_mem hx, hkK hx⟩))

omit [IsAlgClosed Ω] [Fact p.Prime] [CharP Ω p] in
/-- The closure of a subfield of a closed field `K` lies in `K`. -/
theorem limitField_le {A K : Subfield Ω} (hAK : A ≤ K) (hKc : IsClosed (K : Set Ω)) :
    limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring A ≤ K := fun _ hy =>
  T3BaseChangeHR.isClosedField_iff.2 hKc _ (((mem_limitField _).1 hy).mono fun _ h => hAK h)

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [Fact p.Prime] [CharP Ω p] in
/-- **The residue field of the closure of `K ∩ k^a`** (Step 2 of the proof of Theorem 7.13.36). If the residue field of `k` is algebraically closed, then so is the residue field of the closure `L` of `K ∩ k^a`. An element `x` that is algebraic over `L` with `v x ≤ 1` is near some `α ∈ k^a` with `v α ≤ 1`, and `α` is near some `c ∈ k`. -/
theorem residueAlgClosed_limitField {k K : Subfield Ω} (hkK : k ≤ K)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) :
    ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K)) := by
  intro x hx hx1
  obtain ⟨α, hα, hxα⟩ := isLimit_algClosure_of_isAlgebraic hx 1 one_ne_zero
  rw [map_one] at hxα
  have hα1 : (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation α ≤ 1 := by
    have h : α = x - (x - α) := by ring
    rw [h]
    exact (Valuation.map_sub _ _ _).trans (max_le hx1 hxα.le)
  obtain ⟨c, hc, hαc⟩ := hres α (mem_algebraicClosure_iff.1 hα) hα1
  refine ⟨c, le_limitField hkK hc, ?_⟩
  have h : x - c = (x - α) + (α - c) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hxα hαc

omit [Fact p.Prime] [CharP Ω p] in
/-- **`K` is one-dimensional of type 4 over the closure of `K ∩ k^a`** (Step 2 of the proof of Theorem 7.13.36). The coordinate `z` of `K` over `k` is also a coordinate over the closure `L`, because an element that is algebraic over `L` is a limit of elements of `k^a`. -/
theorem isOneDimTypeFour_limitField {k K : Subfield Ω} (hKc : IsClosed (K : Set Ω))
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K) :
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K)) K := by
  have hkL := le_limitField hT.le
  obtain ⟨z, hzK, hz, G, hG, hKG⟩ := hT.coord
  have hmono : Subfield.closure (insert z (k : Set Ω)) ≤ Subfield.closure (insert z
      (limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (algClosure k ⊓ K) : Set Ω)) :=
    Subfield.closure_mono (Set.insert_subset_insert fun _ h => hkL h)
  refine ⟨limitField_le inf_le_right hKc, ⟨z, hzK, fun h => hz ?_, G, fun g hg => ?_, fun y hy => ?_⟩,
    fun x hx hx0 => ?_⟩
  · exact isLimit_trans _ h fun b hb =>
      (isLimit_algClosure_of_isAlgebraic hb).mono fun y hy => mem_algebraicClosure_iff.1 hy
  · obtain ⟨hgK, f, hf0, hfc, hfg⟩ := hG g hg
    exact ⟨hgK, f, hf0, fun i => (hfc i).mono fun _ h => hmono h, hfg⟩
  · exact Subfield.closure_mono (Set.union_subset_union_right _ fun x hx =>
      IsLimit.mono hx fun _ h => hmono h) (hKG y hy)
  · obtain ⟨α, hα, h⟩ := hT.approx x hx hx0
    obtain ⟨q, hq0, hqα⟩ := hα
    refine ⟨α, ⟨q.map (Subfield.inclusion hkL),
      (Polynomial.map_ne_zero_iff (Subfield.inclusion hkL).injective).2 hq0, ?_⟩, h⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hqα

end Reduction

/-! ### Step 3: the stabilisation of the degrees -/

section Stabilise

variable {Ω : Type*} [Field Ω]

/-- **An element of a generated field is in the field of a finite part.** If `x` lies in the field that `s` generates, then `x` lies in the field that a finite set `B ⊆ s` generates. -/
theorem exists_finset_of_mem_closure {s : Set Ω} {x : Ω} (hx : x ∈ Subfield.closure s) :
    ∃ B : Finset Ω, (B : Set Ω) ⊆ s ∧ x ∈ Subfield.closure (B : Set Ω) := by
  classical
  have hl : ∀ B C : Finset Ω, Subfield.closure (B : Set Ω) ≤ Subfield.closure ((B ∪ C : Finset Ω) : Set Ω) :=
    fun B C => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hr : ∀ B C : Finset Ω, Subfield.closure (C : Set Ω) ≤ Subfield.closure ((B ∪ C : Finset Ω) : Set Ω) :=
    fun B C => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hu : ∀ B C : Finset Ω, (B : Set Ω) ⊆ s → (C : Set Ω) ⊆ s → ((B ∪ C : Finset Ω) : Set Ω) ⊆ s :=
    fun B C hB hC => by rw [Finset.coe_union]; exact Set.union_subset hB hC
  induction hx using Subfield.closure_induction with
  | mem x hx => exact ⟨{x}, by simpa using hx, Subfield.subset_closure (by simp)⟩
  | one => exact ⟨∅, by simp, one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B, hB, hxB⟩ := hx
    obtain ⟨C, hC, hyC⟩ := hy
    exact ⟨B ∪ C, hu B C hB hC, add_mem (hl B C hxB) (hr B C hyC)⟩
  | neg x _ hx =>
    obtain ⟨B, hB, hxB⟩ := hx
    exact ⟨B, hB, neg_mem hxB⟩
  | inv x _ hx =>
    obtain ⟨B, hB, hxB⟩ := hx
    exact ⟨B, hB, inv_mem hxB⟩
  | mul x y _ _ hx hy =>
    obtain ⟨B, hB, hxB⟩ := hx
    obtain ⟨C, hC, hyC⟩ := hy
    exact ⟨B ∪ C, hu B C hB hC, mul_mem (hl B C hxB) (hr B C hyC)⟩

variable [Valued Ω ℝ≥0] [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [CompleteSpace Ω]

omit [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- **`K` has a finite degree over the closure of `k(z)`** for the coordinate `z` of a field `K` that is one-dimensional of type 4 over `k` (Volume 9, Definition 7.13.2 of the handbook). The finite set `G` of the coordinate is algebraic over `cl k(z)`, and `K` lies in the field that `cl k(z)` and `G` generate. -/
theorem finiteDimensional_of_coord {k K : Subfield Ω} {z : Ω} (hzK' : adjoinClosure k z ≤ K)
    {G : Finset Ω}
    (hG : ∀ g ∈ G, g ∈ K ∧ ∃ f : Polynomial Ω, f ≠ 0 ∧
      (∀ i, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) (f.coeff i)) ∧ f.eval g = 0)
    (hKG : ∀ y ∈ K, y ∈ Subfield.closure ((G : Set Ω) ∪
      {x | IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) x})) :
    FiniteDimensional (adjoinClosure k z) (Subfield.extendScalars hzK') := by
  set Mz := adjoinClosure k z with hMz
  have hmem : ∀ x, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) x → x ∈ Mz := fun x hx =>
    T3BaseChangeHR.isLimit_iff_mem_closure.1 hx
  have hGint : ∀ g ∈ (G : Set Ω), IsIntegral Mz g := fun g hg => by
    obtain ⟨-, f, hf0, hfc, hfg⟩ := hG g hg
    have hlift : f ∈ Polynomial.lifts (algebraMap Mz Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun n => ⟨⟨_, hmem _ (hfc n)⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts f).1 hlift
    refine IsAlgebraic.isIntegral ⟨q, ?_, ?_⟩
    · rintro rfl
      exact hf0 (by rw [← hq, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, hfg]
  let E : IntermediateField Mz Ω := IntermediateField.adjoin Mz (G : Set Ω)
  have : FiniteDimensional Mz E := IntermediateField.finiteDimensional_adjoin hGint
  have hle : ∀ ω ∈ K, ω ∈ E := fun ω hω => by
    have h2 : Subfield.closure ((G : Set Ω) ∪ {x | IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) x}) ≤ E.toSubfield := by
      rw [Subfield.closure_le]
      rintro x (hx | hx)
      · exact IntermediateField.subset_adjoin Mz _ hx
      · exact E.algebraMap_mem ⟨x, hmem x hx⟩
    exact h2 (hKG ω hω)
  obtain ⟨x, -, hx⟩ := exists_span_of_finiteDimensional E
  exact (finiteDimensional_of_subset_span hzK' x fun ω hω => hx ω (hle ω hω)).1

/-- **The stabilisation of the degrees** (Volume 9, Theorem 7.13.36, Step 3, of the handbook). Let `A ≤ K`, with `K` closed and one-dimensional of type 4 over `k`, and with a valuation that is not trivial on `k`. Let `T ∈ K`, and let `K` be the closure of `A(T)`. Then `K` is the closure of `k(B)(T)` for a finite set `B ⊆ A`.

The coordinate `z` of `K` has a positive distance `r` to `k^a`, and `K` is finite over `cl k(z)`. Take `z' ∈ A(T)` with `v (z' - z) < r`. By Lemmas 7.13.27 and 7.13.28, `K` is finite over `M = cl k(z')`. The element `z'` lies in `k(B₀)(T)` for a finite set `B₀ ⊆ A`. For `B₀ ⊆ B ⊆ A`, the field `N_B = cl k(B)(T)` is an `M`-subspace of `K`. Take `B₁` with a maximal `N_{B₁}`. Then each `a ∈ A` lies in `N_{B₁ ∪ {a}} = N_{B₁}`, so `K = N_{B₁}`. This proof does not use [Tem3, Corollary 6.3.4]. -/
theorem exists_finset_of_subset_closure {k K A : Subfield Ω}
    (hkv : ∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) (hKc : IsClosed (K : Set Ω))
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K) (hAK : A ≤ K) {T : Ω} (hTK : T ∈ K)
    (hK : (K : Set Ω) ⊆ closure (Subfield.closure (insert T (A : Set Ω)) : Set Ω)) :
    ∃ B : Finset Ω, (B : Set Ω) ⊆ A ∧
      (K : Set Ω) ⊆ closure (Subfield.closure (insert T ((k : Set Ω) ∪ B)) : Set Ω) := by
  classical
  obtain ⟨z, hzK, hz, G, hG, hKG⟩ := hT.coord
  -- The distance `r` from `z` to `k^a`.
  obtain ⟨r, hr, hzr⟩ : ∃ r : ℝ≥0, 0 < r ∧ ∀ γ : Ω, IsAlgebraic k γ → r ≤ Valued.v (z - γ) := by
    by_contra hne
    refine hz fun w hw0 => ?_
    have hw : 0 < Valued.v w := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hw0)
    obtain ⟨γ, hγ, hlt⟩ : ∃ γ, IsAlgebraic k γ ∧ Valued.v (z - γ) < Valued.v w := by
      by_contra h'
      exact hne ⟨_, hw, fun γ hγ => not_lt.1 fun h => h' ⟨γ, hγ, h⟩⟩
    exact ⟨γ, hγ, valuationSubring_lt_iff.2 hlt⟩
  -- The degree of `K` over `cl k(z)` is finite.
  have hzK' : adjoinClosure k z ≤ K := adjoinClosure_le hT.le hzK hKc
  have hfin := finiteDimensional_of_coord hzK' hG hKG
  -- An element `z' ∈ A(T)` near `z`.
  have hzc := hK hzK
  rw [mem_closure_iff_valuation] at hzc
  obtain ⟨z', hz'A, hzz'⟩ := hzc r hr
  have hzz : Valued.v (z' - z) < r := by rwa [Valuation.map_sub_swap]
  have hz'K : z' ∈ K :=
    Subfield.closure_le.2 (Set.insert_subset hTK (SetLike.coe_subset_coe.2 hAK)) hz'A
  obtain ⟨B₀', hB₀', hz'B₀'⟩ := exists_finset_of_mem_closure hz'A
  set B₀ := B₀'.filter (· ∈ A) with hB₀
  have hB₀A : (B₀ : Set Ω) ⊆ A := fun x hx => (Finset.mem_filter.1 hx).2
  have hz'B : ∀ B : Finset Ω, B₀ ⊆ B → z' ∈ Subfield.closure (insert T ((k : Set Ω) ∪ B)) :=
    fun B hB => by
    refine Subfield.closure_mono ?_ hz'B₀'
    intro x hx
    rcases hB₀' hx with rfl | hxA
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Or.inr (hB (Finset.mem_filter.2 ⟨hx, hxA⟩)))
  -- The fields `N_B`.
  set N : Finset Ω → Subfield Ω := fun B =>
    (Subfield.closure (insert T ((k : Set Ω) ∪ B))).topologicalClosure with hN
  have hNc : ∀ B, IsClosed (N B : Set Ω) := fun B => Subfield.isClosed_topologicalClosure _
  have hNmono : ∀ B C : Finset Ω, B ⊆ C → N B ≤ N C := fun B C h =>
    Subfield.topologicalClosure_minimal _ ((Subfield.closure_mono (Set.insert_subset_insert
      (Set.union_subset_union_right _ (Finset.coe_subset.2 h)))).trans
        (Subfield.le_topologicalClosure _)) (hNc C)
  -- The field `M = cl k(z')`.
  set M := adjoinClosure k z' with hM
  have hMK : M ≤ K := adjoinClosure_le hT.le hz'K hKc
  have hMfin : FiniteDimensional M (Subfield.extendScalars hMK) :=
    (finrank_adjoinClosure_eq_of_lt_dist hkv hr hzr hzz hzK' hMK).1
  have hMN : ∀ B : Finset Ω, B₀ ⊆ B → M ≤ N B := fun B hB =>
    adjoinClosure_le (fun x hx => Subfield.le_topologicalClosure _
        (Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inl hx))))
      (Subfield.le_topologicalClosure _ (hz'B B hB)) (hNc B)
  -- The `M`-subspaces `N_B` of `K`.
  set E := Subfield.extendScalars hMK with hE
  let P : ∀ B : Finset Ω, B₀ ⊆ B → Submodule M E := fun B hB =>
    { carrier := {x | (x : Ω) ∈ N B}
      add_mem' := fun ha hb => (N B).add_mem ha hb
      zero_mem' := (N B).zero_mem
      smul_mem' := fun c x hx => (N B).mul_mem (hMN B hB c.2) hx }
  have hnoeth : IsNoetherian M E := IsNoetherian.iff_fg.2 hMfin
  obtain ⟨P₁, ⟨B₁, hB₁A, hB₀₁, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hnoeth
    {Q | ∃ B : Finset Ω, (B : Set Ω) ⊆ A ∧ ∃ h : B₀ ⊆ B, Q = P B h}
    ⟨P B₀ subset_rfl, B₀, hB₀A, subset_rfl, rfl⟩
  -- Each `a ∈ A` lies in `N_{B₁}`.
  have hAN : ∀ a ∈ A, a ∈ N B₁ := fun a ha => by
    have hsub : P B₁ hB₀₁ ≤ P (insert a B₁) (hB₀₁.trans (Finset.subset_insert _ _)) :=
      fun x hx => hNmono _ _ (Finset.subset_insert _ _) hx
    have hins : ((insert a B₁ : Finset Ω) : Set Ω) ⊆ A := by
      rw [Finset.coe_insert]
      exact Set.insert_subset ha hB₁A
    have heq := eq_of_le_of_not_lt hsub (hmax _ ⟨insert a B₁, hins, hB₀₁.trans (Finset.subset_insert _ _), rfl⟩)
    have hx : (⟨a, hAK ha⟩ : E) ∈ P (insert a B₁) (hB₀₁.trans (Finset.subset_insert _ _)) :=
      show a ∈ N (insert a B₁) from Subfield.le_topologicalClosure _
        (Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr (by simp))))
    rw [← heq] at hx
    exact hx
  refine ⟨B₁, hB₁A, fun y hy => ?_⟩
  have hcl : Subfield.closure (insert T (A : Set Ω)) ≤ N B₁ :=
    Subfield.closure_le.2 (Set.insert_subset (Subfield.le_topologicalClosure _
      (Subfield.subset_closure (Set.mem_insert _ _))) hAN)
  exact closure_minimal hcl (hNc B₁) (hK hy)

end Stabilise

/-! ### Theorem C -/

section TheoremC

/-- **Theorem C** (Volume 9, Theorem 7.13.36 of the handbook) from the five named parts of Theorem B (Theorem 7.13.35).

Step 2: let `L` be the closure of `A = K ∩ k^a`. Then `L` satisfies the hypotheses of Theorem B, and `L` is algebraically closed in `K`. Step 1 over `L`: Theorem B (`T3TameClosureDescent.exists_generator`) gives `T ∈ K` with `K = cl L(T)`. Then `K` is the closure of `A(T)`, because `L` is the closure of `A`. Step 3: the stabilisation `exists_finset_of_subset_closure` gives a finite set `B ⊆ A` with `K = cl k(B)(T)`. -/
theorem typeFourSplitStatement_of_parts {p : ℕ} (hreg : KummerRegularStatement.{u} p)
    (hA : TypeFourGeneratorStatement.{u} p) (htame : TameClosedStatement.{u} p)
    (htype : TameTypeFourStatement.{u} p) (hdesc : TameKummerDescentStatement.{u} p) :
    TypeFourSplitStatement.{u} p := by
  intro hp Ω _ _ _ _ _ _ k K _ hk hkv hres hKc hT
  have : Fact p.Prime := ⟨hp⟩
  set A := algClosure k ⊓ K with hA'
  set L := limitField (Valued.v : Valuation Ω ℝ≥0).valuationSubring A with hL
  have hkL : k ≤ L := le_limitField hT.le
  have hLK : L ≤ K := limitField_le inf_le_right hKc
  have hLc : IsClosed (L : Set Ω) := by
    rw [hL, coe_limitField]
    exact isClosed_closure
  have hLp : ∀ a ∈ L, ∃ b ∈ L, b ^ p = a := fun a ha =>
    exists_pow_eq_of_mem_limitField p hk hT.le ha
  have hLv : ∃ a ∈ L, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 := by
    obtain ⟨a, ha, h⟩ := hkv
    exact ⟨a, hkL ha, h⟩
  have hLres := residueAlgClosed_limitField hT.le hres
  have hTL := isOneDimTypeFour_limitField hKc hT
  have : PerfectField k := perfectField_of_forall p hk
  have hLalg : ∀ x ∈ K, IsAlgebraic L x → x ∈ L := fun x hx halg =>
    mem_limitField_of_isAlgebraic p hT.le (T3BaseChangeHR.isClosedField_iff.2 hKc) hkv hx halg
  -- Step 1 over `L`: Theorem B.
  obtain ⟨T, hTK, hKT⟩ := exists_generator p hLc hLv hLres hLp hLK hKc
    (hreg hp Ω L K hLc hLp hLv hLres hKc hTL hLalg) (hA hp Ω) (htame hp Ω L hLc hLp hLv hLres)
    (htype hp Ω L K hLc hLp hLv hLres hKc hTL hLalg) (hdesc hp Ω L K hLc hLp hLv hLres hKc hTL hLalg)
  -- `K` is the closure of `A(T)`.
  have hK' : (K : Set Ω) ⊆ closure (Subfield.closure (insert T (A : Set Ω)) : Set Ω) := by
    have hle : Subfield.closure (insert T (L : Set Ω)) ≤
        (Subfield.closure (insert T (A : Set Ω))).topologicalClosure := by
      rw [Subfield.closure_le]
      refine Set.insert_subset (Subfield.le_topologicalClosure _
        (Subfield.subset_closure (Set.mem_insert _ _))) fun x hx => ?_
      have hx' : x ∈ closure (A : Set Ω) := by
        rw [← coe_limitField]
        exact hx
      exact closure_mono (fun y hy => Subfield.subset_closure (Set.mem_insert_of_mem _ hy)) hx'
    intro y hy
    have hy' : y ∈ adjoinClosure L T := hKT.le hy
    exact closure_minimal hle (Subfield.isClosed_topologicalClosure _) hy'
  -- Step 3: the stabilisation.
  obtain ⟨B', hB'A, hKB'⟩ := exists_finset_of_subset_closure hkv hKc hT inf_le_right hTK hK'
  exact ⟨B', T, fun b hb => ⟨(Subfield.mem_inf.1 (hB'A hb)).2,
    mem_algebraicClosure_iff.1 (Subfield.mem_inf.1 (hB'A hb)).1⟩, hTK, hKB'⟩

end TheoremC

/-! ### Step 4: the valuation ring of dimension one -/

section Bridge

variable {Ω : Type*} [Field Ω]

/-- **A valuation ring of dimension one has an archimedean value group** (Step 4 of the proof). For `v a > 1` and `v b > 1`, the element `b⁻¹` of the maximal ideal is in the radical of the ideal `(a⁻¹)`, so `b⁻ⁿ = c a⁻¹` with `c ∈ W` for some `n`, and `v a ≤ v b ^ n`. -/
theorem mulArchimedean_of_ringKrullDim_eq_one {W : ValuationSubring Ω} (hW : ringKrullDim W = 1) :
    MulArchimedean W.ValueGroup := by
  have hrad := ((ringKrullDim_eq_one_iff_of_isLocalRing_isDomain (R := W)).1 hW).2
  refine ⟨fun γ g hg => ?_⟩
  obtain ⟨a, rfl⟩ := W.valuation_surjective γ
  obtain ⟨b, rfl⟩ := W.valuation_surjective g
  by_cases ha : W.valuation a ≤ 1
  · exact ⟨0, by rwa [pow_zero]⟩
  rw [not_le] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact absurd ha (not_lt.2 zero_le)
  have hai : W.valuation a⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact (inv_lt_one_of_one_lt₀ ha).le
  have hbi : W.valuation b⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hg
  let a' : W := ⟨a⁻¹, (W.valuation_le_one_iff _).1 hai⟩
  let b' : W := ⟨b⁻¹, (W.valuation_le_one_iff _).1 hbi.le⟩
  have ha' : a' ≠ 0 := fun h => inv_ne_zero ha0 (congrArg Subtype.val h)
  have hbm : b' ∈ IsLocalRing.maximalIdeal W := (W.valuation_lt_one_iff b').2 hbi
  obtain ⟨n, hn⟩ := hrad a' ha' hbm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hv : W.valuation (c : Ω) * W.valuation a⁻¹ = W.valuation b⁻¹ ^ n := by
    rw [← map_mul, ← map_pow]
    congr 1
    have h := congrArg Subtype.val hc
    push_cast at h
    exact h
  have h1 : W.valuation b⁻¹ ^ n ≤ W.valuation a⁻¹ := by
    rw [← hv]
    exact mul_le_of_le_one_left' (W.valuation_le_one c)
  rw [map_inv₀, map_inv₀, inv_pow] at h1
  exact ⟨n, (inv_le_inv₀ (pow_pos (zero_lt_one.trans hg) n)
    (zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 ha0))).1 h1⟩

/-- **A valuation ring of dimension one is the ring of a valuation with values in `ℝ≥0`** (Step 4 of the proof). There is a valuation `v` with values in `ℝ≥0` that has the order of the valuation of `W`. -/
theorem exists_valuation_le_iff {W : ValuationSubring Ω} (hW : ringKrullDim W = 1) :
    ∃ v : Valuation Ω ℝ≥0, ∀ x y : Ω, v x ≤ v y ↔ W.valuation x ≤ W.valuation y := by
  have := mulArchimedean_of_ringKrullDim_eq_one hW
  obtain ⟨φ, hφ⟩ := exists_strictMono_nnreal W.ValueGroup
  exact ⟨{ toFun := fun x => φ (W.valuation x)
           map_zero' := by simp
           map_one' := by simp
           map_mul' := fun x y => by simp
           map_add_le_max' := fun x y =>
             (hφ.monotone (W.valuation.map_add x y)).trans_eq hφ.monotone.map_max },
    fun x y => hφ.le_iff_le⟩

/-- **`TemkinTypeFourSplit` from Theorem C** (Step 4 of the proof). The valuation ring `W` of dimension one is the valuation ring of a valuation `v` with values in `ℝ≥0` (`exists_valuation_le_iff`). With `v`, the field `Ω` is a valued field. The valuation is not trivial, because it is not trivial on `k`, and `Ω` is complete, because `W` is sequentially complete. The closed fields and the limits for `W` are the closed fields and the points of the closures for `v`. -/
theorem temkinTypeFourSplit_of_typeFourSplit {p : ℕ} (hC : TypeFourSplitStatement.{u} p) :
    TemkinTypeFourSplit.{u} p := by
  intro hp Ω _ _ _ W hW hseq k K hk hkc hkv hres hKc hT
  have : CharP Ω p := (expChar_prime_iff Ω hp).1 inferInstance
  obtain ⟨v, hv⟩ := exists_valuation_le_iff hW
  obtain ⟨a, hak, ha0, ha1⟩ := hkv
  have hv0 : v a ≠ 0 := (v.ne_zero_iff).2 ha0
  have hv1 : v a ≠ 1 := by
    intro h
    apply ha1
    apply le_antisymm
    · exact ((hv a 1).1 (h.trans (map_one v).symm).le).trans_eq (map_one _)
    · exact (map_one W.valuation).symm.le.trans ((hv 1 a).1 ((map_one v).trans h.symm).le)
  let : Valued Ω ℝ≥0 := Valued.mk' v
  have hsub : (Valued.v : Valuation Ω ℝ≥0).valuationSubring = W := by
    ext x
    rw [Valuation.mem_valuationSubring_iff, ← W.valuation_le_one_iff]
    show v x ≤ 1 ↔ _
    rw [← map_one v, ← map_one W.valuation]
    exact hv x 1
  subst hsub
  have hnt : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := ⟨⟨a, hv0, hv1⟩⟩
  have : CompleteSpace Ω := T3DenseGenerator.completeSpace_of_isSequentiallyComplete fun s hs => by
    obtain ⟨y, hy⟩ := hseq s fun z hz => by
      obtain ⟨N, hN⟩ := hs (Valued.v z) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))
      exact ⟨N, fun i hi j hj => valuationSubring_lt_iff.2 (hN i j hi hj)⟩
    refine ⟨y, fun ε hε => ?_⟩
    obtain ⟨c, hc0, hcε⟩ := T3DistanceBound.exists_ne_zero_valuation_le (Ω := Ω) hε
    obtain ⟨N, hN⟩ := hy c hc0
    exact ⟨N, fun i hi => (valuationSubring_lt_iff.1 (hN i hi)).trans_le hcε⟩
  obtain ⟨B, T, hB, hTK, hKT⟩ := hC hp Ω k K (T3BaseChangeHR.isClosedField_iff.1 hkc) hk
    ⟨a, hak, hv0, hv1⟩ hres (T3BaseChangeHR.isClosedField_iff.1 hKc) hT
  exact ⟨B, T, hB, hTK, fun y hy => T3BaseChangeHR.isLimit_iff_mem_closure.2 (hKT hy)⟩

/-- **The theorem of Temkin on fields of type 4 from the parts of Theorem B** (Volume 9, Theorem 7.13.36 of the handbook, [Tem13, Theorem 3.2.3] with an algebraically closed residue field). The five named hypotheses are the hypotheses of `T3TameClosureDescent.exists_generator`, for each base and each field:

* `hreg`: Lemma 7.13.33, part 1 (`KummerRegularStatement`).
* `hA`: Theorem A, Theorem 7.13.29 (`TypeFourGeneratorStatement`).
* `htame`: Lemma 7.13.32, part 1 (`TameClosedStatement`).
* `htype`: Lemma 7.13.33, part 3 (`TameTypeFourStatement`).
* `hdesc`: Theorem 7.4.41, part 1, in the Kummer case (`TameKummerDescentStatement`). -/
theorem temkinTypeFourSplit_of_parts {p : ℕ} (hreg : KummerRegularStatement.{u} p)
    (hA : TypeFourGeneratorStatement.{u} p) (htame : TameClosedStatement.{u} p)
    (htype : TameTypeFourStatement.{u} p) (hdesc : TameKummerDescentStatement.{u} p) :
    TemkinTypeFourSplit.{u} p :=
  temkinTypeFourSplit_of_typeFourSplit (typeFourSplitStatement_of_parts hreg hA htame htype hdesc)

/-- **The split disc from the parts of Theorem B** (Volume 9, Theorem 7.4.47, part 2, and Theorem 7.13.36 of the handbook). `temkinTypeFourSplit_of_parts` with `T3SplitDiscOfTypeFour.temkinSplitDiscOver_of_typeFour` gives `TemkinSplitDiscOver p` from the same five named hypotheses. -/
theorem temkinSplitDiscOver_of_parts {p : ℕ} (hreg : KummerRegularStatement.{u} p)
    (hA : TypeFourGeneratorStatement.{u} p) (htame : TameClosedStatement.{u} p)
    (htype : TameTypeFourStatement.{u} p) (hdesc : TameKummerDescentStatement.{u} p) :
    TemkinSplitDiscOver.{u} p :=
  T3SplitDiscOfTypeFour.temkinSplitDiscOver_of_typeFour
    (temkinTypeFourSplit_of_parts hreg hA htame htype hdesc)

end Bridge

end T3TypeFourSplit

end Singularity
