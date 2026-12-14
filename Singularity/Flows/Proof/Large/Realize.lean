/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Singularity.Flows.Proof.Large.Extension

/-!
# Realizing countable data of a valued field in a large valued field

Let `(Q, μ)` be an algebraically closed valued field over `k` and `(P, w)` a large valued field over `k` (`Singularity.IsLargeValuedField`). An isometric `k`-embedding into `P` of an intermediate field of `Q` of countable transcendence degree extends isometrically to an intermediate field that contains any given sequence of elements of `Q`. This is the step of item F38L of the plan for Statement F that realizes an ultrapower limit inside `P`.

The extension is built one element at a time. A stage is an algebraically closed intermediate field `A` of countable transcendence degree with an isometric embedding `τ`. To add `z ∉ A`, choose `b ∈ P` with `w (b - τ c) = μ (z - c)` for every `c ∈ A` (`Singularity.LargeField.exists_valuation_sub_eq`): if the distance from `z` to `A` is attained at `c₀`, take `b = τ c₀ + t` with `t` of the right value and residually far from `τ(A)`, which exists since the residue field of `P` is large; otherwise spherical completeness gives `b`. Since `A` is algebraically closed, every polynomial over `A` splits, so `w (G^τ(b)) = μ (G(z))` for every `G`, and `τ` extends to `A(z)` sending `z` to `b`, then to the algebraic closure of `A(z)` in `Q`. The union of the stages along the sequence is the required field.

## Main results

* `Singularity.LargeField.trdeg_le_add_of_le_adjoin`: `trdeg_k G ≤ trdeg_k F + #s` when `G ⊆ F(s)`.
* `Singularity.LargeField.exists_valuation_sub_eq`: a point of `P` at the same distances from `τ(A)` as `z` from `A`.
* `Singularity.LargeField.exists_realize`: the extension to a field containing a given sequence.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Polynomial

namespace Singularity.LargeField

universe u

section Trdeg

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]

/-- If `F ⊆ G ⊆ F(s)` then `trdeg_k G ≤ trdeg_k F + #s`. -/
theorem trdeg_le_add_of_le_adjoin {F G : IntermediateField k E} {s : Set E} (hFG : F ≤ G)
    (hsG : s ⊆ G) (hG : ∀ y ∈ G, y ∈ IntermediateField.adjoin F s) :
    Algebra.trdeg k G ≤ Algebra.trdeg k F + #s := by
  let _ : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
  have : IsScalarTower F G E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k F G := .of_algebraMap_eq fun _ => rfl
  let x : s → G := fun y => ⟨y, hsG y.2⟩
  have hS : (IsScalarTower.toAlgHom F G E) '' Set.range x = s := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact z.2
    · intro hy
      exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  have htop : ∀ y : G, y ∈ IntermediateField.adjoin F (Set.range x) := by
    intro y
    have hy : (y : E) ∈ (IntermediateField.adjoin F (Set.range x)).map
        (IsScalarTower.toAlgHom F G E) := by
      rw [IntermediateField.adjoin_map, hS]
      exact hG y y.2
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
    rwa [@Subtype.val_injective _ _ z y hzy] at hz
  have := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun y => isAlgebraic_algebraMap (⟨y, htop y⟩ : IntermediateField.adjoin F (Set.range x))⟩
  have hle : Algebra.trdeg F G ≤ #s :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (Set.range x)).trans Cardinal.mk_range_le
  rw [← trdeg_add_eq k F (A := G)]
  gcongr

/-- If `F ⊆ G` and `G` is algebraic over `F` then `trdeg_k G = trdeg_k F`. -/
theorem trdeg_eq_of_isAlgebraic {F G : IntermediateField k E} (hFG : F ≤ G)
    (hG : ∀ y ∈ G, IsAlgebraic F y) : Algebra.trdeg k G = Algebra.trdeg k F := by
  let _ : Algebra F G := (IntermediateField.inclusion hFG).toAlgebra
  have : IsScalarTower F G E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k F G := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F G := ⟨fun y =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F G E) Subtype.val_injective).1 (hG y y.2)⟩
  rw [← trdeg_add_eq k F (A := G), trdeg_eq_zero (R := F) (A := G), add_zero]

end Trdeg

section Values

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Two elements of different values are at distance the larger value. -/
theorem val_sub_eq_max {R : Type*} [Ring R] (v : Valuation R ℝ≥0) {x y : R} (h : v x ≠ v y) :
    v (x - y) = max (v x) (v y) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [v.map_sub_eq_of_lt_right h, max_eq_right h.le]
  · rw [v.map_sub_eq_of_lt_left h, max_eq_left h.le]

/-- **Isometric embeddings along algebraically independent tuples, between two fields.** The form of `Singularity.LargeField.exists_extend_adjoin` for a map `σ : R → P` from a field `R` below a valued field `(Q, μ)`: if `a` is algebraically independent over `R` and `w (G^σ(a')) = μ (G(a))` for every polynomial `G` over `R`, then `σ` extends to an isometric embedding of `R(a)` that sends `a` to `a'`. -/
theorem exists_extend_adjoin_of_valuation_eq {Q : Type*} [Field Q] (μ : Valuation Q ℝ≥0)
    {R : Type*} [Field R] [Algebra R Q] (σ : R →+* P) {ι : Type*} {a : ι → Q} {a' : ι → P}
    (hind : AlgebraicIndependent R a)
    (ha' : ∀ G : MvPolynomial ι R, w (G.eval₂ σ a') = μ (MvPolynomial.aeval a G)) :
    ∃ τ : IntermediateField.adjoin R (Set.range a) →+* P, (∀ x, w (τ x) = μ x) ∧
      (∀ f : R, τ (algebraMap R _ f) = σ f) ∧
      ∀ i, τ ⟨a i, IntermediateField.subset_adjoin R _ ⟨i, rfl⟩⟩ = a' i := by
  set ψ : MvPolynomial ι R →+* P := MvPolynomial.eval₂Hom σ a'
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun G hG =>
    algebraicIndependent_iff.1 hind G <| (Valuation.zero_iff μ).1 <| by
      rw [← ha' G, show G.eval₂ σ a' = ψ G from rfl, hG, map_zero]
  set Ra := IntermediateField.adjoin R (Set.range a)
  let Rr : Ra →ₐ[R] FractionRing (MvPolynomial ι R) := AlgebraicIndependent.reprField hind
  let L : FractionRing (MvPolynomial ι R) →+* P :=
    IsFractionRing.lift (K := FractionRing (MvPolynomial ι R)) hψ
  have hτ₀ : ∀ z : Ra, w (L (Rr z)) = μ (z : Q) := by
    intro z
    have hz := AlgebraicIndependent.lift_reprField hind z
    obtain ⟨⟨G, H⟩, hGH⟩ := IsLocalization.mk'_surjective
      (nonZeroDivisors (MvPolynomial ι R)) (Rr z)
    dsimp only at hGH
    rw [← hz]
    change w (L (Rr z)) = μ (IsFractionRing.lift _ (Rr z))
    rw [← hGH, IsFractionRing.lift_mk',
      IsFractionRing.lift_mk' (algebraicIndependent_iff_injective_aeval.2 hind), map_div₀,
      map_div₀]
    exact congrArg₂ (· / ·) (ha' G) (ha' H)
  refine ⟨L.comp (Rr : Ra →+* FractionRing (MvPolynomial ι R)), fun x => hτ₀ x, fun f => ?_,
    fun i => ?_⟩
  · rw [RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes,
      IsScalarTower.algebraMap_apply R (MvPolynomial ι R) (FractionRing (MvPolynomial ι R)),
      IsFractionRing.lift_algebraMap]
    simp [ψ, MvPolynomial.algebraMap_eq]
  · have h1 : (⟨a i, IntermediateField.subset_adjoin R _ ⟨i, rfl⟩⟩ : Ra) =
        AlgebraicIndependent.aevalEquivField hind (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by
        rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have h2 : Rr (AlgebraicIndependent.aevalEquivField hind
        (algebraMap _ _ (MvPolynomial.X i : MvPolynomial ι R))) =
        algebraMap _ (FractionRing (MvPolynomial ι R)) (MvPolynomial.X i : MvPolynomial ι R) :=
      (AlgebraicIndependent.aevalEquivField hind).symm_apply_apply _
    rw [RingHom.comp_apply, h1, RingHom.coe_coe, h2, IsFractionRing.lift_algebraMap]
    simp [ψ]

/-- Let `A` be algebraically closed, `τ, ι` maps of `A` into valued fields `(P, w)` and `(Q, μ)` with `w ∘ τ = μ ∘ ι`, and `b, z` points with `w (b - τ c) = μ (z - ι c)` for every `c`. Then `w (G^τ(b)) = μ (G^ι(z))` for every polynomial `G` over `A`, since `G` is a product of linear factors. -/
theorem valuation_eval₂_eq_of_isAlgClosed {A Q : Type*} [Field A] [IsAlgClosed A] [Field Q]
    (μ : Valuation Q ℝ≥0) (τ : A →+* P) (ι : A →+* Q) {b : P} {z : Q}
    (hτ : ∀ c, w (τ c) = μ (ι c)) (hb : ∀ c, w (b - τ c) = μ (z - ι c)) (g : A[X]) :
    w (g.eval₂ τ b) = μ (g.eval₂ ι z) := by
  have hg : C g.leadingCoeff * (g.roots.map fun a => X - C a).prod = g :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  rw [← hg]
  generalize g.leadingCoeff = lc
  generalize g.roots = s
  rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, map_mul, map_mul, hτ, eval₂_multiset_prod,
    eval₂_multiset_prod, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map,
    Multiset.map_map, Multiset.map_map]
  refine congrArg (_ * ·) (congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => ?_))
  simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, hb]

end Values

section Realize

variable {k : Type u} [Field k] {P : Type u} [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- There is `u ∈ P` with `w (u - τ x) = 1` for every `x` with `w (τ x) ≤ 1`: a residue outside the residues of `τ(A)`, which have countable transcendence degree. -/
theorem exists_valuation_sub_eq_one (h : IsLargeValuedField k w) {A : Type u} [Field A]
    [Algebra k A] (hA : Algebra.trdeg k A ≤ ℵ₀) (τ : A →ₐ[k] P) :
    ∃ u : P, ∀ x : A, w (τ x) ≤ 1 → w (u - τ x) = 1 := by
  set T := (τ : A →+* P).fieldRange
  have hkT : (algebraMap k P).fieldRange ≤ T := fun x hx => by
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hx
    exact RingHom.mem_fieldRange.2 ⟨algebraMap k A c, τ.commutes c⟩
  obtain ⟨c, hc⟩ : ∃ c, c ∉ resSubfield w T := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have htop : resField w T hkT = ⊤ := eq_top_iff.2 fun c _ => hcon c
    have h1 := trdeg_resField_le h τ hkT rfl
    rw [htop, IntermediateField.topEquiv.trdeg_eq] at h1
    exact not_le.2 (aleph0_lt_trdeg_resBase h) (h1.trans hA)
  obtain ⟨u, hu1, huc⟩ := exists_res_eq (v := w) c
  refine ⟨u, fun x hx => le_antisymm ((w.map_sub _ _).trans (max_le hu1 hx))
    (not_lt.1 fun hlt => hc ?_)⟩
  rw [← huc, (res_eq_res_iff hu1 hx).2 hlt]
  exact mem_resSubfield.2 ⟨τ x, RingHom.mem_fieldRange.2 ⟨x, rfl⟩, hx, rfl⟩

variable {Q : Type u} [Field Q] [Algebra k Q] (μ : Valuation Q ℝ≥0)

/-- **A point at the same distances.** Let `A` be an intermediate field of `Q` of countable transcendence degree and `τ : A → P` an isometric `k`-embedding. For every `z ∈ Q` there is `b ∈ P` with `w (b - τ c) = μ (z - c)` for every `c ∈ A`. -/
theorem exists_valuation_sub_eq (h : IsLargeValuedField k w) {A : IntermediateField k Q}
    (hA : Algebra.trdeg k A ≤ ℵ₀) (τ : A →ₐ[k] P) (hτ : ∀ x, w (τ x) = μ x) (z : Q) :
    ∃ b : P, ∀ c : A, w (b - τ c) = μ (z - c) := by
  by_cases hmin : ∃ c₀ : A, ∀ c : A, μ (z - c₀) ≤ μ (z - c)
  · obtain ⟨c₀, hc₀⟩ := hmin
    have hzc : ∀ c : A, μ (z - c) = max (μ (z - c₀)) (μ ((c : Q) - c₀)) := fun c => by
      have he : z - c = (z - c₀) - ((c : Q) - c₀) := by ring
      rcases lt_trichotomy (μ ((c : Q) - c₀)) (μ (z - c₀)) with hlt | heq | hgt
      · rw [max_eq_left hlt.le, he, μ.map_sub_eq_of_lt_left hlt]
      · rw [heq, max_self]
        refine le_antisymm ?_ (hc₀ c)
        rw [he]
        exact (μ.map_sub _ _).trans (by rw [heq, max_self])
      · rw [max_eq_right hgt.le, he, μ.map_sub_eq_of_lt_right hgt]
    obtain ⟨t, ht⟩ : ∃ t : P, ∀ y : A, w (t - τ y) = max (μ (z - c₀)) (μ y) := by
      by_cases hy₀ : ∃ y₀ : A, μ y₀ = μ (z - c₀) ∧ μ (z - c₀) ≠ 0
      · obtain ⟨y₀, hy₀, hr0⟩ := hy₀
        obtain ⟨u, hu⟩ := exists_valuation_sub_eq_one h hA τ
        have hu1 : w u = 1 := by simpa using hu 0 (by simp)
        have hy₀0 : y₀ ≠ 0 := fun e => hr0 (by rw [← hy₀, e]; simp)
        have hτy₀ : τ y₀ ≠ 0 := (map_ne_zero τ).2 hy₀0
        refine ⟨τ y₀ * u, fun y => ?_⟩
        by_cases hyr : μ y = μ (z - c₀)
        · rw [hyr, max_self]
          have h1 : w (τ (y / y₀)) ≤ 1 := by
            rw [map_div₀, map_div₀, hτ, hτ, hyr, hy₀, div_self hr0]
          have he : τ y₀ * u - τ y = τ y₀ * (u - τ (y / y₀)) := by
            rw [map_div₀, mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hτy₀]
          rw [he, map_mul, hτ, hy₀, hu _ h1, mul_one]
        · rw [val_sub_eq_max w (by rw [map_mul, hu1, mul_one, hτ, hτ, hy₀]; exact fun e => hyr e.symm),
            map_mul, hu1, mul_one, hτ, hτ, hy₀]
      · obtain ⟨t, ht⟩ := h.surjective (μ (z - c₀))
        refine ⟨t, fun y => ?_⟩
        by_cases hyr : μ y = μ (z - c₀)
        · have hr0 : μ (z - c₀) = 0 := by_contra fun hr0 => hy₀ ⟨y, hyr, hr0⟩
          have hy : y = 0 := Subtype.ext ((Valuation.zero_iff μ).1 (hyr.trans hr0))
          subst hy
          simp [ht, hr0]
        · rw [val_sub_eq_max w (by rw [ht, hτ]; exact fun e => hyr e.symm), ht, hτ]
    refine ⟨τ c₀ + t, fun c => ?_⟩
    have he : τ c₀ + t - τ c = t - τ (c - c₀) := by
      rw [map_sub]
      ring
    rw [he, ht, hzc c]
    rfl
  · simp only [not_exists, not_forall, not_le] at hmin
    obtain ⟨b, hb⟩ := h.isSphericallyComplete.exists_forall (fun c : A => τ c)
      (fun c => μ (z - c)) fun c c' => by
        rw [← map_sub, hτ]
        have he : ((c - c' : A) : Q) = (z - c') - (z - c) := by
          show (c : Q) - c' = _
          ring
        rw [he, max_comm]
        exact μ.map_sub _ _
    refine ⟨b, fun c => le_antisymm (hb c) ?_⟩
    obtain ⟨c', hc'⟩ := hmin c
    have h1 : μ ((c' : Q) - c) = μ (z - c) := by
      rw [show (c' : Q) - c = (z - c) - (z - c') by ring, μ.map_sub_eq_of_lt_left hc']
    have h2 : b - τ c = (b - τ c') + τ (c' - c) := by
      rw [map_sub]
      ring
    have h3 : w (b - τ c') < w (τ (c' - c)) := by
      rw [hτ]
      exact (hb c').trans_lt (hc'.trans_eq h1.symm)
    rw [h2, w.map_add_eq_of_lt_right h3, hτ]
    exact h1.ge

variable (k w) in
/-- A stage of the construction: an algebraically closed intermediate field of `Q` of countable transcendence degree with an isometric `k`-embedding into `P`. -/
structure Stage where
  /-- The field of the stage. -/
  A : IntermediateField k Q
  isAlgClosed : IsAlgClosed A
  trdeg_le : Algebra.trdeg k A ≤ ℵ₀
  /-- The embedding of the stage. -/
  τ : A →ₐ[k] P
  iso : ∀ x, w (τ x) = μ x

/-- **The closure step.** An isometric `k`-embedding of an intermediate field `K` of countable transcendence degree extends to the algebraic closure of `K` in `Q`, a stage. -/
theorem exists_stage (h : IsLargeValuedField k w) [IsAlgClosed Q] (K : IntermediateField k Q)
    (hK : Algebra.trdeg k K ≤ ℵ₀) (τK : K →ₐ[k] P) (hτK : ∀ x, w (τK x) = μ x) :
    ∃ (S : Stage k w μ) (hle : K ≤ S.A), ∀ x : K, S.τ (IntermediateField.inclusion hle x) = τK x := by
  have := h.isAlgClosed
  set L := algebraicClosure K Q
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed (R := K)
  obtain ⟨τL, hcomp, hiso⟩ := Charts.exists_ringHom_valuation_eq (K := K) (L := L) (M := P)
    (τK : K →+* P) w (μ.comap (algebraMap L Q)) fun c => hτK c
  have hKL : K ≤ L.restrictScalars k := fun x hx => L.algebraMap_mem ⟨x, hx⟩
  -- `L` and its restriction of scalars to `k` have the same elements.
  let e : L ≃+* L.restrictScalars k :=
    { Equiv.subtypeEquivRight fun _ => Iff.rfl with
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have hAc : IsAlgClosed (L.restrictScalars k) := IsAlgClosed.of_ringEquiv _ _ e
  let τ' : L.restrictScalars k →ₐ[k] P :=
    { τL.comp e.symm.toRingHom with
      commutes' := fun c => (RingHom.congr_fun hcomp (algebraMap k K c)).trans (τK.commutes c) }
  refine ⟨⟨L.restrictScalars k, hAc, ?_, τ', fun x => hiso ⟨x.1, x.2⟩⟩, hKL,
    fun x => RingHom.congr_fun hcomp x⟩
  rw [trdeg_eq_of_isAlgebraic hKL fun y hy => mem_algebraicClosure_iff.1 hy]
  exact hK

/-- **The adjunction step.** Every stage extends to a stage containing a given element `z`. -/
theorem exists_stage_mem (h : IsLargeValuedField k w) [IsAlgClosed Q] (S : Stage k w μ) (z : Q) :
    ∃ (S' : Stage k w μ) (hle : S.A ≤ S'.A), z ∈ S'.A ∧
      ∀ x : S.A, S'.τ (IntermediateField.inclusion hle x) = S.τ x := by
  by_cases hz : z ∈ S.A
  · exact ⟨S, le_rfl, hz, fun x => rfl⟩
  have := S.isAlgClosed
  have htr : Transcendental S.A z := fun halg => hz (by
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible (k := S.A)
      (minpoly.irreducible halg.isIntegral)
    obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 (natDegree_eq_of_degree_eq_some h1)
    rw [← hy]
    exact y.2)
  obtain ⟨b, hb⟩ := exists_valuation_sub_eq μ h S.trdeg_le S.τ S.iso z
  obtain ⟨τ1, hτ1, hτ1c, -⟩ := exists_extend_adjoin_of_valuation_eq μ (w := w)
    (S.τ : S.A →+* P) (a := fun _ : Unit => z) (a' := fun _ => b)
    (algebraicIndependent_unique_type_iff.2 htr) fun G => by
      rw [MvPolynomial.aeval_def, ← MvPolynomial.eval₂_const_uniqueAlgEquiv,
        ← MvPolynomial.eval₂_const_uniqueAlgEquiv]
      exact valuation_eval₂_eq_of_isAlgClosed μ (S.τ : S.A →+* P) (algebraMap S.A Q)
        (fun c => S.iso c) (fun c => hb c) _
  set K := (IntermediateField.adjoin S.A (Set.range fun _ : Unit => z)).restrictScalars k
  have hSK : S.A ≤ K := fun x hx => (IntermediateField.adjoin S.A _).algebraMap_mem ⟨x, hx⟩
  have hzK : z ∈ K := IntermediateField.subset_adjoin S.A _ ⟨(), rfl⟩
  have hK : Algebra.trdeg k K ≤ ℵ₀ :=
    (trdeg_le_add_of_le_adjoin hSK (fun y hy => IntermediateField.subset_adjoin S.A _ hy)
      fun y hy => hy).trans
      (add_le_aleph0.2 ⟨S.trdeg_le, le_aleph0_iff_set_countable.2 (Set.countable_range _)⟩)
  let τK : K →ₐ[k] P :=
    { toFun := fun x => τ1 ⟨x.1, x.2⟩
      map_one' := τ1.map_one
      map_mul' := fun x y => τ1.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_zero' := τ1.map_zero
      map_add' := fun x y => τ1.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      commutes' := fun c => (hτ1c (algebraMap k S.A c)).trans (S.τ.commutes c) }
  obtain ⟨S', hle, hS'⟩ := exists_stage μ h K hK τK fun x => hτ1 ⟨x.1, x.2⟩
  exact ⟨S', hSK.trans hle, hle hzK, fun x => (hS' ⟨x, hSK x.2⟩).trans (hτ1c x)⟩

/-- An algebra map on an intermediate field, as a map on its subalgebra. -/
def toSubalgebraHom {A : IntermediateField k Q} (τ : A →ₐ[k] P) : A.toSubalgebra →ₐ[k] P where
  toFun x := τ ⟨x.1, x.2⟩
  map_one' := τ.map_one
  map_mul' x y := τ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_zero' := τ.map_zero
  map_add' x y := τ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  commutes' c := τ.commutes c

/-- **Realizing a sequence.** Let `Q` be algebraically closed, `M` an intermediate field of `Q` of countable transcendence degree, `σ : M → P` an isometric `k`-embedding, and `s` a sequence in `Q`. Then `σ` extends to an isometric `k`-embedding of an intermediate field `T ⊇ M` containing every `s j`. -/
theorem exists_realize (h : IsLargeValuedField k w) [IsAlgClosed Q] (M : IntermediateField k Q)
    (hM : Algebra.trdeg k M ≤ ℵ₀) (σ : M →ₐ[k] P) (hσ : ∀ x, w (σ x) = μ x) (s : ℕ → Q) :
    ∃ (T : IntermediateField k Q) (hMT : M ≤ T) (τ : T →ₐ[k] P), (∀ j, s j ∈ T) ∧
      (∀ x, w (τ x) = μ x) ∧ ∀ x : M, τ (IntermediateField.inclusion hMT x) = σ x := by
  obtain ⟨S₀, hle₀, hS₀⟩ := exists_stage μ h M hM σ hσ
  choose next hle hmem hcomp using fun (S : Stage k w μ) (z : Q) => exists_stage_mem μ h S z
  let seq : ℕ → Stage k w μ := fun n =>
    Nat.rec (motive := fun _ => Stage k w μ) S₀ (fun m S => next S (s m)) n
  have hmono : ∀ m n, m ≤ n → (seq m).A ≤ (seq n).A := fun m n hmn => by
    induction hmn with
    | refl => exact le_rfl
    | @step n' _ ih => exact ih.trans (hle (seq n') (s n'))
  have hcompat : ∀ m n, m ≤ n → ∀ (h' : (seq m).A ≤ (seq n).A) (x : (seq m).A),
      (seq n).τ (IntermediateField.inclusion h' x) = (seq m).τ x := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ x => rfl
    | @step n' hmn' ih =>
      exact fun _ x => (hcomp (seq n') (s n')
        (IntermediateField.inclusion (hmono m n' hmn') x)).trans (ih (hmono m n' hmn') x)
  have hdirA : Directed (· ≤ ·) fun n => (seq n).A := fun i j =>
    ⟨max i j, hmono _ _ (le_max_left _ _), hmono _ _ (le_max_right _ _)⟩
  have hdir : Directed (· ≤ ·) fun n => (seq n).A.toSubalgebra := fun i j =>
    ⟨max i j, fun _ hx => hmono _ _ (le_max_left _ _) hx,
      fun _ hx => hmono _ _ (le_max_right _ _) hx⟩
  have hmemT : ∀ x ∈ ⨆ n, (seq n).A, ∃ n, x ∈ (seq n).A := fun x hx => by
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdirA, Set.mem_iUnion] at hx
    exact hx
  set T := ⨆ n, (seq n).A with hTdef
  have hT : T.toSubalgebra ≤ ⨆ n, (seq n).A.toSubalgebra :=
    (IntermediateField.toSubalgebra_iSup_of_directed hdirA).le
  let f : ∀ n, (seq n).A.toSubalgebra →ₐ[k] P := fun n => toSubalgebraHom (seq n).τ
  have hf : ∀ i j (hij : (seq i).A.toSubalgebra ≤ (seq j).A.toSubalgebra),
      f i = (f j).comp (Subalgebra.inclusion hij) := fun i j hij => AlgHom.ext fun x => by
    rcases le_total i j with h' | h'
    · exact (hcompat i j h' (hmono i j h') ⟨x.1, x.2⟩).symm
    · exact hcompat j i h' (hmono j i h') ⟨x.1, hij x.2⟩
  let τT := Subalgebra.iSupLift (fun n => (seq n).A.toSubalgebra) hdir f hf T.toSubalgebra hT
  let τ : T →ₐ[k] P :=
    { toFun := fun x => τT ⟨x.1, x.2⟩
      map_one' := τT.map_one
      map_mul' := fun x y => τT.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_zero' := τT.map_zero
      map_add' := fun x y => τT.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      commutes' := fun c => τT.commutes c }
  have hτT : ∀ (x : T) n (hn : (x : Q) ∈ (seq n).A), τ x = (seq n).τ ⟨x, hn⟩ := fun x n hn =>
    Subalgebra.iSupLift_of_mem (K := fun n => (seq n).A.toSubalgebra) (dir := hdir) (f := f)
      (hf := hf) (T := T.toSubalgebra) (hT := hT) ⟨x.1, x.2⟩ hn
  have hMT : M ≤ T := hle₀.trans (le_iSup (fun n => (seq n).A) 0)
  refine ⟨T, hMT, τ, fun j => le_iSup (fun n => (seq n).A) (j + 1) (hmem (seq j) (s j)),
    fun x => ?_, fun x => (hτT _ 0 (hle₀ x.2)).trans (hS₀ x)⟩
  obtain ⟨n, hn⟩ := hmemT x.1 x.2
  rw [hτT x n hn]
  exact (seq n).iso _

end Realize

end Singularity.LargeField
