/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7PairCriterion
import Singularity.Valuation.T7RationalFields
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# The field of the line (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D.
-/

open Module

namespace Singularity

namespace T7LineField

open Singularity.Algebra Singularity.T7PairCriterion

/-! ### The field `L_a` -/

section Line

variable {k L E : Type*} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [Algebra L E]
  [IsScalarTower k L E] {p : ℕ} [hp : Fact p.Prime] [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] {B : Finset L}

/-- The tower `k ⊆ L' ⊆ E` for a field `L'` between `L` and `E`. -/
instance isScalarTower_intermediateField (S : IntermediateField L E) : IsScalarTower k S E :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The partial derivative `∂_b a` of `a ∈ E` for a finite `p`-basis `B` of `L`: the coordinate of `da` at `db` in `Ω_{E/k}`. -/
noncomputable def partialD (hB : IsPBasis k p B) (a : E) (b : B) : E :=
  (dBasisExt (E := E) hB).repr (KaehlerDifferential.D k E a) b

/-- **The field `L_a` of Theorem 11.48.1** (Volume 9 of the handbook). It is the field generated over `L` by the ratios `∂_i a / ∂_j a` of the partial derivatives of `a`. In Lean the ratio with `∂_j a = 0` is `0`, which lies in `L`, so it does not change the field. -/
noncomputable def lineField (hB : IsPBasis k p B) (a : E) : IntermediateField L E :=
  IntermediateField.adjoin L
    (Set.range fun ij : B × B => partialD hB a ij.1 / partialD hB a ij.2)

theorem partialD_algebraMap (hB : IsPBasis k p B) (x : L) (b : B) :
    partialD hB (algebraMap L E x) b =
      algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L x) b) :=
  dBasisExt_repr hB x b

omit [CharP L p] in
theorem partialD_of_D_eq_smul (hB : IsPBasis k p B) {a g μ : E}
    (h : KaehlerDifferential.D k E g = μ • KaehlerDifferential.D k E a) (b : B) :
    partialD hB g b = μ * partialD hB a b := by
  rw [partialD, h, map_smul, Finsupp.smul_apply, smul_eq_mul, partialD]

omit [CharP L p] in
theorem partialD_pSubring_mul (hB : IsPBasis k p B) {c : E} (hc : c ∈ pSubring (K := E) k p)
    (a : E) (b : B) : partialD hB (c * a) b = c * partialD hB a b :=
  partialD_of_D_eq_smul hB (derivation_map_pSubring_mul _ ⟨c, hc⟩ a) b

omit [CharP L p] in
/-- The form `da` is the sum of the `∂_b a db`. -/
theorem D_eq_sum_partialD (hB : IsPBasis k p B) (a : E) :
    KaehlerDifferential.D k E a =
      ∑ b, partialD hB a b • KaehlerDifferential.D k E (algebraMap L E b) := by
  conv_lhs => rw [← (dBasisExt (E := E) hB).sum_repr (KaehlerDifferential.D k E a)]
  simp only [partialD, dBasisExt_apply]

omit [CharP L p] in
theorem D_ne_zero (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    KaehlerDifferential.D k E a ≠ 0 := by
  classical
  rwa [Ne, D_eq_zero_iff (isPBasis_image (E := E) hB)]

omit [CharP L p] in
theorem exists_partialD_ne_zero (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) : ∃ b, partialD hB a b ≠ 0 := by
  by_contra! H
  exact D_ne_zero hB ha (by rw [D_eq_sum_partialD hB a]; simp [H])

omit [CharP L p] in
/-- **Theorem 11.48.1, part 1, the forms of `Ω_{L'}`** (Volume 9 of the handbook). Let `L'` be a field between `L` and `E`. A form lies in `Ω_{L'}`, the `L'`-span of the `dg` with `g ∈ L'`, if and only if its coordinates in the basis `(db)` lie in `L'`. -/
theorem mem_omegaImage_iff_forall (hB : IsPBasis k p B) (S : IntermediateField L E)
    (ω : Ω[E⁄k]) :
    ω ∈ omegaImage k S E ↔ ∀ b, (dBasisExt (E := E) hB).repr ω b ∈ S := by
  constructor
  · intro hω
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      have hx : KaehlerDifferential.D k S x ∈ Submodule.span S
          (Set.range fun b : B => KaehlerDifferential.D k S (algebraMap L S b)) :=
        span_D_algebraMap (E := S) hB (Submodule.mem_top)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hx
      have h2 : KaehlerDifferential.D k E (algebraMap S E x) =
          ∑ b, (c b : E) • dBasisExt (E := E) hB b := by
        rw [← KaehlerDifferential.map_D k k S E x, ← hc, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, KaehlerDifferential.map_D, dBasisExt_apply, ← algebraMap_smul E (c b)]
        rfl
      intro b
      simp only
      rw [h2, Module.Basis.repr_sum_self]
      exact (c b).2
    | zero => simp
    | add y z _ _ hy hz => intro b; simpa using add_mem (hy b) (hz b)
    | smul r y _ hy =>
      intro b
      change (dBasisExt (E := E) hB).repr ((r : E) • y) b ∈ S
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem r.2 (hy b)
  · intro h
    rw [← (dBasisExt (E := E) hB).sum_repr ω]
    refine Submodule.sum_mem _ fun b _ => ?_
    have : (dBasisExt (E := E) hB).repr ω b • dBasisExt (E := E) hB b =
        (⟨_, h b⟩ : S) • KaehlerDifferential.D k E (algebraMap S E (algebraMap L S b)) := by
      rw [dBasisExt_apply, ← algebraMap_smul E]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [CharP L p] in
/-- The coordinate form of Theorem 11.48.1, part 1. For `a ∉ k E^p` and a field `L'` between `L` and `E`, the line `E · da` has a nonzero form with all its coordinates in `L'` if and only if `L_a ⊆ L'`. -/
theorem exists_coord_mem_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (S : IntermediateField L E) :
    (∃ ω : Ω[E⁄k], ω ≠ 0 ∧ ω ∈ E ∙ KaehlerDifferential.D k E a ∧
      ∀ b, (dBasisExt (E := E) hB).repr ω b ∈ S) ↔ lineField hB a ≤ S := by
  constructor
  · rintro ⟨ω, hω0, hωa, hωS⟩
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.mp hωa
    have he : e ≠ 0 := by
      rintro rfl
      exact hω0 (zero_smul _ _)
    have hc : ∀ b, (dBasisExt (E := E) hB).repr (e • KaehlerDifferential.D k E a) b =
        e * partialD hB a b := fun b => by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, partialD]
    rw [lineField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have := div_mem (hωS i) (hωS j)
    rwa [hc, hc, mul_div_mul_left _ _ he] at this
  · intro h
    obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
    refine ⟨(partialD hB a j)⁻¹ • KaehlerDifferential.D k E a, ?_,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), fun b => ?_⟩
    · rw [Ne, smul_eq_zero, not_or]
      exact ⟨inv_ne_zero hj, D_ne_zero hB ha⟩
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← partialD, inv_mul_eq_div]
      exact h (IntermediateField.subset_adjoin _ _ ⟨(b, j), rfl⟩)

/-- **Theorem 11.48.1, part 1, the smallest field** (Volume 9 of the handbook). Let `a ∈ E \ k E^p` and let `L'` be a field between `L` and `E`. Then `E · da ∩ Ω_{L'} ≠ 0` if and only if `L_a ⊆ L'`. -/
theorem lineField_le_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (S : IntermediateField L E) :
    (∃ ω : Ω[E⁄k], ω ≠ 0 ∧ ω ∈ E ∙ KaehlerDifferential.D k E a ∧ ω ∈ omegaImage k S E) ↔
      lineField hB a ≤ S := by
  simp_rw [mem_omegaImage_iff_forall hB S]
  exact exists_coord_mem_iff hB ha S

/-- **Theorem 11.48.1, part 1, the pair condition** (Volume 9 of the handbook). Let `a ∈ E \ k E^p`. Some `g ∈ L` lies in `k E^p(a) \ k E^p` if and only if `L_a = L`. -/
theorem lineField_eq_bot_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔
      ∃ g : L, algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
        algebraMap L E g ∉ pSubring (K := E) k p := by
  rw [pair_criterion hB ha, ← le_bot_iff, ← exists_coord_mem_iff hB ha]
  refine exists_congr fun ω => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [mem_omegaImage_iff hB]
  simp only [IntermediateField.mem_bot, Set.mem_range]
  constructor
  · intro h
    choose c hc using h
    exact ⟨c, fun b => (hc b).symm⟩
  · rintro ⟨c, hc⟩ b
    exact ⟨c b, (hc b).symm⟩

omit [CharP L p] in
/-- **Theorem 11.48.1, part 1, the invariance** (Volume 9 of the handbook). If `g ∈ k E^p(a) \ k E^p`, then `L_g = L_a`. So `L_a` depends only on the field `k E^p(a)`. -/
theorem lineField_eq_of_mem_adjoin (hB : IsPBasis k p B) {a g : E}
    (ha : a ∉ pSubring (K := E) k p)
    (hg : g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : g ∉ pSubring (K := E) k p) :
    lineField hB g = lineField hB a := by
  classical
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp
    ((mem_adjoin_iff (isPBasis_image (E := E) hB) ha g).mp hg)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact D_ne_zero hB hg' (by rw [← hμ, zero_smul])
  have h := partialD_of_D_eq_smul hB hμ.symm
  unfold lineField
  congr 2
  funext ij
  rw [h, h, mul_div_mul_left _ _ hμ0]

omit [CharP L p] in
/-- **Theorem 11.48.1, part 1, the invariance** (Volume 9 of the handbook). If `k E^p(a) = k E^p(a')` for `a, a' ∉ k E^p`, then `L_a = L_{a'}`. -/
theorem lineField_eq_of_adjoin_eq (hB : IsPBasis k p B) {a a' : E}
    (ha : a ∉ pSubring (K := E) k p) (ha' : a' ∉ pSubring (K := E) k p)
    (h : IntermediateField.adjoin (pSubring (K := E) k p) {a} =
      IntermediateField.adjoin (pSubring (K := E) k p) {a'}) :
    lineField hB a' = lineField hB a :=
  lineField_eq_of_mem_adjoin hB ha (h ▸ IntermediateField.mem_adjoin_simple_self _ a') ha'

/-- **Theorem 11.48.1, part 1, no choice of `p`-basis** (Volume 9 of the handbook). The field `L_a` does not depend on the choice of the finite `p`-basis of `L`. -/
theorem lineField_eq_of_isPBasis (hB : IsPBasis k p B) {B' : Finset L} (hB' : IsPBasis k p B')
    {a : E} (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = lineField hB' a :=
  le_antisymm ((lineField_le_iff hB ha _).mp ((lineField_le_iff hB' ha _).mpr le_rfl))
    ((lineField_le_iff hB' ha _).mp ((lineField_le_iff hB ha _).mpr le_rfl))

omit [CharP L p] in
/-- The pair condition `L_a = L` in coordinates: the partial derivatives of `a` are `μ c_b` for one `μ ∈ E` and some `c_b ∈ L`. -/
theorem lineField_eq_bot_iff_exists (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔ ∃ μ : E, ∃ c : B → L, ∀ b, partialD hB a b = μ * algebraMap L E (c b) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
    have hmem : ∀ b, partialD hB a b / partialD hB a j ∈ Set.range (algebraMap L E) := by
      intro b
      have : partialD hB a b / partialD hB a j ∈ lineField hB a :=
        IntermediateField.subset_adjoin _ _ ⟨(b, j), rfl⟩
      rw [h] at this
      exact IntermediateField.mem_bot.mp this
    choose c hc using hmem
    exact ⟨partialD hB a j, c, fun b => by rw [hc b, mul_div_cancel₀ _ hj]⟩
  · rintro ⟨μ, c, hc⟩
    rw [← le_bot_iff, lineField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [hc]
    by_cases hμ : μ = 0
    · simp [hμ]
    · rw [mul_div_mul_left _ _ hμ, ← map_div₀]
      exact IntermediateField.algebraMap_mem _ _

end Line

end T7LineField

end Singularity
