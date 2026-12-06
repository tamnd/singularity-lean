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

omit [CharP L p] in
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

omit [CharP L p] in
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

/-- The coordinates of the image in `Ω_{E/k}` of a form of `Ω_{L/k}` are the images of its coordinates. -/
theorem repr_map (hB : IsPBasis k p B) (ω : Ω[L⁄k]) (b : B) :
    (dBasisExt (E := E) hB).repr (KaehlerDifferential.map k k L E ω) b =
      algebraMap L E ((dBasis hB).repr ω b) := by
  have h : KaehlerDifferential.map k k L E ω =
      ∑ c, algebraMap L E ((dBasis hB).repr ω c) • dBasisExt (E := E) hB c := by
    conv_lhs => rw [← (dBasis hB).sum_repr ω]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, dBasis_apply, KaehlerDifferential.map_D, dBasisExt_apply, algebraMap_smul]
  rw [h, Module.Basis.repr_sum_self]

/-- The partial derivatives of `a = ∑_l b_l ω_l` for a basis `(b_l)` of `E` over `L` and forms `ω_l ∈ Ω_L`. -/
theorem partialD_eq_sum_basis (hB : IsPBasis k p B) {ι : Type*} [Fintype ι]
    (v : Module.Basis ι L E) {a : E} {ω : ι → Ω[L⁄k]}
    (hω : KaehlerDifferential.D k E a = ∑ l, v l • KaehlerDifferential.map k k L E (ω l))
    (b : B) : partialD hB a b = ∑ l, v l * algebraMap L E ((dBasis hB).repr (ω l) b) := by
  rw [partialD, hω, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    repr_map]

/-- A family of vectors, not all zero, lies on one line if and only if its span has dimension `1`. -/
theorem exists_line_iff_finrank {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ω : ι → V) (h : ∃ l, ω l ≠ 0) :
    (∃ η : V, ∀ l, ω l ∈ K ∙ η) ↔ finrank K (Submodule.span K (Set.range ω)) = 1 := by
  constructor
  · rintro ⟨η, hη⟩
    have hle : Submodule.span K (Set.range ω) ≤ K ∙ η :=
      Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hη l)
    obtain ⟨l, hl⟩ := h
    have hη0 : η ≠ 0 := by
      rintro rfl
      exact hl (by simpa using hη l)
    have h1 : finrank K (Submodule.span K (Set.range ω)) ≤ 1 :=
      (Submodule.finrank_mono hle).trans (finrank_span_singleton hη0).le
    have h0 : finrank K (Submodule.span K (Set.range ω)) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero]
      intro hbot
      have hmem := Submodule.subset_span (R := K) (Set.mem_range_self (f := ω) l)
      rw [hbot] at hmem
      exact hl ((Submodule.mem_bot K).mp hmem)
    omega
  · intro h1
    obtain ⟨η, -, hη⟩ := finrank_eq_one_iff'.mp h1
    refine ⟨(η : V), fun l => ?_⟩
    obtain ⟨c, hc⟩ := hη ⟨ω l, Submodule.subset_span (Set.mem_range_self l)⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

/-- **Theorem 11.48.1, part 2, the rank form** (Volume 9 of the handbook). Let `(b_l)` be a basis of `E` over `L`, and let `da = ∑_l b_l ω_l` with `ω_l ∈ Ω_L`. Then `L_a = L` if and only if the forms `ω_l` lie on one line of `Ω_L`. -/
theorem lineField_eq_bot_iff_line (hB : IsPBasis k p B) {ι : Type*} [Fintype ι]
    (v : Module.Basis ι L E) {a : E} (ha : a ∉ pSubring (K := E) k p) {ω : ι → Ω[L⁄k]}
    (hω : KaehlerDifferential.D k E a = ∑ l, v l • KaehlerDifferential.map k k L E (ω l)) :
    lineField hB a = ⊥ ↔ ∃ η : Ω[L⁄k], ∀ l, ω l ∈ L ∙ η := by
  rw [lineField_eq_bot_iff_exists hB ha]
  have hpart := partialD_eq_sum_basis hB v hω
  constructor
  · rintro ⟨μ, c, hc⟩
    refine ⟨∑ b, c b • dBasis hB b, fun l => Submodule.mem_span_singleton.mpr
      ⟨v.repr μ l, (dBasis hB).ext_elem fun b => ?_⟩⟩
    have hcoord : v.repr (partialD hB a b) l = (dBasis hB).repr (ω l) b := by
      have : ∑ l', v l' * algebraMap L E ((dBasis hB).repr (ω l') b) =
          ∑ l', (dBasis hB).repr (ω l') b • v l' := by
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Algebra.smul_def, mul_comm]
      rw [hpart b, this, v.repr_sum_self]
    rw [← hcoord, hc b, mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
      map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_sum_self, mul_comm]
  · rintro ⟨η, hη⟩
    choose r hr using fun l => Submodule.mem_span_singleton.mp (hη l)
    refine ⟨∑ l, v l * algebraMap L E (r l), fun b => (dBasis hB).repr η b, fun b => ?_⟩
    rw [hpart b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hr l, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc]

/-- **Theorem 11.48.1, part 2, the rank form** (Volume 9 of the handbook). Let `(b_l)` be a basis of `E` over `L`, and let `da = ∑_l b_l ω_l` with `ω_l ∈ Ω_L`. Then `L_a = L` if and only if the `L`-vector space spanned by the `ω_l` has dimension `1`. -/
theorem lineField_eq_bot_iff_finrank (hB : IsPBasis k p B) {ι : Type*} [Fintype ι]
    (v : Module.Basis ι L E) {a : E} (ha : a ∉ pSubring (K := E) k p) {ω : ι → Ω[L⁄k]}
    (hω : KaehlerDifferential.D k E a = ∑ l, v l • KaehlerDifferential.map k k L E (ω l)) :
    lineField hB a = ⊥ ↔ finrank L (Submodule.span L (Set.range ω)) = 1 := by
  have : Module.Finite L Ω[L⁄k] := Module.Finite.of_basis (dBasis hB)
  rw [lineField_eq_bot_iff_line hB v ha hω]
  refine exists_line_iff_finrank ω ?_
  by_contra! H
  exact D_ne_zero hB ha (by rw [hω]; simp [H])

/-! ### Elements of `E` over the basis of `p`-monomials -/

omit [CharP L p] in
theorem sum_monBasisExt [DecidableEq L] (hB : IsPBasis k p B) (y : E) :
    y = ∑ α, ((monBasisExt (E := E) hB).repr y α : E) * algebraMap L E (pMonomial B α) := by
  conv_lhs => rw [← (monBasisExt (E := E) hB).sum_repr y]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [monBasisExt_apply, Subring.smul_def, smul_eq_mul]

omit [CharP L p] in
/-- The field `E` is the `L`-span of `k E^p`. -/
theorem mem_span_pSubring (hB : IsPBasis k p B) (y : E) :
    y ∈ Submodule.span L (pSubring (K := E) k p : Set E) := by
  classical
  rw [sum_monBasisExt hB y]
  refine Submodule.sum_mem _ fun α _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (SetLike.coe_mem _))

/-- The partial derivatives of `∑_α f_α u^α` with `f_α ∈ k E^p`. -/
theorem partialD_sum [DecidableEq L] (hB : IsPBasis k p B)
    (f : (B → Fin p) → pSubring (K := E) k p) (b : B) :
    partialD hB (∑ α, (f α : E) * algebraMap L E (pMonomial B α)) b =
      ∑ α, (f α : E) *
        algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L (pMonomial B α)) b) := by
  have hD : KaehlerDifferential.D k E (∑ α, (f α : E) * algebraMap L E (pMonomial B α)) =
      ∑ α, (f α : E) • KaehlerDifferential.D k E (algebraMap L E (pMonomial B α)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => derivation_map_pSubring_mul _ (f α) _
  rw [partialD, hD, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    dBasisExt_repr]

theorem partialD_eq_sum [DecidableEq L] (hB : IsPBasis k p B) (y : E) (b : B) :
    partialD hB y b = ∑ α, ((monBasisExt (E := E) hB).repr y α : E) *
      algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L (pMonomial B α)) b) := by
  conv_lhs => rw [sum_monBasisExt hB y]
  exact partialD_sum hB _ b

/-! ### The Galois form -/

omit hp [CharP L p] [CharP E p] [Algebra.IsSeparable L E] in
/-- An automorphism of `E` over `L` maps `k E^p` into itself. -/
theorem map_mem_pSubring (σ : E ≃ₐ[L] E) {x : E} (hx : x ∈ pSubring (K := E) k p) :
    σ x ∈ pSubring (K := E) k p := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨y, rfl⟩
    · rw [IsScalarTower.algebraMap_apply k L E, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply k L E]
      exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
    · rw [map_pow]
      exact pow_mem_pSubring _
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The derivations `∂_b` commute with the automorphisms of `E` over `L`. -/
theorem partialD_map (hB : IsPBasis k p B) (σ : E ≃ₐ[L] E) (y : E) (b : B) :
    partialD hB (σ y) b = σ (partialD hB y b) := by
  classical
  have hσy : σ y = ∑ α, ((⟨σ ((monBasisExt (E := E) hB).repr y α),
      map_mem_pSubring σ ((monBasisExt (E := E) hB).repr y α).2⟩ : pSubring (K := E) k p) : E) *
        algebraMap L E (pMonomial B α) := by
    conv_lhs => rw [sum_monBasisExt hB y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_mul, AlgEquiv.commutes]
  rw [hσy, partialD_sum, partialD_eq_sum hB y b, map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_mul, AlgEquiv.commutes]

/-- **Theorem 11.48.1, part 3, the fixed elements** (Volume 9 of the handbook), for `N = E`. An automorphism `σ` of `E` over `L` fixes `L_a` pointwise if and only if `σ(a) ∈ k E^p(a)`. -/
theorem forall_mem_lineField_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (σ : E ≃ₐ[L] E) :
    (∀ x ∈ lineField hB a, σ x = x) ↔
      σ a ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  classical
  have hσa : σ a ∉ pSubring (K := E) k p := fun h =>
    ha (by simpa using map_mem_pSubring σ.symm h)
  rw [mem_adjoin_iff (isPBasis_image (E := E) hB) ha]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
    have hj' : partialD hB (σ a) j ≠ 0 := by
      rw [partialD_map]
      exact fun h0 => hj (σ.injective (by rw [h0, map_zero]))
    refine Submodule.mem_span_singleton.mpr
      ⟨partialD hB (σ a) j / partialD hB a j, (dBasisExt (E := E) hB).ext_elem fun b => ?_⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← partialD, ← partialD]
    have hb := h _ (IntermediateField.subset_adjoin _ _ ⟨(b, j), rfl⟩)
    rw [map_div₀, ← partialD_map, ← partialD_map, div_eq_iff hj'] at hb
    rw [hb]
    field_simp
  · intro h
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp h
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact D_ne_zero hB hσa (by rw [← hμ, zero_smul])
    have hpart := partialD_of_D_eq_smul hB hμ.symm
    intro x hx
    rw [lineField] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hx
      rw [map_div₀, ← partialD_map, ← partialD_map, hpart, hpart, mul_div_mul_left _ _ hμ0]
    | algebraMap x => exact σ.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- **Theorem 11.48.1, part 3, the stabilizer** (Volume 9 of the handbook), for `N = E`. The group that fixes `L_a` is the stabilizer of `k E^p(a)`: the set of `σ` with `σ(a) ∈ k E^p(a)`. -/
theorem mem_fixingSubgroup_lineField_iff (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) (σ : E ≃ₐ[L] E) :
    σ ∈ (lineField hB a).fixingSubgroup ↔
      σ a ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  rw [IntermediateField.mem_fixingSubgroup_iff, forall_mem_lineField_iff hB ha]

omit [CharP L p] in
/-- **Theorem 11.48.1, part 3, the degree** (Volume 9 of the handbook), for `N = E` Galois over `L`. The degree `[L_a : L]` is the index of the stabilizer of `k E^p(a)` in the Galois group. -/
theorem finrank_lineField [IsGalois L E] (hB : IsPBasis k p B) (a : E) :
    finrank L (lineField hB a) = (lineField hB a).fixingSubgroup.index :=
  (lineField hB a).finrank_eq_fixingSubgroup_index

/-- **Theorem 11.48.1, part 3, the Galois form** (Volume 9 of the handbook), for `N = E` finite Galois over `L`. Then `L_a = L` if and only if `σ(a) ∈ k E^p(a)` for each `σ` in the Galois group. -/
theorem lineField_eq_bot_iff_forall_galois [FiniteDimensional L E] [IsGalois L E]
    (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔
      ∀ σ : E ≃ₐ[L] E, σ a ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  simp_rw [← forall_mem_lineField_iff hB ha]
  constructor
  · intro h σ x hx
    rw [h] at hx
    exact (IsGalois.mem_bot_iff_fixed x).mp hx σ
  · intro h
    rw [eq_bot_iff]
    intro x hx
    exact (IsGalois.mem_bot_iff_fixed x).mpr fun σ => h σ x hx

/-- **Theorem 11.48.1, part 3, the generators** (Volume 9 of the handbook), for `N = E` finite Galois over `L`. If a set `S` generates the Galois group, then `L_a = L` if and only if `σ(a) ∈ k E^p(a)` for each `σ ∈ S`. -/
theorem lineField_eq_bot_iff_generators [FiniteDimensional L E] [IsGalois L E]
    (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) {S : Set (E ≃ₐ[L] E)}
    (hS : Subgroup.closure S = ⊤) :
    lineField hB a = ⊥ ↔ ∀ σ ∈ S, σ a ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  rw [lineField_eq_bot_iff_forall_galois hB ha]
  refine ⟨fun h σ _ => h σ, fun h σ => ?_⟩
  have hle : Subgroup.closure S ≤ (lineField hB a).fixingSubgroup := by
    rw [Subgroup.closure_le]
    intro τ hτ
    exact (mem_fixingSubgroup_lineField_iff hB ha τ).mpr (h τ hτ)
  exact (mem_fixingSubgroup_lineField_iff hB ha σ).mp (hle (hS ▸ Subgroup.mem_top σ))

end Line

/-! ### The trace -/

section Trace

variable {k L E : Type*} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [Algebra L E]
  [IsScalarTower k L E] {p : ℕ} [hp : Fact p.Prime] [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] [FiniteDimensional L E] {B : Finset L}

omit [Algebra k L] [Algebra k E] [IsScalarTower k L E] [CharP E p] in
/-- The trace commutes with the Frobenius map: `Tr(x ^ p) = Tr(x) ^ p`. -/
theorem trace_pow (x : E) : Algebra.trace L E (x ^ p) = Algebra.trace L E x ^ p := by
  apply (algebraMap L (AlgebraicClosure L)).injective
  rw [(algebraMap L (AlgebraicClosure L)).map_pow,
    trace_eq_sum_embeddings (AlgebraicClosure L) (x := x ^ p),
    trace_eq_sum_embeddings (AlgebraicClosure L) (x := x), sum_pow_char]
  simp only [map_pow]

omit [Algebra k L] [Algebra L E] [IsScalarTower k L E] hp [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] [FiniteDimensional L E] in
/-- The ring `k E^p` lies in the `k`-span of the `p`-th powers. -/
theorem mem_span_pow_of_mem_pSubring {x : E} (hx : x ∈ pSubring (K := E) k p) :
    x ∈ Submodule.span k (Set.range fun y : E => y ^ p) := by
  set P := Submodule.span k (Set.range fun y : E => y ^ p)
  have hmul : ∀ x y : E, x ∈ P → y ∈ P → x * y ∈ P := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_pow u v p⟩
  have h1 : (1 : E) ∈ P := Submodule.subset_span ⟨1, one_pow p⟩
  have hsub : pSubring (K := E) k p ≤ (Submodule.toSubalgebra P h1 hmul).toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | ⟨y, rfl⟩)
    · exact (Submodule.toSubalgebra P h1 hmul).algebraMap_mem c
    · exact Submodule.subset_span ⟨y, rfl⟩
  exact hsub hx

omit [CharP E p] in
/-- The trace maps `k E^p` into `k L^p`. -/
theorem trace_mem_pSubring {x : E} (hx : x ∈ pSubring (K := E) k p) :
    Algebra.trace L E x ∈ pSubring (K := L) k p := by
  have h := mem_span_pow_of_mem_pSubring hx
  clear hx
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, rfl⟩ := hy
    rw [trace_pow]
    exact pow_mem_pSubring _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy =>
    rw [← algebraMap_smul L c y, map_smul, smul_eq_mul]
    exact mul_mem (Subring.subset_closure (Or.inl ⟨c, rfl⟩)) hy

omit [Algebra k L] [Algebra k E] [IsScalarTower k L E] hp [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] [FiniteDimensional L E] in
theorem trace_mul_algebraMap (x : E) (l : L) :
    Algebra.trace L E (x * algebraMap L E l) = l * Algebra.trace L E x := by
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

omit [CharP L p] in
/-- **The nondegenerate trace form on `k E^p`**. If `Tr(c y) = 0` for each `c ∈ k E^p`, then `y = 0`. -/
theorem eq_zero_of_forall_trace_mul (hB : IsPBasis k p B) {y : E}
    (h : ∀ c ∈ pSubring (K := E) k p, Algebra.trace L E (c * y) = 0) : y = 0 := by
  refine (traceForm_nondegenerate L E).1 y fun n => ?_
  rw [Algebra.traceForm_apply]
  have hn := mem_span_pSubring hB n
  induction hn using Submodule.span_induction with
  | mem c hc => rw [mul_comm]; exact h c hc
  | zero => rw [mul_zero, map_zero]
  | add x z _ _ hx hz => rw [mul_add, map_add, hx, hz, add_zero]
  | smul l x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]

omit [CharP L p] [FiniteDimensional L E] in
/-- The trace of `y` in coordinates. -/
theorem trace_eq_sum [DecidableEq L] (hB : IsPBasis k p B) (y : E) :
    Algebra.trace L E y = ∑ α, Algebra.trace L E ((monBasisExt (E := E) hB).repr y α : E) *
      pMonomial B α := by
  conv_lhs => rw [sum_monBasisExt hB y]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [trace_mul_algebraMap, mul_comm]

/-- **Theorem 11.48.1, part 2, the derivatives of the trace** (Volume 9 of the handbook). The derivations `∂_b` commute with the trace: `∂_b Tr(y) = Tr(∂_b y)`. -/
theorem trace_partialD (hB : IsPBasis k p B) (y : E) (b : B) :
    Algebra.trace L E (partialD hB y b) =
      (dBasis hB).repr (KaehlerDifferential.D k L (Algebra.trace L E y)) b := by
  classical
  rw [partialD_eq_sum hB y b, map_sum, trace_eq_sum hB y, map_sum, map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 := trace_mem_pSubring (L := L)
    (SetLike.coe_mem ((monBasisExt (E := E) hB).repr y α))
  rw [derivation_map_pSubring_mul (KaehlerDifferential.D k L) ⟨_, h1⟩, map_smul,
    Finsupp.smul_apply, smul_eq_mul, trace_mul_algebraMap, mul_comm]

theorem partialD_algebraMap_trace (hB : IsPBasis k p B) (y : E) (b : B) :
    partialD hB (algebraMap L E (Algebra.trace L E y)) b =
      algebraMap L E (Algebra.trace L E (partialD hB y b)) := by
  rw [partialD_algebraMap, trace_partialD]

/-- The coordinates of `d Tr(ε a)` when `∂_b a = μ c_b`. -/
theorem repr_D_trace_mul (hB : IsPBasis k p B) {a μ : E} {c : B → L}
    (hc : ∀ b, partialD hB a b = μ * algebraMap L E (c b)) {ε : E}
    (hε : ε ∈ pSubring (K := E) k p) (b : B) :
    (dBasis hB).repr (KaehlerDifferential.D k L (Algebra.trace L E (ε * a))) b =
      Algebra.trace L E (ε * μ) * c b := by
  rw [← trace_partialD, partialD_pSubring_mul hB hε, hc, ← mul_assoc, trace_mul_algebraMap,
    mul_comm]

/-- **Theorem 11.48.1, part 4, the descent** (Volume 9 of the handbook). Let `a ∈ E \ k E^p` with `L_a = L`, and let `ε ∈ k E^p` with `dF ≠ 0` for `F = Tr(ε a)`. Then `F ∈ k E^p(a) \ k E^p`. -/
theorem trace_mem_adjoin (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (h : lineField hB a = ⊥) {ε : E} (hε : ε ∈ pSubring (K := E) k p)
    (hF : KaehlerDifferential.D k L (Algebra.trace L E (ε * a)) ≠ 0) :
    algebraMap L E (Algebra.trace L E (ε * a)) ∈
        IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
      algebraMap L E (Algebra.trace L E (ε * a)) ∉ pSubring (K := E) k p := by
  classical
  obtain ⟨μ, c, hc⟩ := (lineField_eq_bot_iff_exists hB ha).mp h
  have hμ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
    exact hj (by rw [hc, zero_mul])
  refine ⟨?_, ?_⟩
  · rw [mem_adjoin_iff (isPBasis_image (E := E) hB) ha, Submodule.mem_span_singleton]
    refine ⟨algebraMap L E (Algebra.trace L E (ε * μ)) / μ,
      (dBasisExt (E := E) hB).ext_elem fun b => ?_⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← partialD, ← partialD, hc,
      partialD_algebraMap, repr_D_trace_mul hB hc hε, (algebraMap L E).map_mul]
    field_simp
  · rw [algebraMap_mem_pSubring_iff hB, ← D_eq_zero_iff hB]
    exact hF

/-- **Theorem 11.48.1, part 4, the existence of `ε`** (Volume 9 of the handbook). If `L_a = L`, then some `ε ∈ k E^p` gives `d Tr(ε a) ≠ 0`. -/
theorem exists_D_trace_ne_zero (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (h : lineField hB a = ⊥) :
    ∃ ε ∈ pSubring (K := E) k p, KaehlerDifferential.D k L (Algebra.trace L E (ε * a)) ≠ 0 := by
  obtain ⟨μ, c, hc⟩ := (lineField_eq_bot_iff_exists hB ha).mp h
  obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
  have hμ : μ ≠ 0 := fun h0 => hj (by rw [hc, h0, zero_mul])
  have hcj : c j ≠ 0 := fun h0 => hj (by rw [hc, h0, map_zero, mul_zero])
  by_contra! H
  apply hμ
  refine eq_zero_of_forall_trace_mul hB fun ε hε => ?_
  have := congrArg (fun ω => (dBasis hB).repr ω j) (H ε hε)
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  rw [repr_D_trace_mul hB hc hε] at this
  exact (mul_eq_zero.mp this).resolve_right hcj

/-- **Theorem 11.48.1, part 4, the descent works exactly for a pair** (Volume 9 of the handbook). Some `g ∈ L` lies in `k E^p(a) \ k E^p` if and only if some trace `F = Tr(ε a)` with `ε ∈ k E^p` does. -/
theorem pair_iff_exists_trace (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    (∃ g : L, algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
      algebraMap L E g ∉ pSubring (K := E) k p) ↔
      ∃ ε ∈ pSubring (K := E) k p,
        algebraMap L E (Algebra.trace L E (ε * a)) ∈
          IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
        algebraMap L E (Algebra.trace L E (ε * a)) ∉ pSubring (K := E) k p := by
  constructor
  · intro h
    have h' := (lineField_eq_bot_iff hB ha).mpr h
    obtain ⟨ε, hε, hF⟩ := exists_D_trace_ne_zero hB ha h'
    exact ⟨ε, hε, trace_mem_adjoin hB ha h' hε hF⟩
  · rintro ⟨ε, -, h⟩
    exact ⟨_, h⟩

/-- The trace maps `k E^p(a)` into `K'' = k L^p(g)` for each `g ∈ L` in `k E^p(a) \ k E^p`. -/
theorem trace_mem_adjoin_of_mem {a : E}
    (ha : a ∉ pSubring (K := E) k p) {g : L}
    (hg : algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : algebraMap L E g ∉ pSubring (K := E) k p) {x : E}
    (hx : x ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a}) :
    Algebra.trace L E x ∈ IntermediateField.adjoin (pSubring (K := L) k p) {g} := by
  rw [← adjoin_algebraMap_eq ha hg hg'] at hx
  have hx' : x ∈ Algebra.adjoin (pSubring (K := E) k p) {algebraMap L E g} := by
    rw [← adjoin_toSubalgebra_pSubring]
    exact hx
  have hx'' : x ∈ Submodule.span (pSubring (K := E) k p)
      (Submonoid.closure {algebraMap L E g} : Set E) := by
    rw [← Algebra.adjoin_eq_span]
    exact hx'
  suffices H : ∀ c ∈ pSubring (K := E) k p, Algebra.trace L E (c * x) ∈
      IntermediateField.adjoin (pSubring (K := L) k p) {g} by
    simpa using H 1 (one_mem _)
  clear hx hx'
  induction hx'' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hy
    intro c hc
    rw [← map_pow, trace_mul_algebraMap]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ g) n)
      (IntermediateField.algebraMap_mem _
        (⟨_, trace_mem_pSubring hc⟩ : pSubring (K := L) k p))
  | zero =>
    intro c _
    rw [mul_zero, map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    intro c hc
    rw [mul_add, map_add]
    exact add_mem (hy c hc) (hz c hc)
  | smul d y _ hy =>
    intro c hc
    rw [Subring.smul_def, smul_eq_mul, ← mul_assoc]
    exact hy _ (mul_mem hc d.2)

/-- **Theorem 11.48.1, part 4, the image of the trace** (Volume 9 of the handbook). If `g ∈ L` lies in `k E^p(a) \ k E^p`, then `Tr_{E/L}(k E^p(a)) = k L^p(g) = k E^p(a) ∩ L`. -/
theorem trace_image_adjoin (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    {g : L} (hg : algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : algebraMap L E g ∉ pSubring (K := E) k p) :
    Algebra.trace L E '' (IntermediateField.adjoin (pSubring (K := E) k p) {a} : Set E) =
      (IntermediateField.adjoin (pSubring (K := L) k p) {g} : Set L) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact trace_mem_adjoin_of_mem ha hg hg' hy
  · intro hx
    obtain ⟨c, hc, hc0⟩ : ∃ c ∈ pSubring (K := E) k p, Algebra.trace L E c ≠ 0 := by
      by_contra! H
      exact one_ne_zero (eq_zero_of_forall_trace_mul hB (y := (1 : E)) fun c hc => by
        rw [mul_one]
        exact H c hc)
    have ht : Algebra.trace L E c ∈ IntermediateField.adjoin (pSubring (K := L) k p) {g} :=
      IntermediateField.algebraMap_mem _ (⟨_, trace_mem_pSubring hc⟩ : pSubring (K := L) k p)
    refine ⟨algebraMap L E (x / Algebra.trace L E c) * c, mul_mem
      ((algebraMap_mem_adjoin_iff hB ha hg hg' _).mpr (div_mem hx ht))
      (IntermediateField.algebraMap_mem _ (⟨c, hc⟩ : pSubring (K := E) k p)), ?_⟩
    rw [mul_comm, trace_mul_algebraMap, div_mul_cancel₀ _ hc0]

/-- **Theorem 11.48.1, part 2, the trace form** (Volume 9 of the handbook). For `a ∈ E \ k E^p`, `L_a = L` if and only if the forms `d Tr(ε a)` with `ε ∈ k E^p` lie on one line of `Ω_L`. -/
theorem lineField_eq_bot_iff_trace_line (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔ ∃ η : Ω[L⁄k], ∀ ε : pSubring (K := E) k p,
      KaehlerDifferential.D k L (Algebra.trace L E ((ε : E) * a)) ∈ L ∙ η := by
  constructor
  · intro h
    obtain ⟨μ, c, hc⟩ := (lineField_eq_bot_iff_exists hB ha).mp h
    refine ⟨∑ b, c b • dBasis hB b, fun ε => Submodule.mem_span_singleton.mpr
      ⟨Algebra.trace L E (ε * μ), (dBasis hB).ext_elem fun b => ?_⟩⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_sum_self,
      repr_D_trace_mul hB hc ε.2]
  · rintro ⟨η, hη⟩
    choose r hr using fun ε => Submodule.mem_span_singleton.mp (hη ε)
    have hcoord : ∀ (ε : pSubring (K := E) k p) b,
        Algebra.trace L E ((ε : E) * partialD hB a b) = r ε * (dBasis hB).repr η b := by
      intro ε b
      rw [← partialD_pSubring_mul hB ε.2, trace_partialD, ← hr ε, map_smul, Finsupp.smul_apply,
        smul_eq_mul]
    obtain ⟨j0, hj0⟩ : ∃ j0, (dBasis hB).repr η j0 ≠ 0 := by
      by_contra! H
      obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
      apply hj
      refine eq_zero_of_forall_trace_mul hB fun ε hε => ?_
      rw [hcoord ⟨ε, hε⟩ j, H j, mul_zero]
    rw [lineField_eq_bot_iff_exists hB ha]
    refine ⟨partialD hB a j0 / algebraMap L E ((dBasis hB).repr η j0),
      fun b => (dBasis hB).repr η b, fun b => ?_⟩
    have hne : algebraMap L E ((dBasis hB).repr η j0) ≠ 0 := (map_ne_zero _).mpr hj0
    have key : partialD hB a b * algebraMap L E ((dBasis hB).repr η j0) -
        partialD hB a j0 * algebraMap L E ((dBasis hB).repr η b) = 0 := by
      refine eq_zero_of_forall_trace_mul hB fun ε hε => ?_
      rw [mul_sub, ← mul_assoc, ← mul_assoc, map_sub, trace_mul_algebraMap, trace_mul_algebraMap,
        hcoord ⟨ε, hε⟩ b, hcoord ⟨ε, hε⟩ j0]
      ring
    rw [sub_eq_zero] at key
    rw [div_mul_eq_mul_div, eq_div_iff hne, key]

/-- **Theorem 11.48.1, part 2, the trace form** (Volume 9 of the handbook). For `a ∈ E \ k E^p`, `L_a = L` if and only if the forms `d Tr(ε a)` with `ε ∈ k E^p` span a space of dimension `1` over `L`. -/
theorem lineField_eq_bot_iff_trace_finrank (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔ finrank L (Submodule.span L (Set.range fun ε : pSubring (K := E) k p =>
      KaehlerDifferential.D k L (Algebra.trace L E ((ε : E) * a)))) = 1 := by
  have : Module.Finite L Ω[L⁄k] := Module.Finite.of_basis (dBasis hB)
  rw [lineField_eq_bot_iff_trace_line hB ha]
  refine exists_line_iff_finrank _ ?_
  by_contra! H
  obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
  apply hj
  refine eq_zero_of_forall_trace_mul hB fun ε hε => ?_
  rw [← partialD_pSubring_mul hB hε, trace_partialD, H ⟨ε, hε⟩, map_zero, Finsupp.coe_zero,
    Pi.zero_apply]

end Trace

end T7LineField

end Singularity
