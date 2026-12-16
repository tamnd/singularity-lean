/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.IsTensorProduct
import Singularity.Monomialization.Chart.Regular
import Singularity.Statements.FunctionField

/-!
# LM gives Statement M

Theorem 13.1.11 of Volume 10 of the handbook: let `K/k` be a function field, `V` a valuation ring of `K` and `|·|_V` a real absolute value on `K` with valuation ring `V`, such that `(K, |·|_V)` has LM. Then for every affine model `A ⊆ V` of `K` and every finite `Ψ ⊆ K^×` there is an affine model `B ⊆ V` with `A ⊆ B` such that `R = B_{m_V ∩ B}` is the ring `R_C` of a monomial chart `C = (R; x; y; W)` of `(K, |·|_V)`. In particular `R` is regular, with a regular system of parameters `x_1, ..., x_r, y_1, ..., y_c` with `r = rr(V)`, in which every `ψ ∈ Ψ` is a unit of `R` times a Laurent monomial in `x_1, ..., x_r`: the conclusion of Statement M for `(K, V)`.

Local monomialization in Lean is defined for subfields of `Ω` (`Singularity.Charts.HasLM`), so `(K, |·|_V)` having LM is read through an isometric `k`-embedding `σ : K → Ω` whose image has LM, which is Proposition 13.1.10(b).

The proof follows the book. The image `σ(A)` is an affine model of `σ(K)`, and LM gives a monomial chart `C` with `σ(A) ⊆ R_C` in which every `σ(ψ)` is a monomial `e z^m`. With `B_0` the model of `C`, put `B = σ⁻¹(B_0)[A]` (Step 4). Then `σ(B) ⊆ R_C`, and the local ring of `B` at the centre of `V` is `σ⁻¹(R_C)` (Step 5): an element `g / h` of `R_C` with `g, h ∈ B_0` and `|h| = 1` comes from `B`, and an element `h` of `B` with `|h| = 1` has `σ(h)` a unit of `R_C`. Since `B_0 ⊆ σ(B) ⊆ R_C`, the chart with model `σ(B)` in place of `B_0` has the same ring, so it is a monomial chart with model `σ(B)` (`exists_monomialChart_of_hasLM`). By Lemma 13.1.8(a), `R_C` is regular with regular system of parameters `z, y`, and `σ` carries all of this back to `K` (Step 6). The number `r` of the `z_i` is the rational rank of `σ(K)` by (C2), which is the rational rank of `V`, since `σ` is isometric (`rank_valueGroup_eq_rank_span`).

## Main results

* `rank_int_eq_rank_span_rat`: a subgroup of `ℝ` has the same rank over `ℤ` as its `ℚ`-span over `ℚ`.
* `rank_valueGroup_eq_rank_span`: the rational rank of a valuation ring, read through a real logarithm of its values.
* `isAffineModelIn_map_of_isAffineModel`: an isometric embedding maps affine models to affine models (Proposition 13.1.10(b) for affine models).
* `exists_monomialChart_of_hasLM`: Theorem 13.1.11, the monomial chart: `R = B_{m_V ∩ B}` is the ring `R_C` of a monomial chart `C` of `σ(K)`, read through `σ`, in which every `σ(ψ)` is an adapted monomial.
* `statementM_of_hasLM`: Theorem 13.1.11, the regular local ring and its parameters: `R` is regular, with a regular system of parameters containing `rr(V)` members in which every `ψ` is a unit times a Laurent monomial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A subgroup `O` of `ℝ` has the same rank over `ℤ` as its `ℚ`-span over `ℚ`: the inclusion of `O` into its span is the localization at the non-zero integers. -/
theorem rank_int_eq_rank_span_rat (O : AddSubgroup ℝ) :
    Module.rank ℤ O = Module.rank ℚ (Submodule.span ℚ (O : Set ℝ)) := by
  set N := Submodule.span ℚ (O : Set ℝ)
  let f₀ : O →+ N :=
    { toFun := fun x => ⟨x, Submodule.subset_span x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let f : O →ₗ[ℤ] N := { f₀ with map_smul' := fun m x => map_zsmul f₀ m x }
  -- Every element of the span has a non-zero integer multiple in `O`.
  have hsurj : ∀ y ∈ N, ∃ (n : ℤ) (x : O), n ≠ 0 ∧ (n : ℚ) • y = x := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨1, ⟨y, hy⟩, one_ne_zero, by simp⟩
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, a, hm, ha⟩ := hy
      obtain ⟨n, b, hn, hb⟩ := hz
      refine ⟨m * n, n • a + m • b, mul_ne_zero hm hn, ?_⟩
      rw [smul_add, Int.cast_mul, mul_comm (m : ℚ), mul_smul, ha, mul_comm (n : ℚ), mul_smul, hb]
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, Int.cast_smul_eq_zsmul]
    | smul q y _ hy =>
      obtain ⟨m, a, hm, ha⟩ := hy
      refine ⟨q.den * m, q.num • a, mul_ne_zero (by exact_mod_cast q.den_ne_zero) hm, ?_⟩
      have e : ((((q.den : ℤ) * m : ℤ)) : ℚ) * q = (q.num : ℚ) * (m : ℚ) := by
        push_cast
        rw [← Rat.den_mul_eq_num q]
        ring
      rw [smul_smul, e, mul_smul, ha, AddSubgroup.coe_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ) f := by
    refine ⟨fun c => ?_, fun y => ?_, fun {a b} h => ?_⟩
    · rw [Module.End.isUnit_iff]
      have hc : ((c : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero c
      refine ⟨fun a b h => ?_, fun b => ⟨((c : ℤ) : ℚ)⁻¹ • b, ?_⟩⟩
      · simp only [Module.algebraMap_end_apply] at h
        rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h
        exact smul_right_injective _ hc h
      · simp only [Module.algebraMap_end_apply]
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · obtain ⟨n, x, hn, hx⟩ := hsurj y y.2
      refine ⟨⟨x, ⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩⟩, ?_⟩
      rw [Submonoid.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
      exact Subtype.ext hx
    · have h' := congrArg Subtype.val h
      exact ⟨1, by
        rw [one_smul, one_smul]
        exact Subtype.ext h'⟩
  rw [IsFractionRing.rank_right_eq ℤ ℚ N]
  exact (IsLocalizedModule.rank_eq (p := nonZeroDivisors ℤ) (hp := le_rfl) f).symm

/-- Two non-zero elements have the same value exactly when each of their quotients has value at most `1`. -/
theorem valuation_eq_iff_div_le_one {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation K Γ₀) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    w x = w y ↔ w (x / y) ≤ 1 ∧ w (y / x) ≤ 1 := by
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero w).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero w).2 hx)), le_antisymm_iff]

/-- The rational rank `rr(V) = dim_ℚ (ℚ ⊗ Γ_V)` of a valuation ring `V` of `K`, read through a map `φ : K → ℝ` that turns products of non-zero elements into sums and takes the same value at two non-zero elements exactly when `V` gives them the same value: it is the dimension over `ℚ` of the span of the values of `φ` at the non-zero elements. -/
theorem rank_valueGroup_eq_rank_span {K : Type u} [Field K] (V : ValuationSubring K) (φ : K → ℝ)
    (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → φ (x * y) = φ x + φ y)
    (heq : ∀ x y, x ≠ 0 → y ≠ 0 → (φ x = φ y ↔ V.valuation x = V.valuation y)) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) =
      Cardinal.lift.{u} (Module.rank ℚ (Submodule.span ℚ {a | ∃ x, x ≠ 0 ∧ φ x = a})) := by
  classical
  -- The map `Γ_V → ℝ`: the value of `φ` at an element with the given value.
  have hrep : ∀ γ : V.ValueGroupˣ, ∃ x : K, V.valuation x = γ := fun γ => V.valuation_surjective γ
  choose rep hrep using hrep
  have hrep0 : ∀ γ, rep γ ≠ 0 := fun γ h => γ.ne_zero (by rw [← hrep γ, h, map_zero])
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hφ1 : φ 1 = 0 := by
    have h := hmul 1 1 h10 h10
    rw [mul_one] at h
    linarith
  let ψ : Additive V.ValueGroupˣ →+ ℝ :=
    { toFun := fun γ => φ (rep γ.toMul)
      map_zero' := by
        show φ (rep 1) = 0
        rw [(heq _ _ (hrep0 1) h10).2 (by rw [hrep, map_one, Units.val_one]), hφ1]
      map_add' := fun γ δ => by
        show φ (rep (γ.toMul * δ.toMul)) = φ (rep γ.toMul) + φ (rep δ.toMul)
        rw [← hmul _ _ (hrep0 _) (hrep0 _)]
        exact (heq _ _ (hrep0 _) (mul_ne_zero (hrep0 _) (hrep0 _))).2
          (by rw [map_mul, hrep, hrep, hrep, Units.val_mul]) }
  have hinj : Function.Injective ψ := fun γ δ h => by
    have h' := (heq (rep γ.toMul) (rep δ.toMul) (hrep0 _) (hrep0 _)).1 h
    rw [hrep, hrep] at h'
    exact Additive.toMul.injective (Units.ext h')
  have hrange : (ψ.range : Set ℝ) = {a | ∃ x, x ≠ 0 ∧ φ x = a} := by
    ext a
    rw [AddMonoidHom.coe_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨_, hrep0 _, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Additive.ofMul (Units.mk0 (V.valuation x) ((map_ne_zero _).2 hx)), ?_⟩
      exact (heq _ _ (hrep0 _) hx).2 (by rw [hrep]; rfl)
  rw [(TensorProduct.isBaseChange ℤ (Additive V.ValueGroupˣ) ℚ).rank_eq, ← hrange,
    ← rank_int_eq_rank_span_rat, ← Cardinal.lift_uzero.{u} (Module.rank ℤ (Additive V.ValueGroupˣ))]
  exact (AddMonoidHom.ofInjective hinj).toIntLinearEquiv.lift_rank_eq

/-- An affine model `A ⊆ V` of `K/k` maps under an isometric `k`-embedding `σ : K → Ω` to an affine model `σ(A)` of `σ(K)` (Proposition 13.1.10(b) for affine models). -/
theorem isAffineModelIn_map_of_isAffineModel {K : Type u} [Field K] [Algebra k K]
    (v : Valuation K ℝ≥0) (σ : K →ₐ[k] HahnSeries ℝ κ) (hσ : ∀ a, absVal (σ a) = v a)
    {A : Subalgebra k K} (hA : IsAffineModel A) (hAv : ∀ a ∈ A, v a ≤ 1) :
    IsAffineModelIn σ.fieldRange (A.map σ) := by
  refine ⟨hA.1.map σ, ?_, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
  · intro z hz
    obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have := hA.2
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hs0 : (s : K) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    exact ⟨σ a, ⟨a, a.2, rfl⟩, σ s, ⟨s, s.2, rfl⟩, (map_ne_zero σ).2 hs0, map_div₀ σ _ _⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (hσ a).trans_le (hAv a ha)

/-- **Theorem 13.1.11**, the monomial chart. Let `K/k` be a function field, `V` a valuation ring of `K` and `v` a real absolute value on `K` with valuation ring `V`, and let `σ : K → Ω` be a `k`-embedding with `|σ a| = v a` whose image has LM, so that `(K, v)` has LM by Proposition 13.1.10(b). Then for every affine model `A ⊆ V` of `K/k` and every finite `Ψ ⊆ K^×` there is an affine model `B ⊆ V` with `A ⊆ B` such that `R = B_{m_V ∩ B}` is the ring `R_C` of a monomial chart `C` of `σ(K)`, read through `σ`: the model of `C` is `σ(B)`, and `R = σ⁻¹(R_C)`. Every `σ(ψ)`, `ψ ∈ Ψ`, is an adapted monomial of `C`. -/
theorem exists_monomialChart_of_hasLM {K : Type u} [Field K] [Algebra k K]
    (V : ValuationSubring K) (v : Valuation K ℝ≥0) (hvV : ∀ a, v a ≤ 1 ↔ a ∈ V)
    (σ : K →ₐ[k] HahnSeries ℝ κ) (hσ : ∀ a, absVal (σ a) = v a) (hLM : HasLM σ.fieldRange)
    (A : Subalgebra k K) (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K)
    (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (C : Chart k κ), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
      C.model = B.map σ ∧ IsMonomialChart σ.fieldRange C ∧
      centerLocalRing V B = σ ⁻¹' (C.ring : Set (HahnSeries ℝ κ)) ∧
      ∀ ψ ∈ Ψ, IsAdapted C (σ ψ) := by
  classical
  have hσinj : Function.Injective σ := σ.toRingHom.injective
  -- Step 2: `σ(A)` is an affine model of `σ(K)`.
  have hA' : IsAffineModelIn σ.fieldRange (A.map σ) :=
    isAffineModelIn_map_of_isAffineModel v σ hσ hA fun a ha => (hvV a).2 (hAV a ha)
  have hΨ' : ∀ ψ ∈ Ψ.image σ, ψ ∈ σ.fieldRange ∧ ψ ≠ 0 := by
    simp only [Finset.mem_image]
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨AlgHom.mem_fieldRange.2 ⟨ψ, rfl⟩, (map_ne_zero σ).2 (hΨ ψ hψ)⟩
  -- Step 3: a monomial chart with `σ(A) ⊆ R_C`.
  obtain ⟨C, hC, hden, hadapt⟩ := hLM _ hA' _ hΨ'
  have hC' := hC.toIsRegularLocalChart
  have hCA := hC'.model.2.2.2
  have hRL : ∀ f ∈ C.ring, ∃ x, σ x = f := fun f hf =>
    AlgHom.mem_fieldRange.1 (hC'.model.localRing_subset hf)
  -- Step 4: the ring `B = σ⁻¹(B_0)[A]`.
  obtain ⟨t, htfin, ht⟩ := Subalgebra.fg_def.1 hC'.model.1
  have htL : t ⊆ Set.range σ := fun x hx =>
    AlgHom.mem_fieldRange.1 (hC'.model.2.1 (ht ▸ Algebra.subset_adjoin hx))
  have hmodel : (Algebra.adjoin k (σ ⁻¹' t)).map σ = C.model := by
    rw [AlgHom.map_adjoin, Set.image_preimage_eq_of_subset htL, ht]
  let B : Subalgebra k K := Algebra.adjoin k (σ ⁻¹' t) ⊔ A
  have hmodel_mem : ∀ a, σ a ∈ C.model → a ∈ B := fun a ha => by
    rw [← hmodel] at ha
    obtain ⟨a', ha', h⟩ := Subalgebra.mem_map.1 ha
    rw [← hσinj h]
    exact (le_sup_left : Algebra.adjoin k (σ ⁻¹' t) ≤ B) ha'
  have hBR : ∀ b ∈ B, σ b ∈ C.ring := by
    have h : B ≤ (C.ring).comap σ := by
      refine sup_le ?_ fun a ha => hden.1 ⟨a, ha, rfl⟩
      rw [Algebra.adjoin_le_iff]
      intro x hx
      exact mem_localRing_of_mem (ht ▸ Algebra.subset_adjoin hx)
    exact fun b hb => h hb
  have hBv : ∀ b ∈ B, v b ≤ 1 := fun b hb => by
    rw [← hσ]
    exact absVal_le_one_of_mem_localRing hCA (hBR b hb)
  have hB : IsAffineModel B := by
    refine ⟨(Subalgebra.fg_def.2 ⟨_, htfin.preimage hσinj.injOn, rfl⟩).sup hA.1, ?_⟩
    have := hA.2
    have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact ⟨⟨a, (le_sup_right : A ≤ B) a.2⟩, ⟨s, (le_sup_right : A ≤ B) s.2⟩, rfl⟩
  -- Step 5: the local ring of `B` at the centre of `V` is `σ⁻¹(R_C)`.
  have hRcenter : centerLocalRing V B = σ ⁻¹' (C.ring : Set (HahnSeries ℝ κ)) := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨g, hg, h, hh, hh0, hhV, rfl⟩
      have hv1 : absVal (σ h) = 1 := by
        rw [hσ]
        refine le_antisymm (hBv h hh) ?_
        have h' := (hvV _).2 hhV
        rw [map_inv₀] at h'
        exact (inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 hh0))).1 h'
      show σ (g / h) ∈ C.ring
      rw [map_div₀, div_eq_mul_inv]
      exact mul_mem (hBR g hg) (inv_mem_localRing (hBR h hh) hv1)
    · obtain ⟨g, hg, h, hh, hh1, hx⟩ := hx
      obtain ⟨g', rfl⟩ := hRL g (mem_localRing_of_mem hg)
      obtain ⟨h', rfl⟩ := hRL h (mem_localRing_of_mem hh)
      have hh0 : h' ≠ 0 := fun h0 => by simp [h0] at hh1
      refine ⟨g', hmodel_mem g' hg, h', hmodel_mem h' hh, hh0, (hvV _).1 ?_, ?_⟩
      · rw [map_inv₀, ← hσ, hh1, inv_one]
      · apply hσinj
        rw [hx, map_div₀]
  -- The chart with model `σ(B)` has the same ring as `C`.
  have hBmap : IsAffineModelIn σ.fieldRange (B.map σ) :=
    isAffineModelIn_map_of_isAffineModel v σ hσ hB hBv
  let C' : Chart k κ := { C with model := B.map σ }
  have hring : C'.ring = C.ring := by
    refine le_antisymm (localRing_le_localRing ?_) (localRing_mono ?_)
    · rintro _ ⟨b, hb, rfl⟩
      exact hBR b hb
    · intro f hf
      obtain ⟨a, rfl⟩ := hRL f (mem_localRing_of_mem hf)
      exact ⟨a, hmodel_mem a hf, rfl⟩
  obtain ⟨⟨-, hz, hy, hw, hz0, hzl, hyl, hmax, hres, hsep, hcard⟩, hlin, hr, hs⟩ := hC
  have hC'' : IsMonomialChart σ.fieldRange C' := by
    refine ⟨⟨hBmap, ?_, ?_, ?_, hz0, hzl, hyl, ?_, hres, ?_, hcard⟩, hlin, hr, hs⟩ <;>
      rw [hring] <;> assumption
  refine ⟨B, C', le_sup_right, hB, fun b hb => (hvV b).1 (hBv b hb), rfl, hC'', ?_, ?_⟩
  · rw [hRcenter, hring]
  · intro ψ hψ
    have h := hadapt (σ ψ) (Finset.mem_image_of_mem σ hψ)
    unfold IsAdapted IsMonomial at h ⊢
    rw [hring]
    exact h

/-- **Theorem 13.1.11.** Let `K/k` be a function field, `V` a valuation ring of `K` and `v` a real absolute value on `K` with valuation ring `V`, and let `σ : K → Ω` be a `k`-embedding with `|σ a| = v a` whose image has LM, so that `(K, v)` has LM by Proposition 13.1.10(b). Then for every affine model `A ⊆ V` of `K/k` and every finite `Ψ ⊆ K^×` there is an affine model `B ⊆ V` with `A ⊆ B` whose local ring `R` at the centre of `V` is regular, with a regular system of parameters `s`, and a subset `t` of `s` with `rr(V)` members, the coordinates `z_1, ..., z_r` of a monomial chart, such that every `ψ ∈ Ψ` is a unit times a Laurent monomial in the members of `t`: the conclusion of Statement M for `(K, V)`, in the form of the book. -/
theorem statementM_of_hasLM {K : Type u} [Field K] [Algebra k K] (V : ValuationSubring K)
    (v : Valuation K ℝ≥0) (hvV : ∀ a, v a ≤ 1 ↔ a ∈ V) (σ : K →ₐ[k] HahnSeries ℝ κ)
    (hσ : ∀ a, absVal (σ a) = v a) (hLM : HasLM σ.fieldRange) (A : Subalgebra k K)
    (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧
      (∀ b ∈ B, b ∈ V) ∧ (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s t : Finset R), IsRegularSystemOfParameters s ∧
        t ⊆ s ∧ (t.card : Cardinal) = Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ t, (x : K) ^ e x := by
  classical
  have hσinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨B, C, hAB, hB, hBV, -, hC, hcenter, hadapt⟩ :=
    exists_monomialChart_of_hasLM V v hvV σ hσ hLM A hA hAV Ψ hΨ
  have hC' := hC.toIsRegularLocalChart
  have hRL : ∀ f ∈ C.ring, ∃ x, σ x = f := fun f hf =>
    AlgHom.mem_fieldRange.1 (hC'.model.localRing_subset hf)
  let R : Subring K := ((C.ring).comap σ).toSubring
  have hRcenter : (R : Set K) = centerLocalRing V B := hcenter.symm
  -- Step 6: `σ` is an isomorphism of `R` onto `R_C`.
  let f : R →+* C.ring :=
    { toFun := fun x => ⟨σ (x : K), x.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : K) (y : K))
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ (x : K) (y : K)) }
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hσinj (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hRL y y.2
    exact ⟨⟨x, show σ x ∈ C.ring from hx ▸ y.2⟩, Subtype.ext hx⟩
  let e : R ≃+* C.ring := RingEquiv.ofBijective f hf
  have he : ∀ x : R, ((e x : C.ring) : HahnSeries ℝ κ) = σ (x : K) := fun _ => rfl
  have := IsRegularLocalChart.isRegularLocalRing hC'
  have hreg : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv e.symm
  let g : Fin C.r ⊕ Fin C.c → R := fun j => e.symm (IsRegularLocalChart.coords hC' j)
  have hg : Function.Injective g :=
    e.symm.injective.comp (IsRegularLocalChart.coords_injective hC')
  have hσg : ∀ j, σ (g j : K) = IsRegularLocalChart.coords hC' j := fun j => by
    rw [← he, RingEquiv.apply_symm_apply]
  -- (C2): the number `r` of the `z_i` is the rational rank of `σ(K)`, which is that of `V`.
  have hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → (σ (x * y)).order = (σ x).order + (σ y).order :=
    fun x y hx hy => by
      rw [map_mul, HahnSeries.order_mul ((map_ne_zero σ).2 hx) ((map_ne_zero σ).2 hy)]
  have heq : ∀ x y : K, x ≠ 0 → y ≠ 0 →
      ((σ x).order = (σ y).order ↔ V.valuation x = V.valuation y) := by
    intro x y hx hy
    rw [valuation_eq_iff_div_le_one V.valuation hx hy, V.valuation_le_one_iff,
      V.valuation_le_one_iff, ← hvV, ← hvV, ← valuation_eq_iff_div_le_one v hx hy, ← hσ, ← hσ,
      absVal_of_ne_zero ((map_ne_zero σ).2 hx), absVal_of_ne_zero ((map_ne_zero σ).2 hy),
      Real.toNNReal_eq_toNNReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp,
      neg_inj]
  have horders : {a : ℝ | ∃ f ∈ σ.fieldRange, f ≠ 0 ∧ f.order = a} =
      {a | ∃ x : K, x ≠ 0 ∧ (σ x).order = a} := by
    ext a
    constructor
    · rintro ⟨f, hf, hf0, rfl⟩
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      exact ⟨x, fun h => hf0 (by rw [h, map_zero]), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨σ x, AlgHom.mem_fieldRange.2 ⟨x, rfl⟩, (map_ne_zero σ).2 hx, rfl⟩
  have hrank : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) = (C.r : Cardinal) := by
    rw [rank_valueGroup_eq_rank_span V (fun x => (σ x).order) hmul heq, ← horders]
    have h := congrArg Cardinal.lift.{u} hC.r_eq
    rw [Cardinal.lift_natCast] at h
    exact h.symm
  refine ⟨B, R, hAB, hB, hBV, hRcenter, hreg,
    Finset.univ.image g, Finset.univ.image fun i => g (Sum.inl i), ?_, ?_, ?_, ?_⟩
  · -- The image of the regular system of parameters `z, y` of `R_C`.
    have := IsRegularLocalChart.isLocalRing hC'
    have hrsp := IsRegularLocalChart.isRegularSystemOfParameters hC'
    have himage : Finset.univ.image g = (Finset.univ.image (IsRegularLocalChart.coords hC')).image
        e.symm := by
      rw [Finset.image_image]
      rfl
    refine ⟨?_, ?_⟩
    · rw [himage, Finset.coe_image, ← Ideal.map_span, hrsp.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e.symm
    · rw [himage, Finset.card_image_of_injective _ e.symm.injective, hrsp.2,
        ringKrullDim_eq_of_ringEquiv e.symm]
  · -- The `z_i` are among the parameters.
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  · -- There are `r = rr(V)` of them.
    rw [Finset.card_image_of_injective (f := fun i => g (Sum.inl i)) _
      fun a b h => Sum.inl_injective (hg h), Finset.card_univ, Fintype.card_fin, hrank]
  · -- Each `ψ ∈ Ψ` is a unit times a Laurent monomial in the `z_i`.
    intro ψ hψ
    obtain ⟨u, hu, m, hum⟩ := (hadapt ψ hψ).1
    have huu : IsUnit (⟨u, hu.1⟩ : C.ring) :=
      isUnit_iff_exists_inv.2 ⟨⟨u⁻¹, hu.2.2⟩, Subtype.ext (mul_inv_cancel₀ hu.2.1)⟩
    let E : R → ℤ := fun x => if h : ∃ i, g (Sum.inl i) = x then m h.choose else 0
    have hEl : ∀ i, E (g (Sum.inl i)) = m i := fun i => by
      have h : ∃ i', g (Sum.inl i') = g (Sum.inl i) := ⟨i, rfl⟩
      simp only [E, h, ↓reduceDIte]
      exact congrArg m (Sum.inl_injective (hg h.choose_spec))
    refine ⟨(huu.map e.symm).unit, E, hσinj ?_⟩
    rw [Finset.prod_image fun a _ b _ h => Sum.inl_injective (hg h), map_mul, map_prod,
      IsUnit.unit_spec]
    simp only [hEl, map_zpow₀, hσg, IsRegularLocalChart.coords, Sum.elim_inl]
    rw [show σ ((e.symm ⟨u, hu.1⟩ : R) : K) = u from by rw [← he, RingEquiv.apply_symm_apply]]
    exact hum

end Singularity.Monomialization
