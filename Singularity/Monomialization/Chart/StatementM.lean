/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Regular
import Singularity.Statements.FunctionField

/-!
# LM gives Statement M

Theorem 13.1.11 of Volume 10 of the handbook: let `K/k` be a function field, `V` a valuation ring of `K` and `|·|_V` a real absolute value on `K` with valuation ring `V`, such that `(K, |·|_V)` has LM. Then for every affine model `A ⊆ V` of `K` and every finite `Ψ ⊆ K^×` there is an affine model `B ⊆ V` with `A ⊆ B` whose local ring `R = B_{m_V ∩ B}` is regular, with a regular system of parameters in which every `ψ ∈ Ψ` is a unit of `R` times a Laurent monomial: the conclusion of Statement M for `(K, V)`.

Local monomialization in Lean is defined for subfields of `Ω` (`Singularity.Charts.HasLM`), so `(K, |·|_V)` having LM is read through an isometric `k`-embedding `σ : K → Ω` whose image has LM, which is Proposition 13.1.10(b).

The proof follows the book. The image `σ(A)` is an affine model of `σ(K)`, and LM gives a monomial chart `C` with `σ(A) ⊆ R_C` in which every `σ(ψ)` is a monomial `e z^m`. With `B_0` the model of `C`, put `B = σ⁻¹(B_0)[A]` (Step 4). Then `σ(B) ⊆ R_C`, and the local ring of `B` at the centre of `V` is `σ⁻¹(R_C)` (Step 5): an element `g / h` of `R_C` with `g, h ∈ B_0` and `|h| = 1` comes from `B`, and an element `h` of `B` with `|h| = 1` has `σ(h)` a unit of `R_C`. By Lemma 13.1.8(a), `R_C` is regular with regular system of parameters `z, y`, and `σ` carries all of this back to `K` (Step 6).

## Main results

* `statementM_of_hasLM`: Theorem 13.1.11.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Theorem 13.1.11.** Let `K/k` be a function field, `V` a valuation ring of `K` and `v` a real absolute value on `K` with valuation ring `V`, and let `σ : K → Ω` be a `k`-embedding with `|σ a| = v a` whose image has LM, so that `(K, v)` has LM by Proposition 13.1.10(b). Then for every affine model `A ⊆ V` of `K/k` and every finite `Ψ ⊆ K^×` there is an affine model `B ⊆ V` with `A ⊆ B` whose local ring `R` at the centre of `V` is regular, with a regular system of parameters in which every `ψ ∈ Ψ` is a unit times a Laurent monomial: the conclusion of Statement M for `(K, V)`. -/
theorem statementM_of_hasLM {K : Type u} [Field K] [Algebra k K] (V : ValuationSubring K)
    (v : Valuation K ℝ≥0) (hvV : ∀ a, v a ≤ 1 ↔ a ∈ V) (σ : K →ₐ[k] HahnSeries ℝ κ)
    (hσ : ∀ a, absVal (σ a) = v a) (hLM : HasLM σ.fieldRange) (A : Subalgebra k K)
    (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧
      (∀ b ∈ B, b ∈ V) ∧ (R : Set K) = centerLocalRing V B ∧
      ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
        ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x := by
  classical
  have hσinj : Function.Injective σ := σ.toRingHom.injective
  -- Step 2: `σ(A)` is an affine model of `σ(K)`.
  have hA' : IsAffineModelIn σ.fieldRange (A.map σ) := by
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
      exact (hσ a).trans_le ((hvV a).2 (hAV a ha))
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
  let R : Subring K := ((C.ring).comap σ).toSubring
  have hRmem : ∀ x, x ∈ R ↔ σ x ∈ C.ring := fun x => Iff.rfl
  have hRcenter : (R : Set K) = centerLocalRing V B := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨g, hg, h, hh, hh1, hx⟩ := (hRmem x).1 hx
      obtain ⟨g', rfl⟩ := hRL g (mem_localRing_of_mem hg)
      obtain ⟨h', rfl⟩ := hRL h (mem_localRing_of_mem hh)
      have hh0 : h' ≠ 0 := fun h0 => by simp [h0] at hh1
      refine ⟨g', hmodel_mem g' hg, h', hmodel_mem h' hh, hh0, (hvV _).1 ?_, ?_⟩
      · rw [map_inv₀, ← hσ, hh1, inv_one]
      · apply hσinj
        rw [hx, map_div₀]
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
  refine ⟨B, R, le_sup_right, hB, fun b hb => (hvV b).1 (hBv b hb), hRcenter, hreg,
    Finset.univ.image g, ?_, ?_⟩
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
  · -- Each `ψ ∈ Ψ` is a unit times a Laurent monomial in the `z_i`.
    intro ψ hψ
    obtain ⟨u, hu, m, hum⟩ := (hadapt (σ ψ) (Finset.mem_image_of_mem σ hψ)).1
    have huu : IsUnit (⟨u, hu.1⟩ : C.ring) :=
      isUnit_iff_exists_inv.2 ⟨⟨u⁻¹, hu.2.2⟩, Subtype.ext (mul_inv_cancel₀ hu.2.1)⟩
    let E : R → ℤ := fun x => if h : ∃ i, g (Sum.inl i) = x then m h.choose else 0
    have hEl : ∀ i, E (g (Sum.inl i)) = m i := fun i => by
      have h : ∃ i', g (Sum.inl i') = g (Sum.inl i) := ⟨i, rfl⟩
      simp only [E, h, ↓reduceDIte]
      exact congrArg m (Sum.inl_injective (hg h.choose_spec))
    have hEr : ∀ j, E (g (Sum.inr j)) = 0 := fun j => by
      have h : ¬∃ i, g (Sum.inl i) = g (Sum.inr j) := fun ⟨i, hi⟩ => by
        simpa using hg hi
      simp only [E, h, ↓reduceDIte]
    refine ⟨(huu.map e.symm).unit, E, hσinj ?_⟩
    rw [Finset.prod_image fun a _ b _ h => hg h, Fintype.prod_sum_type, map_mul, map_mul,
      map_prod, map_prod, IsUnit.unit_spec]
    simp only [hEl, hEr, zpow_zero, map_one, Finset.prod_const_one, mul_one, map_zpow₀, hσg,
      IsRegularLocalChart.coords, Sum.elim_inl]
    rw [show σ ((e.symm ⟨u, hu.1⟩ : R) : K) = u from by rw [← he, RingEquiv.apply_symm_apply]]
    exact hum

end Singularity.Monomialization
