/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.Henselization
import Singularity.Charts.Proof.GaussExtend
import Singularity.Charts.Proof.ThetaAxis
import Singularity.Charts.Tower.CentredExtend
import Singularity.Charts.Tower.ChartTowerEq
import Singularity.Charts.Tower.TowerData

/-!
# Risk stubs for the U7 core, blocks I5 and I7

Statements only, with `sorry` bodies, to check that they type-check against main. This file is on
a review branch and is not meant for main.

* I5 (R1): nearness of an extension `P₁'` on `K(a)`, and the Gauss property of `τ` over
  `P₁'(K(a))` in the form `IsLarge.exists_isIsometric_of_isGaussTuple` consumes.
* I7 (R2): the values of `extendToHensel π` on `H(C, a)` lie in the henselization of any field
  containing the values of `π`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### I5 (R1) -/

/-- **Nearness on `K(a)`.** Let `a` be a Gauss tuple of radius `1` over `K` and `φ` a
`k`-embedding of `K(a)` fixing `a` with `|φ f - f| ≤ θ |f|` on `K`, `θ < 1`; then
`|φ x - x| ≤ θ |x|` on `K(a)`. -/
theorem absVal_sub_le_of_near_adjoinTuple {K : IntermediateField k Ω} {ι : Type*}
    {a : ι → Ω} (ha : IsGaussTuple K a fun _ => 1) (φ : adjoinTuple K a →ₐ[k] Ω)
    {θ : ℝ≥0} (hθ : θ < 1)
    (hK : ∀ f : K, absVal (φ (IntermediateField.inclusion (le_adjoinTuple K a) f) - (f : Ω)) ≤
      θ * absVal (f : Ω))
    (ha' : ∀ i, φ ⟨a i, mem_adjoinTuple K a i⟩ = a i) (x : adjoinTuple K a) :
    absVal (φ x - (x : Ω)) ≤ θ * absVal (x : Ω) := by
  classical
  set i₀ : K →+* adjoinTuple K a := (IntermediateField.inclusion (le_adjoinTuple K a)).toRingHom
  set g : ι → adjoinTuple K a := fun i => ⟨a i, mem_adjoinTuple K a i⟩
  -- A polynomial over `K` evaluated at `a` inside `K(a)`.
  have hv : ∀ P : MvPolynomial ι K,
      ((MvPolynomial.eval₂ i₀ g P : adjoinTuple K a) : Ω) = MvPolynomial.aeval a P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C f => rw [MvPolynomial.eval₂_C, MvPolynomial.aeval_C]; rfl
    | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, ← hp, ← hq]; rfl
    | mul_X p j hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X, ← hp]; rfl
  have hφ : ∀ P : MvPolynomial ι K, φ (MvPolynomial.eval₂ i₀ g P) =
      MvPolynomial.eval₂ ((φ : adjoinTuple K a →+* Ω).comp i₀) a P := by
    intro P
    have h := MvPolynomial.eval₂_comp_left (φ : adjoinTuple K a →+* Ω) i₀ g P
    have hg : ((φ : adjoinTuple K a →+* Ω) ∘ g) = a := funext ha'
    rw [hg] at h
    exact h
  -- On polynomials: each coefficient moves by at most `θ |P_d|`, and `|P(a)| = max |P_d|`.
  have hpoly : ∀ P : MvPolynomial ι K, absVal (φ (MvPolynomial.eval₂ i₀ g P) -
      MvPolynomial.aeval a P) ≤ θ * absVal (MvPolynomial.aeval a P) := by
    intro P
    rw [ha P, hφ, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
      ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le absVal fun d hd => ?_
    have hprod : ∏ i ∈ d.support, absVal (a i ^ d i) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [map_pow, ha.absVal_eq i]; exact one_pow _
    rw [← sub_mul, map_mul, map_prod, hprod, mul_one]
    refine (hK (P.coeff d)).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    refine le_trans (le_of_eq ?_) (Finset.le_sup hd)
    simp [Finsupp.prod]
  obtain ⟨P, Q, -, hx⟩ := exists_eq_div_of_mem_adjoinTuple x.2
  have hx' : x = MvPolynomial.eval₂ i₀ g P / MvPolynomial.eval₂ i₀ g Q := by
    apply Subtype.ext
    rw [IntermediateField.coe_div, hv, hv]
    exact hx
  rw [hx', map_div₀, IntermediateField.coe_div, hv, hv]
  exact absVal_div_sub_div_le hθ (hpoly P) (hpoly Q)

/-- **Gauss tuples over a near image, evaluated.** If `τ` is a Gauss tuple of radii `c` over `F`
and `φ` is a `k`-embedding of `F` with `|φ x - x| ≤ θ |x|`, `θ < 1`, then
`|P^φ(τ)| = ‖P‖_c` for every polynomial `P` over `F`. -/
theorem absVal_eval₂_eq_gaussNorm_of_near {F : IntermediateField k Ω} {ι : Type*}
    {τ : ι → Ω} {c : ι → ℝ≥0} (hτ : IsGaussTuple F τ c) (φ : F →ₐ[k] Ω) {θ : ℝ≥0}
    (hθ : θ < 1) (hn : ∀ x : F, absVal (φ x - (x : Ω)) ≤ θ * absVal (x : Ω))
    (P : MvPolynomial ι F) :
    absVal (MvPolynomial.eval₂ (φ : F →+* Ω) τ P) = gaussNorm P c := by
  have hval : ∀ y : F, absVal (φ y) = absVal (y : Ω) := fun y =>
    absVal_eq_of_sub_le_mul hθ (hn y)
  rw [(isGaussTuple_fieldRange_iff φ τ c).1 (hτ.of_near φ hθ hn) P, gaussNorm]
  exact Finset.sup_congr rfl fun d _ => by rw [hval]

/-! ### I7 (R2) -/

/-- **Values of a local contraction of a Hensel closure.** A local contraction `σ` of `Hens(D)`
that maps `D` into a Hensel closed ring `S` maps all of `Hens(D)` into `S`. -/
theorem IsLocalContraction.apply_mem_of_isHenselClosed {D : Subring Ω}
    {σ : hensClosure D →+* Ω} (hσ : IsLocalContraction σ) {S : Subring Ω}
    (hS : IsHenselClosed S) (hD : ∀ x (hx : x ∈ D), σ ⟨x, le_hensClosure D hx⟩ ∈ S)
    (x : hensClosure D) : σ x ∈ S := by
  have hH := isHenselClosed_hensClosure D
  set E := (S.comap σ).map (hensClosure D).subtype
  have hmem : ∀ {y : Ω}, y ∈ E ↔ ∃ hy : y ∈ hensClosure D, σ ⟨y, hy⟩ ∈ S := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨hy, h⟩
      exact ⟨⟨y, hy⟩, h, rfl⟩
  have hDE : D ≤ E := fun y hy => hmem.2 ⟨_, hD y hy⟩
  have hE : IsHenselClosed E := by
    refine ⟨fun u hu h1 => ?_, ?_⟩
    · obtain ⟨hu, hσu⟩ := hmem.1 hu
      have hu0 : u ≠ 0 := by rintro rfl; simp at h1
      have hv : u⁻¹ ∈ hensClosure D := hH.1 u hu h1
      have huv : (⟨u, hu⟩ : hensClosure D) * ⟨u⁻¹, hv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hu0)
      have hinv : σ ⟨u⁻¹, hv⟩ = (σ ⟨u, hu⟩)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, huv, map_one])
      refine hmem.2 ⟨hv, ?_⟩
      rw [hinv]
      exact hS.1 _ hσu (hσ.absVal_map_eq_one huv)
    · rintro P hP hc ϑ h0 hd ⟨ϑ₀, hϑ₀, hlt⟩
      obtain ⟨hϑ₀H, hσϑ₀⟩ := hmem.1 hϑ₀
      have hcH : ∀ i, P.coeff i ∈ hensClosure D := fun i => (hmem.1 (hc i)).1
      have hϑ : ϑ ∈ hensClosure D := hH.2 P hP hcH ϑ h0 hd ⟨ϑ₀, hϑ₀H, hlt⟩
      refine hmem.2 ⟨hϑ, ?_⟩
      -- Move `P` to a polynomial `P₀` over `Hens(D)` and push it forward along `σ`.
      have hcs : (P.coeffs : Set Ω) ⊆ hensClosure D := fun y hy => by
        obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hy
        exact hcH n
      set P₀ := P.toSubring (hensClosure D) hcs
      have hmap : P₀.map (hensClosure D).subtype = P := Polynomial.map_toSubring _ _ _
      have heval : ∀ y : hensClosure D, P.eval (y : Ω) = ((P₀.eval y : hensClosure D) : Ω) :=
        fun y => by
          rw [← hmap]
          exact Polynomial.eval_map_apply (f := (hensClosure D).subtype) y
      have heval' : ∀ y : hensClosure D,
          P.derivative.eval (y : Ω) = ((P₀.derivative.eval y : hensClosure D) : Ω) := fun y => by
        rw [← hmap, Polynomial.derivative_map]
        exact Polynomial.eval_map_apply (f := (hensClosure D).subtype) y
      have hP₀ : P₀.eval ⟨ϑ, hϑ⟩ = 0 := Subtype.ext (by rw [← heval, h0]; rfl)
      set w := P₀.derivative.eval ⟨ϑ, hϑ⟩
      have hw : absVal (w : Ω) = 1 := by rw [← heval']; exact hd
      have hw' : w * ⟨(w : Ω)⁻¹, hH.1 _ w.2 hw⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ (by intro h; rw [h, map_zero] at hw; exact zero_ne_one hw))
      refine hS.2 (P₀.map σ) (((Polynomial.monic_toSubring _ _ _).2 hP).map σ) (fun i => ?_)
        (σ ⟨ϑ, hϑ⟩) ?_ ?_ ⟨σ ⟨ϑ₀, hϑ₀H⟩, hσϑ₀, ?_⟩
      · rw [Polynomial.coeff_map, show P₀.coeff i = ⟨P.coeff i, hcH i⟩ from
          Subtype.ext (Polynomial.coeff_toSubring _ _ _)]
        exact (hmem.1 (hc i)).2
      · rw [Polynomial.eval_map_apply, hP₀, map_zero]
      · rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
        exact hσ.absVal_map_eq_one hw'
      · rw [← map_sub]
        exact hσ.2 _ hlt
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (hensClosure_le hDE hE x.2)
  obtain rfl : y = x := Subtype.ext hyx
  exact hy

namespace Tower

/-- **Values of `extendToHensel` at a centred point.** If `π` is centred and its values lie in
`F`, then the values of `extendToHensel π` on `H(C, a)` lie in the henselization of `F`. -/
theorem IsCentredPt.extendToHensel_mem_henselizationField {L : IntermediateField k Ω}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple L a fun _ => 1) (ha1 : ∀ i, absVal (a i) ≤ 1) {ι : Type*}
    {x : ι → (Monomialization.productChart C a).ring} {π : ChartPt C a} (hπ : IsCentredPt x π)
    {F : IntermediateField k Ω} (hF : ∀ f : (Monomialization.productChart C a).ring, π f ∈ F)
    (f : chartHenselSubring C a) :
    extendToHensel π f ∈ henselizationField F := by
  obtain ⟨hσ, hσπ⟩ :=
    extendToHensel_spec (hπ.existsUnique_extend_chartHensel hC ha ha1).exists
  refine (Subring.mem_inf.1 (hσ.apply_mem_of_isHenselClosed
    (isHenselClosed_henselization_integer F) (fun y hy => ?_) f)).1
  have hyR : y ∈ (Monomialization.productChart C a).ring :=
    (Subring.closure_le (t := (chartBaseRing C a).toSubring)).2
      ring_union_range_subset_chartBaseRing hy
  refine Subring.mem_inf.2 ⟨?_, (Valuation.mem_integer_iff _ _).2 (hσ.1 _)⟩
  change extendToHensel π (inclHens C a ⟨y, hyR⟩) ∈ henselizationField F
  rw [hσπ]
  exact le_henselizationField F (hF _)

end Tower

end Singularity.Charts
