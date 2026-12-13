/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Presentable
import Singularity.Charts.Proof.DeltaHensel
import Singularity.Charts.GaussTuple
import Singularity.Algebra.Normalization

/-!
# The specialization of the patch ring

This file is part II-c of the patch base of route Θ for Statement C♭ (item Θ3 of Statement C). It proves Lemma A, existence: over a local contraction `π` of `S = Hens(D)`, for a local normal `D ≤ 𝒪` inside a subfield `F` and a Gauss tuple `τ` over `F` of radii `0 < r ≤ 1`, every `t` with `|t_i| ≤ r_i` and `|δ^π(t)| = 1` has a local contraction of the patch ring `patchRing S τ δ` that extends `π` and sends `τ` to `t`.

The proof uses the presentable elements of part II-b over the ring `A = D[τ][δ₀(τ)⁻¹]`, where `δ₀` is `δ` with each coefficient replaced by an element of `D` at distance `< 1`. Since `τ` is Gauss, `A` is a localization of a polynomial ring over `D`, so it is normal. The point `τ ↦ t` is a local contraction of `A`, by the Gauss norm. The presentable subring `P(A)` holds `Hens(D)` and `τ`, and it is `δ(τ)`-Hensel closed, because `δ(τ)⁻¹` is presentable. So the patch ring lies in `P(A)`, and the specialization of `P(A)` restricts to it.

## Main results

* `Charts.absVal_eval₂_eq_sup`, `Charts.eval₂_injective_of_isGaussTuple`: the Gauss norm over a subring of `F`, and the injectivity of evaluation at a Gauss tuple.
* `Charts.patchBase`: the ring `A = D[τ][δ₀(τ)⁻¹]`, the image of a localization of a polynomial ring, with `Charts.isIntegrallyClosed_patchBase`.
* `Charts.patchBasePoint`, `Charts.isLocalContraction_patchBasePoint`: the point `τ ↦ t` of `A` over a local contraction of `D`.
* `Charts.presentableSubring_mono`: `B ≤ B'` gives `P(B) ≤ P(B')`.
* `Charts.isDeltaHenselClosed_presentableSubring_of_inv`: `P(B)` is `δ`-Hensel closed when `δ` and `δ⁻¹` are presentable and `|δ| = 1`.
* `Charts.exists_specialize_deltaHens`: Lemma A, existence.
-/

universe u

open MvPolynomial NNReal

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal (κ := κ))

/-! ### The Gauss norm over a subring -/

section Gauss

variable {F : IntermediateField k (HahnSeries ℝ κ)} {D : Subring (HahnSeries ℝ κ)} (hDF : ∀ x ∈ D, x ∈ F)

/-- The inclusion of `D` into the subfield `F`. -/
noncomputable def subringToField : D →+* F :=
  D.subtype.codRestrict F fun x => hDF x x.2

theorem subringToField_injective : Function.Injective (subringToField hDF) := by
  intro x y h
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

variable {e : ℕ} {τ : Fin e → (HahnSeries ℝ κ)} {r : Fin e → ℝ≥0}

include hDF in
/-- **The Gauss norm over `D`.** For `τ` Gauss over `F ⊇ D`, `|p(τ)| = max_d |p_d| r^d`. -/
theorem absVal_eval₂_eq_sup (hτ : IsGaussTuple F τ r) (p : MvPolynomial (Fin e) D) :
    absVal (eval₂ D.subtype τ p) =
      p.support.sup fun d => absVal (p.coeff d : Ω) * d.prod fun i n => r i ^ n := by
  have h := hτ (map (subringToField hDF) p)
  have e1 : aeval τ (map (subringToField hDF) p) = eval₂ D.subtype τ p := by
    rw [aeval_def, eval₂_map]
    rfl
  rw [e1, support_map_of_injective _ (subringToField_injective hDF)] at h
  rw [h]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [coeff_map]
  rfl

include hDF in
/-- Evaluation at a Gauss tuple of positive radii is injective on polynomials over `D`. -/
theorem eval₂_injective_of_isGaussTuple (hτ : IsGaussTuple F τ r) (hr0 : ∀ i, 0 < r i) :
    Function.Injective (eval₂Hom D.subtype τ) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  obtain ⟨d, hd⟩ := ne_zero_iff.1 hne
  have hsup := absVal_eval₂_eq_sup hDF hτ p
  rw [coe_eval₂Hom] at hp
  rw [hp, map_zero] at hsup
  have hle : absVal (p.coeff d : Ω) * d.prod (fun i n => r i ^ n) ≤ 0 :=
    (Finset.le_sup (f := fun d => absVal (p.coeff d : Ω) * d.prod fun i n => r i ^ n)
      (mem_support_iff.2 hd)).trans hsup.symm.le
  have hc : (p.coeff d : Ω) ≠ 0 := fun h => hd (Subtype.ext h)
  have hpos : 0 < absVal (p.coeff d : Ω) * d.prod (fun i n => r i ^ n) := by
    refine mul_pos (pos_iff_ne_zero.2 ((map_ne_zero _).2 hc)) ?_
    unfold Finsupp.prod
    exact Finset.prod_pos fun i _ => pow_pos (hr0 i) _
  exact absurd hle (not_le.2 hpos)

include hDF in
/-- **Contraction at a smaller point.** For `τ` Gauss over `F ⊇ D ⊆ 𝒪` of radii `r ≤ 1`, a local contraction `π` of `D` and `|t_i| ≤ r_i`, `|p(τ)| < 1` gives `|p^π(t)| < 1`. -/
theorem absVal_eval₂_lt_one_of_gauss (hD : D ≤ 𝒪) (hτ : IsGaussTuple F τ r)
    (hr : ∀ i, r i ≤ 1) {π : D →+* Ω} (hπ : IsLocalContraction π) {t : Fin e → Ω}
    (ht : ∀ i, absVal (t i) ≤ r i) {p : MvPolynomial (Fin e) D}
    (hp : absVal (eval₂ D.subtype τ p) < 1) : absVal (eval₂ π t p) < 1 := by
  rw [absVal_eval₂_eq_sup hDF hτ p, Finset.sup_lt_iff (by simp)] at hp
  rw [eval₂_eq]
  refine Valuation.map_sum_lt _ one_ne_zero fun d hd => ?_
  have hdp := hp d hd
  rw [map_mul, map_prod]
  have hBt : ∏ i ∈ d.support, absVal (t i ^ d i) ≤ d.prod fun i n => r i ^ n := by
    unfold Finsupp.prod
    refine Finset.prod_le_prod fun i _ => ?_
    rw [map_pow]
    exact pow_le_pow_left₀ zero_le (ht i) _
  have hBt1 : ∏ i ∈ d.support, absVal (t i ^ d i) ≤ 1 :=
    Finset.prod_le_one fun i _ => by
      rw [map_pow]; exact pow_le_one₀ zero_le ((ht i).trans (hr i))
  have hc1 : absVal (p.coeff d : Ω) ≤ 1 := hD (p.coeff d).2
  rcases lt_or_eq_of_le hc1 with hc | hc
  · exact (mul_le_of_le_one_right' hBt1).trans_lt (hπ.2 _ hc)
  · rw [hc, one_mul] at hdp
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hπ.1 _)) (hBt.trans_lt hdp)

end Gauss

/-! ### The base ring `A = D[τ][δ₀(τ)⁻¹]` -/

section Base

variable {F : IntermediateField k (HahnSeries ℝ κ)} {D : Subring (HahnSeries ℝ κ)} (hDF : ∀ x ∈ D, x ∈ F)
  {e : ℕ} {τ : Fin e → (HahnSeries ℝ κ)} {r : Fin e → ℝ≥0} (hτ : IsGaussTuple F τ r) (hr0 : ∀ i, 0 < r i)
  (δ₀ : MvPolynomial (Fin e) D) (hδ₀ : absVal (eval₂ D.subtype τ δ₀) = 1)

include hδ₀ in
theorem isUnit_eval₂Hom_of_absVal_eq_one : IsUnit (eval₂Hom D.subtype τ δ₀) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  rw [coe_eval₂Hom] at h
  rw [h, map_zero] at hδ₀
  exact zero_ne_one hδ₀

/-- The evaluation of `D[X][δ₀⁻¹]` at `τ`. -/
noncomputable def patchBaseEval : Localization.Away δ₀ →+* Ω :=
  IsLocalization.Away.lift δ₀ (isUnit_eval₂Hom_of_absVal_eq_one δ₀ hδ₀)

theorem patchBaseEval_algebraMap (p : MvPolynomial (Fin e) D) :
    patchBaseEval δ₀ hδ₀ (algebraMap _ _ p) = eval₂ D.subtype τ p :=
  IsLocalization.Away.lift_eq _ _ p

include hδ₀ in
theorem ne_zero_of_absVal_eq_one : δ₀ ≠ 0 := by
  rintro rfl
  rw [eval₂_zero, map_zero] at hδ₀
  exact zero_ne_one hδ₀

include hDF hτ hr0 in
theorem patchBaseEval_injective : Function.Injective (patchBaseEval (τ := τ) δ₀ hδ₀) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hs := IsLocalization.Away.sec_spec δ₀ z
  have h := congrArg (patchBaseEval (τ := τ) δ₀ hδ₀) hs
  rw [map_mul, hz, zero_mul, patchBaseEval_algebraMap, eq_comm, ← coe_eval₂Hom] at h
  have hp := (injective_iff_map_eq_zero _).1 (eval₂_injective_of_isGaussTuple hDF hτ hr0) _ h
  rw [hp, map_zero, map_pow] at hs
  exact (IsUnit.mul_left_eq_zero (IsLocalization.Away.algebraMap_pow_isUnit δ₀ _)).1 hs

/-- The ring `A = D[τ][δ₀(τ)⁻¹]`, as the image of `D[X][δ₀⁻¹]`. -/
noncomputable abbrev patchBase : Subring Ω :=
  (patchBaseEval (τ := τ) δ₀ hδ₀).range

/-- `A` is isomorphic to `D[X][δ₀⁻¹]`. -/
noncomputable def patchBaseEquiv : Localization.Away δ₀ ≃+* patchBase (τ := τ) δ₀ hδ₀ :=
  RingEquiv.ofBijective (patchBaseEval δ₀ hδ₀).rangeRestrict
    ⟨fun _ _ h => patchBaseEval_injective hDF hτ hr0 δ₀ hδ₀ (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

theorem patchBaseEquiv_coe (z : Localization.Away δ₀) :
    (patchBaseEquiv hDF hτ hr0 δ₀ hδ₀ z : Ω) = patchBaseEval δ₀ hδ₀ z :=
  rfl

theorem patchBaseEval_symm (a : patchBase (τ := τ) δ₀ hδ₀) :
    patchBaseEval δ₀ hδ₀ ((patchBaseEquiv hDF hτ hr0 δ₀ hδ₀).symm a) = a := by
  rw [← patchBaseEquiv_coe hDF hτ hr0, RingEquiv.apply_symm_apply]

include hDF hτ hr0 in
/-- **Normality.** For normal `D`, the ring `A` is integrally closed. -/
theorem isIntegrallyClosed_patchBase [IsIntegrallyClosed D] :
    IsIntegrallyClosed (patchBase (τ := τ) δ₀ hδ₀) := by
  have : IsIntegrallyClosed (MvPolynomial (Fin e) D) := Singularity.Algebra.isIntegrallyClosed_mvPolynomial_fin D e
  have : IsIntegrallyClosed (Localization.Away δ₀) :=
    isIntegrallyClosed_of_isLocalization (R := MvPolynomial (Fin e) D)
      (S := Localization.Away δ₀) (Submonoid.powers δ₀)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (ne_zero_of_absVal_eq_one δ₀ hδ₀))
  exact IsIntegrallyClosed.of_equiv (patchBaseEquiv hDF hτ hr0 δ₀ hδ₀)

theorem mem_patchBase_of_mem {x : Ω} (hx : x ∈ D) : x ∈ patchBase (τ := τ) δ₀ hδ₀ :=
  RingHom.mem_range.2 ⟨algebraMap (MvPolynomial (Fin e) D) (Localization.Away δ₀) (C (⟨x, hx⟩ : D)),
    by rw [patchBaseEval_algebraMap, eval₂_C] ; rfl⟩

theorem τ_mem_patchBase (i : Fin e) : τ i ∈ patchBase (τ := τ) δ₀ hδ₀ :=
  RingHom.mem_range.2 ⟨algebraMap _ _ (X i), by rw [patchBaseEval_algebraMap, eval₂_X]⟩

theorem inv_mem_patchBase : (eval₂ D.subtype τ δ₀)⁻¹ ∈ patchBase (τ := τ) δ₀ hδ₀ := by
  refine RingHom.mem_range.2 ⟨IsLocalization.Away.invSelf δ₀, ?_⟩
  have h := congrArg (patchBaseEval (τ := τ) δ₀ hδ₀) (IsLocalization.Away.mul_invSelf
    (S := Localization.Away δ₀) δ₀)
  rw [map_mul, map_one, patchBaseEval_algebraMap] at h
  exact eq_inv_of_mul_eq_one_right h

/-- Every element of `D[X][δ₀⁻¹]` is `p / δ₀^n`, in the same way for every map out of it. -/
theorem exists_mul_pow_eq (z : Localization.Away δ₀) :
    ∃ (p : MvPolynomial (Fin e) D) (n : ℕ), ∀ (g : MvPolynomial (Fin e) D →+* Ω)
      (hg : IsUnit (g δ₀)), IsLocalization.Away.lift δ₀ hg z * g δ₀ ^ n = g p := by
  refine ⟨(IsLocalization.Away.sec δ₀ z).1, (IsLocalization.Away.sec δ₀ z).2, fun g hg => ?_⟩
  have h := congrArg (IsLocalization.Away.lift δ₀ hg) (IsLocalization.Away.sec_spec δ₀ z)
  rwa [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at h

variable (hD : D ≤ Valuation.integer (absVal (κ := κ))) (hr : ∀ i, r i ≤ 1)

include hD hr hτ in
theorem patchBase_le_integer : patchBase (τ := τ) δ₀ hδ₀ ≤ 𝒪 := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, n, hpn⟩ := exists_mul_pow_eq δ₀ z
  have h := hpn _ (isUnit_eval₂Hom_of_absVal_eq_one δ₀ hδ₀)
  have h' := congrArg absVal h
  simp only [map_mul, map_pow, coe_eval₂Hom, hδ₀, one_pow, mul_one] at h'
  show absVal (patchBaseEval δ₀ hδ₀ z) ≤ 1
  rw [patchBaseEval, h']
  exact absVal_eval₂_le_one (fun a => hD a.2)
    (fun i => by rw [hτ.absVal_eq i]; exact hr i) p

variable {π : D →+* (HahnSeries ℝ κ)} {t : Fin e → (HahnSeries ℝ κ)} (hδt : absVal (eval₂ π t δ₀) = 1)

include hδt in
theorem isUnit_eval₂Hom_point : IsUnit (eval₂Hom π t δ₀) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  rw [coe_eval₂Hom] at h
  rw [h, map_zero] at hδt
  exact zero_ne_one hδt

/-- **The point `τ ↦ t` of `A`** over `π` on `D`, for `|δ₀^π(t)| = 1`. -/
noncomputable def patchBasePoint : patchBase (τ := τ) δ₀ hδ₀ →+* Ω :=
  (IsLocalization.Away.lift δ₀ (isUnit_eval₂Hom_point δ₀ hδt)).comp
    (patchBaseEquiv hDF hτ hr0 δ₀ hδ₀).symm.toRingHom

theorem patchBasePoint_apply_eval (p : MvPolynomial (Fin e) D) (a : patchBase (τ := τ) δ₀ hδ₀)
    (ha : (a : Ω) = eval₂ D.subtype τ p) :
    patchBasePoint hDF hτ hr0 δ₀ hδ₀ hδt a = eval₂ π t p := by
  have hz : (patchBaseEquiv hDF hτ hr0 δ₀ hδ₀).symm a = algebraMap _ _ p := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext (ha.trans (patchBaseEval_algebraMap δ₀ hδ₀ p).symm)
  show IsLocalization.Away.lift δ₀ (isUnit_eval₂Hom_point δ₀ hδt)
    ((patchBaseEquiv hDF hτ hr0 δ₀ hδ₀).symm a) = _
  rw [hz, IsLocalization.Away.lift_eq, coe_eval₂Hom]

theorem patchBasePoint_of_mem {x : Ω} (hx : x ∈ D) :
    patchBasePoint hDF hτ hr0 δ₀ hδ₀ hδt ⟨x, mem_patchBase_of_mem δ₀ hδ₀ hx⟩ = π ⟨x, hx⟩ :=
  (patchBasePoint_apply_eval hDF hτ hr0 δ₀ hδ₀ hδt (C (⟨x, hx⟩ : D)) _
    (by rw [eval₂_C] ; rfl)).trans (eval₂_C π t _)

theorem patchBasePoint_τ (i : Fin e) :
    patchBasePoint hDF hτ hr0 δ₀ hδ₀ hδt ⟨τ i, τ_mem_patchBase δ₀ hδ₀ i⟩ = t i :=
  (patchBasePoint_apply_eval hDF hτ hr0 δ₀ hδ₀ hδt (X i) _
    (by rw [eval₂_X])).trans (eval₂_X π t i)

include hD hr in
/-- **The point `τ ↦ t` is a local contraction**, by the Gauss norm. -/
theorem isLocalContraction_patchBasePoint (hπ : IsLocalContraction π)
    (ht : ∀ i, absVal (t i) ≤ r i) :
    IsLocalContraction (patchBasePoint hDF hτ hr0 δ₀ hδ₀ hδt) := by
  have key : ∀ a : patchBase (τ := τ) δ₀ hδ₀, ∃ p : MvPolynomial (Fin e) D,
      absVal (a : Ω) = absVal (eval₂ D.subtype τ p) ∧
        absVal (patchBasePoint hDF hτ hr0 δ₀ hδ₀ hδt a) = absVal (eval₂ π t p) := by
    intro a
    set z := (patchBaseEquiv hDF hτ hr0 δ₀ hδ₀).symm a
    obtain ⟨p, n, hpn⟩ := exists_mul_pow_eq δ₀ z
    refine ⟨p, ?_, ?_⟩
    · have h := congrArg absVal (hpn _ (isUnit_eval₂Hom_of_absVal_eq_one δ₀ hδ₀))
      simp only [map_mul, map_pow, coe_eval₂Hom, hδ₀, one_pow, mul_one] at h
      rw [← h, ← patchBaseEval_symm hDF hτ hr0 δ₀ hδ₀ a]
      rfl
    · have h := congrArg absVal (hpn _ (isUnit_eval₂Hom_point δ₀ hδt))
      simp only [map_mul, map_pow, coe_eval₂Hom, hδt, one_pow, mul_one] at h
      rw [← h]
      rfl
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨p, -, hp⟩ := key a
    rw [hp]
    exact absVal_eval₂_le_one (fun c => hπ.1 c) (fun i => (ht i).trans (hr i)) p
  · obtain ⟨p, hpa, hp⟩ := key a
    rw [hp]
    rw [hpa] at ha
    exact absVal_eval₂_lt_one_of_gauss hDF hD hτ hr hπ ht ha

end Base

/-! ### Two facts on presentable elements -/

section Presentable

/-- The Hensel system `p` over `B`, read over `B' ⊇ B`. -/
noncomputable def HenselSystem.mapSubring {B B' : Subring Ω} (hB : B ≤ 𝒪) (hB' : B' ≤ 𝒪)
    (h : B ≤ B') (p : HenselSystem B (ballIdeal hB)) : HenselSystem B' (ballIdeal hB') where
  m := p.m
  G i := map (Subring.inclusion h) (p.G i)
  y₀ i := Subring.inclusion h (p.y₀ i)
  hG i := by
    have e : aeval (fun j => Subring.inclusion h (p.y₀ j)) (map (Subring.inclusion h) (p.G i)) =
        Subring.inclusion h (aeval p.y₀ (p.G i)) := by
      rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
      rfl
    rw [mem_ballIdeal, e]
    exact (mem_ballIdeal (hB := hB)).1 (p.hG i)
  hJ := by
    obtain ⟨w, hw⟩ := p.hJ
    refine ⟨Subring.inclusion h w, ?_⟩
    have hJ : jacobianDet (fun i => map (Subring.inclusion h) (p.G i)) =
        map (Subring.inclusion h) (jacobianDet p.G) := by
      rw [jacobianDet, jacobianDet, RingHom.map_det]
      congr 1
      ext i j
      simp [pderiv_map]
    have e : aeval (fun j => Subring.inclusion h (p.y₀ j))
        (map (Subring.inclusion h) (jacobianDet p.G)) =
        Subring.inclusion h (aeval p.y₀ (jacobianDet p.G)) := by
      rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
      rfl
    rw [mem_ballIdeal, hJ, e, ← map_mul, ← map_one (Subring.inclusion h), ← map_sub]
    exact (mem_ballIdeal (hB := hB)).1 hw

/-- **Monotonicity.** `B ≤ B'` gives `P(B) ≤ P(B')`. -/
theorem presentableSubring_mono {B B' : Subring Ω} (hB : B ≤ 𝒪) (hB' : B' ≤ 𝒪) (h : B ≤ B') :
    presentableSubring hB ≤ presentableSubring hB' := by
  rintro x ⟨S, q, rfl⟩
  have hcomp : B'.subtype.comp (Subring.inclusion h) = B.subtype := rfl
  let S' : PresentedSystem hB' :=
    { sys := S.sys.mapSubring hB hB' h
      Y := S.Y
      hY := ⟨fun i => by
          show eval₂ B'.subtype S.Y (map (Subring.inclusion h) (S.sys.G i)) = 0
          rw [eval₂_map, hcomp]; exact S.hY.1 i,
        fun i => S.hY.2 i⟩
      solvable := fun π hπ => by
        obtain ⟨y, hy⟩ := S.solvable (π.comp (Subring.inclusion h))
          ⟨fun x => hπ.1 _, fun x hx => hπ.2 _ hx⟩
        exact ⟨y, fun i => by
            show eval₂ π y (map (Subring.inclusion h) (S.sys.G i)) = 0
            rw [eval₂_map]; exact hy.1 i,
          fun i => hy.2 i⟩ }
  refine ⟨S', map (Subring.inclusion h) q, ?_⟩
  show eval₂ B'.subtype S.Y (map (Subring.inclusion h) q) = _
  rw [eval₂_map, hcomp]

variable {B : Subring (HahnSeries ℝ κ)} (hB : B ≤ Valuation.integer (absVal (κ := κ)))

/-- The inverse of a `δ`-unit of `P(B)` is presentable when `δ⁻¹` is, for `|δ| = 1`. -/
theorem isPresentable_inv_of_isDeltaUnit {δ : Ω} (hδi : IsPresentable hB δ⁻¹)
    (hδ1 : absVal δ = 1) {u : Ω} (hu : IsPresentable hB u)
    (hδu : IsDeltaUnit (presentableSubring hB) δ u) : IsPresentable hB u⁻¹ := by
  obtain ⟨hu1, w, hw, n, hlt⟩ := hδu
  have hδn : absVal (δ ^ n) = 1 := by rw [map_pow, hδ1, one_pow]
  have huw : absVal (u * w) = 1 := by
    rw [← hδn]
    exact Valuation.map_eq_of_sub_lt _ (by rw [hδn]; exact hlt)
  have hw1 : absVal w = 1 := by rwa [map_mul, hu1, one_mul] at huw
  have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  refine isPresentable_inv_of_sub_lt (s₀ := δ ^ n * w⁻¹) hu hu1 ?_ ?_
  · rw [show u - δ ^ n * w⁻¹ = (u * w - δ ^ n) * w⁻¹ by
      rw [sub_mul, mul_assoc, mul_inv_cancel₀ hw0, mul_one],
      map_mul, map_inv₀, hw1, inv_one, mul_one]
    exact hlt
  · rw [mul_inv, inv_inv, ← inv_pow]
    exact (presentableSubring hB).mul_mem ((presentableSubring hB).pow_mem hδi n) hw

/-- **`δ`-Hensel closedness** of `P(B)`, for presentable `δ⁻¹` with `|δ| = 1`. No locality of `B` is needed. -/
theorem isDeltaHenselClosed_presentableSubring_of_inv {δ : Ω} (hδi : IsPresentable hB δ⁻¹)
    (hδ1 : absVal δ = 1) : IsDeltaHenselClosed δ (presentableSubring hB) := by
  refine ⟨fun u hu hδu => isPresentable_inv_of_isDeltaUnit hB hδi hδ1 hu hδu,
    fun P _ hP ϑ hϑ ϑ₀ hϑ₀ hϑϑ₀ hδd => ?_⟩
  have hdP : IsPresentable hB (P.derivative.eval ϑ₀) := by
    show P.derivative.eval ϑ₀ ∈ presentableSubring hB
    rw [Polynomial.eval_eq_sum_range]
    refine Subring.sum_mem _ fun j _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ hϑ₀ j)
    rw [Polynomial.coeff_derivative]
    exact (presentableSubring hB).mul_mem (hP _)
      ((presentableSubring hB).add_mem (natCast_mem _ j) (presentableSubring hB).one_mem)
  have h0 : P.derivative.eval ϑ₀ ≠ 0 := fun h => by
    have h1 := hδd.1
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  refine isPresentable_of_root P hP hϑ hϑ₀ hϑϑ₀
    (isPresentable_inv_of_isDeltaUnit hB hδi hδ1 hdP hδd) ?_
  rw [mul_inv_cancel₀ h0, sub_self, map_zero]
  exact zero_lt_one

end Presentable

/-! ### The localization `D₁` of `D` at its elements of absolute value `1` -/

section UnitLoc

theorem ne_zero_of_absVal_one {x : Ω} (h : absVal x = 1) : x ≠ 0 := fun h0 => by
  rw [h0, map_zero] at h
  exact zero_ne_one h

variable (D : Subring (HahnSeries ℝ κ))

/-- The ring `D₁ = {p / q : p, q ∈ D, |q| = 1}`. -/
def unitLoc : Subring Ω where
  carrier := {x | ∃ p ∈ D, ∃ q ∈ D, absVal q = 1 ∧ x * q = p}
  mul_mem' := by
    rintro x y ⟨p, hp, q, hq, hq1, hx⟩ ⟨p', hp', q', hq', hq1', hy⟩
    exact ⟨p * p', D.mul_mem hp hp', q * q', D.mul_mem hq hq',
      by rw [map_mul, hq1, hq1', one_mul], by rw [← hx, ← hy]; ring⟩
  one_mem' := ⟨1, D.one_mem, 1, D.one_mem, map_one _, one_mul 1⟩
  add_mem' := by
    rintro x y ⟨p, hp, q, hq, hq1, hx⟩ ⟨p', hp', q', hq', hq1', hy⟩
    exact ⟨p * q' + p' * q, D.add_mem (D.mul_mem hp hq') (D.mul_mem hp' hq), q * q',
      D.mul_mem hq hq', by rw [map_mul, hq1, hq1', one_mul], by rw [← hx, ← hy]; ring⟩
  zero_mem' := ⟨0, D.zero_mem, 1, D.one_mem, map_one _, zero_mul 1⟩
  neg_mem' := by
    rintro x ⟨p, hp, q, hq, hq1, hx⟩
    exact ⟨-p, D.neg_mem hp, q, hq, hq1, by rw [← hx]; ring⟩

theorem mem_unitLoc {x : Ω} :
    x ∈ unitLoc D ↔ ∃ p ∈ D, ∃ q ∈ D, absVal q = 1 ∧ x * q = p :=
  Iff.rfl

theorem le_unitLoc : D ≤ unitLoc D := fun x hx => ⟨x, hx, 1, D.one_mem, map_one _, mul_one x⟩

theorem inv_mem_unitLoc {q : Ω} (hq : q ∈ D) (hq1 : absVal q = 1) : q⁻¹ ∈ unitLoc D :=
  ⟨1, D.one_mem, q, hq, hq1, inv_mul_cancel₀ (ne_zero_of_absVal_one hq1)⟩

theorem eq_mul_inv_of_mem_unitLoc {x p q : Ω} (hq1 : absVal q = 1) (hx : x * q = p) :
    x = p * q⁻¹ := by
  rw [← hx, mul_assoc, mul_inv_cancel₀ (ne_zero_of_absVal_one hq1), mul_one]

/-- **`D₁` is local**: an element of absolute value `1` has its inverse in `D₁`. -/
theorem unitLoc_inv_mem {x : Ω} (hx : x ∈ unitLoc D) (hx1 : absVal x = 1) :
    x⁻¹ ∈ unitLoc D := by
  obtain ⟨p, hp, q, hq, hq1, hxq⟩ := (mem_unitLoc D).1 hx
  have hp1 : absVal p = 1 := by rw [← hxq, map_mul, hx1, hq1, one_mul]
  refine ⟨q, hq, p, hp, hp1, ?_⟩
  rw [← hxq, ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_absVal_one hx1), one_mul]

theorem unitLoc_le_integer (hD : D ≤ 𝒪) : unitLoc D ≤ 𝒪 := by
  intro x hx
  obtain ⟨p, hp, q, -, hq1, hxq⟩ := (mem_unitLoc D).1 hx
  have h := congrArg absVal hxq
  rw [map_mul, hq1, mul_one] at h
  show absVal x ≤ 1
  rw [h]
  exact hD hp

theorem unitLoc_subset {F : IntermediateField k Ω} (hDF : ∀ x ∈ D, x ∈ F) :
    ∀ x ∈ unitLoc D, x ∈ F := by
  intro x hx
  obtain ⟨p, hp, q, hq, hq1, hxq⟩ := (mem_unitLoc D).1 hx
  rw [eq_mul_inv_of_mem_unitLoc hq1 hxq]
  exact mul_mem (hDF p hp) (inv_mem (hDF q hq))

/-- `D₁ ⊆ Hens(D)`, by clause 1 of Hensel closedness. -/
theorem unitLoc_le_hensClosure : unitLoc D ≤ hensClosure D := by
  intro x hx
  obtain ⟨p, hp, q, hq, hq1, hxq⟩ := (mem_unitLoc D).1 hx
  rw [eq_mul_inv_of_mem_unitLoc hq1 hxq]
  exact (hensClosure D).mul_mem (le_hensClosure D hp)
    ((isHenselClosed_hensClosure D).1 q (le_hensClosure D hq) hq1)

/-- The elements of `D` of absolute value `1`. -/
def unitSubmonoid : Submonoid D where
  carrier := {q | absVal (q : Ω) = 1}
  mul_mem' := fun {a b} ha hb => by
    change absVal (a : Ω) = 1 at ha
    change absVal (b : Ω) = 1 at hb
    show absVal ((a : Ω) * (b : Ω)) = 1
    rw [map_mul, ha, hb, one_mul]
  one_mem' := map_one (absVal (κ := κ))

theorem mem_unitSubmonoid {q : D} : q ∈ unitSubmonoid D ↔ absVal (q : Ω) = 1 :=
  Iff.rfl

theorem unitSubmonoid_le : unitSubmonoid D ≤ nonZeroDivisors D := by
  intro q hq
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  have h1 := (mem_unitSubmonoid D).1 hq
  rw [h] at h1
  simp at h1

/-- **`D₁` is normal** when `D` is, as a localization of `D`. -/
theorem isIntegrallyClosed_unitLoc [IsIntegrallyClosed D] : IsIntegrallyClosed (unitLoc D) := by
  let _ : Algebra D (unitLoc D) := (Subring.inclusion (le_unitLoc D)).toAlgebra
  have : IsLocalization (unitSubmonoid D) (unitLoc D) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · have hy1 := (mem_unitSubmonoid D).1 y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : D) : Ω)⁻¹, inv_mem_unitLoc D (y : D).2 hy1⟩, ?_⟩
      exact Subtype.ext (mul_inv_cancel₀ (ne_zero_of_absVal_one hy1))
    · obtain ⟨p, hp, q, hq, hq1, hz⟩ := (mem_unitLoc D).1 z.2
      exact ⟨(⟨p, hp⟩, ⟨⟨q, hq⟩, hq1⟩), Subtype.ext hz⟩
    · have h' := congrArg Subtype.val h
      have hxy : x = y := Subtype.ext h'
      exact ⟨1, by rw [hxy]⟩
  exact isIntegrallyClosed_of_isLocalization (R := D) (S := unitLoc D) (unitSubmonoid D)
    (unitSubmonoid_le D)

end UnitLoc

/-! ### Residues of the Hensel closure of a local ring -/

section Residue

/-- The elements of `𝒪` at distance `< 1` from `B`. -/
def residueHull (B : Subring Ω) : Subring Ω where
  carrier := {s | absVal s ≤ 1 ∧ ∃ d ∈ B, absVal (s - d) < 1}
  zero_mem' := ⟨by simp, 0, B.zero_mem, by simp⟩
  one_mem' := ⟨(map_one _).le, 1, B.one_mem, by simp⟩
  add_mem' := by
    rintro s s' ⟨hs, d, hd, hsd⟩ ⟨hs', d', hd', hsd'⟩
    refine ⟨(Valuation.map_add _ _ _).trans (max_le hs hs'), d + d', B.add_mem hd hd', ?_⟩
    rw [show s + s' - (d + d') = (s - d) + (s' - d') by ring]
    exact Valuation.map_add_lt _ hsd hsd'
  mul_mem' := by
    rintro s s' ⟨hs, d, hd, hsd⟩ ⟨hs', d', hd', hsd'⟩
    have hd'1 : absVal d' ≤ 1 := by
      have h := Valuation.map_sub (absVal (κ := κ)) s' (s' - d')
      rw [sub_sub_cancel] at h
      exact h.trans (max_le hs' hsd'.le)
    refine ⟨by rw [map_mul]; exact (mul_le_of_le_one_left' hs).trans hs', d * d',
      B.mul_mem hd hd', ?_⟩
    rw [show s * s' - d * d' = s * (s' - d') + (s - d) * d' by ring]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left' hs).trans_lt hsd'
    · rw [map_mul]; exact (mul_le_of_le_one_right' hd'1).trans_lt hsd
  neg_mem' := by
    rintro s ⟨hs, d, hd, hsd⟩
    refine ⟨by rw [Valuation.map_neg]; exact hs, -d, B.neg_mem hd, ?_⟩
    rw [show -s - -d = -(s - d) by ring, Valuation.map_neg]
    exact hsd

variable {B : Subring (HahnSeries ℝ κ)} (hloc : ∀ x ∈ B, absVal x = 1 → x⁻¹ ∈ B)

include hloc in
theorem isHenselClosed_residueHull : IsHenselClosed (residueHull B) := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨hs, d, hd, hsd⟩ hs1
    have hds : absVal (d - s) < 1 := by rwa [Valuation.map_sub_swap]
    have hd1 : absVal d = 1 := by
      rw [← hs1]
      exact Valuation.map_eq_of_sub_lt _ (by rwa [hs1])
    refine ⟨by simp [map_inv₀, hs1], d⁻¹, hloc d hd hd1, ?_⟩
    rw [inv_sub_inv (ne_zero_of_absVal_one hs1) (ne_zero_of_absVal_one hd1), map_div₀, map_mul,
      hs1, hd1, mul_one, div_one]
    exact hds
  · rintro P - - ϑ - - ⟨ϑ₀, ⟨hϑ₀, d, hd, hϑ₀d⟩, hϑ⟩
    refine ⟨?_, d, hd, ?_⟩
    · have h := Valuation.map_add (absVal (κ := κ)) (ϑ - ϑ₀) ϑ₀
      rw [sub_add_cancel] at h
      exact h.trans (max_le hϑ.le hϑ₀)
    · rw [show ϑ - d = (ϑ - ϑ₀) + (ϑ₀ - d) by ring]
      exact Valuation.map_add_lt _ hϑ hϑ₀d

include hloc in
/-- **Residues.** Over a local `B ≤ 𝒪`, every element of `Hens(B)` is at distance `< 1` from `B`. -/
theorem exists_sub_lt_of_mem_hensClosure (hB : B ≤ 𝒪) {s : Ω} (hs : s ∈ hensClosure B) :
    ∃ d ∈ B, absVal (s - d) < 1 := by
  have hle : B ≤ residueHull B := fun x hx =>
    (⟨hB hx, x, hx, by simp⟩ : absVal x ≤ 1 ∧ ∃ d ∈ B, absVal (x - d) < 1)
  obtain ⟨-, h⟩ := hensClosure_le hle (isHenselClosed_residueHull hloc) hs
  exact h

variable {S : Subring (HahnSeries ℝ κ)} (hBS : B ≤ S)

omit hloc in
/-- A polynomial over `S` with coefficients approximated in `B`, uniformly over local contractions and points of the closed unit polydisc. -/
theorem exists_approx_mvPolynomial (happ : ∀ s ∈ S, ∃ d ∈ B, absVal (s - d) < 1) {e : ℕ}
    (p : MvPolynomial (Fin e) S) :
    ∃ p₀ : MvPolynomial (Fin e) B, ∀ g : S →+* Ω, IsLocalContraction g → ∀ v : Fin e → Ω,
      (∀ i, absVal (v i) ≤ 1) →
        absVal (eval₂ g v p - eval₂ (g.comp (Subring.inclusion hBS)) v p₀) < 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨d, hd, had⟩ := happ a a.2
    refine ⟨C ⟨d, hd⟩, fun g hg v _ => ?_⟩
    rw [eval₂_C, eval₂_C, RingHom.comp_apply, ← map_sub]
    exact hg.2 _ had
  | add p q hp hq =>
    obtain ⟨p₀, hp₀⟩ := hp
    obtain ⟨q₀, hq₀⟩ := hq
    refine ⟨p₀ + q₀, fun g hg v hv => ?_⟩
    rw [eval₂_add, eval₂_add, add_sub_add_comm]
    exact Valuation.map_add_lt _ (hp₀ g hg v hv) (hq₀ g hg v hv)
  | mul_X p i hp =>
    obtain ⟨p₀, hp₀⟩ := hp
    refine ⟨p₀ * X i, fun g hg v hv => ?_⟩
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, ← sub_mul, map_mul]
    exact (mul_le_of_le_one_right' (hv i)).trans_lt (hp₀ g hg v hv)

end Residue

/-! ### Lemma A -/

/-- **Lemma A, existence.** Let `D ≤ 𝒪` be a normal subring of the subfield `F`, let `τ` be a Gauss tuple over `F` of radii `0 < r ≤ 1`, and let `δ` be a polynomial over `S = Hens(D)` with `|δ(τ)| = 1`. Over a local contraction `π` of `S`, every `t` with `|t_i| ≤ r_i` and `|δ^π(t)| = 1` has a local contraction of the patch ring `patchRing S τ δ` that extends `π` and sends `τ` to `t`. -/
theorem exists_specialize_deltaHens {F : IntermediateField k Ω} {D : Subring Ω}
    (hDF : ∀ x ∈ D, x ∈ F) (hD : D ≤ 𝒪) [IsIntegrallyClosed D] {e : ℕ} {τ : Fin e → Ω}
    {r : Fin e → ℝ≥0} (hτ : IsGaussTuple F τ r) (hr0 : ∀ i, 0 < r i) (hr : ∀ i, r i ≤ 1)
    {δ : MvPolynomial (Fin e) (hensClosure D)}
    (hδ : absVal (eval₂ (hensClosure D).subtype τ δ) = 1)
    {π : hensClosure D →+* Ω} (hπ : IsLocalContraction π) {t : Fin e → Ω}
    (ht : ∀ i, absVal (t i) ≤ r i) (hgood : absVal (eval₂ π t δ) = 1) :
    ∃ σ : patchRing (hensClosure D) τ δ →+* Ω, IsLocalContraction σ ∧
      (∀ x : hensClosure D, σ ⟨x, patchRing.left_le x.2⟩ = π x) ∧
      ∀ i, σ ⟨τ i, patchRing.τ_mem i⟩ = t i := by
  -- The local normal ring `D₁` and the approximation `δ₀` of `δ` over it.
  have hDD₁ : D ≤ unitLoc D := le_unitLoc D
  have hD₁S : unitLoc D ≤ hensClosure D := unitLoc_le_hensClosure D
  have hD₁F : ∀ x ∈ unitLoc D, x ∈ F := unitLoc_subset D hDF
  have hD₁ : unitLoc D ≤ 𝒪 := unitLoc_le_integer D hD
  have hloc₁ : ∀ x ∈ unitLoc D, absVal x = 1 → x⁻¹ ∈ unitLoc D :=
    fun x hx hx1 => unitLoc_inv_mem D hx hx1
  have : IsIntegrallyClosed (unitLoc D) := isIntegrallyClosed_unitLoc D
  have happ : ∀ s ∈ hensClosure D, ∃ d ∈ unitLoc D, absVal (s - d) < 1 := fun s hs =>
    exists_sub_lt_of_mem_hensClosure hloc₁ hD₁ (hensClosure_mono hDD₁ hs)
  obtain ⟨δ₀, hδ₀⟩ := exists_approx_mvPolynomial hD₁S happ δ
  have hS : hensClosure D ≤ 𝒪 := hensClosure_le_integer hD
  have hSc : IsLocalContraction (hensClosure D).subtype := ⟨fun x => hS x.2, fun _ hx => hx⟩
  have hτ1 : ∀ i, absVal (τ i) ≤ 1 := fun i => by rw [hτ.absVal_eq i]; exact hr i
  have hcomp : (hensClosure D).subtype.comp (Subring.inclusion hD₁S) = (unitLoc D).subtype := rfl
  have h1 := hδ₀ _ hSc τ hτ1
  rw [hcomp] at h1
  have hδ₀τ : absVal (eval₂ (unitLoc D).subtype τ δ₀) = 1 := by
    rw [← hδ]
    exact Valuation.map_eq_of_sub_lt _ (by rw [hδ, Valuation.map_sub_swap]; exact h1)
  set π₁ : unitLoc D →+* Ω := π.comp (Subring.inclusion hD₁S) with hπ₁
  have hπ₁c : IsLocalContraction π₁ := ⟨fun _ => hπ.1 _, fun _ hx => hπ.2 _ hx⟩
  have h2 := hδ₀ π hπ t fun i => (ht i).trans (hr i)
  have hδt : absVal (eval₂ π₁ t δ₀) = 1 := by
    rw [← hgood]
    exact Valuation.map_eq_of_sub_lt _ (by rw [hgood, Valuation.map_sub_swap]; exact h2)
  -- The base ring `A = D₁[τ][δ₀(τ)⁻¹]` and its point `τ ↦ t`.
  have hA : patchBase (τ := τ) δ₀ hδ₀τ ≤ 𝒪 :=
    patchBase_le_integer (hτ := hτ) (δ₀ := δ₀) (hδ₀ := hδ₀τ) (hD := hD₁) (hr := hr)
  have : IsIntegrallyClosed (patchBase (τ := τ) δ₀ hδ₀τ) :=
    isIntegrallyClosed_patchBase (hDF := hD₁F) (hτ := hτ) (hr0 := hr0) (δ₀ := δ₀) (hδ₀ := hδ₀τ)
  have hρ := isLocalContraction_patchBasePoint (hDF := hD₁F) (hτ := hτ) (hr0 := hr0) (δ₀ := δ₀)
    (hδ₀ := hδ₀τ) (hδt := hδt) (hD := hD₁) (hr := hr) hπ₁c ht
  obtain ⟨σA, hσA, hσAb, -⟩ := exists_specialize_presentableSubring hA hρ
  -- The patch ring lies in `P(A)`.
  have hD₁A : unitLoc D ≤ patchBase (τ := τ) δ₀ hδ₀τ := fun x hx => mem_patchBase_of_mem δ₀ hδ₀τ hx
  have hSP : hensClosure D ≤ presentableSubring hA :=
    (hensClosure_mono hDD₁).trans ((hensClosure_le_presentableSubring hD₁ hloc₁).trans
      (presentableSubring_mono hD₁ hA hD₁A))
  have hτP : ∀ i, τ i ∈ presentableSubring hA := fun i =>
    le_presentableSubring hA (τ_mem_patchBase δ₀ hδ₀τ i)
  have hadj : adjoinRing (hensClosure D) τ ≤ presentableSubring hA :=
    Subring.closure_le.2 (Set.union_subset hSP (Set.range_subset_iff.2 hτP))
  have hδP : IsPresentable hA (eval₂ (hensClosure D).subtype τ δ) :=
    mem_presentableSubring.1 (hadj (eval₂_mem_adjoinRing τ δ))
  have hδ₀i : IsPresentable hA (eval₂ (unitLoc D).subtype τ δ₀)⁻¹ :=
    mem_presentableSubring.1 (le_presentableSubring hA (inv_mem_patchBase δ₀ hδ₀τ))
  have hδi : IsPresentable hA (eval₂ (hensClosure D).subtype τ δ)⁻¹ :=
    isPresentable_inv_of_sub_lt hδP hδ h1 hδ₀i
  have hPP : patchRing (hensClosure D) τ δ ≤ presentableSubring hA :=
    deltaHens_le hadj (isDeltaHenselClosed_presentableSubring_of_inv hA hδi hδ)
  -- The specialization.
  set σ : patchRing (hensClosure D) τ δ →+* Ω := σA.comp (Subring.inclusion hPP) with hσ
  have hσc : IsLocalContraction σ := ⟨fun _ => hσA.1 _, fun _ hx => hσA.2 _ hx⟩
  have hσS : IsLocalContraction (σ.comp (Subring.inclusion patchRing.left_le)) :=
    ⟨fun _ => hσc.1 _, fun _ hx => hσc.2 _ hx⟩
  have hext : σ.comp (Subring.inclusion patchRing.left_le) = π := by
    refine ringHom_ext_hensClosure hσS hπ fun x hx => ?_
    exact (hσAb ⟨x, hD₁A (hDD₁ hx)⟩).trans
      (patchBasePoint_of_mem (hDF := hD₁F) (hτ := hτ) (hr0 := hr0) (δ₀ := δ₀) (hδ₀ := hδ₀τ)
        (hδt := hδt) (hDD₁ hx))
  refine ⟨σ, hσc, fun x => RingHom.congr_fun hext x, fun i => ?_⟩
  exact (hσAb ⟨τ i, τ_mem_patchBase δ₀ hδ₀τ i⟩).trans
    (patchBasePoint_τ (hDF := hD₁F) (hτ := hτ) (hr0 := hr0) (δ₀ := δ₀) (hδ₀ := hδ₀τ)
      (hδt := hδt) i)

end Singularity.Charts
