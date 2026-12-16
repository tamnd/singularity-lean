/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.CurveLevel

/-!
# Bounded curves are additive

This file is step C1-9 of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of
Statement F (issue #1434). Let `L` be the level data of the curves stabilizing `J`
(`Singularity.Wound.CurveLevel`), and `c` a curve over a separable map `T : κ → E` to an infinite
field that is bounded by `L`. For `y ∈ E`, the curve `c(y)⁻¹ c(t + y) c(t)⁻¹` is again bounded,
and on its `r`-th subdiagonal the coefficient of `t^d` cancels, so it is `1` by G2. Hence
`c(t + y) = c(y) c(t)` for every `y`, and since `E` is infinite, `c` is additive. If the coefficient
of `t` of `c` vanishes, Frobenius makes `c` a polynomial in `t^p`, and its contraction is a bounded
curve of degree below `d`, so `c = 1` by G2.

## Main results

* `Singularity.Wound.CurveLevel.IsBounded.map_taylor`: `c(t + y) = c(y) c(t)`.
* `Singularity.Wound.CurveLevel.IsBounded.isAdditiveCurve`: a bounded curve over a separable map to
  an infinite field is additive.
* `Singularity.Wound.CurveLevel.IsBounded.eq_one_of_coeff_one`: such a curve whose coefficient of
  `t` vanishes is `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity

namespace Wound

universe u

variable {m : ℕ}

section Taylor

variable {R : Type*} [CommRing R]

/-- The coefficient of `t^d` of `f(t + y)` is that of `f` when `f` has degree at most `d`. -/
theorem coeff_taylor_eq_of_natDegree_le {f : R[X]} {d : ℕ} (hf : f.natDegree ≤ d) (y : R) :
    (taylor y f).coeff d = f.coeff d := by
  rw [taylor_coeff]
  have h : (hasseDeriv d f).natDegree = 0 := by
    have := natDegree_hasseDeriv_le f d
    omega
  rw [eq_C_of_natDegree_eq_zero h, eval_C, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul]

/-- A polynomial of degree at most `d ≥ 1` whose coefficient of `t^d` vanishes has degree below
`d`. -/
theorem natDegree_lt_of_le_of_coeff_eq_zero {f : R[X]} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.natDegree ≤ d) (h : f.coeff d = 0) : f.natDegree < d := by
  rcases hf.lt_or_eq with hlt | heq
  · exact hlt
  · have h0 : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, heq, h])
    rw [h0, natDegree_zero]
    omega

end Taylor

variable {κ : Type u} [Field κ] {p : ℕ} {J : Set (MvPolynomial (Fin m) κ)}

namespace CurveLevel

variable {L : CurveLevel p J} {E : Type u} [Field E] {T : κ →+* E}
  {c : Matrix (Fin m) (Fin m) E[X]}

/-- **Translation** (step C1-9 of the canonical subgroup). A bounded curve over a separable map
satisfies `c(t + y) = c(y) c(t)` for every `y`: the curve `c(y)⁻¹ c(t + y) c(t)⁻¹` is bounded, and
the coefficient of `t^d` of its `r`-th subdiagonal cancels, so it is `1` by G2. -/
theorem IsBounded.map_taylor [ExpChar κ p] (hJ : BoundedTotalDegree J) (hT : IsSeparableHom p T)
    (hc : L.IsBounded T c) (y : E) :
    c.map (taylor y) = c.map (fun f => C (f.eval y)) * c := by
  unfold IsBounded at hc
  obtain ⟨hs, h0, hl, hd⟩ := hc
  have hr := L.one_le
  have hu := hl.isLowerUnitriangular hr
  obtain ⟨τ, hτC, hτ⟩ : ∃ τ : E[X] →+* E[X], τ.comp C = C ∧ ∀ f, τ f = taylor y f :=
    ⟨compRingHom (X + C y), RingHom.ext fun a => by simp,
      fun f => by rw [coe_compRingHom_apply, taylor_apply]⟩
  obtain ⟨ε, hεC, hε⟩ : ∃ ε : E[X] →+* E[X], ε.comp C = C ∧ ∀ f, ε f = C (f.eval y) :=
    ⟨C.comp (evalRingHom y), RingHom.ext fun a => by simp, fun _ => rfl⟩
  have eX : c.map (taylor y) = c.map τ := by
    refine Matrix.ext fun a l => ?_
    rw [Matrix.map_apply, Matrix.map_apply, hτ]
  have eY : c.map (fun f => C (f.eval y)) = c.map ε := by
    refine Matrix.ext fun a l => ?_
    rw [Matrix.map_apply, Matrix.map_apply, hε]
  rw [eX, eY]
  have hsτ : Stabilizes (C.comp T) J (c.map τ) := by
    have := hs.map τ
    rwa [← RingHom.comp_assoc, hτC] at this
  have hsε : Stabilizes (C.comp T) J (c.map ε) := by
    have := hs.map ε
    rwa [← RingHom.comp_assoc, hεC] at this
  have hlτ := hl.map τ
  have hlε := hl.map ε
  have huε := hlε.isLowerUnitriangular hr
  have hsZ : Stabilizes (C.comp T) J ((c.map ε)⁻¹ * c.map τ * c⁻¹) :=
    ((hsε.inv_of_isDomain hJ huε).mul hsτ).mul (hs.inv_of_isDomain hJ hu)
  have hlZ : HasLevel L.r ((c.map ε)⁻¹ * c.map τ * c⁻¹) :=
    ((hlε.inv hr).mul hlτ).mul (hl.inv hr)
  have hτ0 : coeffMatrix (c.map τ) 0 = coeffMatrix (c.map ε) 0 := by
    ext a l
    simp only [coeffMatrix_apply, Matrix.map_apply, hτ, hε, taylor_coeff_zero, coeff_C_zero]
  have h0Z : coeffMatrix ((c.map ε)⁻¹ * c.map τ * c⁻¹) 0 = 1 := by
    rw [coeffMatrix_mul_zero, coeffMatrix_mul_zero, hτ0, ← coeffMatrix_mul_zero, huε.inv_mul,
      coeffMatrix_one_zero, one_mul, (coeffMatrix_one_of_mul_eq_one h0 hu.mul_inv).1]
  have hdZ : ∀ a l : Fin m, (a : ℕ) = l + L.r →
      (((c.map ε)⁻¹ * c.map τ * c⁻¹) a l).natDegree < L.d := by
    intro a l hal
    have hne := L.ne_of_eq_add_r hal
    have hr2 : (a : ℕ) < l + (L.r + L.r) := by omega
    have e := ((hlε.inv hr).mul hlτ).mul_sub_one_apply (hl.inv hr) hr2
    rw [(hlε.inv hr).mul_sub_one_apply hlτ hr2, hlε.inv_sub_one_apply hr hr2,
      hl.inv_sub_one_apply hr hr2] at e
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, Matrix.map_apply, hτ,
      hε] at e
    have hf := hd a l hal
    have hd1 := L.one_le_d
    have hd0 : L.d ≠ 0 := by omega
    rw [e]
    refine natDegree_lt_of_le_of_coeff_eq_zero hd1 ?_ ?_
    · refine (natDegree_add_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_neg, natDegree_C]
        exact Nat.zero_le _
      · rw [natDegree_taylor]
        exact hf
      · rw [natDegree_neg]
        exact hf
    · rw [coeff_add, coeff_add, coeff_neg, coeff_neg, coeff_C_of_ne_zero hd0,
        coeff_taylor_eq_of_natDegree_le hf]
      ring
  have hZ := L.eq_one_of_natDegree_lt E T hT _ hsZ h0Z hlZ hdZ
  calc c.map τ = c.map ε * ((c.map ε)⁻¹ * c.map τ * c⁻¹) * c := by
        rw [← mul_assoc, ← mul_assoc, huε.mul_inv, one_mul, mul_assoc, hu.inv_mul, mul_one]
    _ = c.map ε * c := by rw [hZ, mul_one]

/-- **Bounded curves are additive** (step C1-9 of the canonical subgroup). A bounded curve over a
separable map to an infinite field satisfies `c(s + t) = c(s) c(t)`. -/
theorem IsBounded.isAdditiveCurve [ExpChar κ p] [Infinite E] (hJ : BoundedTotalDegree J)
    (hT : IsSeparableHom p T) (hc : L.IsBounded T c) : IsAdditiveCurve c := by
  refine isAdditiveCurve_iff.mpr fun i j => ?_
  ext a l
  have key : hasseDeriv j (c a l) = ∑ b, C ((c b l).coeff j) * c a b := by
    refine Polynomial.funext fun y => ?_
    have := congrArg (fun M => (M a l).coeff j) (hc.map_taylor hJ hT y)
    simp only [Matrix.map_apply, Matrix.mul_apply, taylor_coeff, finsetSum_coeff,
      coeff_C_mul] at this
    rw [this, eval_finsetSum]
    simp only [eval_mul, eval_C]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have := congrArg (fun P => P.coeff i) key
  simp only [hasseDeriv_coeff, finsetSum_coeff, coeff_C_mul] at this
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, coeffMatrix_apply]
  rw [this]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- **Bounded curves with no linear term are trivial** (step C1-9 of the canonical subgroup). A
bounded curve over a separable map to an infinite field whose coefficient of `t` vanishes is `1`:
by Frobenius it is a polynomial in `t^p`, and its contraction is a bounded curve whose `r`-th
subdiagonal has degree below `d`, so it is `1` by G2. -/
theorem IsBounded.eq_one_of_coeff_one [ExpChar κ p] (hp : p.Prime) [Infinite E]
    (hJ : BoundedTotalDegree J) (hT : IsSeparableHom p T) (hc : L.IsBounded T c)
    (h1 : coeffMatrix c 1 = 0) : c = 1 := by
  have hadd := hc.isAdditiveCurve hJ hT
  have hκ : CharP κ p := by
    obtain _ | @⟨_, _, hchar⟩ := ‹ExpChar κ p›
    · exact absurd hp Nat.not_prime_one
    · exact hchar
  have : CharP E p := charP_of_injective_ringHom T.injective p
  unfold IsBounded at hc
  obtain ⟨hs, h0, hl, hd⟩ := hc
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨ex, hex⟩ : ∃ ex : E[X] →+* E[X], ∀ f, ex f = expand E p f :=
    ⟨(expand E p).toRingHom, fun _ => rfl⟩
  have hinj : Function.Injective ex := fun f g h => by
    rw [hex, hex] at h
    exact expand_injective hp.pos h
  have hce : ∀ a l, ex (contract p (c a l)) = c a l := by
    intro a l
    rw [hex]
    ext n
    rw [coeff_expand hp.pos, coeff_contract hp0]
    split_ifs with h
    · rw [Nat.div_mul_cancel h]
    · rw [← coeffMatrix_apply, hadd.coeffMatrix_eq_zero_of_not_dvd p h1 h, Matrix.zero_apply]
  have hcm : (c.map (contract p)).map ex = c := by
    refine Matrix.ext fun a l => ?_
    rw [Matrix.map_apply, Matrix.map_apply, hce]
  have hexC : ex.comp (C.comp T) = C.comp T := RingHom.ext fun x => by simp [hex]
  have hs₁ : Stabilizes (C.comp T) J (c.map (contract p)) := by
    refine Stabilizes.of_map ex hinj hJ ?_
    rw [hexC, hcm]
    exact hs
  have h0₁ : coeffMatrix (c.map (contract p)) 0 = 1 := by
    rw [← h0]
    ext a l
    rw [coeffMatrix_apply, coeffMatrix_apply, Matrix.map_apply, coeff_contract hp0, zero_mul]
  have e1 : ∀ a l : Fin m, ex ((1 : Matrix (Fin m) (Fin m) E[X]) a l) =
      (1 : Matrix (Fin m) (Fin m) E[X]) a l := by
    intro a l
    rw [Matrix.one_apply]
    split_ifs
    · exact map_one ex
    · exact map_zero ex
  have hl₁ : HasLevel L.r (c.map (contract p)) := by
    intro a l hal
    apply hinj
    rw [Matrix.sub_apply, Matrix.map_apply, map_sub, hce, e1, map_zero, ← Matrix.sub_apply]
    exact hl a l hal
  have hd₁ : ∀ a l : Fin m, (a : ℕ) = l + L.r → ((c.map (contract p)) a l).natDegree < L.d := by
    intro a l hal
    have h := hd a l hal
    rw [← hce a l, hex, natDegree_expand] at h
    rw [Matrix.map_apply]
    have h2 := (Nat.mul_le_mul_left (contract p (c a l)).natDegree hp.two_le).trans h
    have := L.one_le_d
    omega
  have h₁ := L.eq_one_of_natDegree_lt E T hT _ hs₁ h0₁ hl₁ hd₁
  rw [← hcm, h₁]
  exact Matrix.map_one _ (map_zero ex) (map_one ex)

end CurveLevel

end Wound

end Singularity
