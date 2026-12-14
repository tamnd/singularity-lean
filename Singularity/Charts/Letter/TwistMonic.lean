/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Rescale
import Singularity.Charts.Letter.TwistQuotient
import Singularity.Charts.Tower.MonicRelation

/-!
# Word functions on the twist quotient

A word function `wd` takes a base point `R₀ → Ω` and a tuple `z` of the twist variables. On a
point `χ` of the twist quotient over `R` with scale `ν` it is read at the variables divided by the
value of `ν`. At a zero of the twist system the variables scaled by `φ ν` give a point of the twist
quotient with scale `ν`, and a point with scale `ν` gives one with scale `1` and the same word.

## Main definitions

* `Letter.twistQuotWord`: a word function read on a point of the twist quotient.

This is part of item RC-monic of block B4 of route R1 for Statement C (issue #1435).
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

open HenselFun

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

section Ring

variable {R₀ R : Type u} [CommRing R₀] [CommRing R] {e D p : ℕ}

/-- The word function `wd` read on a point `χ` of the twist quotient over `R`: the base point is
pulled back along `f`, and the variables are divided by the value of the scale `ν`. -/
noncomputable def twistQuotWord (p : ℕ) (f : R₀ →+* R) (wd : (R₀ →+* Ω) → (Fin e ⊕ Fin e → Ω) → Ω)
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R) (ν : R) (χ : TwistQuot p c ν →+* Ω) : Ω :=
  wd (((χ.comp (algebraMap (MvPolynomial (Fin e) _) _)).comp C).comp f) fun j =>
    χ (Ideal.Quotient.mk _ (pivVar j)) / χ (algebraMap (MvPolynomial (Fin e) _) _ (C ν))

/-- The point of the twist quotient at a zero `w` of the homogenized system over `φ`. -/
private noncomputable def twistPt {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R} {ν : R}
    (φ : R →+* Ω) (w : Fin e ⊕ Fin e → Ω)
    (hw : ∀ i, eval₂ (eval₂Hom φ (w ∘ Sum.inl)) (w ∘ Sum.inr) (homTwistPoly p c ν i) = 0) :
    TwistQuot p c ν →+* Ω :=
  Ideal.Quotient.lift _ (eval₂Hom (eval₂Hom φ (w ∘ Sum.inl)) (w ∘ Sum.inr)) fun _ hq =>
    RingHom.mem_ker.1 <| (Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
      SetLike.mem_coe.2 (RingHom.mem_ker.2 (hw i)))) hq

private theorem twistPt_comp {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R} {ν : R}
    (φ : R →+* Ω) (w : Fin e ⊕ Fin e → Ω)
    (hw : ∀ i, eval₂ (eval₂Hom φ (w ∘ Sum.inl)) (w ∘ Sum.inr) (homTwistPoly p c ν i) = 0) :
    (twistPt φ w hw).comp (algebraMap (MvPolynomial (Fin e) _) _) = eval₂Hom φ (w ∘ Sum.inl) :=
  RingHom.ext fun a => by
    rw [RingHom.comp_apply, ← Ideal.Quotient.mk_algebraMap, twistPt, Ideal.Quotient.lift_mk,
      algebraMap_eq, coe_eval₂Hom, eval₂_C]

private theorem twistPt_pivVar {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R} {ν : R}
    (φ : R →+* Ω) (w : Fin e ⊕ Fin e → Ω)
    (hw : ∀ i, eval₂ (eval₂Hom φ (w ∘ Sum.inl)) (w ∘ Sum.inr) (homTwistPoly p c ν i) = 0)
    (j : Fin e ⊕ Fin e) : twistPt φ w hw (Ideal.Quotient.mk _ (pivVar j)) = w j := by
  rw [twistPt, Ideal.Quotient.lift_mk]
  cases j <;> simp [pivVar]

/-- Each point of the twist quotient is a zero of the homogenized system at its own values. -/
private theorem eval₂_homTwistPoly_eq_zero {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R} {ν : R}
    (χ : TwistQuot p c ν →+* Ω) (i : Fin e) :
    eval₂ (eval₂Hom ((χ.comp (algebraMap (MvPolynomial (Fin e) _) _)).comp C)
        ((fun j => χ (Ideal.Quotient.mk _ (pivVar j))) ∘ Sum.inl))
      ((fun j => χ (Ideal.Quotient.mk _ (pivVar j))) ∘ Sum.inr) (homTwistPoly p c ν i) = 0 := by
  have h1 : (χ.comp (Ideal.Quotient.mk _)).comp C =
      eval₂Hom ((χ.comp (algebraMap (MvPolynomial (Fin e) _) _)).comp C)
      ((fun j => χ (Ideal.Quotient.mk _ (pivVar j))) ∘ Sum.inl) :=
    MvPolynomial.ringHom_ext (fun r => by rw [coe_eval₂Hom, eval₂_C]; rfl)
      fun l => by rw [coe_eval₂Hom, eval₂_X]; rfl
  have h2 : χ.comp (Ideal.Quotient.mk _) =
      eval₂Hom (eval₂Hom ((χ.comp (algebraMap (MvPolynomial (Fin e) _) _)).comp C)
      ((fun j => χ (Ideal.Quotient.mk _ (pivVar j))) ∘ Sum.inl))
      ((fun j => χ (Ideal.Quotient.mk _ (pivVar j))) ∘ Sum.inr) :=
    MvPolynomial.ringHom_ext (fun a => by rw [coe_eval₂Hom, eval₂_C, ← h1]; rfl)
      fun l => by rw [coe_eval₂Hom, eval₂_X]; rfl
  rw [← coe_eval₂Hom, ← h2, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i)), map_zero]

/-- The homogenized system read along `φ` is the twist system of the family read along `φ` and
rescaled by `φ ν`. -/
private theorem eval₂_homTwistPoly_eq_eval (φ : R →+* Ω) (z : Fin e ⊕ Fin e → Ω)
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R) (ν : R) (i : Fin e) :
    eval₂ (eval₂Hom φ (z ∘ Sum.inl)) (z ∘ Sum.inr) (homTwistPoly p c ν i) =
      eval z (twistPoly p (rescaleCoeff p (fun i j d => φ (c i j d)) (φ ν)) i) := by
  simp [eval₂_homTwistPoly, twistPoly, rescaleCoeff]

/-- At a point `χ` of the twist quotient with scale `ν` over `ψ`, at the variables scaled by
`ψ ν`, the word satisfies the monic equation whose coefficients at `ψ ∘ h` and `s` have roots the
words over the twist quotient with scale `1`. -/
private theorem twistWord_monic_of_root (hp : 0 < p) (h : R₀ →+* R)
    (wd : (R₀ →+* Ω) → (Fin e ⊕ Fin e → Ω) → Ω) (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R₀)
    (ν : R) (ψ : R →+* Ω) (ψ₀ : R₀ →+* Ω) (hψ₀ : ψ.comp h = ψ₀) (hψν : ψ ν ≠ 0)
    (s : Fin e → Ω) {N : ℕ} (cf : Fin N → (MvPolynomial (Fin e) R₀ →+* Ω) → Ω) (q : Fin N → R₀)
    (f' : Fin N → (MvPolynomial (Fin e) R →+* Ω) → Ω)
    (hroot : ∀ y, y ^ N + ∑ j, cf j (eval₂Hom ψ₀ s) * y ^ (j : ℕ) = 0 ↔
      ∃ χ₀ : TwistQuot p c 1 →+* Ω, χ₀.comp (algebraMap (MvPolynomial (Fin e) R₀) _) =
        eval₂Hom ψ₀ s ∧ twistQuotWord p (RingHom.id R₀) wd c 1 χ₀ = y)
    (hcf : ∀ j, cf j (eval₂Hom ψ₀ s) = ψ₀ (q j) * f' j (eval₂Hom ψ fun l => ψ ν * s l))
    (g : (TwistQuot p (fun a j d => h (c a j d)) ν →+* Ω) → Ω)
    (hgw : ∀ χ, χ (algebraMap (MvPolynomial (Fin e) R) _ (C ν)) ≠ 0 →
      g χ = twistQuotWord p h wd (fun a j d => h (c a j d)) ν χ)
    (χ : TwistQuot p (fun a j d => h (c a j d)) ν →+* Ω)
    (hχ : χ.comp (algebraMap (MvPolynomial (Fin e) R) _) = eval₂Hom ψ fun l => ψ ν * s l) :
    g χ ^ N + ∑ j, ψ (h (q j)) * f' j (χ.comp (algebraMap (MvPolynomial (Fin e) R) _)) *
      g χ ^ (j : ℕ) = 0 := by
  subst hψ₀
  have hφχ : (χ.comp (algebraMap (MvPolynomial (Fin e) R) _)).comp C = ψ :=
    RingHom.ext fun r => (RingHom.congr_fun hχ (C r)).trans (eval₂_C _ _ _)
  have hzl : ∀ l, χ (Ideal.Quotient.mk _ (pivVar (Sum.inl l))) = ψ ν * s l := fun l =>
    (RingHom.congr_fun hχ (X l)).trans (eval₂_X _ _ _)
  have hden : χ (algebraMap (MvPolynomial (Fin e) R) _ (C ν)) = ψ ν :=
    (RingHom.congr_fun hχ (C ν)).trans (eval₂_C _ _ _)
  have hw : ∀ i, eval₂ (eval₂Hom (ψ.comp h)
      ((fun j => χ (Ideal.Quotient.mk _ (pivVar j)) / ψ ν) ∘ Sum.inl))
      ((fun j => χ (Ideal.Quotient.mk _ (pivVar j)) / ψ ν) ∘ Sum.inr)
      (homTwistPoly p c 1 i) = 0 := fun i => by
    have h' := eval₂_homTwistPoly_eq_zero χ i
    rw [eval₂_homTwistPoly_eq_eval, hφχ] at h'
    have hZ : (ψ ν • fun j => χ (Ideal.Quotient.mk _ (pivVar j)) / ψ ν) =
        fun j => χ (Ideal.Quotient.mk _ (pivVar j)) := funext fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_div_cancel₀ _ hψν
    have key := eval_smul_twistPoly_rescaleCoeff hp (fun a j d => ψ (h (c a j d))) (ψ ν)
      (fun j => χ (Ideal.Quotient.mk _ (pivVar j)) / ψ ν) i
    rw [hZ] at key
    rw [eval₂_homTwistPoly_one]
    exact (mul_eq_zero.1 (key.symm.trans h')).resolve_left (pow_ne_zero _ hψν)
  have h₁ : (twistPt _ _ hw).comp (algebraMap (MvPolynomial (Fin e) R₀) _) =
      eval₂Hom (ψ.comp h) s := by
    rw [twistPt_comp]
    congr 1
    funext l
    simp only [Function.comp_apply, hzl, mul_div_cancel_left₀ _ hψν]
  have h₂ : twistQuotWord p (RingHom.id R₀) wd c 1 (twistPt _ _ hw) =
      twistQuotWord p h wd (fun a j d => h (c a j d)) ν χ := by
    simp only [twistQuotWord]
    congr 1
    · rw [twistPt_comp, hφχ, eval₂Hom_comp_C]
      rfl
    · funext j
      rw [twistPt_pivVar, hden]
      simp only [map_one, div_one]
  have key := (hroot _).2 ⟨_, h₁, h₂⟩
  simp only [hcf] at key
  rw [hχ, hgw χ (hden.trans_ne hψν)]
  exact key

/-- A zero `z` of the twist system over `φ ∘ h`, at which the words over the twist quotient with
scale `ν` satisfy monic equations with Henselian coefficients, has its word bounded by `φ (h a)`. -/
private theorem absVal_twistWord_le_of_rel (hp : 0 < p) (h : R₀ →+* R)
    (wd : (R₀ →+* Ω) → (Fin e ⊕ Fin e → Ω) → Ω) (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R₀)
    (ν : R) {N : ℕ} (a : R₀) {I : Ideal (MvPolynomial (Fin e) R)}
    {f' : Fin N → (MvPolynomial (Fin e) R →+* Ω) → Ω} (hf' : ∀ j, IsHenselFun I (f' j) 0)
    (g : (TwistQuot p (fun a j d => h (c a j d)) ν →+* Ω) → Ω)
    (hgw : ∀ χ, χ (algebraMap (MvPolynomial (Fin e) R) _ (C ν)) ≠ 0 →
      g χ = twistQuotWord p h wd (fun a j d => h (c a j d)) ν χ)
    (hrel : ∀ π, IsAdmissiblePoint I π → ∀ χ : TwistQuot p (fun a j d => h (c a j d)) ν →+* Ω,
      χ.comp (algebraMap (MvPolynomial (Fin e) R) _) = π →
        g χ ^ N + ∑ j : Fin N, π (C (h (a ^ (N - (j : ℕ))))) * f' j π * g χ ^ (j : ℕ) = 0)
    (φ : R →+* Ω) (hφν : φ ν ≠ 0) (z : Fin e ⊕ Fin e → Ω)
    (hz : ∀ i, eval z (twistPoly p (fun a j d => φ (h (c a j d))) i) = 0)
    (hπ : IsAdmissiblePoint I (eval₂Hom φ fun l => φ ν * z (Sum.inl l))) :
    absVal (wd (φ.comp h) z) ≤ absVal (φ (h a)) := by
  have hw : ∀ i, eval₂ (eval₂Hom φ ((fun j => φ ν * z j) ∘ Sum.inl))
      ((fun j => φ ν * z j) ∘ Sum.inr) (homTwistPoly p (fun a j d => h (c a j d)) ν i) = 0 :=
    fun i => by
      rw [eval₂_homTwistPoly_eq_eval]
      exact (eval_smul_twistPoly_rescaleCoeff hp (fun a j d => φ (h (c a j d))) (φ ν) z i).trans
        (by rw [hz i, mul_zero])
  have hχ := twistPt_comp _ _ hw
  have hden : twistPt _ _ hw (algebraMap (MvPolynomial (Fin e) R) _ (C ν)) = φ ν :=
    (RingHom.congr_fun hχ (C ν)).trans (eval₂_C _ _ _)
  have hword : twistQuotWord p h wd (fun a j d => h (c a j d)) ν (twistPt _ _ hw) =
      wd (φ.comp h) z := by
    simp only [twistQuotWord]
    congr 1
    · rw [hχ]
      exact congrArg (RingHom.comp · h) (eval₂Hom_comp_C _ _)
    · funext j
      rw [twistPt_pivVar, hden, mul_div_cancel_left₀ _ hφν]
  have hb := absVal_le_of_monicRelation (C (h a)) hf' hπ (z := g (twistPt _ _ hw)) (by
    simpa only [map_pow] using hrel _ hπ _ hχ)
  rw [hgw _ (hden.trans_ne hφν), hword] at hb
  exact hb.trans_eq (congrArg absVal (eval₂_C _ _ _))

end Ring

end Singularity.Charts.Letter
