/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Rescale
import Singularity.Charts.Letter.TwistQuotient
import Singularity.Charts.Proof.HenselFunSeriesAdm
import Singularity.Charts.Tower.LiftInputs
import Singularity.Charts.Tower.MonicRelation
import Singularity.Charts.Tower.PointContraction

/-!
# Word functions on the twist quotient

A word function `wd` takes a base point `R₀ → Ω` and a tuple `z` of the twist variables. On a
point `χ` of the twist quotient over `R` with scale `ν` it is read at the variables divided by the
value of `ν`. At `ν = 1` over `R₀` this is a function of the free finite algebra `TwistQuot p c 1`,
and the monic relation of block B4 bounds it at every contraction of a larger subring `R` that
contains `ν`, at each zero `z` of the twist system with `|φ ν · z_l| ≤ 1` for the parameters.

## Main definitions

* `Letter.twistQuotWord`: a word function read on a point of the twist quotient.

## Main statements

* `Letter.exists_absVal_twistWord_le`: there is `ρb < 1` such that for each `ν` with
  `ρb < |ν|`, over each normal subring `R` of the closed unit ball that contains `R₀`, `ν` and a
  finite set `S`, the word function at a zero of the twist system is at most `|φ (ϖ x i)|`.
* `Letter.absVal_twistWord_le_of_productChart`: the same bound over the ring of the product chart
  of a monomial chart `C'` and a Gauss tuple `a`, at a centred point `π`, when `ϖ` and `ν` are
  adapted monomials of `C'`: the word is at most `|ϖ| |π (x i)|` at `|z_l| ≤ 1 / |ν|`.

This is part of item RC-monic of block B4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

variable {k : Type u} [Field k] [Algebra k κ] {L : IntermediateField k (HahnSeries ℝ κ)}
  {e D p : ℕ}

local notation "𝒪L" => Valuation.integer (Valuation.comap (algebraMap L Ω) absVal)

/-- A contraction of a subring at a tuple of the closed unit polydisc is admissible for the
ideal of small constants. -/
private theorem isAdmissiblePoint_evalPt_of_le {R : Subring L} {φ : R →+* Ω}
    (hφ : ∀ r, absVal (φ r) ≤ 1) (hφ' : ∀ r : R, absVal ((r : L) : Ω) < 1 → absVal (φ r) < 1)
    {s : Fin e → Ω} (hs : ∀ l, absVal (s l) ≤ 1) :
    IsAdmissiblePoint (ballCIdeal R e) (evalPt φ s) := by
  rw [ballCIdeal_eq_map]
  refine IsAdmissiblePoint.eval₂Hom ⟨hφ, fun r hr => ?_⟩ hs
  induction hr using Submodule.span_induction with
  | mem y hy => exact hφ' y hy
  | zero => rw [φ.map_zero, Valuation.map_zero]; exact zero_lt_one
  | add y y' _ _ hy hy' =>
    rw [φ.map_add]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hy hy')
  | smul a y _ hy =>
    rw [smul_eq_mul, φ.map_mul, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hφ a)).trans_lt hy

/-- **The bound of a word function on the twist quotient.** Let `wd i` be finitely many word
functions over `R₀`, Henselian on the twist quotient `TwistQuot p c 1`, with values at most
`ϑ |x i|` over the Gauss point `s₀`, where `ϑ < |ϖ|`. Then there is `ρb < 1` such that for each
`ν` with `ρb < |ν|` there is a finite set `S` of the closed unit ball with this property. Over
each normal subring `R` of the closed unit ball containing `R₀`, `ν` and `S`, for Henselian
functions `g i` of `TwistQuot p c ν` equal to the words read on it wherever `χ (C ν) ≠ 0`, at
each contraction `φ` of `R` with `φ ν ≠ 0` and each
zero `z` of the twist system over `φ` with `|φ ν · z_l| ≤ 1` for the parameters,
`|wd i φ z| ≤ |φ (ϖ x i)|`. -/
theorem exists_absVal_twistWord_le (hF1 : FiniteFreeCharpoly κ)
    (hO3 : OverconvergentEvaluation κ) [IsAlgClosed Ω] {R₀ : Subring L} (hR₀ : R₀ ≤ 𝒪L)
    (hp : 1 < p) (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R₀)
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) {ι : Type*}
    [Fintype ι] (wd : ι → (R₀ →+* Ω) → (Fin e ⊕ Fin e → Ω) → Ω)
    (hg₀ : ∀ i, ∃ b, IsHenselFun
      ((ballCIdeal R₀ e).map (algebraMap (MvPolynomial (Fin e) _) (TwistQuot p c 1)))
      (twistQuotWord p (RingHom.id R₀) (wd i) c 1) b)
    (x : ι → R₀) (hx : ∀ i, x i ≠ 0) (ϖ : R₀) {ϑ : ℝ≥0} (hϑ : ϑ < absVal ((ϖ : L) : Ω))
    (hL : ∃ r : L, r ≠ 0 ∧ absVal (r : Ω) < 1) {s₀ : Fin e → Ω} (hs₀ : IsGaussTuple L s₀ 1)
    (hfib : ∀ (i : ι) (χ : TwistQuot p c 1 →+* Ω),
      χ.comp (algebraMap (MvPolynomial (Fin e) _) _) =
          evalPt ((algebraMap L Ω).comp R₀.subtype) s₀ →
        absVal (twistQuotWord p (RingHom.id R₀) (wd i) c 1 χ) ≤ ϑ * absVal ((x i : L) : Ω)) :
    ∃ ρb : ℝ≥0, ρb < 1 ∧ ∀ ν : 𝒪L, ρb < absVal ((ν : L) : Ω) → ∃ S : Finset L,
      (∀ y ∈ S, absVal (y : Ω) ≤ 1) ∧ ∀ (R : Subring L), R ≤ 𝒪L → ∀ [IsIntegrallyClosed R]
        (h₀ : R₀ ≤ R) (hν : (ν : L) ∈ R), (↑S : Set L) ⊆ R →
        ∀ g : ι → (TwistQuot p (fun a j d => Subring.inclusion h₀ (c a j d)) ⟨ν, hν⟩ →+* Ω) → Ω,
        (∀ i, ∃ b, IsHenselFun ((ballCIdeal R e).map (algebraMap (MvPolynomial (Fin e) _)
            (TwistQuot p (fun a j d => Subring.inclusion h₀ (c a j d)) ⟨ν, hν⟩))) (g i) b) →
        (∀ i χ, χ (algebraMap (MvPolynomial (Fin e) R) _ (C ⟨ν, hν⟩)) ≠ 0 →
          g i χ = twistQuotWord p (Subring.inclusion h₀) (wd i)
            (fun a j d => Subring.inclusion h₀ (c a j d)) ⟨ν, hν⟩ χ) →
        ∀ φ : R →+* Ω, (∀ r, absVal (φ r) ≤ 1) →
          (∀ r : R, absVal ((r : L) : Ω) < 1 → absVal (φ r) < 1) → φ ⟨ν, hν⟩ ≠ 0 →
          ∀ z : Fin e ⊕ Fin e → Ω,
            (∀ i, eval z (twistPoly p (fun a j d => φ (Subring.inclusion h₀ (c a j d))) i) = 0) →
            (∀ l, absVal (φ ⟨ν, hν⟩ * z (Sum.inl l)) ≤ 1) →
            ∀ i, absVal (wd i (φ.comp (Subring.inclusion h₀)) z) ≤
              absVal (φ (Subring.inclusion h₀ (ϖ * x i))) := by
  classical
  have hp0 : 0 < p := by omega
  have hR₀' : ∀ r : R₀, absVal ((r : L) : Ω) ≤ 1 := fun r => hR₀ r.2
  have := twistQuot_free (ν := (1 : R₀)) hp htop
  have := twistQuot_finite (ν := (1 : R₀)) hp htop
  obtain ⟨N, cf, -, hroot, ρb, hρb, hmain⟩ :=
    exists_monicRelation hF1 hO3 hR₀ _ hg₀ x hx ϖ hϑ hL hs₀ hfib
  refine ⟨ρb, hρb, fun ν hν' => ?_⟩
  obtain ⟨S, hS, hSR⟩ := hmain ν hν'
  refine ⟨S, hS, fun R hR _ h₀ hν hSR' g hg hgw φ hφ hφ' hφν z hz hzl i => ?_⟩
  obtain ⟨f', hf', hcf⟩ := hSR R hR hSR'
  have htop' : ∀ a j, Subring.inclusion h₀ (c a (Sum.inr j) (Fin.last D)) =
      if a = j then 1 else 0 := fun a j => by
    rw [htop]
    split_ifs <;> simp
  have := twistQuot_free (c := fun a j d => Subring.inclusion h₀ (c a j d)) (ν := ⟨ν, hν⟩) hp htop'
  have := twistQuot_finite (c := fun a j d => Subring.inclusion h₀ (c a j d)) (ν := ⟨ν, hν⟩) hp
    htop'
  have hνR : Subring.inclusion hR ⟨ν, hν⟩ = ν := Subtype.ext rfl
  have hν0 : (⟨ν, hν⟩ : R) ≠ 0 := fun h => by
    have h' : (ν : L) = 0 := congrArg Subtype.val h
    exact absurd hν' (by simp [h'])
  have hrel := monicRelation_spread
    (E := TwistQuot p (fun a j d => Subring.inclusion h₀ (c a j d)) ⟨ν, hν⟩) hF1 hR ⟨ν, hν⟩ hν0 hs₀
    (g i) (hg i) (N i)
    (fun j => Subring.inclusion h₀ ((ϖ * x i) ^ (N i - (j : ℕ)))) (f' i) (hf' i)
    fun P hP s hs χ hχ => by
      have hPν : P (Subring.inclusion hR ⟨ν, hν⟩) ≠ 0 := fun h => by
        have h' := hP (Subring.inclusion hR ⟨ν, hν⟩)
        rw [h, map_zero, hνR] at h'
        rw [← h'] at hν'
        exact not_lt_zero hν'
      have hcf' : ∀ j, cf i j (evalPt (P.comp (Subring.inclusion hR₀)) s) =
          P (Subring.inclusion hR₀ ((ϖ * x i) ^ (N i - (j : ℕ)))) * f' i j (evalPt
            (P.comp (Subring.inclusion hR)) fun l => P (Subring.inclusion hR ⟨ν, hν⟩) * s l) :=
        fun j => by rw [hνR]; exact hcf i j P hP s hs
      exact twistWord_monic_of_root hp0 (Subring.inclusion h₀) (wd i) c ⟨ν, hν⟩
        (P.comp (Subring.inclusion hR)) (P.comp (Subring.inclusion hR₀))
        (RingHom.ext fun _ => rfl) hPν s (cf i) _ (f' i) (hroot i _ (isAdmissiblePoint_evalPt hR₀'
          (P := P.comp (Subring.inclusion hR₀)) (fun r => hP _) hs)) hcf' (g i) (hgw i) χ hχ
  exact absVal_twistWord_le_of_rel hp0 (Subring.inclusion h₀) (wd i) c ⟨ν, hν⟩ (ϖ * x i) (hf' i)
    (g i) (hgw i) hrel φ hφν z hz (isAdmissiblePoint_evalPt_of_le hφ hφ' hzl)

section ProductChart

set_option hygiene false in
local notation "𝕃" => adjoinTuple K a

set_option hygiene false in
local notation "ℛ" => Tower.chartSub (adjoinTuple K a) (Monomialization.productChart C' a)

/-- **The bound of a word function at a centred point of a product chart.** Take `L = K(a)` for a
Gauss tuple `a` of radius `1` over `K`, and the word functions `wd i` of
`exists_absVal_twistWord_le` over `R₀ ⊆ L`. There is `ρb < 1` such that for each `ν` with
`ρb < |ν|` there is a finite set `S` of the closed unit ball with this property. Let `C'` be a
monomial chart of `K` such that the ring `R` of the product chart of `C'` and `a` contains `R₀`,
`ν` and `S`, and `ϖ` and `ν` are adapted monomials of `C'`. For Henselian functions `g i` of
`TwistQuot p c ν` over `R` equal to the words wherever `χ (C ν) ≠ 0`, at each centred point `π`
of the product chart, read on `R` as `φ`, and each zero `z` of the twist system over `φ` with
`|z_l| ≤ 1 / |ν|` for the parameters, `|wd i φ z| ≤ |ϖ| |φ (x i)|`. -/
theorem absVal_twistWord_le_of_productChart (hF1 : FiniteFreeCharpoly κ)
    (hO3 : OverconvergentEvaluation κ) [IsAlgClosed Ω] {K : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} (ha : IsGaussTuple K a fun _ => 1) {R₀ : Subring 𝕃}
    (hR₀ : R₀ ≤ Valuation.integer (Valuation.comap (algebraMap 𝕃 Ω) absVal)) (hp : 1 < p)
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R₀)
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) {ι : Type*}
    [Fintype ι] (wd : ι → (R₀ →+* Ω) → (Fin e ⊕ Fin e → Ω) → Ω)
    (hg₀ : ∀ i, ∃ b, IsHenselFun
      ((ballCIdeal R₀ e).map (algebraMap (MvPolynomial (Fin e) _) (TwistQuot p c 1)))
      (twistQuotWord p (RingHom.id R₀) (wd i) c 1) b)
    (x : ι → R₀) (hx : ∀ i, x i ≠ 0) (ϖ : R₀) {ϑ : ℝ≥0} (hϑ : ϑ < absVal ((ϖ : 𝕃) : Ω))
    (hL : ∃ r : 𝕃, r ≠ 0 ∧ absVal (r : Ω) < 1) {s₀ : Fin e → Ω} (hs₀ : IsGaussTuple 𝕃 s₀ 1)
    (hfib : ∀ (i : ι) (χ : TwistQuot p c 1 →+* Ω),
      χ.comp (algebraMap (MvPolynomial (Fin e) _) _) =
          evalPt ((algebraMap 𝕃 Ω).comp R₀.subtype) s₀ →
        absVal (twistQuotWord p (RingHom.id R₀) (wd i) c 1 χ) ≤ ϑ * absVal ((x i : 𝕃) : Ω)) :
    ∃ ρb : ℝ≥0, ρb < 1 ∧ ∀ ν : Valuation.integer (Valuation.comap (algebraMap 𝕃 Ω) absVal),
      ρb < absVal ((ν : 𝕃) : Ω) → ∃ S : Finset 𝕃, (∀ y ∈ S, absVal (y : Ω) ≤ 1) ∧
      ∀ (C' : Chart k κ) (hC' : IsMonomialChart K C') (h₀ : R₀ ≤ ℛ) (hν : (ν : 𝕃) ∈ ℛ),
        (↑S : Set 𝕃) ⊆ ℛ → IsAdapted C' ((ϖ : 𝕃) : Ω) → IsAdapted C' ((ν : 𝕃) : Ω) →
        ∀ g : ι → (TwistQuot p (fun b j d => Subring.inclusion h₀ (c b j d)) ⟨ν, hν⟩ →+* Ω) → Ω,
        (∀ i, ∃ b, IsHenselFun ((ballCIdeal ℛ e).map (algebraMap (MvPolynomial (Fin e) ℛ)
            (TwistQuot p (fun b j d => Subring.inclusion h₀ (c b j d)) ⟨ν, hν⟩))) (g i) b) →
        (∀ i χ, χ (algebraMap (MvPolynomial (Fin e) ℛ) _ (C ⟨ν, hν⟩)) ≠ 0 →
          g i χ = twistQuotWord p (Subring.inclusion h₀) (wd i)
            (fun b j d => Subring.inclusion h₀ (c b j d)) ⟨ν, hν⟩ χ) →
        ∀ π : Tower.ChartPt C' a, Tower.IsCentredPt (Tower.ptTuple hC'.toIsRegularLocalChart a) π →
        ∀ φ : ℛ →+* Ω, (∀ r : ℛ, φ r = π ⟨((r : 𝕃) : Ω), Tower.mem_chartSub.mp r.2⟩) →
        ∀ z : Fin e ⊕ Fin e → Ω,
          (∀ i, eval z (twistPoly p (fun b j d => φ (Subring.inclusion h₀ (c b j d))) i) = 0) →
          (∀ l, absVal (z (Sum.inl l)) ≤ 1 / absVal ((ν : 𝕃) : Ω)) →
          ∀ i, absVal (wd i (φ.comp (Subring.inclusion h₀)) z) ≤
            absVal ((ϖ : 𝕃) : Ω) * absVal (φ (Subring.inclusion h₀ (x i))) := by
  obtain ⟨ρb, hρb, hmain⟩ :=
    exists_absVal_twistWord_le hF1 hO3 hR₀ hp c htop wd hg₀ x hx ϖ hϑ hL hs₀ hfib
  refine ⟨ρb, hρb, fun ν hν' => ?_⟩
  obtain ⟨S, hS, hSR⟩ := hmain ν hν'
  refine ⟨S, hS, fun C' hC' h₀ hν hSC hϖ hνa g hg hgw π hπ φ hφπ z hz hzl i => ?_⟩
  have hD := (Monomialization.isMonomialChart_productChart hC' ha).toIsRegularLocalChart
  have := Tower.isIntegrallyClosed_chartSub hD
  have hle : ∀ r : ℛ, absVal ((r : 𝕃) : Ω) ≤ 1 := Tower.absVal_le_one_of_mem_chartSub hD
  -- A centred point keeps the absolute value of an adapted monomial of `C'` in `R`.
  have hiso : ∀ r : ℛ, IsAdapted C' ((r : 𝕃) : Ω) → absVal (φ r) = absVal ((r : 𝕃) : Ω) :=
    fun r hr => by
      rw [hφπ]
      exact Tower.IsCentredPt.absVal_map_of_isMonomial hC'.toIsRegularLocalChart hπ
        (hr.2.1 (hle r)) hr.1
  have hνφ := hiso ⟨ν, hν⟩ hνa
  -- `|ν| > ρb ≥ 0`, so `ν ≠ 0` and the bound `1 / |ν|` is not the junk value.
  have hν0 : absVal ((ν : 𝕃) : Ω) ≠ 0 := ((zero_le : (0 : ℝ≥0) ≤ ρb).trans_lt hν').ne'
  have hφν : φ ⟨ν, hν⟩ ≠ 0 := fun h => hν0 (by rw [← hνφ, h, Valuation.map_zero])
  have hzl' : ∀ l, absVal (φ ⟨ν, hν⟩ * z (Sum.inl l)) ≤ 1 := fun l => by
    rw [Valuation.map_mul, hνφ]
    calc absVal ((ν : 𝕃) : Ω) * absVal (z (Sum.inl l))
        ≤ absVal ((ν : 𝕃) : Ω) * (1 / absVal ((ν : 𝕃) : Ω)) := by gcongr; exact hzl l
      _ = 1 := mul_one_div_cancel hν0
  calc absVal (wd i (φ.comp (Subring.inclusion h₀)) z)
      ≤ absVal (φ (Subring.inclusion h₀ (ϖ * x i))) :=
        hSR _ (fun r hr => hle ⟨r, hr⟩) h₀ hν hSC g hg hgw φ (fun r => by
          rw [hφπ]
          exact hπ.1 _ (hle r)) (fun r hr => by
          rw [hφπ]
          exact hπ.2.1 _ hr) hφν z hz hzl' i
    _ = absVal ((ϖ : 𝕃) : Ω) * absVal (φ (Subring.inclusion h₀ (x i))) := by
      rw [(Subring.inclusion h₀).map_mul, φ.map_mul, Valuation.map_mul,
        hiso (Subring.inclusion h₀ ϖ) hϖ]
      rfl

end ProductChart

end Singularity.Charts.Letter
