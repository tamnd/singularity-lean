/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.GeneratorAction
import Singularity.Charts.Proof.HenselFunClosure
import Singularity.Charts.Proof.NearLiftBound

/-!
# Henselian residues of a point action

`HensRes act y` says that a point action `act` with one parameter is Henselian at `y`, with a
residue congruent to the constant `y` modulo the small constants. These elements form a
`k`-subalgebra, and on the local ring of such a subalgebra `act` is Henselian. If `act` has
Henselian residues at a family `t` and preserves absolute values, then it also has one at each
simple root `θ` of a polynomial over `k[t]` that `act` moves by less than `1`: the Hensel
solution of the polynomial with the coefficients moved by `act` and the value of `act` at `θ` are
two roots within `1` of the point at `θ`, so they agree.

## Main results

* `Charts.Letter.hensRes_of_mem_adjoin`: the subalgebra.
* `Charts.Letter.isHenselianAt_of_mem_localRing`: the local ring.
* `Charts.Letter.hensRes_of_root`: simple roots.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

open Monomialization HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Evaluation of `p(X₀)` at a one-tuple is evaluation of `p` at its entry. -/
private theorem eval₂_aeval_X {R S : Type*} [CommSemiring R] [CommSemiring S] (τ : R →+* S)
    (y : Fin 1 → S) (p : Polynomial R) :
    MvPolynomial.eval₂ τ y (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) p) =
      p.eval₂ τ (y 0) := by
  rw [← MvPolynomial.coe_eval₂Hom, Polynomial.aeval_def, Polynomial.hom_eval₂,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  exact congrArg (fun f => Polynomial.eval₂ f (y 0) p)
    (RingHom.ext fun c => MvPolynomial.eval₂_C τ y c)

/-- The residue ring of the closed ball polynomials in one variable, as a `def` with a single ring
structure, so that elaboration does not unfold the quotient. -/
private def ResQ (K : IntermediateField k (HahnSeries ℝ κ)) :=
  MvPolynomial (Fin 1) (unitBall K) ⧸ ballCIdeal (unitBall K) 1

private noncomputable instance (K : IntermediateField k (HahnSeries ℝ κ)) : CommRing (ResQ K) :=
  inferInstanceAs (CommRing (_ ⧸ ballCIdeal (unitBall K) 1))

/-- The residue map onto `ResQ K`. -/
private noncomputable def resMk (K : IntermediateField k (HahnSeries ℝ κ)) :
    MvPolynomial (Fin 1) (unitBall K) →+* ResQ K :=
  Ideal.Quotient.mk (ballCIdeal (unitBall K) 1)

section Res

variable {K : IntermediateField k (HahnSeries ℝ κ)}
  {act : (K →ₐ[k] HahnSeries ℝ κ) → (Fin 1 → HahnSeries ℝ κ) →
    (K →ₐ[k] HahnSeries ℝ κ)}

/-- An element of the unit ball of `K` of absolute value `1` is a unit of the unit ball. -/
theorem isUnit_of_absVal_eq_one {v : unitBall K}
    (h : absVal ((v : K) : HahnSeries ℝ κ) = 1) : IsUnit v :=
  (Valuation.integer.integers (absVal.comap (algebraMap K (HahnSeries ℝ κ)))).isUnit_of_one' h

variable (act) in
/-- `act` is Henselian at `y`, with a residue congruent to the constant `y` modulo the small
constants. -/
def HensRes (y : unitBall K) : Prop :=
  ∃ (G : (MvPolynomial (Fin 1) (unitBall K) →+* HahnSeries ℝ κ) → HahnSeries ℝ κ)
    (r : MvPolynomial (Fin 1) (unitBall K)), IsHenselFun (ballCIdeal (unitBall K) 1) G r ∧
    r - MvPolynomial.C y ∈ ballCIdeal (unitBall K) 1 ∧
    ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin 1 → HahnSeries ℝ κ), IsPt P →
      (∀ i, absVal (s i) ≤ 1) →
      act P s y = G (evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s)

/-- The elements of `Ω` that are some `y` with `HensRes act y` form a `k`-subalgebra. -/
theorem hensRes_of_mem_adjoin {S : Set (HahnSeries ℝ κ)}
    (hS : ∀ a ∈ S, ∃ y : unitBall K, ((y : K) : HahnSeries ℝ κ) = a ∧ HensRes act y)
    {a : HahnSeries ℝ κ} (ha : a ∈ Algebra.adjoin k S) :
    ∃ y : unitBall K, ((y : K) : HahnSeries ℝ κ) = a ∧ HensRes act y := by
  have hcl := henselFun_closure κ _ (ballCIdeal (unitBall K) 1)
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hS a ha
  | algebraMap c =>
    have hc : algebraMap k K c ∈ unitBall K :=
      (Valuation.mem_integer_iff _ _).2 (absVal_C_le_one (algebraMap k κ c))
    refine ⟨⟨algebraMap k K c, hc⟩, rfl,
      fun π => π (MvPolynomial.C ⟨algebraMap k K c, hc⟩), MvPolynomial.C ⟨algebraMap k K c, hc⟩,
      isHenselFun_apply _, by simp, fun P s _ _ => ?_⟩
    simp [evalPt_apply]
  | add a b _ _ ha hb =>
    obtain ⟨y₁, rfl, G₁, r₁, h₁, hr₁, e₁⟩ := ha
    obtain ⟨y₂, rfl, G₂, r₂, h₂, hr₂, e₂⟩ := hb
    refine ⟨y₁ + y₂, rfl, _, _, hcl.add h₁ h₂, ?_, fun P s hP hs => ?_⟩
    · rw [MvPolynomial.C_add, add_sub_add_comm]
      exact add_mem hr₁ hr₂
    · rw [Subring.coe_add, map_add, e₁ P s hP hs, e₂ P s hP hs]
  | mul a b _ _ ha hb =>
    obtain ⟨y₁, rfl, G₁, r₁, h₁, hr₁, e₁⟩ := ha
    obtain ⟨y₂, rfl, G₂, r₂, h₂, hr₂, e₂⟩ := hb
    refine ⟨y₁ * y₂, rfl, _, _, hcl.mul h₁ h₂, ?_, fun P s hP hs => ?_⟩
    · rw [MvPolynomial.C_mul, show r₁ * r₂ - MvPolynomial.C y₁ * MvPolynomial.C y₂ =
        (r₁ - MvPolynomial.C y₁) * r₂ + MvPolynomial.C y₁ * (r₂ - MvPolynomial.C y₂) by
          ring]
      exact add_mem (Ideal.mul_mem_right _ _ hr₁) (Ideal.mul_mem_left _ _ hr₂)
    · rw [Subring.coe_mul, map_mul, e₁ P s hP hs, e₂ P s hP hs]

/-- If `HensRes act` holds on a subalgebra `B`, then `act` is Henselian on the local ring of `B`:
`a / d` with `|d| = 1` gives `G_a G_d⁻¹`, with residue `r_a d⁻¹`. -/
theorem isHenselianAt_of_mem_localRing {B : Subalgebra k (HahnSeries ℝ κ)}
    (hB : ∀ a ∈ B, ∃ y : unitBall K, ((y : K) : HahnSeries ℝ κ) = a ∧ HensRes act y)
    (x : K) (hx : (x : HahnSeries ℝ κ) ∈ localRing B) : IsHenselianAt act x := by
  have hcl := henselFun_closure κ _ (ballCIdeal (unitBall K) 1)
  obtain ⟨a, ha, d, hd, hd1, e⟩ := hx
  obtain ⟨ya, rfl, Ga, ra, hGa, -, ea⟩ := hB a ha
  obtain ⟨yd, rfl, Gd, rd, hGd, hrd, ed⟩ := hB d hd
  obtain ⟨v, hv⟩ := isUnit_of_absVal_eq_one hd1
  have hxe : x = (ya : K) * (yd : K)⁻¹ := Subtype.ext (by rw [e, div_eq_mul_inv]; norm_cast)
  refine ⟨fun π => Ga π * (Gd π)⁻¹, ra * MvPolynomial.C (↑v⁻¹ : unitBall K),
    hcl.mul hGa (hcl.inv hGd ?_), fun P s hP hs => ?_⟩
  · rw [show MvPolynomial.C (↑v⁻¹ : unitBall K) * rd - 1 =
      MvPolynomial.C ↑v⁻¹ * (rd - MvPolynomial.C yd) by
        rw [mul_sub, ← MvPolynomial.C_mul, ← hv, Units.inv_mul, MvPolynomial.C_1]]
    exact Ideal.mul_mem_left _ _ hrd
  · rw [hxe, map_mul, map_inv₀, ea P s hP hs, ed P s hP hs]

/-- **Simple roots.** Let `act` have Henselian residues at a family `t` of the unit ball, preserve
absolute values on the unit ball, and move `θ` by less than `1`. If `θ` is a simple root of a
polynomial `f` over `k[X_l]` taken at `t`, then `act` has a Henselian residue at `θ`. -/
theorem hensRes_of_root {ι : Type} (t : ι → unitBall K) (ht : ∀ l, HensRes act (t l))
    {θ : unitBall K} {f : Polynomial (MvPolynomial ι k)}
    (hf0 : f.eval₂ (MvPolynomial.aeval fun l => ((t l : K) : HahnSeries ℝ κ)).toRingHom
      ((θ : K) : HahnSeries ℝ κ) = 0)
    (hf1 : absVal ((Polynomial.derivative f).eval₂
      (MvPolynomial.aeval fun l => ((t l : K) : HahnSeries ℝ κ)).toRingHom
        ((θ : K) : HahnSeries ℝ κ)) = 1)
    (hiso : ∀ P s, IsPt P → (∀ i, absVal (s i) ≤ 1) → ∀ x : unitBall K,
      absVal (act P s (x : K)) = absVal ((x : K) : HahnSeries ℝ κ))
    (hnear : ∀ P s, IsPt P → (∀ i, absVal (s i) ≤ 1) →
      absVal (act P s (θ : K) - P (θ : K)) < 1) :
    HensRes act θ := by
  set I := ballCIdeal (unitBall K) 1 with hI
  have hcl := henselFun_closure κ _ I
  choose G r hG hr he using ht
  set kb : k →+* unitBall K := (algebraMap k K).codRestrict (unitBall K) fun c =>
    (Valuation.mem_integer_iff _ _).2 (absVal_C_le_one (algebraMap k κ c)) with hkb
  set Φ : MvPolynomial ι k →+* MvPolynomial (Fin 1) (unitBall K) :=
    MvPolynomial.eval₂Hom (RingHom.comp MvPolynomial.C kb) r with hΦd
  set Ψ : MvPolynomial ι k →+* unitBall K := MvPolynomial.eval₂Hom kb t with hΨd
  set ιK : unitBall K →+* HahnSeries ℝ κ :=
    (algebraMap K (HahnSeries ℝ κ)).comp (unitBall K).subtype with hιd
  set T : (MvPolynomial (Fin 1) (unitBall K) →+* HahnSeries ℝ κ) →
      (MvPolynomial ι k →+* HahnSeries ℝ κ) := fun π =>
    MvPolynomial.eval₂Hom (π.comp (RingHom.comp MvPolynomial.C kb)) fun l => G l π with hTd
  have hΦ : (resMk K).comp Φ = ((resMk K).comp MvPolynomial.C).comp Ψ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · simp only [RingHom.comp_apply, hΦd, hΨd, MvPolynomial.eval₂Hom_C]
    · simp only [RingHom.comp_apply, hΦd, hΨd, MvPolynomial.eval₂Hom_X']
      exact Ideal.Quotient.eq.2 (hr l)
  have hred : ∀ q : Polynomial (MvPolynomial ι k),
      q.eval₂ ((resMk K).comp Φ) (resMk K (MvPolynomial.C θ)) =
        resMk K (MvPolynomial.C (q.eval₂ Ψ θ)) := fun q => by
    rw [hΦ]
    exact (Polynomial.hom_eval₂ q Ψ ((resMk K).comp MvPolynomial.C) θ).symm
  have hιΨ : ιK.comp Ψ = (MvPolynomial.aeval fun l => ((t l : K) : HahnSeries ℝ κ)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · show ιK (Ψ (MvPolynomial.C c)) = MvPolynomial.aeval _ (MvPolynomial.C c)
      rw [hΨd, MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
      rfl
    · show ιK (Ψ (MvPolynomial.X l)) = MvPolynomial.aeval _ (MvPolynomial.X l)
      rw [hΨd, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
      rfl
  have hval : ∀ q : Polynomial (MvPolynomial ι k), ιK (q.eval₂ Ψ θ) =
      q.eval₂ (MvPolynomial.aeval fun l => ((t l : K) : HahnSeries ℝ κ)).toRingHom
        ((θ : K) : HahnSeries ℝ κ) := fun q => by
    have h := Polynomial.hom_eval₂ q Ψ ιK θ
    rw [hιΨ] at h
    exact h
  have hz : f.eval₂ Ψ θ = 0 := Subtype.ext (Subtype.ext ((hval f).trans hf0))
  have hd1 : absVal (ιK ((Polynomial.derivative f).eval₂ Ψ θ)) = 1 := by
    rw [hval]
    exact hf1
  have hΦ' : ∀ b, (resMk K).comp Φ b = MvPolynomial.eval₂ ((resMk K).comp (MvPolynomial.C.comp kb))
      (fun l => resMk K (r l)) b := fun b => by
    rw [RingHom.comp_apply, hΦd, MvPolynomial.coe_eval₂Hom]
    exact MvPolynomial.eval₂_comp_left (S₂ := ResQ K) (resMk K) (MvPolynomial.C.comp kb) r b
  have hT : ∀ b a, resMk K a = ((resMk K).comp Φ) b →
      IsHenselFun I (fun π => T π b) a := fun b a hab =>
    IsHenselFun.eval₂ (fun π => π.comp (RingHom.comp MvPolynomial.C kb))
      ((resMk K).comp (RingHom.comp MvPolynomial.C kb))
      (fun c a' hc => (isHenselFun_apply (MvPolynomial.C (kb c))).of_sub_mem
        (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (MvPolynomial.C (kb c)) = _ from hc.symm)))
      (fun π l => G l π) r hG b a (hab.trans (hΦ' b))
  have hG' : ∀ i : Fin 1, MvPolynomial.eval₂ ((resMk K).comp Φ)
      (fun _ : Fin 1 => resMk K (MvPolynomial.C θ))
      (Polynomial.aeval (MvPolynomial.X 0) f) = 0 := fun _ => by
    rw [eval₂_aeval_X, hred, hz, map_zero, map_zero]
  have hJ : IsUnit (MvPolynomial.eval₂ ((resMk K).comp Φ)
      (fun _ : Fin 1 => resMk K (MvPolynomial.C θ))
      (jacobianDet fun _ : Fin 1 => Polynomial.aeval (MvPolynomial.X 0) f)) := by
    rw [jacobianDet, Matrix.det_fin_one, Matrix.of_apply, Derivation.map_aeval,
      MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, eval₂_aeval_X, hred]
    exact (isUnit_of_absVal_eq_one (v := (Polynomial.derivative f).eval₂ Ψ θ) hd1).map
      ((resMk K).comp MvPolynomial.C)
  obtain ⟨y, hy, hroot⟩ := hcl.hensel T ((resMk K).comp Φ) hT
    (fun _ : Fin 1 => Polynomial.aeval (MvPolynomial.X 0) f) (fun _ => MvPolynomial.C θ) hG' hJ
  refine ⟨fun π => y π 0, MvPolynomial.C θ, hy 0, by simp, fun P s hP hs => ?_⟩
  set π := evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s with hπd
  have hπ : IsAdmissiblePoint I π := isAdmissiblePoint_evalPt (fun z => z.2) (fun z => hP z) hs
  set σ := (act P s : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype with hσd
  have hσ : ∀ z, absVal (σ z) = absVal (ιK z) := hiso P s hP hs
  have hπσ : T π = σ.comp Ψ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · simp only [hTd, RingHom.comp_apply, hΨd, MvPolynomial.eval₂Hom_C, hπd, evalPt_apply,
        MvPolynomial.eval₂_C]
      exact (P.commutes c).trans ((act P s).commutes c).symm
    · simp only [hTd, RingHom.comp_apply, hΨd, MvPolynomial.eval₂Hom_X']
      exact (he l P s hP hs).symm
  have hH : ∀ q : Polynomial (MvPolynomial ι k),
      (q.map (T π)).eval (σ θ) = σ (q.eval₂ Ψ θ) := fun q => by
    rw [Polynomial.eval_map, hπσ, Polynomial.hom_eval₂]
  have h₂ : MvPolynomial.eval₂ (T π) (y π) (Polynomial.aeval (MvPolynomial.X 0) f) = 0 :=
    hroot π hπ 0
  rw [eval₂_aeval_X, ← Polynomial.eval_map] at h₂
  have hy₂ : absVal (y π 0 - σ θ) < 1 := by
    have h₁ : absVal (y π 0 - π (MvPolynomial.C θ)) < 1 :=
      ((hy 0).absVal_sub_lt_and_le_one hπ).1
    rw [show π (MvPolynomial.C θ) = P (θ : K) from MvPolynomial.eval₂_C _ _ _] at h₁
    rw [show y π 0 - σ θ = (y π 0 - P (θ : K)) - (σ θ - P (θ : K)) by ring]
    exact Valuation.map_sub_lt _ h₁ (hnear P s hP hs)
  show σ θ = y π 0
  refine eq_of_eval_eq_zero (H := f.map (T π)) (x := σ θ) (fun i => ?_) ?_ ?_
    ((hH f).trans ?_) h₂ (by simp) hy₂
  · rw [Polynomial.coeff_map, hπσ, RingHom.comp_apply, hσ]
    exact (Valuation.mem_integer_iff _ _).1 (Ψ (f.coeff i)).2
  · rw [hσ]
    exact (Valuation.mem_integer_iff _ _).1 θ.2
  · rw [Polynomial.derivative_map, hH, hσ]
    exact hd1
  · rw [hz, map_zero]

end Res

end Singularity.Charts.Letter
