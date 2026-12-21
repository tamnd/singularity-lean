/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.HenselMapTest
import Singularity.Charts.Letter.ActionData
import Singularity.Charts.Proof.AxisLetter

/-!
# Axis letters as series

Let `Φ` be an isometric family over `(K, a)` and `ℓ` a letter of `Φ` along the axis `i₀`. If `Φ`
agrees on a set `R` with an axis family of the formal flow `α` at the parameter `z a_{i₀}`, then
the letter is the axis series: at the inclusion of `K` and the parameter `a_{i₀}`, its value at
`f ∈ R` is `Σ_e coeff_e α(f) (z a_{i₀})^e`. A lift `T` of `ℓ` from a chart `C` to a regular local
chart `C'` along `ν`, with `z = zν ν`, is then the polynomial `Σ_e c_e (zν X)^e` at every
admissible point, on each `f` whose series is a polynomial with coefficients `c_e` in `C'`.

## Main results

* `Letter.IsLetterOfFamily.act_val_eq_hsum`: the letter at the inclusion is the axis series.
* `Letter.IsLetterOfFamily.lift_apply_eq_sum`: a lift of the letter is the polynomial of the axis
  series at every admissible point.

## Proof outline

The move of the inclusion of `K` by `a` itself is witnessed by the identity of `Ω`, so the letter
clause gives `ℓ.act K.val ![a_{i₀}] = Φ` on `K`, and the axis family computes `Φ`. For the lift,
both sides are Henselian functions of the point; the clause `act` of the lift and the first result
make them agree at the test point `X ↦ ν a_{i₀}`, where the evaluation is injective because
`a_{i₀}` is Gauss over `K`. The identity principle does the rest.

This is part of step S13 of the corank step (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open MvPolynomial Tower HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- One entry of a Gauss tuple of radius `1` is a Gauss tuple of radius `1` in one variable. -/
theorem IsGaussTuple.single_one (h : IsGaussTuple K a 1) (i₀ : Fin N) :
    IsGaussTuple K ![a i₀] 1 := by
  have hf : Function.Injective (fun _ : Fin 1 => i₀) := fun x y _ => Subsingleton.elim x y
  have ha : (![a i₀] : Fin 1 → Ω) = a ∘ fun _ => i₀ := funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  intro P
  have hP := h (rename (fun _ : Fin 1 => i₀) P)
  rw [aeval_rename, ← ha] at hP
  rw [hP, support_rename_of_injective hf, Finset.sup_image]
  congr 1
  funext d
  simp only [Function.comp_apply, Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one,
    mul_one, coeff_rename_mapDomain _ hf]

namespace Letter

variable {Φ : Bridge.IsometricFamily K a} {i₀ : Fin N} {ℓ : HenselianPointAction K 1}
  {L : IntermediateField k (HahnSeries ℝ κ)} {α : L → PowerSeries L} {R : Set (HahnSeries ℝ κ)}
  {z : HahnSeries ℝ κ} {g' : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- At the inclusion of `K` and the parameter `a_{i₀}`, a letter of `Φ` along `i₀` acts as `Φ`. -/
theorem IsLetterOfFamily.act_val_apply (hℓ : IsLetterOfFamily Φ i₀ ℓ) (f : K) :
    ℓ.act K.val ![a i₀] f = Φ.g f := by
  let Q' : K →ₐ[k] Ω := (Φ.toAlgEquiv : Ω →ₐ[k] Ω).comp K.val
  have hm : Φ.Moves true a K.val Q' :=
    ⟨RingEquiv.refl Ω, fun _ => rfl, fun _ hx => (congrArg Subtype.val (ofAmbient_of_mem hx)).symm,
      fun _ => rfl, fun _ hx => congrArg Φ.g (congrArg Subtype.val (ofAmbient_of_mem hx))⟩
  have hQ := hℓ.2.2 a K.val Q' (fun _ => rfl) (fun _ _ => rfl) hm
  rw [← hQ]
  rfl

/-- **The letter at the inclusion is the axis series.** If `Φ` agrees on `R` with an axis family
of `α` at `z a_{i₀}`, then at `f ∈ R` the terms `coeff_e α(f) (z a_{i₀})^e` are small with sum
`ℓ.act K.val ![a_{i₀}] f`. -/
theorem IsLetterOfFamily.act_val_eq_hsum (hℓ : IsLetterOfFamily Φ i₀ ℓ)
    (hΦ : IsAxisFamily L α R z a i₀ g') (hg : ∀ f ∈ R, Φ.g f = g' f) {f : K}
    (hf : (f : Ω) ∈ R) :
    ∃ hs : IsSmall (axisTerm L α (z * a i₀) f), ℓ.act K.val ![a i₀] f = hs.family.hsum := by
  obtain ⟨hs, hsum⟩ := hΦ.1 f hf
  exact ⟨hs, by rw [hℓ.act_val_apply, hg f hf, hsum]⟩

/-- **A lift of an axis letter is the axis polynomial.** Let `T` lift `ℓ` from `C` to a regular
local chart `C'` along `ν ≠ 0`, and let `zν ν = z`. If the series of `α` at `f ∈ R` vanishes
above degree `d` and has coefficients `c_e` in `C'`, then at every admissible point `π`, `T π f`
is the value of `Σ_{e ≤ d} c_e (zν X)^e`. -/
theorem IsLetterOfFamily.lift_apply_eq_sum (hℓ : IsLetterOfFamily Φ i₀ ℓ)
    (hga : IsGaussTuple K a 1) (hΦ : IsAxisFamily L α R z a i₀ g')
    (hg : ∀ f ∈ R, Φ.g f = g' f) {C C' : Chart k κ} (hC' : IsRegularLocalChart K C')
    {ν : chartSub K C'} (hν : (ν : K) ≠ 0)
    {T : (MvPolynomial (Fin 1) (chartSub K C') →+* Ω) → chartSub K C →+* Ω}
    (hT : Tower.IsActionLift K ℓ C C' ν T) (zν : chartSub K C')
    (hzν : ((zν : K) : Ω) * ((ν : K) : Ω) = z) (f : chartSub K C) (hfR : ((f : K) : Ω) ∈ R)
    (d : ℕ) (c : ℕ → chartSub K C') (hc : ∀ e, ((c e : K) : Ω) = seriesCoeff L α e ((f : K) : Ω))
    (hd : ∀ e, d < e → seriesCoeff L α e ((f : K) : Ω) = 0)
    {π : MvPolynomial (Fin 1) (chartSub K C') →+* Ω}
    (hπ : IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K C') 1) π) :
    T π f = π (∑ e ∈ Finset.range (d + 1),
      MvPolynomial.C (c e) * (MvPolynomial.C zν * X 0) ^ e) := by
  have := Tower.isIntegrallyClosed_chartSub hC'
  have hR := Tower.absVal_le_one_of_mem_chartSub hC'
  have hs₀ := hga.single_one i₀
  have hs : ∀ i, absVal (((ν : K) : Ω) * ![a i₀] i) ≤ 1 := fun i => by
    rw [map_mul]
    exact mul_le_one' (hR ν) (hs₀.absVal_eq i).le
  refine HenselFun.IsHenselFun.eq_of_injective_evalPt hR (hT.hens f)
    (HenselFun.isHenselFun_apply _) (fun _ => rfl) hs
    (Tower.injective_evalPt_scaled hs₀ hν) ?_ hπ
  have hact := hT.act K.val ![a i₀] (fun _ => rfl) (fun i => (hs₀.absVal_eq i).le) f
  obtain ⟨hsm, hsum⟩ := hℓ.act_val_eq_hsum hΦ hg hfR
  have hfin : ∀ e ∉ Finset.range (d + 1), axisTerm L α (z * a i₀) ((f : K) : Ω) e = 0 :=
    fun e he => by
      rw [Finset.mem_range] at he
      rw [axisTerm, hd e (by omega), zero_mul]
  change T (extendPt (restrictPt K.val C') fun i => K.val (ν : K) * ![a i₀] i) f = _
  rw [hact, hsum, hsm.hsum_eq_sum hfin]
  simp only [map_sum, map_mul, map_pow, evalPt_apply, eval₂_C, eval₂_X]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [axisTerm, ← hc e, ← hzν]
  simp only [Matrix.cons_val_fin_one, RingHom.comp_apply, Subring.coe_subtype,
    IntermediateField.algebraMap_apply, mul_assoc]

end Letter

end Singularity.Charts
