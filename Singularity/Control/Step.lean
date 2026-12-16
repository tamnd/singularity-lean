/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Transitivity

/-!
# The step makes a controlled ideal principal

This file proves the "only if" half of Proposition 9.3.5(3) of Volume 10 of the handbook: if `s ▷_w J`, then `J` is principal at the centre of `w` on the normalized blowup along the step `step(s, J)`.

Let `R` be the local ring of the centre of `w` on `X_s` and `R'` the local ring of the centre of `w` on the step. The book proves the statement in two paragraphs. The first shows that `Tc_R(J) R'` is principal. It uses the construction of the step in Proposition 9.3.5(1) and (2), which glues the Taylor coefficient ideals to a coherent ideal `𝔗` on the log regular locus of `X_s` and blows it up, and the factorization of the step through `X_s` (Proposition 6.2.5). The property they give is `IsStepAt`: there is a local homomorphism `R → R'` over `X` that preserves the values at `w` and makes `Tc_R(J) R'` principal. The file `Singularity.Control.StepConstruction` derives it from Propositions 6.2.5, 6.2.10 and 9.3.5(1).

The second paragraph is the value argument, which this file proves. Write `Tc_R(J) R' = m R'`. Since `J R ⊆ Tc_R(J)` (Lemma 9.1.5), `J R' = m J''` for the ideal `J'' = {x : m x ∈ J R'}`. Control says `|m|_w = |Tc_R(J)|_w ≤ |J|_w`, values are multiplicative, and `|J|_w > 0` for an admissible `J` at a point of the link, so `|J''|_w = 1`. A finitely generated ideal of value `1` is the unit ideal, because the seminorm is smaller than `1` on the maximal ideal. So `J R' = m R'`.

## Main definitions

* `IsStepAt p f π s J w`: the property of the step `f` at `w` that Propositions 9.3.5(1), 9.3.5(2) and 6.2.5 give.

## Main results

* `seminormIdeal_map_eq`: a ring homomorphism that preserves values preserves the values of ideals.
* `eq_span_of_le_span`: an ideal inside `(m)` whose value is at least `|m|` and positive is `(m)`.
* `LinkPoint.idealNorm_pos`: `|J|_w > 0` for `π ⊆ √J` at a point of the link.
* `isPrincipal_of_controlsAt`: Proposition 9.3.5(3), the "only if" half.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- If `φ : R → S` preserves values, `|I S| = |I|`. -/
theorem seminormIdeal_map_eq {v : MulRingSeminorm R} {v' : MulRingSeminorm S} {φ : R →+* S}
    (hv' : ∀ x, v' x ≤ 1) (hφ : ∀ x, v' (φ x) = v x) (I : Ideal R) :
    seminormIdeal v' (I.map φ) = seminormIdeal v I := by
  have hv : ∀ x, v x ≤ 1 := fun x => hφ x ▸ hv' (φ x)
  rw [Ideal.map, seminormIdeal_span_eq_iSup hv']
  refine le_antisymm (Real.iSup_le (fun g => ?_) (seminormIdeal_nonneg _))
    (seminormIdeal_le fun a ha => ?_)
  · obtain ⟨a, ha, hg⟩ := g.2
    rw [← hg, hφ]
    exact le_seminormIdeal hv ha
  · rw [← hφ]
    exact le_ciSup (f := fun g : (φ '' I : Set S) => v' g)
      ⟨1, by rintro _ ⟨g, rfl⟩; exact hv' _⟩ ⟨_, a, ha, rfl⟩

/-- The value of `(m)` is `|m|`. -/
theorem seminormIdeal_span_singleton {v : MulRingSeminorm R} (hv : ∀ x, v x ≤ 1) (m : R) :
    seminormIdeal v (Ideal.span {m}) = v m := by
  refine le_antisymm (seminormIdeal_le fun f hf => ?_)
    (le_seminormIdeal hv (Ideal.mem_span_singleton_self m))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  rw [map_mul]
  exact mul_le_of_le_one_left (apply_nonneg v m) (hv a)

/-- Let `R` be a Noetherian local ring with a multiplicative seminorm `v ≤ 1` that is smaller than `1` on the maximal ideal. If `A ⊆ (m)`, `|m| ≤ |A|` and `|A| > 0`, then `A = (m)`. -/
theorem eq_span_of_le_span [IsLocalRing R] [IsNoetherianRing R] {v : MulRingSeminorm R}
    (hv : ∀ x, v x ≤ 1) (hm : ∀ f ∈ maximalIdeal R, v f < 1) {A : Ideal R} {m : R}
    (hA : A ≤ Ideal.span {m}) (hle : v m ≤ seminormIdeal v A) (hpos : 0 < seminormIdeal v A) :
    A = Ideal.span {m} := by
  set B : Ideal R := Submodule.comap (LinearMap.mulLeft R m) A with hB
  have hmemB : ∀ x, x ∈ B ↔ m * x ∈ A := fun x => by simp [hB]
  have hAB : A = Ideal.span {m} * B := by
    refine le_antisymm (fun x hx => ?_) (Ideal.mul_le.2 fun r hr s hs => ?_)
    · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hA hx)
      rw [← hy, mul_comm y m]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self m)
        ((hmemB y).2 (by rw [mul_comm m y, hy]; exact hx))
    · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [mul_assoc]
      exact A.mul_mem_left a ((hmemB s).1 hs)
  have hval : seminormIdeal v A = v m * seminormIdeal v B := by
    rw [hAB, seminormIdeal_mul hv, seminormIdeal_span_singleton hv]
  have hB1 : seminormIdeal v B = 1 := by
    have h1 := seminormIdeal_le_one hv B
    have hm0 : 0 < v m := by
      by_contra h
      rw [hval, le_antisymm (not_lt.1 h) (apply_nonneg v m), zero_mul] at hpos
      exact lt_irrefl 0 hpos
    refine le_antisymm h1 ?_
    by_contra h
    have : seminormIdeal v A < v m := by
      rw [hval]
      exact mul_lt_of_lt_one_right hm0 (not_le.1 h)
    exact absurd hle (not_le.2 this)
  have hBtop : B = ⊤ := by
    by_contra h
    exact absurd ((seminormIdeal_lt_one_iff hv hm (IsNoetherian.noetherian B)).2 h)
      (by rw [hB1]; exact lt_irrefl 1)
  rw [hAB, hBtop, Ideal.mul_top]

end Ring

variable {X Y Z : Scheme.{u}}

/-- `|J|_w > 0` at a point `w` of the link `L(X, π)` when `π ⊆ √J` at the centre. -/
theorem LinkPoint.idealNorm_pos {π J : X.IdealSheafData} (w : LinkPoint X π)
    (hJ : stalkIdeal π w.centre ≤ (stalkIdeal J w.centre).radical) :
    0 < w.toBethPoint.idealNorm J := by
  have hπ : 0 < w.toBethPoint.idealNorm π := by
    rw [w.idealNorm_boundary]
    exact Real.exp_pos _
  obtain ⟨g, hg, hpos⟩ : ∃ g ∈ stalkIdeal π w.centre, 0 < w.seminorm g := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    exact absurd (seminormIdeal_le h) (not_le.2 hπ)
  obtain ⟨n, hn⟩ := hJ hg
  calc 0 < w.seminorm g ^ n := pow_pos hpos n
    _ = w.seminorm (g ^ n) := (map_pow _ _ _).symm
    _ ≤ w.toBethPoint.idealNorm J := le_seminormIdeal w.le_one hn

/-- The property of the normalized blowup `f : Y ⟶ X` along the step `step(s, J)` at the point `w` that the construction of the step gives (Proposition 9.3.5(1) and (2) with Proposition 6.2.5). For every normalized blowup `g : Z ⟶ X` along `s`, every point `w₀` of `Z` over `w` with a log chart, lifts `b` of an absolute `p`-basis of the residue field and a log Taylor map `τ` at its centre, and every point `w'` of `Y` over `w`, there is a ring homomorphism `φ` from the local ring `R` of `Z` at the centre of `w₀` to the local ring `R'` of `Y` at the centre of `w'` that preserves the values, maps `J R` onto the generators of `J R'`, and makes `Tc_R(J) R'` principal. The file `Singularity.Control.StepConstruction` constructs an admissible ideal whose normalized blowups have this property at every point of the link, from Propositions 6.2.5, 6.2.10 and 9.3.5(1). -/
def IsStepAt (p : ℕ) (f : Y ⟶ X) (π s J : X.IdealSheafData) (w : BethPoint X) : Prop :=
  ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g s → ∀ w₀ : BethPoint Z, w₀.LiesOver g w →
    ∀ (C : LogChart (Z.presheaf.stalk w₀.centre) (pullbackIdealAt g π w₀.centre)) (n : ℕ)
      (b : Fin n → Z.presheaf.stalk w₀.centre),
      (∃ _ : ExpChar (ResidueField (Z.presheaf.stalk w₀.centre)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ →
    ∀ w' : BethPoint Y, w'.LiesOver f w →
      ∃ φ : Z.presheaf.stalk w₀.centre →+* Y.presheaf.stalk w'.centre,
        (∀ x, w'.seminorm (φ x) = w₀.seminorm x) ∧
        (pullbackIdealAt g J w₀.centre).map φ = pullbackIdealAt f J w'.centre ∧
        ((taylorCoeffIdeal τ (pullbackIdealAt g J w₀.centre)).map φ).IsPrincipal

/-- Proposition 9.3.5(3), the "only if" half. Let `J` be admissible for `π`, in the form `π ⊆ √J` at the centre of the point `w` of the link, and let `f : Y ⟶ X` have the property `IsStepAt` of the step `step(s, J)` at `w`. If `s ▷_w J`, then the inverse image of `J` at the centre of every point `w'` of `Y` over `w` is principal. -/
theorem isPrincipal_of_controlsAt [IsLocallyNoetherian Y] {p : ℕ} {f : Y ⟶ X}
    {π s J : X.IdealSheafData} {w : LinkPoint X π}
    (hJ : stalkIdeal π w.centre ≤ (stalkIdeal J w.centre).radical)
    (hstep : IsStepAt p f π s J w.toBethPoint) (hc : ControlsAt p π s J w.toBethPoint)
    {w' : BethPoint Y} (hw' : w'.LiesOver f w.toBethPoint) :
    (pullbackIdealAt f J w'.centre).IsPrincipal := by
  obtain ⟨Z, g, hg, w₀, hw₀, C, n, b, hb, τ, hτ, hle⟩ := hc
  obtain ⟨φ, hφ, hJφ, ⟨m, hm⟩⟩ := hstep Z g hg w₀ hw₀ C n b hb τ hτ w' hw'
  rw [Ideal.submodule_span_eq] at hm
  have hA : pullbackIdealAt f J w'.centre ≤ Ideal.span {m} := by
    rw [← hJφ, ← hm]
    exact Ideal.map_mono (le_taylorCoeffIdeal hτ.constantCoeff_eq _)
  have hvJ : w'.norm (pullbackIdealAt f J w'.centre) = w.toBethPoint.idealNorm J :=
    hw'.norm_pullbackIdealAt J
  have hvm : w'.seminorm m ≤ w'.norm (pullbackIdealAt f J w'.centre) := by
    rw [← seminormIdeal_span_singleton w'.le_one m, ← hm, seminormIdeal_map_eq w'.le_one hφ, hvJ,
      ← hw₀.norm_pullbackIdealAt J]
    exact hle
  have hpos : 0 < w'.norm (pullbackIdealAt f J w'.centre) := by
    rw [hvJ]
    exact w.idealNorm_pos hJ
  exact ⟨m, (eq_span_of_le_span w'.le_one w'.lt_one hA hvm hpos).trans
    Ideal.submodule_span_eq.symm⟩

end Singularity
