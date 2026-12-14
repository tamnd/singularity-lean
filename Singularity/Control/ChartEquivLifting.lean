/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Control.Lifting
import Singularity.Control.LogMonomialClosure

/-!
# Transport of the lifting property and the Gauss values along ring isomorphisms

Let `ψ : R ≃+* R'` be an isomorphism of local rings and `C` a log chart of `R`, transported to the
log chart `C.mapEquiv ψ hP` of `R'` (`Singularity.Control.ChartEquiv`). This file shows that the
lifting property of Theorem 9.1.4, Step 3 of Volume 10 of the handbook for `C` and lifts `b` gives
it for the transported chart and `ψ ∘ b`, that the level `v_λ` along a form `λ`, and so the
monomial valuation `2^(-v_λ)`, is transported, and that the Gauss values of Definition 9.2.1 and
the norms of ideals are transported along `ψ`.

## Main results

* `LogChart.HasLogLifting.mapEquiv`: the lifting property is transported to the transported chart;
  `LogChart.HasLogLifting.of_mapEquiv` in `Singularity.Frames.WallControl` gives the converse.
* `LogChart.formIdeal_mapEquiv`: `J_λ(t)` of the transported chart is the image of `J_λ(t)`.
* `LogChart.level_mapEquiv`, `LogChart.levelSeminorm_mapEquiv`: the level and the monomial
  valuation are transported.
* `gaussValue_taylorMapEquiv`: the Gauss value of the transported Taylor map at `ψ(f)` is the
  Gauss value at `f`, for seminorms that correspond under `ψ`.
* `seminormIdeal_map_ringEquiv`: the norm of `ψ(I) R'` is the norm of `I`.
-/

open IsLocalRing MvPowerSeries

universe u

namespace Singularity

section Lifting

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
  {P : Ideal R} {P' : Ideal R'} {p : ℕ} {C : LogChart R P} {s : ℕ} {b : Fin s → R}

/-- **The lifting property is transported along a ring isomorphism.** If `R` has the lifting
property for the chart `C` and the elements `b`, then `R'` has it for the transported chart and the
elements `ψ(b_m)`: a lift `v` of `u ∘ ψ` gives the lift `v ∘ ψ⁻¹` of `u`. -/
theorem LogChart.HasLogLifting.mapEquiv (hC : C.HasLogLifting p b) (ψ : R ≃+* R')
    (hP : P.map ψ = P') : (C.mapEquiv ψ hP).HasLogLifting p (fun m ↦ ψ (b m)) := by
  intro S _ 𝔫 h𝔫 hp u e y z he0 he hue huy huz
  obtain ⟨v, ⟨hv, hve, hvy, hvz⟩, huniq⟩ :=
    hC S 𝔫 h𝔫 hp (u.comp ψ.toRingHom) e y z he0 he hue huy huz
  refine ⟨v.comp ψ.symm.toRingHom, ⟨?_, fun a ↦ ?_, fun l ↦ ?_, fun m ↦ ?_⟩, ?_⟩
  · ext x
    have h := congrArg (fun f : R →+* S ⧸ 𝔫 ↦ f (ψ.symm x)) hv
    simpa using h
  · simpa [LogChart.mapEquiv] using hve a
  · simpa [LogChart.mapEquiv] using hvy l
  · simpa using hvz m
  · rintro w ⟨hw, hwe, hwy, hwz⟩
    have h := huniq (w.comp ψ.toRingHom) ⟨by rw [← RingHom.comp_assoc, hw], hwe, hwy, hwz⟩
    ext x
    simp [← h]

end Lifting

section Level

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
  {P : Ideal R} {P' : Ideal R'}

/-- `J_λ(t)` of the transported chart is the image of `J_λ(t)`. -/
theorem LogChart.formIdeal_mapEquiv (C : LogChart R P) (ψ : R ≃+* R') (hP : P.map ψ = P')
    (ℓ : Fin C.rank → ℤ) (t : ℤ) :
    (C.mapEquiv ψ hP).formIdeal ℓ t = (C.formIdeal ℓ t).map ψ := by
  change Ideal.span (_ '' _) = Ideal.map ψ (Ideal.span (_ '' _))
  rw [Ideal.map_span, ← Set.image_comp]
  rfl

/-- **The level depends only on the form ideals containing the element.** If `g'` lies in
`J'_λ'(t)` exactly when `g` lies in `J_λ(t)`, for every `t`, then `v'_λ'(g') = v_λ(g)`: the level
is the unique `t` with `g ∈ J_λ(t)` and `g ∉ J_λ(t + 1)`, since `J_λ(t)` decreases in `t`. -/
theorem LogChart.level_congr {C : LogChart R P} {C' : LogChart R' P'} {ℓ : Fin C.rank → ℤ}
    {ℓ' : Fin C'.rank → ℤ} {g : R} {g' : R'}
    (h : ∀ t : ℤ, g' ∈ C'.formIdeal ℓ' t ↔ g ∈ C.formIdeal ℓ t) :
    C'.level ℓ' g' = C.level ℓ g := by
  have key : ∀ t₁ t₂ : ℕ, g ∈ C.formIdeal ℓ t₁ → g ∉ C.formIdeal ℓ ((t₁ : ℤ) + 1) →
      g ∈ C.formIdeal ℓ t₂ → t₂ ≤ t₁ := fun t₁ t₂ h₁ h₁' h₂ ↦ by
    by_contra hlt
    exact h₁' (LogChart.formIdeal_anti (by omega) h₂)
  unfold LogChart.level
  split_ifs with h₁ h₂ h₂
  · obtain ⟨ha, ha'⟩ := h₁.choose_spec
    obtain ⟨hb, hb'⟩ := h₂.choose_spec
    rw [h] at ha ha'
    have := key _ _ ha ha' hb
    have := key _ _ hb hb' ha
    congr 1
    omega
  · obtain ⟨ha, ha'⟩ := h₁.choose_spec
    rw [h] at ha ha'
    exact absurd ⟨_, ha, ha'⟩ h₂
  · obtain ⟨hb, hb'⟩ := h₂.choose_spec
    rw [← h] at hb hb'
    exact absurd ⟨_, hb, hb'⟩ h₁
  · rfl

/-- The level of `ψ(g)` along `λ` for the transported chart is the level of `g`. -/
theorem LogChart.level_mapEquiv (C : LogChart R P) (ψ : R ≃+* R') (hP : P.map ψ = P')
    (ℓ : Fin C.rank → ℤ) (g : R) : (C.mapEquiv ψ hP).level ℓ (ψ g) = C.level ℓ g :=
  LogChart.level_congr fun t ↦ by
    rw [LogChart.formIdeal_mapEquiv, Ideal.apply_mem_of_equiv_iff]

/-- The function `2^(-v_λ)` of the transported chart at `ψ(g)` is its value at `g`. -/
theorem LogChart.levelNorm_mapEquiv (C : LogChart R P) (ψ : R ≃+* R') (hP : P.map ψ = P')
    (ℓ : Fin C.rank → ℤ) (g : R) : (C.mapEquiv ψ hP).levelNorm ℓ (ψ g) = C.levelNorm ℓ g := by
  unfold LogChart.levelNorm
  rw [LogChart.level_mapEquiv, map_eq_zero_iff _ ψ.injective]

/-- **The monomial valuation is transported.** For a form `λ` positive on `Q ∖ 0`, the monomial
valuation `2^(-v_λ)` of the transported chart at `ψ(g)` is its value at `g`. -/
theorem LogChart.levelSeminorm_mapEquiv [IsNoetherianRing R] [IsNoetherianRing R']
    (C : LogChart R P) (ψ : R ≃+* R') (hP : P.map ψ = P') (𝕜 𝕜' : Type*) [Field 𝕜] [Field 𝕜']
    [Algebra 𝕜 R] [Algebra 𝕜' R'] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜' →+* S)] {ℓ : Fin C.rank → ℤ}
    (hℓ : ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a)
    (hℓ' : ∀ a ∈ (C.mapEquiv ψ hP).monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) (g : R) :
    LogChart.levelSeminorm (C := C.mapEquiv ψ hP) 𝕜' hℓ' (ψ g) =
      LogChart.levelSeminorm (C := C) 𝕜 hℓ g :=
  C.levelNorm_mapEquiv ψ hP ℓ g

end Level

section Gauss

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- **The Gauss value is transported.** If the seminorms `v` of `R` and `v'` of `R'` correspond
under `ψ`, then the Gauss value of `ψ ∘ τ ∘ ψ⁻¹` at `ψ(f)` for `v'` is the Gauss value of `τ` at `f`
for `v`. -/
theorem gaussValue_taylorMapEquiv {σ : Type*} (ψ : R ≃+* R') (τ : R →+* MvPowerSeries σ R)
    {v : MulRingSeminorm R} {v' : MulRingSeminorm R'} (hv : ∀ x, v' (ψ x) = v x) (f : R) :
    gaussValue v' (taylorMapEquiv ψ τ) (ψ f) = gaussValue v τ f := by
  unfold gaussValue
  refine iSup_congr fun n ↦ ?_
  rw [taylorMapEquiv_apply, coeff_map]
  exact hv _

/-- **The norm of an ideal is transported.** If the seminorms `v` of `R` and `v'` of `R'`
correspond under `ψ`, then the norm of `ψ(I) R'` for `v'` is the norm of `I` for `v`. -/
theorem seminormIdeal_map_ringEquiv (ψ : R ≃+* R') {v : MulRingSeminorm R}
    {v' : MulRingSeminorm R'} (hv : ∀ x, v' (ψ x) = v x) (I : Ideal R) :
    seminormIdeal v' (I.map ψ) = seminormIdeal v I :=
  (Equiv.iSup_congr (ψ.toEquiv.subtypeEquiv fun _ ↦ Ideal.apply_mem_of_equiv_iff.symm)
    fun x ↦ hv x).symm

end Gauss

end Singularity
