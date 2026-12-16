/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlatFlows
import Singularity.Charts.Proof.ThetaInterface
import Singularity.Charts.Letter.Equivariant.Family
import Singularity.Charts.Letter.Lipschitz.Action

/-!
# The commutator word at the Gauss point is near the inclusion

Item (O-c) of block B4.5 of route R1 of Statement C (issue #1435). The word
`Θi(s') ∘ g⁻¹ ∘ Θ(s₀) ∘ g` of a pushed action `Θ`, its inverse `Θi` and an isometric family `g`
is read at the inclusion of `K`. If `Θ(s₀)` after the move by `g` is `ϑ`-near the move by `g`
of `Θ(s')`, then the word is `ϑ`-near the inclusion. The nearness is carried through the move
by `g⁻¹`, which needs nearness on the henselization of `K(a)`, and then through the Lipschitz
bound of `Θi`.

## Main results

* `Singularity.Charts.Letter.absVal_sub_le_of_mem_henselization`: two isometric automorphisms
  that fix a Gauss tuple `a` over `L` and are `ϑ`-near on `L` are `ϑ`-near on the henselization
  of `L(a)`.
* `Singularity.Charts.Letter.pointNear_word`: the word is `ϑ`-near the inclusion.
* `Singularity.Charts.Letter.hfib_of_pointNear`: the resulting bound on the word differences
  at the Gauss point, in the form read by the monic relation.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

section Transfer

variable {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {ρ : Fin N → ℝ≥0} {j j' : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {ϑ : ℝ≥0}

/-- **Nearness on the henselization.** Two isometric automorphisms of `Ω` that fix a Gauss tuple
`a` over `L` and are `ϑ`-near on `L` are `ϑ`-near on the henselization of `L(a)`: on `L(a)` by
`IsGaussTuple.absVal_sub_le_of_mem_adjoinTuple`, and on its limits by the ultrametric
inequality. -/
theorem absVal_sub_le_of_mem_henselization (ha : IsGaussTuple L a ρ) (hj : IsIsometric j)
    (hj' : IsIsometric j') (hja : ∀ i, j (a i) = a i) (hj'a : ∀ i, j' (a i) = a i)
    (hL : ∀ f ∈ L, absVal (j' f - j f : Ω) ≤ ϑ * absVal f) :
    ∀ x ∈ henselization (adjoinTuple L a), absVal (j' x - j x : Ω) ≤ ϑ * absVal x := by
  have hiso : ∀ y, absVal (j' y - j y : Ω) ≤ absVal y := fun y =>
    ((absVal (κ := κ)).map_sub _ _).trans (by rw [hj, hj', max_self])
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc, hxc⟩ := hx.2 _ (lt_of_le_of_lt zero_le hlt)
  have hcx : absVal c = absVal x := Valuation.map_eq_of_sub_lt _ (by
    rw [Valuation.map_sub_swap]
    exact hxc.trans_le (hiso x))
  have e : j' x - j x = (j' (x - c) - j (x - c)) + (j' c - j c) := by
    rw [map_sub, map_sub]
    ring
  have h2 := ha.absVal_sub_le_of_mem_adjoinTuple hj' hj hj'a hja hL hc
  rw [hcx] at h2
  have h3 := (absVal (κ := κ)).map_add (j' (x - c) - j (x - c)) (j' c - j c)
  rw [← e] at h3
  exact lt_irrefl _ (h3.trans_lt (max_lt ((hiso _).trans_lt hxc) (h2.trans_lt hlt)))

end Transfer

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- **The word is near the inclusion.** Let `Q₂` be the move by `g` of `Θ(s')` at the inclusion
and `Q₃` the move by `g⁻¹` of `Θ(s₀)` at `Q₁`. If `Θ(s₀)` at `Q₁` is `ϑ`-near `Q₂` with `ϑ < 1`,
then `Θi(s')` at `Q₃` is `ϑ`-near the inclusion of `K`. -/
theorem pointNear_word (ha : IsGaussTuple K a 1) (Φ : Bridge.IsometricFamily K a) {e : ℕ}
    {Θ Θi : HenselianPointAction K e} (hinv : IsInverseAction Θ Θi) {ϑ : ℝ≥0} (hϑ : ϑ < 1)
    {s₀ s' : Fin e → Ω} (hs' : ∀ i, absVal (s' i) ≤ 1) {Q₁ Q₂ Q₃ : K →ₐ[k] Ω}
    (h₂ : Φ.Moves true a (Θ.act (IntermediateField.val K) s') Q₂)
    (h₃ : Φ.Moves false a (Θ.act Q₁ s₀) Q₃)
    (hnear : PointNear K ϑ (Θ.act Q₁ s₀ : K →+* Ω) Q₂) :
    PointNear K ϑ ((IntermediateField.val K : K →ₐ[k] Ω) : K →+* Ω) (Θi.act Q₃ s') := by
  obtain ⟨j₁, hj₁, hj₁K, hj₁a, hQ₃⟩ := h₃
  obtain ⟨j₂, hj₂, hj₂K, hj₂a, hQ₂⟩ := h₂
  have hval : IsPt (IntermediateField.val K) := fun _ => rfl
  have hP : IsPt (Θ.act (IntermediateField.val K) s') := Θ.isPt_act hval hs'
  have hPf : ∀ f : K, absVal (Θ.act (IntermediateField.val K) s' f : Ω) = absVal (f : Ω) := hP
  have hj' : IsIsometric (Φ.g.trans j₂) := fun y => by
    rw [RingEquiv.trans_apply, hj₂, Φ.isIsometric]
  have hL : ∀ f ∈ K, absVal ((Φ.g.trans j₂) f - j₁ f : Ω) ≤ ϑ * absVal f := fun f hf => by
    lift f to K using hf
    have h1 := hj₁K f f.2
    have h2 := hQ₂ f f.2
    simp only [Charts.ofAmbient_coe, Bridge.IsometricFamily.flow, ↓reduceIte] at h1 h2
    rw [RingEquiv.trans_apply, ← h2, h1, ← hj₁ f, h1]
    exact hnear f
  have ha' : ∀ i, (Φ.g.trans j₂) (a i) = a i := fun i => by
    rw [RingEquiv.trans_apply, Φ.map_param, hj₂a]
  have hH : ∀ f : K, Φ.g.symm f ∈ henselization (adjoinTuple K a) := fun f => by
    have hf : (f : Ω) ∈ henselization (adjoinTuple K a) := by
      rw [← coe_henselizationField]
      exact le_henselizationField_adjoinTuple K a f.2
    rw [← Φ.image_henselization] at hf
    obtain ⟨y, hy, hyf⟩ := hf
    rw [← hyf, RingEquiv.symm_apply_apply]
    exact hy
  have hclose : ∀ f : K, (absVal (Q₃ f - Θ.act (IntermediateField.val K) s' f) : ℝ) ≤
      ϑ * absVal (Θ.act (IntermediateField.val K) s' f) := fun f => by
    have h3 := hQ₃ f f.2
    have h4 := hj₂K f f.2
    simp only [Charts.ofAmbient_coe, Bridge.IsometricFamily.flow, Bool.false_eq_true,
      ↓reduceIte] at h3 h4
    have h5 := absVal_sub_le_of_mem_henselization ha hj₁ hj' hj₁a ha' hL _ (hH f)
    have hg : absVal (Φ.g.symm (f : Ω) : Ω) = absVal (f : Ω) := by
      rw [← Φ.isIsometric, RingEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, h4, ← h3, hg, ← hPf f,
      Valuation.map_sub_swap] at h5
    exact_mod_cast h5
  intro f
  have h := Θi.isLipschitzWith (θ := ϑ) ϑ.2 (by exact_mod_cast hϑ) _ Q₃ s' s' hP hs' hs' hclose
    (fun i => by simp) f
  rw [(hinv _ s' hval hs').1, hPf f] at h
  exact_mod_cast h

/-- **The fiber bound of the monic relation.** If at every point `χ` over the Gauss point
`s₀` each word difference `g₀ i χ` is `W (ξ i) - ξ i` for a point `W` that is `ϑ`-near the
inclusion, and `|ξ i| ≤ |x i|`, then `|g₀ i χ| ≤ ϑ |x i|`. -/
theorem hfib_of_pointNear {R₀ : Subring K} {e : ℕ} {E₀ : Type*} [CommRing E₀]
    [Algebra (MvPolynomial (Fin e) R₀) E₀] {ι : Type*} (g₀ : ι → (E₀ →+* Ω) → Ω) (x : ι → R₀)
    (ξ : ι → K) (hξ : ∀ i, absVal (ξ i : Ω) ≤ absVal ((x i : K) : Ω)) {ϑ : ℝ≥0}
    {s₀ : Fin e → Ω}
    (hword : ∀ χ : E₀ →+* Ω, χ.comp (algebraMap (MvPolynomial (Fin e) R₀) E₀) =
        HenselFun.evalPt ((algebraMap K Ω).comp R₀.subtype) s₀ →
      ∃ W : K →ₐ[k] Ω, PointNear K ϑ ((IntermediateField.val K : K →ₐ[k] Ω) : K →+* Ω) W ∧
        ∀ i, g₀ i χ = W (ξ i) - ξ i) :
    ∀ (i : ι) (χ : E₀ →+* Ω), χ.comp (algebraMap (MvPolynomial (Fin e) R₀) E₀) =
        HenselFun.evalPt ((algebraMap K Ω).comp R₀.subtype) s₀ →
      absVal (g₀ i χ) ≤ ϑ * absVal ((x i : K) : Ω) := by
  intro i χ hχ
  obtain ⟨W, hW, hg⟩ := hword χ hχ
  rw [hg i]
  exact (hW (ξ i)).trans (mul_le_mul_of_nonneg_left (hξ i) zero_le)

end

end Singularity.Charts.Letter
