/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Letter.GoodRadius.Slack
import Singularity.Charts.ModelLarge

/-!
# The good radius of a coordinate: part (iii) and the statement

Let `C` be a monomial chart of a full function field `K` with local monomialization, `y_j` a non-monomial coordinate of `C` and `r` the good radius, the radius of the translation along `y_j` with the cap `(1 + |y_j|) / 2`. This file proves part (iii) of the good radius and assembles the statement of part B3.1b of plan block R1 for Statement C (#1435).

* **Part (iii).** If `Ω` is large over `k`, then a translate `Q` of a point `P` by a Gauss element `b` of radius `r` over `P(K)` is never near `P`. Let `g` be an isometric automorphism of `Ω` that extends `P`. Then `g⁻¹ Q` is the point of `g⁻¹ b` on the ring of `C`, and `g⁻¹ b` is a Gauss element of radius `r` over `K`. If `Q` were `ϑ`-near `P`, the Gauss bound of the move would give `|coeff_e α(f)| r^e ≤ ϑ |f|` on the ring, so the translation would be norm-nonincreasing beyond `r`.
* **The statement.** Under the standing hypotheses `Ω` is large (Proposition 20.2.4), so the good radius has parts (i) to (iii) and is norm-nonincreasing.

## Main results

* `Charts.Letter.not_isNear_of_isGaussTuple`: part (iii) of the good radius.
* `Charts.Letter.ExistsGoodRadius`, `Charts.Letter.existsGoodRadius`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

open Monomialization IsCoordinateTranslation

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

section Near

variable {p : ℕ} [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) (hC : IsMonomialChart K C)
  (j : Fin C.c)

/-- **Part (iii) of the good radius.** If `Ω` is large over `k`, `K` is a full function field with local monomialization, then a translate along `y_j` of a point `P` of `K` by a Gauss element of radius `r` over `P(K)` is not near `P`. -/
theorem not_isNear_of_isGaussTuple (hκ : IsLarge k κ) (hK : IsFunctionFieldIn K)
    (hLM : HasLM K) (hfull : IsFull K)
    {P Q : K →ₐ[k] HahnSeries ℝ κ} {b : HahnSeries ℝ κ} (hP : IsPt P)
    (hb : IsGaussTuple P.fieldRange ![b] fun _ => (goodFlow hk hC j).radius)
    (hQ : IsTranslate C j P b Q) : ¬ IsNear K (P : K →+* _) (Q : K →+* _) := by
  rintro ⟨ϑ, hϑ, hnear⟩
  set F := goodFlow hk hC j
  have hG := hasGaussElements_of_isLarge hκ
  obtain ⟨-, hrc, -⟩ := goodRadius_pos_lt hk hC j hG hLM hfull
  obtain ⟨g, hg, hgP⟩ := exists_algEquiv_extend hκ (trdeg_lt_aleph0_of_fg hK.1).le hP
  have hgs : ∀ x, absVal (g.symm x) = absVal x := fun x =>
    (hg (g.symm x)).symm.trans (congrArg absVal (g.apply_symm_apply x))
  have hP' : ∀ f : K, absVal (P f) = absVal (f : HahnSeries ℝ κ) := hP
  have hR := hC.toIsRegularLocalChart
  have hRK : (C.ring : Set (HahnSeries ℝ κ)) ⊆ K := hR.model.localRing_subset
  have hα : IsCoordinateTranslation K C (Sum.inr (Sum.inl j)) F.toAlgHom :=
    isCoordinateTranslation_yTranslation hk hC j
  -- `g⁻¹ b` is a Gauss element of radius `r` over `K`
  have hu : IsGaussTuple K (fun _ : Fin 1 => g.symm b) fun _ => F.radius := by
    have e : (g.toRingEquiv ∘ fun _ : Fin 1 => g.symm b) = ![b] :=
      funext fun i => by rw [Fin.fin_one_eq_zero i]; exact g.apply_symm_apply b
    have h : IsGaussTuple P.fieldRange (g.toRingEquiv ∘ fun _ : Fin 1 => g.symm b)
        fun _ => F.radius := by
      rw [e]
      exact hb
    exact IsGaussTuple.of_comp hg
      (fun f hf => AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, (hgP ⟨f, hf⟩).symm⟩) h
  have hb1 : absVal (g.symm b) < 1 := by
    rw [show absVal (g.symm b) = F.radius from hu.absVal_eq 0]
    exact hrc.trans (goodCap_lt_one hC j)
  -- `g⁻¹ Q` is the point of `g⁻¹ b` on the ring
  set Q₀ := (g.symm : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp Q
  have hkey : ∀ f : K, absVal (Q₀ f - (f : HahnSeries ℝ κ)) = absVal (Q f - P f) := fun f => by
    rw [← hgs (Q f - P f), map_sub g.symm, ← hgP f, g.symm_apply_apply]
    rfl
  have hQ₀ : ∀ f : C.ring, Q₀ (ofAmbient K f) = point hR hα hb1 f :=
    restrict_eq_point hR hα hb1 (fun f => by
      rw [ofAmbient_of_mem (hRK f.2)]
      exact (hkey _).trans_lt (hQ.1 _ f.2)) fun l f hf => by
      change g.symm (Q f) = _
      rw [hQ.2 l f hf, map_add, ← hgP f, g.symm_apply_apply]
      split_ifs <;> simp
  -- the slack at `r`, against the definition of `r`
  have hslack : ∀ (f : C.ring) e, e ≠ 0 → absVal (seriesCoeff K F.toAlgHom e f) * F.radius ^ e ≤
      ϑ * absVal (f : HahnSeries ℝ κ) := fun f e he => by
    refine (absVal_seriesCoeff_mul_le_point_sub hR hα hb1 hu f he).trans ?_
    rw [← hQ₀ f, ofAmbient_of_mem (hRK f.2)]
    have h1 := hnear ⟨f, hRK f.2⟩
    change absVal (Q _ - P _) ≤ ϑ * absVal (P _) at h1
    rw [hP'] at h1
    exact (hkey _).trans_le h1
  obtain ⟨s, hrs, hsc, hs⟩ :=
    exists_isNormNonincreasingAt_gt_of_slack hG hLM hfull hC F hα hϑ hrc hslack
  exact absurd ((F.isNormNonincreasingAt_iff hsc).1 hs) (not_le.2 hrs)

end Near

/-- B3.1b. Every non-monomial coordinate `y_j` of a monomial chart of a full function field `K` with local monomialization has a good radius `0 < r < 1`: the translates of radius at most `r` along `y_j` keep the leading terms, every translation along `y_j` is norm-nonincreasing at `r`, and a translate by a Gauss element of radius `r` is never near. -/
def ExistsGoodRadius : Prop := Bridge.StandingHypotheses₁.{u} fun k κ _ =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K →
    HasLM K → IsFull K → ∀ (C : Chart k κ), IsMonomialChart K C → ∀ j : Fin C.c,
      ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ ClosedDiscShiftsSameGraded K C j r ∧
        (∀ F : FormalFlow K, IsCoordinateTranslation K C (Sum.inr (Sum.inl j)) F.toAlgHom →
          IsNormNonincreasingAt K F.toAlgHom r) ∧
        ∀ (P Q : K →ₐ[k] HahnSeries ℝ κ) (b : HahnSeries ℝ κ), IsPt P →
          IsGaussTuple (P.fieldRange) ![b] (fun _ => r) → IsTranslate C j P b Q →
            ¬ IsNear K (P : K →+* _) (Q : K →+* _)

/-- **Item B3.1b.** Under the standing hypotheses every non-monomial coordinate has a good radius: the radius of the translation along `y_j` with the cap `(1 + |y_j|) / 2`. -/
theorem existsGoodRadius : ExistsGoodRadius.{u} := by
  intro k κ p _ _ _ _ _ _ _ hκ0 hκk K hK hLM hfull C hC j
  have hk := isFFiniteField_of_perfectRing k p
  have hκ : IsLarge k κ := isLarge_model (p := p) hκ0 hκk
  obtain ⟨h0, hrc, -⟩ := goodRadius_pos_lt hk hC j (hasGaussElements_of_isLarge hκ) hLM hfull
  exact ⟨_, h0, hrc.trans (goodCap_lt_one hC j),
    closedDiscShiftsSameGraded_goodRadius hk hC j hκ hK hLM hfull,
    isNormNonincreasingAt_goodRadius hk hC j, fun P Q b hP hb hQ =>
      not_isNear_of_isGaussTuple hk hC j hκ hK hLM hfull hP hb hQ⟩

end Singularity.Charts.Letter
