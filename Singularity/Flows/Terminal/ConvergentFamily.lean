/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.DualDerivations
import Singularity.Flows.Terminal.Overconvergent
import Singularity.Flows.Terminal.TranslationFixedPoint

/-!
# A convergent stable family at a generic radius

This file is item T4 of the passage from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3d. Let `k` be a perfect field of characteristic `p`, `K / k` a function field with a valuation `v` that has bounded derivations over `k`, takes countably many values and embeds isometrically in an algebraically closed valued field, and let `θ` be an approximate additive flow of radius `Λ` on `K`. For every finite set `S ⊆ K` without `0`, there are a radius `ρ > Λ` that is generic for `v` and a finitely generated `k`-subalgebra `A₀ ⊆ K` whose localization `A` at its elements of index zero is a convergent stable family at `ρ` with bounded dual derivations, has fraction field `K`, and contains the elements of `S`, which have index zero.

## Main results

* `Singularity.exists_one_lt_pow_mul_le`: for `c < 1` and every `N` there is `κ > 1` with `κ^N c ≤ 1`.
* `Singularity.IsApproximateAdditiveFlow.exists_convergentStableFamily`: the radius and the algebra.

## Proof

Choose `c₀ < c₁ < 1`, with `c₀` the defect constant of `θ` at `Λ`, and `κ > 1` with `κ^{4n + 4} c₁ ≤ 1`, where `n = trdeg_k K`; take a `κ`-near-orthogonal `p`-basis `τ` with `n` members (`Singularity.IsThick.exists_isNearOrthogonalPBasis_isTranscendenceBasis`). Overconvergence (`Singularity.IsApproximateAdditiveFlow.exists_overconvergent`) gives a radius `Λ' > Λ` and a finitely generated algebra `A₀` with fraction field `K`, stable under the `θ_m`, on which `θ` is bounded at `Λ'`. Write each element of `S`, each `τ_i` and each `∂_i t` for the generators `t` of `A₀` as a quotient of elements of `A₀`. Slightly above `Λ`, the finitely many denominators and the elements of `S` have index zero, the group law holds up to `κ^{2n + 2} c₁ < 1` (`Singularity.IsNearOrthogonalPBasis.eventually_almostAdditive`), and the dual derivations are bounded by `κ^{2n + 2}` (`Singularity.IsNearOrthogonalPBasis.eventually_dualDerivation_bound`). Choose a generic radius `ρ` there (`Singularity.exists_isGenericRadius`). Then `τ_i ∈ A`, the derivations `∂_i` map `A₀` into `A` and hence keep `A`, and some element of `A` does not have index zero, since `θ` is sharp at `Λ` and a quotient of elements of index zero has index zero.
-/

open Filter Topology

noncomputable section

namespace Singularity

open scoped NNReal

/-- For `c < 1` and every `N` there is `κ > 1` with `κ^N c ≤ 1`. -/
theorem exists_one_lt_pow_mul_le {c : ℝ≥0} (hc : c < 1) (N : ℕ) :
    ∃ κ : ℝ≥0, 1 < κ ∧ κ ^ N * c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ⟨2, one_lt_two, by rw [mul_zero]; exact zero_le⟩
  have h1 : (1 : ℝ≥0) ^ N < c⁻¹ := by rw [one_pow]; exact one_lt_inv₀ (pos_iff_ne_zero.2 hc0) |>.2 hc
  have hev : ∀ᶠ κ in 𝓝[>] (1 : ℝ≥0), κ ^ N < c⁻¹ :=
    eventually_nhdsWithin_of_eventually_nhds (((continuous_pow N).tendsto 1).eventually
      (gt_mem_nhds h1))
  obtain ⟨κ, hκ, hκ1⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨κ, hκ1, (mul_le_mul_of_nonneg_right hκ.le zero_le).trans (inv_mul_cancel₀ hc0).le⟩

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
  [CharP K p] [PerfectRing k p] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {Λ : ℝ≥0}

/-- **Item T4, a convergent stable family at a generic radius.** Let `k` be a perfect field of characteristic `p` and `K / k` a function field with a valuation `v` that has bounded derivations over `k`, takes countably many values and embeds isometrically in an algebraically closed valued field, and let `θ` be an approximate additive flow of radius `Λ`. For every finite set `S ⊆ K` without `0`, there are a radius `ρ > Λ`, a constant `c` and a finitely generated `k`-subalgebra `A₀ ⊆ K` whose localization `A` at its elements of index zero at `ρ` is a convergent stable family at `ρ` with constant `c`, has bounded dual derivations at `ρ` and fraction field `K`, and contains the elements of `S`, which have index zero at `ρ`. -/
theorem IsApproximateAdditiveFlow.exists_convergentStableFamily (hK : IsFunctionField k K)
    (hθ : IsApproximateAdditiveFlow p v θ Λ) (hv : IsThick k v) {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (f : K →+* Ω) (hf : ∀ a, w (f a) = v a)
    (hval : (Set.range v).Countable) (S : Finset K) (hS : 0 ∉ S) :
    ∃ ρ > Λ, ∃ c : ℝ≥0, ∃ A₀ : Subalgebra k K, A₀.FG ∧
      IsConvergentStableFamily v θ ρ (indexZeroLocalization v θ ρ hθ.constantCoeff_eq A₀) c ∧
      HasBoundedDualDerivations v θ ρ (indexZeroLocalization v θ ρ hθ.constantCoeff_eq A₀) ∧
      (∀ g, ∃ a ∈ indexZeroLocalization v θ ρ hθ.constantCoeff_eq A₀,
        ∃ b ∈ indexZeroLocalization v θ ρ hθ.constantCoeff_eq A₀, b ≠ 0 ∧ g = a / b) ∧
      ∀ s ∈ S, s ∈ indexZeroLocalization v θ ρ hθ.constantCoeff_eq A₀ ∧
        IsIndexZero v θ ρ s := by
  classical
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : PerfectField k := PerfectRing.toPerfectField k p
  have h0 := hθ.constantCoeff_eq
  -- the constants
  obtain ⟨c₀, hc₀1, hc₀⟩ := hθ.almostAdditive
  obtain ⟨c₁, hc₀₁, hc₁⟩ := exists_between hc₀1
  obtain ⟨n, -, -, hn, -⟩ :=
    hv.exists_isNearOrthogonalPBasis_isTranscendenceBasis (p := p) w f hf one_lt_two
  obtain ⟨κ, hκ1, hκc⟩ := exists_one_lt_pow_mul_le hc₁ (4 * n + 4)
  obtain ⟨n', τ, hτ, hn', -, -, -⟩ :=
    hv.exists_isNearOrthogonalPBasis_isTranscendenceBasis (p := p) w f hf hκ1
  obtain rfl : n' = n := by exact_mod_cast hn'.symm.trans hn
  have hc₁0 : 0 < c₁ := zero_le.trans_lt hc₀₁
  have hlt : κ ^ (2 * n' + 2) * c₁ < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hκ1 (by omega)) hc₁0) hκc
  have hlt₀ : κ ^ (2 * Fintype.card (Fin n') + 2) * c₀ < 1 := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc₀₁.le zero_le) hlt
  have hκc' : κ ^ (4 * Fintype.card (Fin n') + 4) * c₁ ≤ 1 := by rwa [Fintype.card_fin]
  -- overconvergence
  have hover : ∀ g, IsOverconvergent (σ := Unit) v Λ (θ g) := hθ.isOverconvergent_flow hK
  have hover2 : ∀ g, IsOverconvergent v Λ (doubleFlow θ g) := hθ.isOverconvergent_doubleFlow hK
  obtain ⟨Λ', hΛ', A₀, ⟨t, ht⟩, hfrac, hstab, hbd⟩ := hθ.exists_overconvergent hK
  choose num hnum den hden hden0 hnd using hfrac
  set hR := hτ.1.isRingPBasis
  set Z : Finset K := S ∪ S.image den ∪ Finset.univ.image (fun i => den (τ i)) ∪
    (Finset.univ ×ˢ t).image (fun q => den (hR.derivFun q.1 q.2)) with hZ
  have hZ0 : ∀ z ∈ Z, z ≠ 0 := by
    intro z hz
    simp only [Z, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with ((hz | ⟨s, -, rfl⟩) | ⟨i, -, rfl⟩) | ⟨q, -, rfl⟩
    · rintro rfl
      exact hS hz
    all_goals exact hden0 _
  have hmS : ∀ s ∈ S, s ∈ Z ∧ den s ∈ Z := fun s hs => by
    simp only [Z, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inl (Or.inl (Or.inl hs)), Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩))⟩
  have hmτ : ∀ i, den (τ i) ∈ Z := fun i => by
    simp only [Z, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨i, Finset.mem_univ i, rfl⟩)
  have hmd : ∀ i, ∀ y ∈ t, den (hR.derivFun i y) ∈ Z := fun i y hy => by
    simp only [Z, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨(i, y), Finset.mem_product.2 ⟨Finset.mem_univ i, hy⟩, rfl⟩
  -- the conditions near `Λ`
  have hev := ((Filter.eventually_all_finset Z).2 fun z hz =>
    hθ.eventually_isIndexZero (hZ0 z hz) (hover z)).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hΛ')).and
    ((hτ.eventually_almostAdditive hκ1.le hθ hc₀ hc₀₁ hκc' (fun i => hover _)
      (fun i => hover2 _)).and
    (hτ.eventually_dualDerivation_bound hκ1.le hθ hc₀ hlt₀ fun i => hover _)))
  obtain ⟨Λ₁, hΛ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨ρ, hρΛ, hρΛ₁, hgen⟩ := exists_isGenericRadius hval hΛ₁
  obtain ⟨hZρ, hρΛ', hadd, hdual⟩ := hsub ⟨hρΛ, hρΛ₁⟩
  set A := indexZeroLocalization v θ ρ h0 A₀
  have hdiv : ∀ x, den x ∈ Z → x ∈ A := fun x hx => by
    rw [hnd x]
    exact mem_indexZeroLocalization.2
      ⟨num x, hnum x, den x, hden x, hZρ _ hx, div_eq_mul_inv _ _⟩
  have htend : ∀ g ∈ A₀,
      Tendsto (fun m => v (PowerSeries.coeff m (θ g)) * ρ ^ m) atTop (𝓝 0) := by
    intro g hg
    obtain ⟨C, hC⟩ := hbd g hg
    refine tendsto_coeff_mul_pow_of_seriesBdd (B := C) hρΛ'
      ((seriesBdd_powerSeries_iff v).2 fun m => ?_)
    have := hC 0 m
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, add_zero] at this
  have htendA : ∀ g ∈ A, Tendsto (fun m => v (PowerSeries.coeff m (θ g)) * ρ ^ m) atTop (𝓝 0) :=
    fun g hg => tendsto_of_mem_indexZeroLocalization htend hg
  have hbddA : ∀ g ∈ A, BddAbove (Set.range fun m => v (PowerSeries.coeff m (θ g)) * ρ ^ m) :=
    fun g hg => (htendA g hg).bddAbove_range
  have hfrac : ∀ g, ∃ a ∈ A₀, ∃ b ∈ A₀, b ≠ 0 ∧ g = a / b :=
    fun g => ⟨num g, hnum g, den g, hden g, hden0 g, hnd g⟩
  refine ⟨ρ, hρΛ, κ ^ (2 * n' + 2) * c₁, A₀, ⟨t, ht⟩,
    ⟨h0, hθ.pos.trans hρΛ, hlt, hgen, htendA, fun g hg m => coeff_mem_indexZeroLocalization hstab hg m,
      fun g hg hg0 => inv_mem_indexZeroLocalization hg hg0, fun g hg l m => ?_, ?_⟩, ?_,
    exists_eq_div_indexZeroLocalization hfrac, fun s hs => ⟨hdiv s ?_, hZρ s ?_⟩⟩
  · simpa only [Fintype.card_fin] using hadd g (hbddA g hg) l m
  · obtain ⟨g, hg0, m, hm, hgm⟩ := hθ.sharp ρ hρΛ
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_indexZeroLocalization (v := v) (θ := θ)
      (ρ := ρ) (h0 := h0) hfrac g
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hg0 (zero_div b)
    by_cases hia : IsIndexZero v θ ρ a
    · by_cases hib : IsIndexZero v θ ρ b
      · have h := (hia.mul h0 (hib.inv (h0 b))).2 m hm
        rw [← div_eq_mul_inv] at h
        exact absurd hgm (not_le.2 h)
      · exact ⟨b, hb, hb0, hib⟩
    · exact ⟨a, ha, ha0, hia⟩
  · refine hR.hasBoundedDualDerivations hτ.1.ne_zero
      (fun i => hdiv _ (hmτ i))
      (fun i g hg => hR.derivFun_mem_indexZeroLocalization i (fun x hx => ?_) hg)
      (fun g hg i m => by simpa only [Fintype.card_fin] using hdual g (hbddA g hg) i m)
    rw [← ht] at hx
    refine hR.derivFun_mem_of_mem_adjoin i (fun y hy => le_indexZeroLocalization ?_)
      (fun y hy => hdiv _ (hmd i y hy)) hx
    rw [← ht]
    exact Algebra.subset_adjoin hy
  · exact (hmS s hs).2
  · exact (hmS s hs).1

end Singularity
