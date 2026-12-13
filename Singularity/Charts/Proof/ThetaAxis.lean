/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaStart
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.ThetaExpansion
import Singularity.Charts.Proof.CorankZeroTight
import Singularity.Charts.Proof.BallPointHensel

/-!
# The start family on the new variables and the exact axis clause

The start family `φ` of a formal flow `F` of `L` realizes `F` on the ring of a chart `C` of `L`, and fixes the new variables `u`. When `u` is a Gauss tuple over `L` with positive radii, `F` extends to the formal flow `F' = F.extendTuple` of `L(u)` that fixes `u`, with the radius of `F`. This file shows that `φ s` is the realization of `F'` at `s` on all of `L(u)`, for `|s| < r(F)` (item A1 of the axis clause of Statement C). The chart tower of Θ3 compares its axis values with these realizations.

A chart tower is exact on an axis when, along that coordinate axis, it is the realization of a formal flow at `σ b` for `|σ| < 1`. Then the coefficients of its expansions along the axis are those of the flow (by the identity principle in one variable), and when `|b| = r(F)` is positive and below the cap, the tower is expanding: some element of the chart ring is smaller than its tower value at every Gauss tuple of common radius near `ρ` (item A2 of the axis clause).

## Main statements

* `Charts.FormalFlow.ExtendsTo.realize_eq_realize`: an extension of a formal flow has the same realizations on the smaller field.
* `Charts.IsStartFamily.apply_eq_realize`: on `L`, `φ s` is the realization of `F` at `s`, for `|s| < r(F)`.
* `Charts.IsStartFamily.apply_eq_realize_extendTuple`: on `L(u)`, `φ s` is the realization of `F.extendTuple` at `s`, for `|s| < r(F)`.
* `Charts.ChartTowerθ.IsExactOnAxis`: the chart tower is the realization of a formal flow along a coordinate axis.
* `Charts.ChartTowerθ.axis_coeff_eq`: the coefficients of an expansion along an exact axis are those of the flow.
* `Charts.ChartTowerθ.isExpanding_of_isExactOnAxis`: a chart tower with expansions that is exact on an axis, with `|b| = r(F) > 0` below the cap, is expanding.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace FormalFlow

/-- An extension `F'` of a formal flow `F` has the realizations of `F` on the smaller field: `Q'_b(f) = Q_b(f)` for `f ∈ L`. -/
theorem ExtendsTo.realize_eq_realize {L L' : IntermediateField k Ω} {F : FormalFlow L}
    {F' : FormalFlow L'} (h : F.ExtendsTo F') (b : Ω) (f : L) :
    F'.realize b ⟨f, h.le f.2⟩ = F.realize b f := by
  have hterm : F'.realizeTerm b ⟨f, h.le f.2⟩ = F.realizeTerm b f := by
    funext e
    have he := h.seriesCoeff_eq f f.2 e
    rw [seriesCoeff, seriesCoeff, ofAmbient_of_mem (h.le f.2), ofAmbient_coe] at he
    rw [realizeTerm, realizeTerm, he]
  rw [realize, realize, hterm]

end FormalFlow

/-- On `L`, the start family is the realization of `F`: `φ s (f) = Q_s(f)` for `f ∈ L` and `|s| < r(F)`. Every `f ∈ L` is a quotient of two elements of the affine model of the chart, which lie in the ring of the chart, where `φ s` realizes `F`. -/
theorem IsStartFamily.apply_eq_realize
    {G : (Ω ≃+* Ω) → Prop} {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {d : ℕ}
    {u : Fin d → Ω} {j : ℕ} {T : Fin j → Ω} {C : Chart k κ} {F : FormalFlow L}
    {φ : Ω → (Ω ≃+* Ω)} {s₀ : Ω}
    (hφ : IsStartFamily G L a u T C F φ s₀)
    (hC : IsRegularLocalChart L C) {s : Ω} (hs : absVal s < F.radius) (f : L) :
    φ s f = F.realize s f := by
  obtain ⟨x, hx, y, hy, -, hxy⟩ := hC.model.2.2.1 f f.2
  have hxR : x ∈ C.ring := Monomialization.mem_localRing_of_mem hx
  have hyR : y ∈ C.ring := Monomialization.mem_localRing_of_mem hy
  set Q := F.realizeAlgHom le_rfl (FormalFlow.isBallRadius_of_lt_radius hs)
  have hfxy : f = ofAmbient L x / ofAmbient L y := by
    refine Subtype.ext ?_
    rw [IntermediateField.coe_div, ofAmbient_of_mem (hC.model.2.1 hx),
      ofAmbient_of_mem (hC.model.2.1 hy)]
    exact hxy
  have hQ : F.realize s f = Q (ofAmbient L x) / Q (ofAmbient L y) := by
    rw [← map_div₀, ← hfxy]
    rfl
  rw [hQ, hxy, map_div₀, hφ.act s hs.le x hxR, hφ.act s hs.le y hyR]
  rfl

/-- **The start family on the new variables** (item A1 of the axis clause of Statement C). Let `u` be a Gauss tuple over `L` (so algebraically independent when its radii are positive, `IsGaussTuple.algebraicIndependent`) and `F' = F.extendTuple` the extension of `F` to `L(u)` that fixes `u`. On `L(u)`, `φ s` is the realization of `F'` at `s`, for `|s| < r(F)`: both are ring maps of `L(u)`, they agree on `L` by `IsStartFamily.apply_eq_realize`, and both fix `u`. -/
theorem IsStartFamily.apply_eq_realize_extendTuple
    {G : (Ω ≃+* Ω) → Prop} {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {d : ℕ}
    {u : Fin d → Ω} {j : ℕ} {T : Fin j → Ω} {C : Chart k κ} {F : FormalFlow L}
    {φ : Ω → (Ω ≃+* Ω)} {s₀ : Ω}
    (hφ : IsStartFamily G L a u T C F φ s₀)
    (hC : IsRegularLocalChart L C) {c : Fin d → ℝ≥0} (hu : IsGaussTuple L u c)
    (hind : AlgebraicIndependent L u) {s : Ω} (hs : absVal s < F.radius) (f : adjoinTuple L u) :
    φ s f = (F.extendTuple hind).realize s f := by
  have hs' : absVal s < (F.extendTuple hind).radius := by
    rwa [FormalFlow.radius_eq_of_extendsTo_adjoinTuple hu (F.extendsTo_extendTuple hind)
      (F.extendTuple_fix hind)]
  have hγ : (φ s).toRingHom.comp (adjoinTuple L u).val.toRingHom =
      ((F.extendTuple hind).realizeAlgHom le_rfl
        (FormalFlow.isBallRadius_of_lt_radius hs')).toRingHom := by
    refine ringHom_ext_adjoinTuple hind (fun g => ?_) (fun i => ?_)
    · have hg : inclAdjoinTuple L u g = ⟨g, le_adjoinTuple L u g.2⟩ := Subtype.ext rfl
      have h' : (F.extendTuple hind).realize s (inclAdjoinTuple L u g) = F.realize s g := by
        rw [hg]
        exact (F.extendsTo_extendTuple _).realize_eq_realize s g
      exact (hφ.apply_eq_realize hC hs g).trans h'.symm
    · have h := F.extendTuple_fix hind i
      rw [ofAmbient_of_mem (mem_adjoinTuple L u i)] at h
      exact (hφ.fix_u s i).trans (FormalFlow.realize_of_map_eq_C _ s h).symm
  exact RingHom.congr_fun hγ f

/-! ## The identity principle and the axis coefficients -/

/-- **The identity principle in one variable.** If, for every `σ ≠ 0` with `|σ| < 1`, the finite sums of `Δ_m σ^m` tend to `0`, then every `Δ_m` is `0`. Choose `|σ| = c` with `-log c` off the countable set where two terms `|Δ_m| c^m` and `|Δ_{m'}| c^{m'}` with `m ≠ m'` can be equal; then a finite sum containing a nonzero term has a unique largest term and the absolute value of that term. -/
theorem eq_zero_of_tendsto_sum_pow {Δ : ℕ → Ω}
    (h : ∀ σ : Ω, σ ≠ 0 → absVal σ < 1 → ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset ℕ, ∀ M' ⊇ M,
      absVal (∑ m ∈ M', Δ m * σ ^ m) < ε) (m₀ : ℕ) : Δ m₀ = 0 := by
  by_contra hm₀
  set B : Set ℝ := ⋃ p : ℕ × ℕ,
    {x | p.1 ≠ p.2 ∧ (Δ p.1).order + p.1 * x = (Δ p.2).order + p.2 * x} with hBdef
  have hB : B.Countable := Set.countable_iUnion fun p => Set.Subsingleton.countable
    fun x₁ h₁ x₂ h₂ => by
      have hne : ((p.1 : ℝ) - p.2) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne h₁.1)
      have h₁' := h₁.2
      have h₂' := h₂.2
      refine mul_left_cancel₀ hne ?_
      linarith
  obtain ⟨c, hc0, hc1, hcB⟩ := exists_lt_lt_neg_log_not_mem hB zero_lt_one
  set σ : Ω := HahnSeries.single (-Real.log c) (1 : κ) with hσ
  have hσc : absVal σ = c := absVal_single_neg_log hc0
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hσc
    exact hc0.ne hσc
  set τ : ℕ → Ω := fun m => Δ m * σ ^ m with hτ
  have hτabs (m : ℕ) : absVal (τ m) = absVal (Δ m) * c ^ m := by
    rw [hτ, map_mul, map_pow, hσc]
  -- Two nonzero terms of equal absolute value have the same index.
  have hinj {m m' : ℕ} (hm : Δ m ≠ 0) (hm' : Δ m' ≠ 0)
      (heq : absVal (τ m) = absVal (τ m')) : m = m' := by
    by_contra hmm
    refine hcB (Set.mem_iUnion.2 ⟨(m, m'), show _ ∧ _ from ⟨hmm, ?_⟩⟩)
    rw [hτabs, hτabs, absVal_of_ne_zero hm, absVal_of_ne_zero hm'] at heq
    have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc0
    have h2 := congrArg (fun x : ℝ≥0 => Real.log (x : ℝ)) heq
    simp only [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_pos _).le] at h2
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hc' _).ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hc' _).ne', Real.log_exp, Real.log_exp,
      Real.log_pow, Real.log_pow] at h2
    dsimp only
    linarith
  have hτ₀ : 0 < absVal (τ m₀) := by
    rw [hτabs]
    exact mul_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hm₀)) (pow_pos hc0 _)
  obtain ⟨M, hM⟩ := h σ hσ0 (hσc.trans_lt hc1) _ hτ₀
  set M₁ := insert m₀ M
  obtain ⟨m', hm'M, hmax⟩ := Finset.exists_mem_eq_sup M₁ (Finset.insert_nonempty _ _)
    fun m => absVal (τ m)
  set μ := M₁.sup fun m => absVal (τ m) with hμ
  have hμ₀ : absVal (τ m₀) ≤ μ := Finset.le_sup (f := fun m => absVal (τ m)) (Finset.mem_insert_self _ _)
  have hμpos : 0 < μ := hτ₀.trans_le hμ₀
  have hm'0 : Δ m' ≠ 0 := by
    intro h0
    rw [hmax, hτabs, h0, map_zero, zero_mul] at hμpos
    exact lt_irrefl _ hμpos
  have hrest : absVal (∑ m ∈ M₁.erase m', τ m) < μ := by
    refine Valuation.map_sum_lt _ hμpos.ne' fun m hm => ?_
    have hle : absVal (τ m) ≤ μ := Finset.le_sup (f := fun m => absVal (τ m)) (Finset.mem_of_mem_erase hm)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hm0 : Δ m ≠ 0 := by
      intro h0
      rw [hτabs, h0, map_zero, zero_mul] at heq
      exact hμpos.ne heq
    exact Finset.ne_of_mem_erase hm (hinj hm0 hm'0 (heq.trans hmax))
  have hsum : absVal (∑ m ∈ M₁, τ m) = μ := by
    have hlt : absVal (∑ m ∈ M₁.erase m', τ m) < absVal (τ m') := hrest.trans_eq hmax
    rw [← Finset.add_sum_erase _ _ hm'M, Valuation.map_add_eq_of_lt_left _ hlt, ← hmax]
  have := hM M₁ (Finset.subset_insert _ _)
  rw [← hsum] at hμ₀
  exact absurd (hμ₀.trans_lt this) (lt_irrefl _)

namespace FormalFlow

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- On a ball of realization, the finite sums of the terms of the realization tend to the realization: for every `ε > 0` there is a finite set `M` such that every finite sum over `M' ⊇ M` is within `ε` of `Q_b(f)`. -/
theorem tendsto_sum_realizeTerm (F : FormalFlow L) {b : Ω} {ρ : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) (f : L) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ M : Finset ℕ, ∀ M' : Finset ℕ, M ⊆ M' →
      absVal (F.realize b f - ∑ m ∈ M', F.realizeTerm b f m) < ε := by
  classical
  have hf := F.absValTendsToZero_realizeTerm hb hρ f
  obtain ⟨N, hN⟩ := hf ε hε
  obtain ⟨ht, hsplit⟩ := hf.hsum_eq_sum_add N
  refine ⟨Finset.range N, fun M' hM' => ?_⟩
  have htail : absVal ht.family.hsum < ε := by
    refine absVal_hsum_lt _ hε fun e => ?_
    simp only [AbsValTendsToZero.family_apply]
    split_ifs with he
    · rwa [map_zero]
    · exact hN e (not_lt.1 he)
  have hrest : absVal (∑ m ∈ M' \ Finset.range N, F.realizeTerm b f m) < ε :=
    Valuation.map_sum_lt _ hε.ne' fun m hm =>
      hN m (not_lt.1 fun h => (Finset.mem_sdiff.1 hm).2 (Finset.mem_range.2 h))
  rw [realize_eq hf, hsplit, ← Finset.sum_sdiff hM']
  have heq : ∑ e ∈ Finset.range N, F.realizeTerm b f e + ht.family.hsum -
      (∑ m ∈ M' \ Finset.range N, F.realizeTerm b f m +
        ∑ m ∈ Finset.range N, F.realizeTerm b f m) =
      ht.family.hsum - ∑ m ∈ M' \ Finset.range N, F.realizeTerm b f m := by ring
  rw [heq]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt htail hrest)

/-- If a formal flow is not norm-nonincreasing at `c`, some element `g` of the ring of a regular local chart of `L` witnesses it: `|g| < |coeff_m α(g)| c^m` for some `m`. Every element of `L` is a quotient of two elements of the affine model, and the bound passes to quotients (`HasseSchmidtMap.coeff_mul_pow_le_of_mul_eq`). -/
theorem exists_mem_ring_lt_of_not_isNormNonincreasingAt (F : FormalFlow L) {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {c : ℝ≥0} (hc : ¬ IsNormNonincreasingAt L F.toAlgHom c) :
    ∃ g : L, (g : Ω) ∈ C.ring ∧ ∃ m : ℕ,
      absVal (g : Ω) < absVal ((PowerSeries.coeff m (F.toAlgHom g) : L) : Ω) * c ^ m := by
  by_contra! h
  refine hc ((F.isIsometricAt_iff c).1 fun f m => ?_)
  obtain ⟨x, hx, y, hy, hy0, hxy⟩ := hC.model.2.2.1 f f.2
  refine HasseSchmidtMap.coeff_mul_pow_le_of_mul_eq F.toHasseSchmidtMap
    (a := ⟨x, hC.model.2.1 hx⟩) (b := ⟨y, hC.model.2.1 hy⟩)
    (fun h0 => hy0 (congrArg Subtype.val h0)) ?_
    (fun m => h _ (Monomialization.mem_localRing_of_mem hx) m)
    (fun m => h _ (Monomialization.mem_localRing_of_mem hy) m) m
  apply Subtype.ext
  change y * (f : Ω) = x
  rw [hxy, mul_div_cancel₀ _ hy0]

end FormalFlow

/-- The monomials of `s = σ e_{i₀}`: `s^n` is `σ^{n_{i₀}}` when `n` is a multiple of `e_{i₀}`, and `0` otherwise. -/
theorem prod_single_pow {e : ℕ} (i₀ : Fin e) (σ : Ω) (n : Fin e → ℕ) :
    ∏ i, (Pi.single i₀ σ : Fin e → Ω) i ^ n i =
      if n = Pi.single i₀ (n i₀) then σ ^ n i₀ else 0 := by
  classical
  split_ifs with hn
  · rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [hn]; simp [Pi.single_eq_of_ne hi])
      (by simp), Pi.single_eq_same]
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ (Pi.single i₀ (n i₀) : Fin e → ℕ) i := by
      by_contra! h
      exact hn (funext h)
    have hii : i ≠ i₀ := by
      rintro rfl
      exact hi (by simp)
    rw [Pi.single_eq_of_ne hii] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Pi.single_eq_of_ne hii, zero_pow hi])

/-- A finite sum of terms `β_n s^n` at `s = σ e_{i₀}`, over a set that contains the multiples `m e_{i₀}` for `m ∈ M'` and otherwise only indices `n` with `n_{i₀} ∈ M'`, is the sum of `β_{m e_{i₀}} σ^m` over `M'`. -/
theorem sum_mul_prod_single_pow {e : ℕ} (β : (Fin e → ℕ) → Ω) (i₀ : Fin e) (σ : Ω)
    (M : Finset (Fin e → ℕ)) (M' : Finset ℕ) (hM' : M.image (fun n => n i₀) ⊆ M') :
    ∑ n ∈ M ∪ M'.image (Pi.single i₀), β n * ∏ i, (Pi.single i₀ σ : Fin e → Ω) i ^ n i =
      ∑ m ∈ M', β (Pi.single i₀ m) * σ ^ m := by
  classical
  have hsub : M'.image (Pi.single i₀) ⊆ M ∪ M'.image (Pi.single i₀) := fun x hx =>
    Finset.mem_union_right _ hx
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun x _ y _ h => by simpa using congrFun h i₀]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [prod_single_pow, Pi.single_eq_same, ite_eq_left rfl]
  · intro n hn hn'
    rw [prod_single_pow, ite_eq_right, mul_zero]
    intro h
    refine hn' (Finset.mem_image.2 ⟨n i₀, ?_, h.symm⟩)
    rcases Finset.mem_union.1 hn with hn | hn
    · exact hM' (Finset.mem_image_of_mem _ hn)
    · exact absurd hn hn'

variable {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {e : ℕ}
  {ϑ : ℝ≥0} {Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ)}

/-- **The exact axis clause.** Over the inclusion, along the coordinate axis `i₀`, the chart tower is the realization of the formal flow `F` of `L` at `σ b`, for every `|σ| < 1` and every `f ∈ L` in the Henselian chart ring. In route Θ, `L` is the field of the start datum, `F` is the extension of the start flow that fixes `u`, `i₀ = 0` and `b = u₀`. -/
def ChartTowerθ.IsExactOnAxis (T : ChartTowerθ L a ϑ Θ) (i₀ : Fin e) (F : FormalFlow L) (b : Ω) :
    Prop :=
  ∀ σ : Ω, absVal σ < 1 → ∀ (f : L) (h : (f : Ω) ∈ chartHenselSubring T.H.C a),
    T.eval (chartHenselSubring T.H.C' a).subtype (Pi.single i₀ σ) ⟨f, h⟩ = F.realize (σ * b) f

/-- **The axis coefficients.** If the chart tower is exact on the axis `i₀` with the flow `F` at `b`, `|b| ≤ r(F)` and `r(F) > 0`, then the coefficients `β` of an expansion of `f ∈ L` along the axis are those of the flow: `β_{m e_{i₀}} = coeff_m α(f) b^m`. Both sides give convergent sums at `σ e_{i₀}` with the same value for every `|σ| < 1`, so the identity principle applies. -/
theorem ChartTowerθ.axis_coeff_eq {T : ChartTowerθ L a ϑ Θ} {i₀ : Fin e} {F : FormalFlow L}
    {b : Ω} (hax : T.IsExactOnAxis i₀ F b) (hb : absVal b ≤ F.radius) (hr : 0 < F.radius)
    (f : L) (h : (f : Ω) ∈ chartHenselSubring T.H.C a) {β : (Fin e → ℕ) → Ω}
    (hβ : ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ T.ρ) → ∀ ε : ℝ≥0, 0 < ε →
      ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s ⟨f, h⟩ -
          ∑ n ∈ M', β n * ∏ i, s i ^ n i) < ε) (m : ℕ) :
    β (Pi.single i₀ m) = ((PowerSeries.coeff m (F.toAlgHom f) : L) : Ω) * b ^ m := by
  classical
  set Δ : ℕ → Ω := fun m =>
    β (Pi.single i₀ m) - ((PowerSeries.coeff m (F.toAlgHom f) : L) : Ω) * b ^ m with hΔ
  suffices Δ m = 0 from sub_eq_zero.1 this
  refine eq_zero_of_tendsto_sum_pow (fun σ _ hσ ε hε => ?_) m
  have hσb : absVal (σ * b) < F.radius := by
    rw [map_mul]
    calc absVal σ * absVal b ≤ absVal σ * F.radius := by gcongr
      _ < 1 * F.radius := mul_lt_mul_of_pos_right hσ hr
      _ = F.radius := one_mul _
  have hs : ∀ i, absVal ((Pi.single i₀ σ : Fin e → Ω) i) ≤ T.ρ := fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [Pi.single_eq_same]
      exact hσ.le.trans T.one_lt_ρ.le
    · rw [Pi.single_eq_of_ne hi, map_zero]
      exact zero_le
  obtain ⟨M₁, hM₁⟩ := hβ (Pi.single i₀ σ) hs ε hε
  obtain ⟨M₂, hM₂⟩ :=
    F.tendsto_sum_realizeTerm le_rfl (FormalFlow.isBallRadius_of_lt_radius hσb) f hε
  refine ⟨M₁.image (fun n => n i₀) ∪ M₂, fun M' hM' => ?_⟩
  have h1 := hM₁ (M₁ ∪ M'.image (Pi.single i₀)) fun x hx => Finset.mem_union_left _ hx
  rw [sum_mul_prod_single_pow β i₀ σ M₁ M' fun x hx => hM' (Finset.mem_union_left _ hx),
    hax σ hσ f h] at h1
  have h2 := hM₂ M' fun x hx => hM' (Finset.mem_union_right _ hx)
  have hsum : ∑ m ∈ M', Δ m * σ ^ m =
      (F.realize (σ * b) f - ∑ m ∈ M', F.realizeTerm (σ * b) f m) -
        (F.realize (σ * b) f - ∑ m ∈ M', β (Pi.single i₀ m) * σ ^ m) := by
    rw [Finset.sum_congr rfl fun m _ => show Δ m * σ ^ m =
      β (Pi.single i₀ m) * σ ^ m - F.realizeTerm (σ * b) f m by
        simp only [hΔ, FormalFlow.realizeTerm]; ring, Finset.sum_sub_distrib]
    ring
  rw [hsum]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt h2 h1)

/-- The chart tower is expanding: there are `ρ' ∈ (1, ρ)` and an element `f` of the ring of the chart such that, at every Gauss tuple `s` of common radius `t ∈ (ρ', ρ]` over `L(a)`, the tower value at `s` is larger than `f`. -/
def ChartTowerθ.IsExpanding (T : ChartTowerθ L a ϑ Θ) : Prop :=
  ∃ ρ' : ℝ≥0, 1 < ρ' ∧ ρ' < T.ρ ∧ ∃ f ∈ T.H.C.ring, ∀ (t : ℝ≥0) (s : Fin e → Ω), ρ' < t →
    t ≤ T.ρ → IsGaussTuple (adjoinTuple L a) s (fun _ => t) →
      ∀ h : f ∈ chartHenselSubring T.H.C a,
        absVal f < absVal (T.eval (chartHenselSubring T.H.C' a).subtype s ⟨f, h⟩)

/-- **Item A2 of the axis clause of Statement C.** A chart tower with expansions that is exact on an axis with a formal flow `F` at `b`, with `|b| = r(F) > 0` and `r(F)` below the cap, is expanding. Take `ρ' ∈ (1, ρ)` with `ρ' r(F)` below the cap. Then `F` is not norm-nonincreasing at `ρ' r(F)`, which an element `f` of the ring of the chart witnesses: `|f| < |coeff_m α(f)| (ρ' r(F))^m`. At a Gauss tuple of common radius `t > ρ'` the term of index `m e_{i₀}` of the expansion of `f` is `|coeff_m α(f)| r(F)^m t^m`, and the tower value is at least every term. -/
theorem ChartTowerθ.isExpanding_of_isExactOnAxis {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion)
    {i₀ : Fin e} {F : FormalFlow L} {b : Ω} (hax : T.IsExactOnAxis i₀ F b)
    (hb : absVal b = F.radius) (hr : 0 < F.radius) (hrc : F.radius < F.cap) : T.IsExpanding := by
  classical
  have hcr : 1 < F.cap / F.radius := (one_lt_div hr).2 hrc
  obtain ⟨ρ', h1ρ', hρ'⟩ := exists_between (lt_min T.one_lt_ρ hcr)
  have hρ'ρ : ρ' < T.ρ := hρ'.trans_le (min_le_left _ _)
  have hρ'c : ρ' * F.radius < F.cap := (lt_div_iff₀ hr).1 (hρ'.trans_le (min_le_right _ _))
  have hnot : ¬ IsNormNonincreasingAt L F.toAlgHom (ρ' * F.radius) := fun hN =>
    (lt_mul_of_one_lt_left hr h1ρ').not_ge ((F.isNormNonincreasingAt_iff hρ'c.le).1 hN)
  obtain ⟨g, hgC, m, hm⟩ :=
    F.exists_mem_ring_lt_of_not_isNormNonincreasingAt T.H.chart.toIsRegularLocalChart hnot
  refine ⟨ρ', h1ρ', hρ'ρ, (g : Ω), hgC, fun t s hρ't htρ hs hg => ?_⟩
  obtain ⟨β, -, hcl, hsum⟩ := hT ⟨g, hg⟩
  have hsρ : ∀ i, absVal (s i) ≤ T.ρ := fun i => (hs.absVal_eq i).trans_le htρ
  have hterm := (hs.absVal_of_tendsto_sum hcl (hsum s hsρ)).1 (Pi.single i₀ m)
  rw [ChartTowerθ.axis_coeff_eq hax hb.le hr g hg hsum m, map_mul, map_pow, hb] at hterm
  simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true] at hterm
  calc absVal (g : Ω)
      < absVal ((PowerSeries.coeff m (F.toAlgHom g) : L) : Ω) * (ρ' * F.radius) ^ m := hm
    _ ≤ absVal ((PowerSeries.coeff m (F.toAlgHom g) : L) : Ω) * F.radius ^ m * t ^ m := by
        rw [mul_assoc, ← mul_pow, mul_comm F.radius t]
        gcongr
    _ ≤ _ := hterm

end Singularity.Charts
