/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaAxis
import Singularity.Charts.Proof.CoordinateWitness

/-!
# The expanding clause from the inner axis

On the split tower of Θ3 the tower value is a Laurent series in `s` beyond the closed unit polydisc
(`ChartTowerθ.HasLaurentExpansion`). This file shows that the tower is expanding (item Θ4-c of
Statement C) from data on the inner part of an axis, in the coefficient form.

Fix `1 < ρ' < ρ` with `ρ' r(F)` below the cap. Then `F` is not norm-nonincreasing at `ρ' r(F)`, and
an element `g` of the ring of the start chart witnesses it: `|g| < |coeff_m α(g)| (ρ' |b|)^m`, with
`|b| = r(F)`. At a Gauss element `σ` of radius `t₁ < 1`, the inner axis value `h = Σ_n β_n σ^n` is
within `ϑ₀ |g|` of the realization `Q_{σ b}(g) = Σ_n coeff_n α(g) b^n σ^n`, so the Gauss property
gives `|β_m - coeff_m α(g) b^m| t₁^m ≤ ϑ₀ |g|`; when `ϑ₀ ρ'^m ≤ t₁^m` this is below
`|coeff_m α(g) b^m|`, and `|β_m| ρ'^m > |g|`. The seam carries `β_m` to the Laurent coefficient of
`g` at `m e_{i₀}`, and at a Gauss tuple of common radius `t ∈ (ρ', ρ]` that term bounds the tower
value from below by `|β_m| t^m > |g|`.

Nearness at the outer points `1 < |σ| ≤ ρ` relative to `|g|` does not follow from the inner data,
so the argument passes through the coefficient `β_m` rather than through values on the outer axis.

The margin `ϑ₀ ρ'^m ≤ t₁^m` and the membership of the witness in the ring of the chart of the
tower are hypotheses here; they are to be discharged by clauses of the producers (open).

## Main statements

* `Charts.prod_single_zpow`, `Charts.mul_prod_single_zpow_eq`: the Laurent monomials at a point
  `σ e_{i₀}` of an axis.
* `Charts.FormalFlow.exists_witness_of_lt_cap`: the witness in the start chart.
* `Charts.IsGaussTuple.absVal_mul_pow_le_of_tendsto`: the terms of a convergent power series at a
  Gauss element are bounded by its value.
* `Charts.FormalFlow.absVal_lt_mul_of_innerAxis`: the coefficient `β_m` of the inner axis value.
* `Charts.ChartTowerθ.isExpanding_of_seam`: one Laurent coefficient with `|g| < |c| ρ'^m` makes the
  tower expanding.
* `Charts.ChartTowerθ.isExpanding_of_innerAxis`: item Θ4-c from the inner axis and the seam.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ## Laurent monomials on an axis -/

/-- The Laurent monomials of `σ e_{i₀}`: `(σ e_{i₀})^n` is `σ^{n_{i₀}}` when `n` is a multiple of
`e_{i₀}`, and `0` otherwise, since `0^m = 0` for `m ≠ 0`. -/
theorem prod_single_zpow {e : ℕ} (i₀ : Fin e) (σ : Ω) (n : Fin e → ℤ) :
    ∏ i, (Pi.single i₀ σ : Fin e → Ω) i ^ n i =
      if n = Pi.single i₀ (n i₀) then σ ^ n i₀ else 0 := by
  classical
  split_ifs with hn
  · rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [hn]; simp [Pi.single_eq_of_ne hi])
      (by simp), Pi.single_eq_same]
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ (Pi.single i₀ (n i₀) : Fin e → ℤ) i := by
      by_contra! h
      exact hn (funext h)
    have hii : i ≠ i₀ := by
      rintro rfl
      exact hi (by simp)
    rw [Pi.single_eq_of_ne hii] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [Pi.single_eq_of_ne hii, zero_zpow _ hi])

/-- A term `β_n (σ e_{i₀})^n` with `σ = s_{i₀}` is the term of index `n` at `s` of the series with
the coefficients of `β` on the multiples of `e_{i₀}` and `0` elsewhere. -/
theorem mul_prod_single_zpow_eq {e : ℕ} (i₀ : Fin e) (s : Fin e → Ω) (β : (Fin e → ℤ) → Ω)
    (n : Fin e → ℤ) :
    β n * ∏ i, (Pi.single i₀ (s i₀) : Fin e → Ω) i ^ n i =
      (if n = Pi.single i₀ (n i₀) then β n else 0) * ∏ i, s i ^ n i := by
  classical
  rw [prod_single_zpow]
  split_ifs with hn
  · rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [hn, Pi.single_eq_of_ne hi, zpow_zero])
      (by simp)]
  · rw [mul_zero, zero_mul]

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-! ## The witness and the inner axis -/

/-- **The witness in the start chart.** Let `r(F) > 0` and `1 < ρ'` with `ρ' r(F)` below the cap.
Then `F` is not norm-nonincreasing at `ρ' r(F)`, and an element `g` of the ring of the regular
local chart `C` witnesses it: `|g| < |coeff_m α(g)| (ρ' r(F))^m`. Taken in the chart of the start
data, `g`, `m` and `α(g)` depend only on `F`, `C` and `ρ'`, not on the chart of a tower. -/
theorem FormalFlow.exists_witness_of_lt_cap (F : FormalFlow L) {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (hr : 0 < F.radius) {ρ' : ℝ≥0} (h1ρ' : 1 < ρ')
    (hρ'c : ρ' * F.radius < F.cap) :
    ∃ g : L, (g : Ω) ∈ C.ring ∧ ∃ m : ℕ,
      absVal (g : Ω) < absVal ((PowerSeries.coeff m (F.toAlgHom g) : L) : Ω) *
        (ρ' * F.radius) ^ m :=
  F.exists_mem_ring_lt_of_not_isNormNonincreasingAt hC fun hN =>
    (lt_mul_of_one_lt_left hr h1ρ').not_ge ((F.isNormNonincreasingAt_iff hρ'c.le).1 hN)

/-- **Convergent power series at a Gauss element.** Let `σ` be Gauss of radius `t` over `K`, let
each `γ_m` be a limit of elements of `K`, and let `v` be the limit of the finite sums
`Σ_{m ∈ M} γ_m σ^m`. Then `|γ_m| t^m ≤ |v|` for every `m`. -/
theorem IsGaussTuple.absVal_mul_pow_le_of_tendsto {K : IntermediateField k Ω} {σ : Ω}
    {t : ℝ≥0} (hσ : IsGaussTuple K (fun _ : Fin 1 => σ) fun _ => t) {γ : ℕ → Ω}
    (hγ : ∀ m, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ K, absVal (γ m - y) < ε) {v : Ω}
    (hv : ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset ℕ, ∀ M' : Finset ℕ, M ⊆ M' →
      absVal (v - ∑ m ∈ M', γ m * σ ^ m) < ε) (m : ℕ) :
    absVal (γ m) * t ^ m ≤ absVal v := by
  classical
  have hinj : ∀ M' : Finset (Fin 1 → ℕ), Set.InjOn (fun n : Fin 1 → ℕ => n 0) M' :=
    fun _ x _ y _ h => funext fun i => by rwa [Subsingleton.elim i 0]
  have h := (hσ.absVal_of_tendsto_sum (b := fun n => γ (n 0)) (fun n => hγ (n 0)) (v := v)
    fun ε hε => ?_).1 fun _ => m
  · simpa using h
  obtain ⟨M, hM⟩ := hv ε hε
  refine ⟨M.image fun m _ => m, fun M' hM' => ?_⟩
  have h := hM (M'.image fun n => n 0) fun x hx =>
    Finset.mem_image.2 ⟨fun _ => x, hM' (Finset.mem_image_of_mem _ hx), rfl⟩
  rw [Finset.sum_image (hinj M')] at h
  simpa only [Fin.prod_univ_one] using h

/-- **The coefficient on the inner axis.** Let `b ∈ L` with `|b| ≤ r(F)`, `r(F) > 0`, and let
`|g| < |coeff_m α(g)| (ρ' |b|)^m`. Let `σ` be Gauss of radius `t₁ ∈ (0, 1)` over a
field `K ⊇ L`, and let `h = Σ_n β_n σ^n` with coefficients that are limits of elements of `K`. If
`|h - Q_{σ b}(g)| ≤ ϑ₀ |g|` with `ϑ₀ ρ'^m ≤ t₁^m`, then `|g| < |β_m| ρ'^m`. The difference
`h - Q_{σ b}(g)` is the power series with coefficients `β_n - coeff_n α(g) b^n` at `σ`, so
`|β_m - coeff_m α(g) b^m| t₁^m ≤ ϑ₀ |g|`, which is below `|coeff_m α(g) b^m| t₁^m`; hence
`|β_m| = |coeff_m α(g) b^m|`. -/
theorem FormalFlow.absVal_lt_mul_of_innerAxis (F : FormalFlow L) {K : IntermediateField k Ω}
    (hLK : L ≤ K) {b : Ω} (hbL : b ∈ L) (hb : absVal b ≤ F.radius) (hr : 0 < F.radius)
    {ρ' : ℝ≥0} {g : L} {m : ℕ}
    (hm : absVal (g : Ω) <
      absVal ((PowerSeries.coeff m (F.toAlgHom g) : L) : Ω) * (ρ' * absVal b) ^ m)
    {t₁ : ℝ≥0} (ht₀ : 0 < t₁) (ht₁ : t₁ < 1) {σ : Ω}
    (hσ : IsGaussTuple K (fun _ : Fin 1 => σ) fun _ => t₁) {β : ℕ → Ω}
    (hβ : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ K, absVal (β n - y) < ε) {h : Ω}
    (hh : ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset ℕ, ∀ M' : Finset ℕ, M ⊆ M' →
      absVal (h - ∑ n ∈ M', β n * σ ^ n) < ε) {ϑ₀ : ℝ≥0}
    (hnear : absVal (h - F.realize (σ * b) g) ≤ ϑ₀ * absVal (g : Ω))
    (hϑ₀ : ϑ₀ * ρ' ^ m ≤ t₁ ^ m) :
    absVal (g : Ω) < absVal (β m) * ρ' ^ m := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Ω,
      ∀ n, w n = ((PowerSeries.coeff n (F.toAlgHom g) : L) : Ω) * b ^ n :=
    ⟨_, fun _ => rfl⟩
  have hwK (n : ℕ) : w n ∈ K := by
    rw [hw]
    exact K.mul_mem (hLK (PowerSeries.coeff n (F.toAlgHom g)).2) (K.pow_mem (hLK hbL) n)
  have hγ (n : ℕ) (ε : ℝ≥0) (hε : 0 < ε) : ∃ y ∈ K, absVal (β n - w n - y) < ε := by
    obtain ⟨y, hyK, hy⟩ := hβ n ε hε
    exact ⟨y - w n, K.sub_mem hyK (hwK n), by rwa [show β n - w n - (y - w n) = β n - y by ring]⟩
  have hσb : absVal (σ * b) < F.radius := by
    rw [map_mul, hσ.absVal_eq 0]
    calc t₁ * absVal b ≤ t₁ * F.radius := by gcongr
      _ < 1 * F.radius := mul_lt_mul_of_pos_right ht₁ hr
      _ = F.radius := one_mul _
  have hconv (ε : ℝ≥0) (hε : 0 < ε) : ∃ M : Finset ℕ, ∀ M' : Finset ℕ, M ⊆ M' →
      absVal (h - F.realize (σ * b) g - ∑ n ∈ M', (β n - w n) * σ ^ n) < ε := by
    obtain ⟨M₁, hM₁⟩ := hh ε hε
    obtain ⟨M₂, hM₂⟩ :=
      F.tendsto_sum_realizeTerm le_rfl (FormalFlow.isBallRadius_of_lt_radius hσb) g hε
    refine ⟨M₁ ∪ M₂, fun M' hM' => ?_⟩
    have hsum : h - F.realize (σ * b) g - ∑ n ∈ M', (β n - w n) * σ ^ n =
        (h - ∑ n ∈ M', β n * σ ^ n) -
          (F.realize (σ * b) g - ∑ n ∈ M', F.realizeTerm (σ * b) g n) := by
      rw [Finset.sum_congr rfl fun n _ => show (β n - w n) * σ ^ n =
        β n * σ ^ n - F.realizeTerm (σ * b) g n by
          rw [hw, FormalFlow.realizeTerm]; ring, Finset.sum_sub_distrib]
      ring
    rw [hsum]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt
      (hM₁ M' fun x hx => hM' (Finset.mem_union_left _ hx))
      (hM₂ M' fun x hx => hM' (Finset.mem_union_right _ hx)))
  have hle : absVal (β m - w m) * t₁ ^ m ≤ ϑ₀ * absVal (g : Ω) :=
    (hσ.absVal_mul_pow_le_of_tendsto (γ := fun n => β n - w n) hγ hconv m).trans hnear
  have hm' : absVal (g : Ω) < absVal (w m) * ρ' ^ m := by
    rw [hw, map_mul, map_pow]
    calc absVal (g : Ω) < _ := hm
      _ = _ := by ring
  have hγw : absVal (β m - w m) < absVal (w m) := by
    refine lt_of_mul_lt_mul_right ?_ (zero_le : (0 : ℝ≥0) ≤ t₁ ^ m * ρ' ^ m)
    calc absVal (β m - w m) * (t₁ ^ m * ρ' ^ m)
        = absVal (β m - w m) * t₁ ^ m * ρ' ^ m := by ring
      _ ≤ ϑ₀ * absVal (g : Ω) * ρ' ^ m := mul_le_mul_of_nonneg_right hle zero_le
      _ = ϑ₀ * ρ' ^ m * absVal (g : Ω) := by ring
      _ ≤ t₁ ^ m * absVal (g : Ω) := mul_le_mul_of_nonneg_right hϑ₀ zero_le
      _ < t₁ ^ m * (absVal (w m) * ρ' ^ m) := mul_lt_mul_of_pos_left hm' (pow_pos ht₀ m)
      _ = absVal (w m) * (t₁ ^ m * ρ' ^ m) := by ring
  have hβw : absVal (β m) = absVal (w m) := by
    rw [show β m = w m + (β m - w m) by ring, Valuation.map_add_eq_of_lt_left _ hγw]
  rw [hβw]
  exact hm'

/-! ## The expanding clause -/

variable {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ)}

/-- **The growth from one Laurent coefficient.** Let the chart tower have a Laurent expansion, let
`1 < ρ' < ρ`, and let `g` lie in the ring of the chart. If every family of Laurent coefficients of
`g` (limits of elements of `L(a)` whose sums converge to the tower at the Gauss tuples of common
radius in `(1, ρ]`) has the coefficient `c` at `m e_{i₀}`, and `|g| < |c| ρ'^m`, then the tower is
expanding: at a Gauss tuple of common radius `t ∈ (ρ', ρ]` the tower value is at least
`|c| t^m > |g|`. -/
theorem ChartTowerθ.isExpanding_of_seam {T : ChartTowerθ L a ϑ Θ} (hT : T.HasLaurentExpansion)
    {ρ' : ℝ≥0} (h1ρ' : 1 < ρ') (hρ'ρ : ρ' < T.ρ) {g : Ω} (hgC : g ∈ T.H.C.ring) (i₀ : Fin e)
    (m : ℕ) {c : Ω} (hc : absVal g < absVal c * ρ' ^ m)
    (hseam : ∀ (hg : g ∈ chartHenselSubring T.H.C a) (b : (Fin e → ℤ) → Ω),
      (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ adjoinTuple L a, absVal (b n - y) < ε) →
      (∀ t : ℝ≥0, 1 < t → t ≤ T.ρ → ∀ s : Fin e → Ω,
        IsGaussTuple (adjoinTuple L a) s (fun _ => t) →
        ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
          absVal (T.eval (chartHenselSubring T.H.C' a).subtype s ⟨g, hg⟩ -
            ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε) →
      b (Pi.single i₀ (m : ℤ)) = c) :
    T.IsExpanding := by
  classical
  refine ⟨ρ', h1ρ', hρ'ρ, g, hgC, fun t s hρ't htρ hs hg => ?_⟩
  have ht1 : 1 < t := h1ρ'.trans hρ't
  obtain ⟨b, -, hcl, hsum, -⟩ := hT ⟨g, hg⟩
  have hterm := (hs.absVal_of_tendsto_laurentSum (zero_lt_one.trans ht1).ne' hcl
    (hsum t ht1 htρ s hs)).1 (Pi.single i₀ (m : ℤ))
  rw [hseam hg b hcl hsum] at hterm
  simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, zpow_natCast] at hterm
  calc absVal g < absVal c * ρ' ^ m := hc
    _ ≤ absVal c * t ^ m := by gcongr
    _ ≤ _ := hterm

/-- **Item Θ4-c of the axis clause of Statement C, from the inner axis.** Let the chart tower have
a Laurent expansion, `b ∈ L` with `|b| ≤ r(F)`, `r(F) > 0`, `1 < ρ' < ρ`, and let `g` lie in the
ring of the chart with `|g| < |coeff_m α(g)| (ρ' |b|)^m`
(`FormalFlow.exists_witness_of_lt_cap`). Let `σ` be Gauss of radius `t₁ ∈ (0, 1)` over a field
`K ⊇ L`, and let `h = Σ_n β_n σ^n`, with `β_n` limits of elements of `K`, be within `ϑ₀ |g|` of
`Q_{σ b}(g)`, with `ϑ₀ ρ'^m ≤ t₁^m`: in route Θ, `h` is the inner axis value at `σ e_{i₀}`, and
the bound comes from the formulas and the normal action. If the seam gives the coefficient
`β_m` at `m e_{i₀}` to every family of Laurent coefficients of `g`, then the tower is expanding. -/
theorem ChartTowerθ.isExpanding_of_innerAxis {T : ChartTowerθ L a ϑ Θ}
    (hT : T.HasLaurentExpansion) (i₀ : Fin e) (F : FormalFlow L) {K : IntermediateField k Ω}
    (hLK : L ≤ K) {b : Ω} (hbL : b ∈ L) (hb : absVal b ≤ F.radius) (hr : 0 < F.radius)
    {ρ' : ℝ≥0} (h1ρ' : 1 < ρ') (hρ'ρ : ρ' < T.ρ) {g : L} (hgC : (g : Ω) ∈ T.H.C.ring) {m : ℕ}
    (hm : absVal (g : Ω) <
      absVal ((PowerSeries.coeff m (F.toAlgHom g) : L) : Ω) * (ρ' * absVal b) ^ m)
    {t₁ : ℝ≥0} (ht₀ : 0 < t₁) (ht₁ : t₁ < 1) {σ : Ω}
    (hσ : IsGaussTuple K (fun _ : Fin 1 => σ) fun _ => t₁) {β : ℕ → Ω}
    (hβ : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ K, absVal (β n - y) < ε) {h : Ω}
    (hh : ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset ℕ, ∀ M' : Finset ℕ, M ⊆ M' →
      absVal (h - ∑ n ∈ M', β n * σ ^ n) < ε) {ϑ₀ : ℝ≥0}
    (hnear : absVal (h - F.realize (σ * b) g) ≤ ϑ₀ * absVal (g : Ω))
    (hϑ₀ : ϑ₀ * ρ' ^ m ≤ t₁ ^ m)
    (hseam : ∀ (hg : (g : Ω) ∈ chartHenselSubring T.H.C a) (b' : (Fin e → ℤ) → Ω),
      (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ adjoinTuple L a, absVal (b' n - y) < ε) →
      (∀ t : ℝ≥0, 1 < t → t ≤ T.ρ → ∀ s : Fin e → Ω,
        IsGaussTuple (adjoinTuple L a) s (fun _ => t) →
        ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
          absVal (T.eval (chartHenselSubring T.H.C' a).subtype s ⟨g, hg⟩ -
            ∑ n ∈ M', b' n * ∏ i, s i ^ n i) < ε) →
      b' (Pi.single i₀ (m : ℤ)) = β m) :
    T.IsExpanding :=
  T.isExpanding_of_seam hT h1ρ' hρ'ρ hgC i₀ m
    (F.absVal_lt_mul_of_innerAxis hLK hbL hb hr hm ht₀ ht₁ hσ hβ hh
      hnear hϑ₀) hseam

end Singularity.Charts
