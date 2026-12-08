/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.ArtinSchreier
import Singularity.Flows.Radius
import Singularity.Flows.Taylor
import Singularity.Valuation.Temkin.ArtinSchreierRamified

/-!
# Artin-Schreier lifts of exact translations

This file proves part (a) of Proposition 19.3.1 of Volume 10, the parts of (b) on (F1), (F3), (F4) and iterativity, and the first criterion of (c). Let `K` be a field of characteristic `p` with a rank one valuation `v`, written multiplicatively as an absolute value, let `θ` be a Hasse-Schmidt map of `K` and let `L = K[Z]/(Z^p - Z - h)` with `Z^p - Z - h` irreducible, `z` the class of `Z`. Let `w` be a valuation of `L` extending `v`. Assume `θ(h) = h - λ t + λ^p t^p` with `λ ∈ K`, so that the extension `Θ` of `θ` to `L` of Proposition 18.5.4 sends `z` to `z + λ t`, and that the powers of `z` are orthogonal:

  `|∑_{j < p} g_j z^j| = max_j |g_j| |z|^j` for all `g_0, ..., g_{p-1} ∈ K`.

Then:

* (a) if `λ ≠ 0`, the radius of `Θ` is `min(r(θ), |z| / |λ|)`;
* (b) for `Λ > 0` with `|λ| Λ < |z|`, conditions (F1), (F3) and (F4) at `Λ` pass from `θ` to `Θ`; and if `θ` is iterative and `θ(λ) = λ`, then `Θ` is iterative.

* (c) if `|h| > 1` and `|h|` is not the `p`-th power of a value of `K`, the powers of `z` are orthogonal and `|z|^p = |h|`.

The other two statements of (c), for `|h| ≤ 1` and for `e(w/v) = f(w/v) = 1`, and the parts of (b) on (F2) and (F5) are not in this file. The proposition concerns the defectless case: by (c), the orthogonality forces `e(w/v) = p` or `f(w/v) = p`.

The proof is the book's. Every element of `L` is `G = ∑_{j < p} g_j z^j`, and `Θ(G) = ∑_j θ(g_j) (z + λ t)^j`. At a radius `Λ` with `|λ| Λ ≤ |z|`, each coefficient of `t^n` in `z + λ t` has size at most `|z| Λ^{-n}`, so each coefficient of `t^m` in a term has size at most `|g_j| |z|^j Λ^{-m}`, and the orthogonality says the largest of the numbers `|g_j| |z|^j` is `|G|`. The bounds are kept coefficientwise, through the ultrametric inequality: if `|F_n| Λ^n ≤ c` and `|F'_n| Λ^n ≤ c'` for all `n`, then `|(F F')_n| Λ^n ≤ c c'`, with strict inequality for `n ≥ 1` when both bounds are strict for `n ≥ 1`. For (F4), a series whose terms `|F_n| Λ^n` tend to `0` keeps this property after multiplication by a polynomial. For iterativity, the two ring maps `Θ^{(t)} ∘ Θ^{(s)}` and `Θ^{(s + t)}` from `L` to `L[[s, t]]` agree on `K` because `θ` is iterative, and on `z`, where both give `z + λ (s + t)` because `θ(λ) = λ`.

## Main results

* `Singularity.HasseSchmidtMap.exists_eq_sum_root`: every element of `L` is `∑_{j < p} g_j z^j`.
* `Singularity.HasseSchmidtMap.isIsometricAt_artinSchreierExtend`: if `|θ_m g| Λ^m ≤ |g|` for all `g`, `m` and `|λ| Λ ≤ |z|`, then the same holds for `Θ`.
* `Singularity.HasseSchmidtMap.radius_artinSchreierExtend`: Proposition 19.3.1(a), `r(Θ) = min(r(θ), |z| / |λ|)`.
* `Singularity.HasseSchmidtMap.artinSchreierExtend_lt`, `Singularity.HasseSchmidtMap.artinSchreierExtend_sharp`, `Singularity.HasseSchmidtMap.artinSchreierExtend_tendsto`: Proposition 19.3.1(b), conditions (F1), (F3) and (F4) pass from `θ` to `Θ`.
* `Singularity.HasseSchmidtMap.isIterative_artinSchreierExtend`: Proposition 19.3.1(b), `Θ` is iterative if `θ` is and `θ(λ) = λ`.
* `Singularity.HasseSchmidtMap.orthogonal_of_one_lt`: Proposition 19.3.1(c), the first criterion for the orthogonality.
-/

open PowerSeries NNReal ENNReal Filter Topology

noncomputable section

namespace Singularity

section Bounds

variable {R : Type*} [Field R] (w : Valuation R ℝ≥0) {Λ : ℝ≥0}

/-- If every `|a_i| μ` is at most `c`, so is `|∑_i a_i| μ`, by the ultrametric inequality. -/
private theorem map_sum_mul_le {ι : Type*} {s : Finset ι} {a : ι → R} {c μ : ℝ≥0}
    (h : ∀ i ∈ s, w (a i) * μ ≤ c) : w (∑ i ∈ s, a i) * μ ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup s hs fun i => w (a i)
  refine (mul_le_mul_of_nonneg_right ?_ zero_le).trans (h i hi)
  rw [← hmax]
  exact w.map_sum_le fun j hj => Finset.le_sup (f := fun i => w (a i)) hj

/-- If every `|a_i| μ` is less than `c > 0`, so is `|∑_i a_i| μ`. -/
private theorem map_sum_mul_lt {ι : Type*} {s : Finset ι} {a : ι → R} {c μ : ℝ≥0} (hc : 0 < c)
    (h : ∀ i ∈ s, w (a i) * μ < c) : w (∑ i ∈ s, a i) * μ < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup s hs fun i => w (a i)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ zero_le) (h i hi)
  rw [← hmax]
  exact w.map_sum_le fun j hj => Finset.le_sup (f := fun i => w (a i)) hj

/-- If `|F_n| Λ^n ≤ c` and `|F'_n| Λ^n ≤ c'` for all `n`, then `|(F F')_n| Λ^n ≤ c c'`. -/
private theorem coeff_mul_le {F F' : R⟦X⟧} {c c' : ℝ≥0} (hF : ∀ n, w (coeff n F) * Λ ^ n ≤ c)
    (hF' : ∀ n, w (coeff n F') * Λ ^ n ≤ c') (n : ℕ) :
    w (coeff n (F * F')) * Λ ^ n ≤ c * c' := by
  rw [coeff_mul]
  refine map_sum_mul_le w fun q hq => ?_
  rw [map_mul, ← Finset.mem_antidiagonal.1 hq, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hF _) (hF' _) zero_le zero_le

/-- If moreover the bounds are strict for `n ≥ 1` and `c, c' > 0`, then `|(F F')_n| Λ^n < c c'` for `n ≥ 1`. -/
private theorem coeff_mul_lt {F F' : R⟦X⟧} {c c' : ℝ≥0} (hc : 0 < c) (hc' : 0 < c')
    (hF : ∀ n, w (coeff n F) * Λ ^ n ≤ c) (hF' : ∀ n, w (coeff n F') * Λ ^ n ≤ c')
    (sF : ∀ n, 0 < n → w (coeff n F) * Λ ^ n < c) (sF' : ∀ n, 0 < n → w (coeff n F') * Λ ^ n < c')
    {n : ℕ} (hn : 0 < n) : w (coeff n (F * F')) * Λ ^ n < c * c' := by
  rw [coeff_mul]
  refine map_sum_mul_lt w (mul_pos hc hc') fun q hq => ?_
  have hq' := Finset.mem_antidiagonal.1 hq
  rw [map_mul, ← hq', pow_add, mul_mul_mul_comm]
  rcases Nat.eq_zero_or_pos q.1 with h1 | h1
  · exact (mul_le_mul_of_nonneg_right (hF _) zero_le).trans_lt
      (mul_lt_mul_of_pos_left (sF' _ (by omega)) hc)
  · exact (mul_le_mul_of_nonneg_left (hF' _) zero_le).trans_lt
      (mul_lt_mul_of_pos_right (sF _ h1) hc')

/-- If `|F_n| Λ^n ≤ c` for all `n`, then `|(F^j)_n| Λ^n ≤ c^j`. -/
private theorem coeff_pow_le {F : R⟦X⟧} {c : ℝ≥0} (hF : ∀ n, w (coeff n F) * Λ ^ n ≤ c) (j n : ℕ) :
    w (coeff n (F ^ j)) * Λ ^ n ≤ c ^ j := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · simp [h]
    · simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_le w ih hF n

/-- If moreover `|F_n| Λ^n < c` for `n ≥ 1` and `c > 0`, then `|(F^j)_n| Λ^n < c^j` for `n ≥ 1`. -/
private theorem coeff_pow_lt {F : R⟦X⟧} {c : ℝ≥0} (hc : 0 < c) (hF : ∀ n, w (coeff n F) * Λ ^ n ≤ c)
    (sF : ∀ n, 0 < n → w (coeff n F) * Λ ^ n < c) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    w (coeff n (F ^ j)) * Λ ^ n < c ^ j := by
  induction j generalizing n with
  | zero => simp [coeff_one, hn.ne']
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_lt w (pow_pos hc j) hc (coeff_pow_le w hF j) hF (fun _ hm => ih hm) sF hn

/-- The coefficients of the translation `z + c t` satisfy `|·| Λ^n ≤ |z|` when `|c| Λ ≤ |z|`. -/
private theorem coeff_translation_le {z c : R} (h : w c * Λ ≤ w z) (n : ℕ) :
    w (coeff n (C z + C c * X)) * Λ ^ n ≤ w z := by
  rcases n with _ | _ | n <;> simp [coeff_X, h]

/-- The coefficients of `t^n`, `n ≥ 1`, of `z + c t` satisfy `|·| Λ^n < |z|` when `|c| Λ < |z|`. -/
private theorem coeff_translation_lt {z c : R} (h : w c * Λ < w z) {n : ℕ} (hn : 0 < n) :
    w (coeff n (C z + C c * X)) * Λ ^ n < w z := by
  rcases n with _ | _ | n
  · exact absurd hn (lt_irrefl 0)
  · simpa [coeff_X] using h
  · simpa [coeff_X] using lt_of_le_of_lt zero_le h

/-- If the terms `|F_n| Λ^n` and `|F'_n| Λ^n` tend to `0`, so do the terms of `F + F'`. -/
private theorem tendsto_coeff_add {F F' : R⟦X⟧}
    (hF : Tendsto (fun n => w (coeff n F) * Λ ^ n) atTop (𝓝 0))
    (hF' : Tendsto (fun n => w (coeff n F') * Λ ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => w (coeff n (F + F')) * Λ ^ n) atTop (𝓝 0) := by
  have h := hF.max hF'
  rw [max_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  dsimp only
  rw [map_add, ← max_mul_of_nonneg _ _ zero_le]
  exact mul_le_mul_of_nonneg_right (w.map_add _ _) zero_le

/-- If the terms `|F_n| Λ^n` tend to `0`, so do the terms of `F P` for a polynomial `P`. -/
private theorem tendsto_coeff_mul_polynomial {F : R⟦X⟧}
    (hF : Tendsto (fun n => w (coeff n F) * Λ ^ n) atTop (𝓝 0)) (P : Polynomial R) :
    Tendsto (fun n => w (coeff n (F * P)) * Λ ^ n) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.coe_add, mul_add]
    exact tendsto_coeff_add w hP hQ
  | monomial k a =>
    have h := (hF.comp (tendsto_sub_atTop_nat k)).const_mul (w a * Λ ^ k)
    rw [mul_zero] at h
    refine h.congr' ((eventually_ge_atTop k).mono fun n hn => ?_)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    dsimp only [Function.comp_apply]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, ← mul_assoc F, coeff_mul_X_pow', if_pos hn, coeff_mul_C,
      map_mul, Nat.add_sub_cancel_left, pow_add]
    ring

end Bounds

namespace HasseSchmidtMap

section Lift

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {h : K}

local notation "z" => AdjoinRoot.root (artinSchreierPoly p h)
local notation "ι" => AdjoinRoot.of (artinSchreierPoly p h)

/-- Every element of `L = K[Z]/(Z^p - Z - h)` is `∑_{j < p} g_j z^j` with `g_j ∈ K`. -/
theorem exists_eq_sum_root (G : AdjoinRoot (artinSchreierPoly p h)) :
    ∃ g : ℕ → K, G = ∑ j ∈ Finset.range p, ι (g j) * z ^ j := by
  have hf := artinSchreierPoly_monic p h
  have hdeg := artinSchreierPoly_natDegree p h
  have hf1 : artinSchreierPoly p h ≠ 1 := fun h1 =>
    hp.out.ne_zero (by rw [← hdeg, h1, Polynomial.natDegree_one])
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective G
  have hlt := Polynomial.natDegree_modByMonic_lt q hf hf1
  rw [hdeg] at hlt
  refine ⟨(q %ₘ artinSchreierPoly p h).coeff, ?_⟩
  rw [← AdjoinRoot.mk_leftInverse hf (AdjoinRoot.mk _ q), AdjoinRoot.modByMonicHom_mk,
    ← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range' hlt]
  simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq]

variable [Fact (Irreducible (artinSchreierPoly p h))] {v : Valuation K ℝ≥0}
  {w : Valuation (AdjoinRoot (artinSchreierPoly p h)) ℝ≥0} {θ : HasseSchmidtMap K} {lam : K}

/-- If `θ(h) = h - λ t + λ^p t^p`, then `Θ(z) = z + λ t` (Proposition 18.5.4). -/
theorem artinSchreierExtend_root_eq (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p) :
    (θ.artinSchreierExtend p h).toRingHom z = C z + C (ι lam) * X :=
  (θ.artinSchreierExtend_root_eq_iff p h _).2 (by simp [hθh])

/-- `Θ(∑_j g_j z^j) = ∑_j θ(g_j) (z + λ t)^j`. -/
theorem artinSchreierExtend_sum (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p)
    (g : ℕ → K) :
    (θ.artinSchreierExtend p h).toRingHom (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      ∑ j ∈ Finset.range p, PowerSeries.map ι (θ.toRingHom (g j)) * (C z + C (ι lam) * X) ^ j := by
  simp only [map_sum, map_mul, map_pow, artinSchreierExtend_of, artinSchreierExtend_root_eq hθh]

/-- If `|θ_m g| Λ^m ≤ |g|` for all `g ∈ K` and `m`, and `|λ| Λ ≤ |z|`, then `|Θ_m G| Λ^m ≤ |G|` for all `G ∈ L` and `m`. -/
theorem isIsometricAt_artinSchreierExtend (hw : ∀ g, w (ι g) = v g)
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p)
    (horth : ∀ g : ℕ → K, w (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      (Finset.range p).sup fun j => v (g j) * w z ^ j)
    {Λ : ℝ≥0} (hθ : θ.IsIsometricAt v Λ) (hΛ : v lam * Λ ≤ w z) :
    (θ.artinSchreierExtend p h).IsIsometricAt w Λ := by
  intro G m
  obtain ⟨g, rfl⟩ := exists_eq_sum_root G
  rw [horth, coeff_apply, artinSchreierExtend_sum hθh, map_sum]
  refine map_sum_mul_le w fun j hj => (coeff_mul_le w (fun n => ?_)
    (coeff_pow_le w (coeff_translation_le w (by rwa [hw])) j) m).trans
    (Finset.le_sup (f := fun j => v (g j) * w z ^ j) hj)
  rw [coeff_map, hw]
  exact hθ (g j) n

/-- **Proposition 19.3.1(a).** Let `θ(h) = h - λ t + λ^p t^p` with `λ ≠ 0`, let `w` extend `v` to `L` and let the powers of `z` be orthogonal. Then the extension `Θ` of `θ` to `L` has radius `r(Θ) = min(r(θ), |z| / |λ|)`. -/
theorem radius_artinSchreierExtend (hw : ∀ g, w (ι g) = v g)
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p)
    (horth : ∀ g : ℕ → K, w (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      (Finset.range p).sup fun j => v (g j) * w z ^ j)
    (hlam : lam ≠ 0) :
    (θ.artinSchreierExtend p h).radius w = min (θ.radius v) ((w z / v lam : ℝ≥0) : ℝ≥0∞) := by
  have hv : 0 < v lam := v.pos_iff.2 hlam
  refine le_antisymm (radius_le fun Λ _ hΘ => le_min (le_radius fun g m => ?_) ?_)
    (ENNReal.le_of_forall_pos_nnreal_lt fun Λ hΛ hlt => le_radius ?_)
  · have := hΘ (ι g) m
    rwa [coeff_apply, artinSchreierExtend_of, coeff_map, hw, hw] at this
  · have := hΘ z 1
    rw [coeff_apply, artinSchreierExtend_root_eq hθh] at this
    simp only [map_add, coeff_C, coeff_C_mul, coeff_X, pow_one] at this
    simp only [one_ne_zero, if_false, if_true, zero_add, mul_one, hw] at this
    exact ENNReal.coe_le_coe.2 ((le_div_iff₀ hv).2 (by rwa [mul_comm]))
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
    refine isIsometricAt_artinSchreierExtend hw hθh horth (isIsometricAt_of_le_radius hΛ h1.le) ?_
    rw [mul_comm]
    exact ((lt_div_iff₀ hv).1 (ENNReal.coe_lt_coe.1 h2)).le

/-- **Proposition 19.3.1(b)**, condition (F1): if `|θ_m g| Λ^m < |g|` for all `g ≠ 0` and `m ≥ 1`, and `|λ| Λ < |z|`, then `|Θ_m G| Λ^m < |G|` for all `G ≠ 0` and `m ≥ 1`. -/
theorem artinSchreierExtend_lt (hw : ∀ g, w (ι g) = v g)
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p)
    (horth : ∀ g : ℕ → K, w (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      (Finset.range p).sup fun j => v (g j) * w z ^ j)
    {Λ : ℝ≥0} (hθ : ∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (θ.coeff m g) * Λ ^ m < v g)
    (hΛ : v lam * Λ < w z) (G : AdjoinRoot (artinSchreierPoly p h)) (hG : G ≠ 0) (m : ℕ)
    (hm : 0 < m) :
    w ((θ.artinSchreierExtend p h).coeff m G) * Λ ^ m < w G := by
  have hlam' : w (ι lam) * Λ < w z := by rwa [hw]
  have hz : 0 < w z := lt_of_le_of_lt zero_le hΛ
  have hb (g : K) (n : ℕ) :
      w (PowerSeries.coeff n (PowerSeries.map ι (θ.toRingHom g))) * Λ ^ n ≤ v g := by
    rw [coeff_map, hw]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, mul_one]
      exact (congrArg v (θ.coeff_zero_apply g)).le
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (hθ g hg n hn).le
  have hG' : 0 < w G := w.pos_iff.2 hG
  obtain ⟨g, rfl⟩ := exists_eq_sum_root G
  rw [coeff_apply, artinSchreierExtend_sum hθh, map_sum]
  refine map_sum_mul_lt w hG' fun j hj => ?_
  rcases eq_or_ne (g j) 0 with h0 | h0
  · simpa [h0] using hG'
  refine (coeff_mul_lt w (v.pos_iff.2 h0) (pow_pos hz j) (hb (g j))
    (coeff_pow_le w (coeff_translation_le w hlam'.le) j) (fun n hn => ?_)
    (fun n hn => coeff_pow_lt w hz (coeff_translation_le w hlam'.le)
      (fun _ hk => coeff_translation_lt w hlam' hk) j hn) hm).trans_le ?_
  · rw [coeff_map, hw]
    exact hθ (g j) h0 n hn
  · rw [horth]
    exact Finset.le_sup (f := fun j => v (g j) * w z ^ j) hj

/-- **Proposition 19.3.1(b)**, condition (F3): if for every `Λ₁ > Λ` some `g ≠ 0` and `m ≥ 1` have `|θ_m g| Λ₁^m ≥ |g|`, the same holds for `Θ`, with the same elements. -/
theorem artinSchreierExtend_sharp (hw : ∀ g, w (ι g) = v g) {Λ : ℝ≥0}
    (hθ : ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g : K, g ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ v g ≤ v (θ.coeff m g) * Λ₁ ^ m)
    (Λ₁ : ℝ≥0) (h₁ : Λ < Λ₁) : ∃ G : AdjoinRoot (artinSchreierPoly p h), G ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧
      w G ≤ w ((θ.artinSchreierExtend p h).coeff m G) * Λ₁ ^ m := by
  obtain ⟨g, hg, m, hm, hle⟩ := hθ Λ₁ h₁
  refine ⟨ι g, (map_ne_zero _).2 hg, m, hm, ?_⟩
  rwa [coeff_apply, artinSchreierExtend_of, coeff_map, hw, hw]

/-- **Proposition 19.3.1(b)**, condition (F4): if the terms `|θ_m g| Λ^m` tend to `0` for every `g ∈ K`, then the terms `|Θ_m G| Λ^m` tend to `0` for every `G ∈ L`. -/
theorem artinSchreierExtend_tendsto (hw : ∀ g, w (ι g) = v g)
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p) {Λ : ℝ≥0}
    (hθ : ∀ g : K, Tendsto (fun m => v (θ.coeff m g) * Λ ^ m) atTop (𝓝 0))
    (G : AdjoinRoot (artinSchreierPoly p h)) :
    Tendsto (fun m => w ((θ.artinSchreierExtend p h).coeff m G) * Λ ^ m) atTop (𝓝 0) := by
  obtain ⟨g, rfl⟩ := exists_eq_sum_root G
  simp only [coeff_apply]
  rw [artinSchreierExtend_sum hθh]
  refine Finset.sum_induction _
    (fun F => Tendsto (fun m => w (PowerSeries.coeff m F) * Λ ^ m) atTop (𝓝 0))
    (fun _ _ => tendsto_coeff_add w) (by simpa using tendsto_const_nhds) fun j _ => ?_
  have hP : (C z + C (ι lam) * X : (AdjoinRoot (artinSchreierPoly p h))⟦X⟧) ^ j =
      ((Polynomial.C z + Polynomial.C (ι lam) * Polynomial.X) ^ j : Polynomial _) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [hP]
  refine tendsto_coeff_mul_polynomial w ?_ _
  simpa only [coeff_map, hw] using hθ (g j)

/-- **Proposition 19.3.1(b)**, iterativity: if `θ(h) = h - λ t + λ^p t^p`, `θ` is iterative and `θ(λ) = λ`, then `Θ` is iterative. -/
theorem isIterative_artinSchreierExtend
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p) (hit : θ.IsIterative)
    (hlam : θ.toRingHom lam = C lam) : (θ.artinSchreierExtend p h).IsIterative := by
  have ha : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X (Sum.inl ()) +
      MvPowerSeries.X (Sum.inr ()) :
        MvPowerSeries (Unit ⊕ Unit) (AdjoinRoot (artinSchreierPoly p h)))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  have hcoeff (g : K) (m : ℕ) : (θ.artinSchreierExtend p h).coeff m (ι g) = ι (θ.coeff m g) := by
    rw [coeff_apply, artinSchreierExtend_of, coeff_map]
    rfl
  have key : (extendCoeffwise (θ.artinSchreierExtend p h).toRingHom).comp
      (θ.artinSchreierExtend p h).toRingHom =
      (MvPowerSeries.substAlgHom ha).toRingHom.comp (θ.artinSchreierExtend p h).toRingHom := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun g => MvPowerSeries.ext fun n => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.coe_substAlgHom]
      rw [eq_sumSplit_symm n, coeff_extendCoeffwise_apply, coeff_subst_inl_add_inr, hcoeff,
        hcoeff, hit, map_mul, map_natCast, add_comm (n (Sum.inl ())), Nat.choose_symm_add,
        ← hcoeff]
      rfl
    · have hΘlam : (θ.artinSchreierExtend p h).toRingHom (ι lam) = C (ι lam) := by
        rw [artinSchreierExtend_of, hlam, map_C]
      rw [RingHom.comp_apply, RingHom.comp_apply, artinSchreierExtend_root_eq hθh]
      simp only [extendCoeffwise, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X, hΘlam,
        artinSchreierExtend_root_eq hθh, PowerSeries.C_apply, PowerSeries.X_apply, sumFlatten_C_C,
        sumFlatten_C_X, sumFlatten_X]
      simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, MvPowerSeries.subst_X ha]
      ring
  rw [isIterative_iff]
  intro G
  have := RingHom.congr_fun key G
  simpa using this

/-- **Proposition 19.3.1(c)**, the first criterion: if `|h| > 1` and `|h|` is not the `p`-th power of a value of `K`, then the powers of `z` are orthogonal and `|z|^p = |h|`. The values `|g_j z^j|` with `g_j ≠ 0` are pairwise distinct (`Singularity.valuation_sum_smul_pow_eq_sup'_of_artinSchreier`). -/
theorem orthogonal_of_one_lt (hw : ∀ g, w (ι g) = v g) (hh : 1 < v h)
    (hhp : ∀ c : K, v h ≠ v c ^ p) :
    (∀ g : ℕ → K, w (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      (Finset.range p).sup fun j => v (g j) * w z ^ j) ∧ w z ^ p = v h := by
  have hz : z ^ p - z = algebraMap K _ h := by
    rw [AdjoinRoot.algebraMap_eq]
    exact sub_eq_zero.1 (root_pow_sub_root_artinSchreierPoly p h)
  have hf : 1 < w (algebraMap K _ h) := by rwa [AdjoinRoot.algebraMap_eq, hw]
  have hfc : ∀ c : K, w (algebraMap K _ h) ≠ w (algebraMap K _ c) ^ p := by
    simpa only [AdjoinRoot.algebraMap_eq, hw] using hhp
  refine ⟨fun g => ?_, ?_⟩
  · have := valuation_sum_smul_pow_eq_sup'_of_artinSchreier hp.out hz hf hfc fun i => g i
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, hw, Fin.sum_univ_eq_sum_range
      (fun j => ι (g j) * z ^ j), Finset.sup'_eq_sup] at this
    rw [this]
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j hj => ?_)
    · exact Finset.le_sup (f := fun j => v (g j) * w z ^ j) (Finset.mem_range.2 i.2)
    · exact Finset.le_sup (f := fun i : Fin p => v (g i) * w z ^ (i : ℕ))
        (Finset.mem_univ ⟨j, Finset.mem_range.1 hj⟩)
  · rw [valuation_pow_eq_of_artinSchreier hp.out.two_le hz hf, AdjoinRoot.algebraMap_eq, hw]

end Lift

end HasseSchmidtMap

end Singularity
