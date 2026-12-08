/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorLocus
import Singularity.Flows.ArtinSchreier
import Singularity.Flows.GroupLaw
import Singularity.Flows.Radius
import Singularity.Flows.Taylor
import Singularity.Monomialization.PBasis.Degree
import Singularity.Monomialization.Valuation.Kaplansky
import Singularity.Valuation.Temkin.ArtinSchreierRamified

/-!
# Artin-Schreier lifts of exact translations

This file proves Proposition 19.3.1 of Volume 10. Let `K` be a field of characteristic `p` with a rank one valuation `v`, written multiplicatively as an absolute value, let `θ` be a Hasse-Schmidt map of `K` and let `L = K[Z]/(Z^p - Z - h)` with `Z^p - Z - h` irreducible, `z` the class of `Z`. Let `w` be a valuation of `L` extending `v`. Assume `θ(h) = h - λ t + λ^p t^p` with `λ ∈ K`, so that the extension `Θ` of `θ` to `L` of Proposition 18.5.4 sends `z` to `z + λ t`, and that the powers of `z` are orthogonal:

  `|∑_{j < p} g_j z^j| = max_j |g_j| |z|^j` for all `g_0, ..., g_{p-1} ∈ K`.

Then:

* (a) if `λ ≠ 0`, the radius of `Θ` is `min(r(θ), |z| / |λ|)`;
* (b) for `Λ > 0` with `|λ| Λ < |z|`, conditions (F1), (F3), (F4) and (F5) at `Λ` pass from `θ` to `Θ`. If in addition `θ(λ) = λ` and `θ` satisfies (F2) at `Λ` with the constant `c₀`, then so does `Θ`, with the same `c₀`; and if `θ` is iterative and `θ(λ) = λ`, then `Θ` is iterative. In particular, if `θ` is an approximate additive flow of radius `Λ` and `θ(λ) = λ`, then so is `Θ`.
* (c) if `|h| > 1` and `|h|` is not the `p`-th power of a value of `K`, the powers of `z` are orthogonal and `|z|^p = |h|`. If `|h| ≤ 1` and the reduction `Z^p - Z - h̄` has no root in the residue field `κ_v`, the powers of `z` are orthogonal and `|z| = 1`. The orthogonality fails if `e(w/v) = f(w/v) = 1`.

The orthogonality is the hypothesis (19.3.1) of the book, nothing stronger; by (c) it fails in the immediate case `e(w/v) = f(w/v) = 1`.

The proof is the book's. Every element of `L` is `G = ∑_{j < p} g_j z^j`, and `Θ(G) = ∑_j θ(g_j) (z + λ t)^j`. At a radius `Λ` with `|λ| Λ ≤ |z|`, each coefficient of `t^n` in `z + λ t` has size at most `|z| Λ^{-n}`, so each coefficient of `t^m` in a term has size at most `|g_j| |z|^j Λ^{-m}`, and the orthogonality says the largest of the numbers `|g_j| |z|^j` is `|G|`. The bounds are kept coefficientwise, through the ultrametric inequality: if `|F_n| Λ^n ≤ c` and `|F'_n| Λ^n ≤ c'` for all `n`, then `|(F F')_n| Λ^n ≤ c c'`, with strict inequality for `n ≥ 1` when both bounds are strict for `n ≥ 1`. For (F4), a series whose terms `|F_n| Λ^n` tend to `0` keeps this property after multiplication by a polynomial. For (F2) and iterativity, the two ring maps `Θ^{(s)} Θ^{(t)}` and `Θ^{(s + t)}` from `L` to `L[[s, t]]` both send `z` to `z + λ (s + t)` because `θ(λ) = λ`. So their difference at `G` is `∑_j D(g_j) (z + λ (s + t))^j`, where `D(g_j)` is their difference at `g_j ∈ K`, and the same coefficientwise bounds, now in two variables with the weight `Λ^{l + m}` on `s^l t^m`, give (F2) with the same `c₀`. For (F5), `L / K` is separable, so a `p`-basis of `K` is one of `L` (Lemma 3.2.6), and `Θ` agrees with `θ` on it. For the second criterion of (c), a polynomial of degree less than `p` over `κ_v` is coprime to the irreducible reduction `Z^p - Z - h̄`, so the residues of `1, z, ..., z^{p-1}` are linearly independent over `κ_v`. For the last statement, `e = 1` gives `c ∈ K` with `|z| = |c|`, `f = 1` gives `d ∈ K` with `|z / c - d| < 1`, and then `|z - c d| < |z|` contradicts the orthogonality.

## Main results

* `Singularity.HasseSchmidtMap.exists_eq_sum_root`: every element of `L` is `∑_{j < p} g_j z^j`.
* `Singularity.HasseSchmidtMap.isIsometricAt_artinSchreierExtend`: if `|θ_m g| Λ^m ≤ |g|` for all `g`, `m` and `|λ| Λ ≤ |z|`, then the same holds for `Θ`.
* `Singularity.HasseSchmidtMap.radius_artinSchreierExtend`: Proposition 19.3.1(a), `r(Θ) = min(r(θ), |z| / |λ|)`.
* `Singularity.HasseSchmidtMap.artinSchreierExtend_lt`, `Singularity.HasseSchmidtMap.artinSchreierExtend_sharp`, `Singularity.HasseSchmidtMap.artinSchreierExtend_tendsto`: Proposition 19.3.1(b), conditions (F1), (F3) and (F4) pass from `θ` to `Θ`.
* `Singularity.HasseSchmidtMap.artinSchreierExtend_almostAdditive`: Proposition 19.3.1(b), (F2) passes from `θ` to `Θ` with the same `c₀` when `θ(λ) = λ`.
* `Singularity.HasseSchmidtMap.artinSchreierExtend_polynomial`: Proposition 19.3.1(b), (F5) passes from `θ` to `Θ`.
* `Singularity.HasseSchmidtMap.isIterative_artinSchreierExtend`: Proposition 19.3.1(b), `Θ` is iterative if `θ` is and `θ(λ) = λ`.
* `Singularity.HasseSchmidtMap.isApproximateAdditiveFlow_artinSchreierExtend`: Proposition 19.3.1(b), an approximate additive flow with `θ(λ) = λ` lifts to one.
* `Singularity.HasseSchmidtMap.orthogonal_of_one_lt`: Proposition 19.3.1(c), the first criterion for the orthogonality.
* `Singularity.HasseSchmidtMap.orthogonal_of_le_one`: Proposition 19.3.1(c), the second criterion for the orthogonality.
* `Singularity.HasseSchmidtMap.not_orthogonal_of_isImmediate`: Proposition 19.3.1(c), the orthogonality fails if `e(w/v) = f(w/v) = 1`.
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
  rw [map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hF _) (hF' _) zero_le zero_le

/-- If moreover the bounds are strict for `n ≥ 1` and `c, c' > 0`, then `|(F F')_n| Λ^n < c c'` for `n ≥ 1`. -/
private theorem coeff_mul_lt {F F' : R⟦X⟧} {c c' : ℝ≥0} (hc : 0 < c) (hc' : 0 < c')
    (hF : ∀ n, w (coeff n F) * Λ ^ n ≤ c) (hF' : ∀ n, w (coeff n F') * Λ ^ n ≤ c')
    (sF : ∀ n, 0 < n → w (coeff n F) * Λ ^ n < c) (sF' : ∀ n, 0 < n → w (coeff n F') * Λ ^ n < c')
    {n : ℕ} (hn : 0 < n) : w (coeff n (F * F')) * Λ ^ n < c * c' := by
  rw [coeff_mul]
  refine map_sum_mul_lt w (mul_pos hc hc') fun q hq => ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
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
  rcases n with _ | _ | n <;> simp [h]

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
    rw [Nat.add_sub_cancel_left, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, ← mul_assoc F, add_comm k n,
      coeff_mul_X_pow, coeff_mul_C, map_mul, pow_add]
    ring

/-- If `|F_n| Λ^{|n|} ≤ c` and `|F'_n| Λ^{|n|} ≤ c` for all exponents `n`, then `|(F + F')_n| Λ^{|n|} ≤ c`. -/
private theorem mvCoeff_add_le {σ : Type*} {F F' : MvPowerSeries σ R} {c : ℝ≥0}
    (hF : ∀ n, w (MvPowerSeries.coeff n F) * Λ ^ n.degree ≤ c)
    (hF' : ∀ n, w (MvPowerSeries.coeff n F') * Λ ^ n.degree ≤ c) (n : σ →₀ ℕ) :
    w (MvPowerSeries.coeff n (F + F')) * Λ ^ n.degree ≤ c := by
  rw [map_add]
  refine (mul_le_mul_of_nonneg_right (w.map_add _ _) zero_le).trans ?_
  rw [max_mul_of_nonneg _ _ zero_le]
  exact max_le (hF n) (hF' n)

/-- If `|F_n| Λ^{|n|} ≤ c` and `|F'_n| Λ^{|n|} ≤ c'` for all exponents `n`, then `|(F F')_n| Λ^{|n|} ≤ c c'`. -/
private theorem mvCoeff_mul_le {σ : Type*} {F F' : MvPowerSeries σ R} {c c' : ℝ≥0}
    (hF : ∀ n, w (MvPowerSeries.coeff n F) * Λ ^ n.degree ≤ c)
    (hF' : ∀ n, w (MvPowerSeries.coeff n F') * Λ ^ n.degree ≤ c') (n : σ →₀ ℕ) :
    w (MvPowerSeries.coeff n (F * F')) * Λ ^ n.degree ≤ c * c' := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine map_sum_mul_le w fun q hq => ?_
  rw [map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, map_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hF _) (hF' _) zero_le zero_le

/-- If `|F_n| Λ^{|n|} ≤ c` for all exponents `n`, then `|(F^j)_n| Λ^{|n|} ≤ c^j`. -/
private theorem mvCoeff_pow_le {σ : Type*} {F : MvPowerSeries σ R} {c : ℝ≥0}
    (hF : ∀ n, w (MvPowerSeries.coeff n F) * Λ ^ n.degree ≤ c) (j : ℕ) (n : σ →₀ ℕ) :
    w (MvPowerSeries.coeff n (F ^ j)) * Λ ^ n.degree ≤ c ^ j := by
  classical
  induction j generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, MvPowerSeries.coeff_one]
    split_ifs with h
    · simp [h]
    · simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact mvCoeff_mul_le w ih hF n

/-- The coefficients of `z + c (s + t)` in `R[[s, t]]` satisfy `|·| Λ^{|n|} ≤ |z|` when `|c| Λ ≤ |z|`. -/
private theorem mvCoeff_translation_le {z c : R} (h : w c * Λ ≤ w z) (n : Unit ⊕ Unit →₀ ℕ) :
    w (MvPowerSeries.coeff n (MvPowerSeries.C z + MvPowerSeries.C c *
      (MvPowerSeries.X (Sum.inl ()) + MvPowerSeries.X (Sum.inr ())))) * Λ ^ n.degree ≤ w z := by
  classical
  have hX (i : Unit ⊕ Unit) (n : Unit ⊕ Unit →₀ ℕ) :
      w (MvPowerSeries.coeff n (MvPowerSeries.C c * MvPowerSeries.X i)) * Λ ^ n.degree ≤ w z := by
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    split_ifs with hn
    · simpa [hn] using h
    · simp
  rw [mul_add]
  refine mvCoeff_add_le w (fun n => ?_) (mvCoeff_add_le w (hX _) (hX _)) n
  rw [MvPowerSeries.coeff_C]
  split_ifs with hn
  · simp [hn]
  · simp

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

/-- The members of an absolute `p`-basis are pairwise distinct. -/
private theorem injective_of_isAbsolutePBasis {d : ℕ} {τ : Fin d → K} (hτ : IsAbsolutePBasis p τ) :
    Function.Injective τ := by
  classical
  let e (i : Fin d) : Fin d → Fin p := fun j => if j = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
  have he (i : Fin d) : ∏ j, τ j ^ (e i j : ℕ) = τ i := by
    rw [Fintype.prod_eq_single i fun j hj => by simp [e, hj]]
    simp [e]
  intro i i' hii'
  by_contra hne
  have := congrFun (hτ.1.injective (show (fun α : Fin d → Fin p => ∏ j, τ j ^ (α j : ℕ)) (e i) =
    (fun α : Fin d → Fin p => ∏ j, τ j ^ (α j : ℕ)) (e i') by simp only [he, hii'])) i
  simp [e, hne] at this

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
    simp only [one_ne_zero, ↓reduceIte, zero_add, mul_one, hw] at this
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
    (fun _ _ => tendsto_coeff_add w) (by simp) fun j _ => ?_
  have hP : (C z + C (ι lam) * X : (AdjoinRoot (artinSchreierPoly p h))⟦X⟧) ^ j =
      ((Polynomial.C z + Polynomial.C (ι lam) * Polynomial.X) ^ j : Polynomial _) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [hP]
  refine tendsto_coeff_mul_polynomial w ?_ _
  simpa only [coeff_map, hw, coeff_apply] using hθ (g j)

omit [Fact (Irreducible (artinSchreierPoly p h))] in
/-- `Θ_m(g) = θ_m(g)` for `g ∈ K`. -/
theorem coeff_artinSchreierExtend_of (g : K) (m : ℕ) :
    (θ.artinSchreierExtend p h).coeff m (ι g) = ι (θ.coeff m g) := by
  rw [coeff_apply, artinSchreierExtend_of, coeff_map]
  rfl

/-- The group law defect of `Θ` at `g ∈ K` is that of `θ`. -/
theorem coeff_groupLawDefect_artinSchreierExtend_of (g : K) (n : Unit ⊕ Unit →₀ ℕ) :
    MvPowerSeries.coeff n ((θ.artinSchreierExtend p h).groupLawDefect (ι g)) =
      ι (MvPowerSeries.coeff n (θ.groupLawDefect g)) := by
  simp only [coeff_groupLawDefect, coeff_artinSchreierExtend_of, map_sub, map_mul, map_natCast]

/-- If `θ(h) = h - λ t + λ^p t^p` and `θ(λ) = λ`, the two ring maps `Θ^{(s)} Θ^{(t)}` and `Θ^{(s+t)}` from `L` to `L[[s, t]]` both send `z` to `z + λ (s + t)`. Hence the group law defect `Θ^{(s)} Θ^{(t)}(G) - Θ^{(s+t)}(G)` at `G = ∑_j g_j z^j` is `∑_j D(g_j) (z + λ (s + t))^j`, where `D(g_j)` is the defect at `g_j ∈ K`. -/
theorem groupLawDefect_artinSchreierExtend
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p) (hlam : θ.toRingHom lam = C lam)
    (g : ℕ → K) :
    (θ.artinSchreierExtend p h).groupLawDefect (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      ∑ j ∈ Finset.range p, (θ.artinSchreierExtend p h).groupLawDefect (ι (g j)) *
        (MvPowerSeries.C z + MvPowerSeries.C (ι lam) *
          (MvPowerSeries.X (Sum.inl ()) + MvPowerSeries.X (Sum.inr ()))) ^ j := by
  have ha : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X (Sum.inl ()) +
      MvPowerSeries.X (Sum.inr ()) :
        MvPowerSeries (Unit ⊕ Unit) (AdjoinRoot (artinSchreierPoly p h)))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  have hΘlam : (θ.artinSchreierExtend p h).toRingHom (ι lam) = C (ι lam) := by
    rw [artinSchreierExtend_of, hlam, map_C]
  have hE : extendCoeffwise (θ.artinSchreierExtend p h).toRingHom
      ((θ.artinSchreierExtend p h).toRingHom z) = MvPowerSeries.C z + MvPowerSeries.C (ι lam) *
        (MvPowerSeries.X (Sum.inl ()) + MvPowerSeries.X (Sum.inr ())) := by
    simp only [artinSchreierExtend_root_eq hθh, extendCoeffwise, RingHom.comp_apply, map_add,
      map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X, hΘlam, PowerSeries.C_apply,
      PowerSeries.X_apply, sumFlatten_C_C, sumFlatten_C_X, sumFlatten_X]
    ring
  have hS : MvPowerSeries.substAlgHom ha ((θ.artinSchreierExtend p h).toRingHom z) =
      MvPowerSeries.C z + MvPowerSeries.C (ι lam) *
        (MvPowerSeries.X (Sum.inl ()) + MvPowerSeries.X (Sum.inr ())) := by
    simp only [artinSchreierExtend_root_eq hθh, map_add, map_mul, PowerSeries.C_apply,
      PowerSeries.X_apply]
    simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, MvPowerSeries.subst_X ha]
  rw [groupLawDefect, ← MvPowerSeries.coe_substAlgHom ha]
  simp only [map_sum, map_mul, map_pow, hE, hS, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul, groupLawDefect, MvPowerSeries.coe_substAlgHom]

/-- **Proposition 19.3.1(b)**, iterativity: if `θ(h) = h - λ t + λ^p t^p`, `θ` is iterative and `θ(λ) = λ`, then `Θ` is iterative. -/
theorem isIterative_artinSchreierExtend
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p) (hit : θ.IsIterative)
    (hlam : θ.toRingHom lam = C lam) : (θ.artinSchreierExtend p h).IsIterative := by
  refine ((θ.artinSchreierExtend p h).isIterative_iff).2 fun G => sub_eq_zero.1 ?_
  obtain ⟨g, rfl⟩ := exists_eq_sum_root G
  change (θ.artinSchreierExtend p h).groupLawDefect _ = 0
  rw [groupLawDefect_artinSchreierExtend hθh hlam]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : θ.groupLawDefect (g j) = 0 := sub_eq_zero.2 ((θ.isIterative_iff).1 hit (g j))
  have hD : (θ.artinSchreierExtend p h).groupLawDefect (ι (g j)) = 0 :=
    MvPowerSeries.ext fun n => by simp [coeff_groupLawDefect_artinSchreierExtend_of, h0]
  rw [hD, zero_mul]

/-- **Proposition 19.3.1(b)**, condition (F2): if `θ(λ) = λ`, `|λ| Λ ≤ |z|` and `θ` satisfies (F2) at `Λ` with the constant `c₀`, then `Θ` satisfies (F2) at `Λ` with the same constant `c₀`. -/
theorem artinSchreierExtend_almostAdditive (hw : ∀ g, w (ι g) = v g)
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p)
    (horth : ∀ g : ℕ → K, w (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      (Finset.range p).sup fun j => v (g j) * w z ^ j)
    (hlam : θ.toRingHom lam = C lam) {Λ : ℝ≥0} (hΛ : v lam * Λ ≤ w z) {c₀ : ℝ≥0}
    (hθ : ∀ (g : K) (l m : ℕ),
      v (θ.coeff m (θ.coeff l g) - ((m + l).choose l : K) * θ.coeff (m + l) g) * Λ ^ (m + l) ≤
        c₀ * v g)
    (G : AdjoinRoot (artinSchreierPoly p h)) (l m : ℕ) :
    w ((θ.artinSchreierExtend p h).coeff m ((θ.artinSchreierExtend p h).coeff l G) -
      ((m + l).choose l : AdjoinRoot (artinSchreierPoly p h)) *
        (θ.artinSchreierExtend p h).coeff (m + l) G) * Λ ^ (m + l) ≤ c₀ * w G := by
  have hdeg (n : Unit ⊕ Unit →₀ ℕ) : n.degree = n (Sum.inr ()) + n (Sum.inl ()) := by
    simp [Finsupp.degree_eq_sum, add_comm]
  have hD (g : K) (n : Unit ⊕ Unit →₀ ℕ) :
      w (MvPowerSeries.coeff n ((θ.artinSchreierExtend p h).groupLawDefect (ι g))) *
        Λ ^ n.degree ≤ c₀ * v g := by
    rw [coeff_groupLawDefect_artinSchreierExtend_of, hw, coeff_groupLawDefect, hdeg]
    exact hθ g _ _
  obtain ⟨g, rfl⟩ := exists_eq_sum_root G
  let n : Unit ⊕ Unit →₀ ℕ := Finsupp.single (Sum.inl ()) l + Finsupp.single (Sum.inr ()) m
  have e1 : n (Sum.inl ()) = l := by simp [n]
  have e2 : n (Sum.inr ()) = m := by simp [n]
  have hn := coeff_groupLawDefect (θ.artinSchreierExtend p h)
    (∑ j ∈ Finset.range p, ι (g j) * z ^ j) n
  rw [e1, e2] at hn
  rw [← hn, show m + l = n.degree by rw [hdeg, e1, e2], horth,
    groupLawDefect_artinSchreierExtend hθh hlam, map_sum]
  refine map_sum_mul_le w fun j hj => (mvCoeff_mul_le w (hD (g j))
    (mvCoeff_pow_le w (mvCoeff_translation_le w (by rwa [hw])) j) n).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun j => v (g j) * w z ^ j) hj) zero_le

/-- `L / K` is separable: the derivative of `Z^p - Z - h` is `-1`. -/
theorem isSeparable_artinSchreier : Algebra.IsSeparable K (AdjoinRoot (artinSchreierPoly p h)) := by
  have hmonic := artinSchreierPoly_monic p h
  have hx : IsSeparable K z := by
    rw [IsSeparable, AdjoinRoot.minpoly_root hmonic.ne_zero, hmonic.leadingCoeff, inv_one, map_one,
      mul_one, Polynomial.separable_def,
      show Polynomial.derivative (artinSchreierPoly p h) = -1 by
        simp [artinSchreierPoly_eq, Polynomial.derivative_X_pow, CharP.cast_eq_zero]]
    exact isCoprime_one_right.neg_right
  have hL := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K _).2 hx
  rw [IntermediateField.adjoin_root_eq_top] at hL
  exact Algebra.IsSeparable.of_algHom K _
    (IntermediateField.topEquiv (F := K) (E := AdjoinRoot (artinSchreierPoly p h))).symm.toAlgHom

/-- **Proposition 19.3.1(b)**, condition (F5): if `θ` sends the members of an absolute `p`-basis of `K` to polynomials, so does `Θ` for an absolute `p`-basis of `L`. The same elements serve: `L / K` is separable, so a `p`-basis of `K` is one of `L` (Lemma 3.2.6), and `Θ(b) = θ(b)`. -/
theorem artinSchreierExtend_polynomial
    (hθ : ∃ (d : ℕ) (τ : Fin d → K), IsAbsolutePBasis p τ ∧
      ∀ i, ∃ P : Polynomial K, θ.toRingHom (τ i) = (P : K⟦X⟧)) :
    ∃ (d : ℕ) (τ : Fin d → AdjoinRoot (artinSchreierPoly p h)), IsAbsolutePBasis p τ ∧
      ∀ i, ∃ P : Polynomial (AdjoinRoot (artinSchreierPoly p h)),
        (θ.artinSchreierExtend p h).toRingHom (τ i) =
          (P : (AdjoinRoot (artinSchreierPoly p h))⟦X⟧) := by
  classical
  have := isSeparable_artinSchreier (p := p) (h := h)
  obtain ⟨d, τ, hτ, hP⟩ := hθ
  have hinj := injective_of_isAbsolutePBasis hτ
  let e : Fin d ≃ Finset.univ.image τ := Equiv.ofBijective
    (fun i => ⟨τ i, Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩)
    ⟨fun i j hij => hinj (congrArg Subtype.val hij), fun b => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 b.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hB : Algebra.IsPBasis (⊥ : Subfield K) p (Finset.univ.image τ) := by
    have hfun : ((↑) : Finset.univ.image τ → K) = τ ∘ e.symm :=
      funext fun b => (congrArg Subtype.val (e.apply_symm_apply b)).symm
    refine (isAbsolutePBasis_iff_isPBasis p _).1 ?_
    rw [hfun]
    exact hτ.comp_equiv e.symm
  let B' := (Finset.univ.image τ).image (algebraMap K (AdjoinRoot (artinSchreierPoly p h)))
  have hL : IsAbsolutePBasis p ((↑) : B' → AdjoinRoot (artinSchreierPoly p h)) :=
    (isAbsolutePBasis_iff_isPBasis p _).2 (IsPBasis.image_of_isSeparable_bot hB)
  refine ⟨_, _, hL.comp_equiv B'.equivFin.symm, fun i => ?_⟩
  have hmem : ((B'.equivFin.symm i : B') : AdjoinRoot (artinSchreierPoly p h)) ∈
      (Finset.univ.image τ).image (algebraMap K (AdjoinRoot (artinSchreierPoly p h))) :=
    (B'.equivFin.symm i).2
  obtain ⟨b, hb, hbi⟩ := Finset.mem_image.1 hmem
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨P, hPj⟩ := hP j
  refine ⟨P.map ι, ?_⟩
  rw [Function.comp_apply, ← hbi, AdjoinRoot.algebraMap_eq, artinSchreierExtend_of, hPj,
    Polynomial.polynomial_map_coe]

/-- **Proposition 19.3.1(b)**, in particular: if `θ` is an approximate additive flow of radius `Λ` with `θ(h) = h - λ t + λ^p t^p`, `θ(λ) = λ` and `|λ| Λ < |z|`, then its extension `Θ` to `L` is an approximate additive flow of radius `Λ`. -/
theorem isApproximateAdditiveFlow_artinSchreierExtend (hw : ∀ g, w (ι g) = v g)
    (hθh : θ.toRingHom h = C h - C lam * X + C (lam ^ p) * X ^ p)
    (horth : ∀ g : ℕ → K, w (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      (Finset.range p).sup fun j => v (g j) * w z ^ j)
    (hlam : θ.toRingHom lam = C lam) {Λ : ℝ≥0} (hΛ : v lam * Λ < w z)
    (hθ : IsApproximateAdditiveFlow p v θ.toRingHom Λ) :
    IsApproximateAdditiveFlow p w (θ.artinSchreierExtend p h).toRingHom Λ := by
  obtain ⟨⟨hpos, -, hlt, ⟨c₀, hc₀, hadd⟩, hsharp⟩, htendsto, hpoly⟩ := hθ
  exact ⟨⟨hpos, (θ.artinSchreierExtend p h).constantCoeff_apply',
    artinSchreierExtend_lt hw hθh horth hlt hΛ,
    ⟨c₀, hc₀, artinSchreierExtend_almostAdditive hw hθh horth hlam hΛ.le hadd⟩,
    fun Λ₁ h₁ => artinSchreierExtend_sharp hw hsharp Λ₁ h₁⟩,
    artinSchreierExtend_tendsto hw hθh htendsto, artinSchreierExtend_polynomial hpoly⟩

omit [CharP K p] in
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

omit hp [CharP K p] in
/-- If `|z| ≤ 1`, a polynomial over the valuation ring of `v` has a value at `z` at most `1`, and less than `1` if all its coefficients are. -/
private theorem valuation_eval₂_root_le (hw : ∀ g, w (ι g) = v g) (hz : w z ≤ 1)
    (F : Polynomial v.valuationSubring) :
    w (F.eval₂ (RingHom.comp ι v.valuationSubring.subtype) z) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range, ← mul_one (w _)]
  refine map_sum_mul_le w fun i _ => ?_
  rw [map_mul, map_pow, mul_one]
  exact mul_le_one' (by exact (hw _).trans_le (F.coeff i).2) (pow_le_one₀ zero_le hz)

omit hp [CharP K p] in
/-- If `|z| ≤ 1` and all coefficients of a polynomial over the valuation ring of `v` have value less than `1`, so does its value at `z`. -/
private theorem valuation_eval₂_root_lt (hw : ∀ g, w (ι g) = v g) (hz : w z ≤ 1)
    (F : Polynomial v.valuationSubring) (hF : ∀ i, v (F.coeff i) < 1) :
    w (F.eval₂ (RingHom.comp ι v.valuationSubring.subtype) z) < 1 := by
  rw [Polynomial.eval₂_eq_sum_range, ← mul_one (w _)]
  refine map_sum_mul_lt w one_pos fun i _ => ?_
  rw [map_mul, map_pow, mul_one]
  exact mul_lt_one_of_lt_of_le (by exact (hw _).trans_lt (hF i)) (pow_le_one₀ zero_le hz)

/-- **Proposition 19.3.1(c)**, the second criterion: if `|h| ≤ 1` and the reduction `Z^p - Z - h̄` has no root in the residue field `κ_v`, then the powers of `z` are orthogonal and `|z| = 1`. A nonzero polynomial of degree less than `p` over `κ_v` is coprime to the irreducible `Z^p - Z - h̄`, so the residues of `1, z, ..., z^{p-1}` are linearly independent over `κ_v`. -/
theorem orthogonal_of_le_one (hw : ∀ g, w (ι g) = v g) (hh : v h ≤ 1)
    (hroot : ∀ x : IsLocalRing.ResidueField v.valuationSubring,
      x ^ p - x - IsLocalRing.residue v.valuationSubring ⟨h, hh⟩ ≠ 0) :
    (∀ g : ℕ → K, w (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      (Finset.range p).sup fun j => v (g j) * w z ^ j) ∧ w z = 1 := by
  have hz : z ^ p - z - ι h = 0 := root_pow_sub_root_artinSchreierPoly p h
  have hzh : w (z ^ p - z) = v h := by rw [sub_eq_zero.1 hz, hw]
  have hp0 := hp.out.ne_zero
  have hwz : w z = 1 := by
    rcases lt_trichotomy (w z) 1 with hlt | heq | hgt
    · have hvh : w (z ^ p - z) < 1 := (w.map_sub _ _).trans_lt
        (max_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le hlt hp0) hlt)
      rw [hzh] at hvh
      refine absurd ?_ (hroot 0)
      rw [zero_pow hp0, sub_zero, zero_sub, neg_eq_zero, IsLocalRing.residue_eq_zero_iff,
        Valuation.mem_maximalIdeal_iff]
      exact hvh
    · exact heq
    · have h1 : w (z ^ p) ≤ max (v h) (w z) := by
        rw [← hzh]
        simpa using w.map_add (z ^ p - z) z
      rw [map_pow] at h1
      exact absurd h1 (not_le.2 (max_lt (hh.trans_lt (one_lt_pow₀ hgt hp0))
        (lt_self_pow₀ hgt hp.out.one_lt)))
  have : CharP (IsLocalRing.ResidueField v.valuationSubring) p := by
    refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
    rw [← map_natCast (IsLocalRing.residue v.valuationSubring) p,
      show (p : v.valuationSubring) = 0 from Subtype.ext (by simp), map_zero]
  -- If all `|d_j| ≤ 1` and `|∑_j d_j z^j| < 1`, then all `|d_j| < 1`: the residues of `1, ..., z^{p-1}` are independent.
  have hcore (d : Fin p → K) (hd : ∀ j, v (d j) ≤ 1)
      (hS : w (∑ j, ι (d j) * z ^ (j : ℕ)) < 1) (k : Fin p) : v (d k) < 1 := by
    by_contra hdk
    let P : Polynomial v.valuationSubring :=
      ∑ j, Polynomial.C (⟨d j, hd j⟩ : v.valuationSubring) * Polynomial.X ^ (j : ℕ)
    let Q : Polynomial v.valuationSubring := artinSchreierPoly p ⟨h, hh⟩
    have hQmap : Q.map (IsLocalRing.residue v.valuationSubring) =
        artinSchreierPoly p (IsLocalRing.residue v.valuationSubring ⟨h, hh⟩) :=
      map_artinSchreierPoly _ p _
    have hdeg : (P.map (IsLocalRing.residue v.valuationSubring)).degree <
        (artinSchreierPoly p (IsLocalRing.residue v.valuationSubring ⟨h, hh⟩)).degree := by
      rw [Polynomial.degree_eq_natDegree (artinSchreierPoly_monic p _).ne_zero,
        artinSchreierPoly_natDegree]
      exact Polynomial.degree_map_le.trans_lt (Polynomial.degree_sum_fin_lt _)
    have hk0 : IsLocalRing.residue v.valuationSubring ⟨d k, hd k⟩ ≠ 0 := by
      rw [Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
      exact hdk
    obtain ⟨a, b, hab⟩ := ((artinSchreierPoly_irreducible p hroot).coprime_iff_not_dvd).2
      fun hdvd => hk0 (by
        have := congrArg (Polynomial.coeff · (k : ℕ))
          (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg)
        simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this)
    obtain ⟨A, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective a
    obtain ⟨B, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective b
    have hR (i : ℕ) : v ((A * Q + B * P - 1).coeff i) < 1 := by
      have h0 : (A * Q + B * P - 1).map (IsLocalRing.residue v.valuationSubring) = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_one, hQmap, hab, sub_self]
      have := congrArg (Polynomial.coeff · i) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      rwa [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at this
    have hRz : (A * Q + B * P - 1).eval₂ (RingHom.comp ι v.valuationSubring.subtype) z =
        B.eval₂ (RingHom.comp ι v.valuationSubring.subtype) z * ∑ j, ι (d j) * z ^ (j : ℕ) - 1 := by
      have hQz : Q.eval₂ (RingHom.comp ι v.valuationSubring.subtype) z = 0 := by
        show (artinSchreierPoly p (⟨h, hh⟩ : v.valuationSubring)).eval₂ _ z = 0
        rw [← Polynomial.eval_map, map_artinSchreierPoly, eval_artinSchreierPoly]
        exact hz
      have hPz : P.eval₂ (RingHom.comp ι v.valuationSubring.subtype) z = ∑ j, ι (d j) * z ^ (j : ℕ) := by
        simp [P, Polynomial.eval₂_finsetSum]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
        Polynomial.eval₂_one, hQz, hPz, mul_zero, zero_add]
    have hlt := (w.map_sub _ _).trans_lt (max_lt (by
        rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (valuation_eval₂_root_le hw hwz.le B)).trans_lt hS)
      (valuation_eval₂_root_lt hw hwz.le _ hR))
    rw [hRz, _root_.sub_sub_cancel, map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨fun g => ?_, hwz⟩
  simp only [hwz, one_pow, mul_one]
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range p) (fun j => v (g j))
    ⟨0, Finset.mem_range.2 hp.out.pos⟩
  rw [le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun j => v (g j)) hk),
    ← Fin.sum_univ_eq_sum_range (fun j => ι (g j) * z ^ j)]
  rcases eq_or_ne (g k) 0 with hg | hg
  · have h0 (j : Fin p) : g j = 0 := by
      simpa [hg] using hmax j (Finset.mem_range.2 j.2)
    simp [h0, hg]
  have hd (j : Fin p) : v (g j / g k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (v.pos_iff.2 hg)]
    exact hmax j (Finset.mem_range.2 j.2)
  have hsum : ∑ j : Fin p, ι (g j) * z ^ (j : ℕ) =
      ι (g k) * ∑ j : Fin p, ι (g j / g k) * z ^ (j : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hg]
  have hone : w (∑ j : Fin p, ι (g j / g k) * z ^ (j : ℕ)) = 1 := by
    refine le_antisymm (w.map_sum_le fun j _ => ?_) (not_lt.1 fun hlt => ?_)
    · rw [map_mul, map_pow, hwz, one_pow, mul_one, hw]
      exact hd j
    · have := hcore _ hd hlt ⟨k, Finset.mem_range.1 hk⟩
      rw [div_self hg, map_one] at this
      exact lt_irrefl _ this
  rw [hsum, map_mul, hone, mul_one, hw]

/-- **Proposition 19.3.1(c)**, the last statement: if `e(w/v) = f(w/v) = 1`, the powers of `z` are not orthogonal. Indeed `|z| = |c|` for some `c ∈ K`, the residue of `z / c` is that of some `d ∈ K`, and `|z - c d| < |z|`. -/
theorem not_orthogonal_of_isImmediate
    (himm : Monomialization.IsImmediate K w.valuationSubring) :
    ¬ ∀ g : ℕ → K, w (∑ j ∈ Finset.range p, ι (g j) * z ^ j) =
      (Finset.range p).sup fun j => v (g j) * w z ^ j := by
  intro horth
  have hequiv : w.IsEquiv w.valuationSubring.valuation := w.isEquiv_valuation_valuationSubring
  have hz0 : z ≠ 0 := fun h0 => by
    rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero] at h0
    have := Polynomial.natDegree_le_of_dvd h0 Polynomial.X_ne_zero
    rw [artinSchreierPoly_natDegree, Polynomial.natDegree_X] at this
    exact absurd this (not_le.2 hp.out.one_lt)
  obtain ⟨c, hc⟩ := Monomialization.exists_valuation_eq_of_ramificationIndex_eq_one himm.1 hz0
  rw [AdjoinRoot.algebraMap_eq] at hc
  have hc0 : ι c ≠ 0 := fun h0 => hz0 (by
    rwa [h0, map_zero, eq_comm, Valuation.zero_iff] at hc)
  have hy : w.valuationSubring.valuation (z / ι c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hz0)]
  obtain ⟨d, hd⟩ := Monomialization.exists_valuation_sub_lt_one himm.2 hy
  rw [AdjoinRoot.algebraMap_eq, ← map_one w.valuationSubring.valuation, ← hequiv.lt_iff_lt,
    map_one] at hd
  have hcz : w (ι c) = w z := hequiv.eq_iff.2 hc
  have hlt : w (z - ι (c * d)) < w z := by
    have : z - ι (c * d) = ι c * (z / ι c - ι d) := by
      rw [map_mul, mul_sub, mul_div_cancel₀ _ hc0]
    rw [this, map_mul, hcz]
    exact mul_lt_of_lt_one_right ((w.pos_iff).2 hz0) hd
  let g : ℕ → K := fun j => if j = 0 then -(c * d) else if j = 1 then 1 else 0
  have hsum : ∑ j ∈ Finset.range p, ι (g j) * z ^ j = z - ι (c * d) := by
    rw [← Finset.sum_subset (s₁ := {0, 1}) ?_ fun j _ hj => ?_]
    · simp [g, sub_eq_neg_add]
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_range.2 hp.out.pos
      · exact Finset.mem_range.2 hp.out.one_lt
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [g, hj.1, hj.2]
  have hle : w z ≤ (Finset.range p).sup fun j => v (g j) * w z ^ j := by
    refine le_trans ?_ (Finset.le_sup (f := fun j => v (g j) * w z ^ j)
      (Finset.mem_range.2 hp.out.one_lt))
    simp [g]
  rw [← horth, hsum] at hle
  exact absurd hlt (not_lt.2 hle)

end Lift

end HasseSchmidtMap

end Singularity
