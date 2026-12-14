/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.ArtinSchreierRadius
import Singularity.Flows.CorankOneInvariants

/-!
# The radius drops through an Artin-Schreier extension

This file proves Example 18.5.3 of Volume 10. Let `K = k(x, y)` with `y = ∑_m x^{q_m}` and `θ(g)(t) = g(x, y + t)` the translation along `y` of Example 18.3.9, of radius `|x| = e^{-1}` (`Singularity.CorankOne.translation_radius`), where `k` has characteristic `p` and no `ℓ_m` is zero in `k`. Put `h = y / x^{p + 1}`, so that `v(h) = q_0 - p - 1 = -p - 1/ℓ_0`, and let `L = K(z)` with `z^p - z = h`. Then:

* the extension has degree `p`: `Z^p - Z - h` is irreducible over `K`;
* for every valuation `w` of `L` extending `v`, `|z|^p = |h|` and `|z| > 1`;
* the extension `Θ` of `θ` to `L` of Proposition 18.5.4 has `Θ_{p^j}(z) = -x^{-(p + 1) p^j}` and `Θ_m(z) = 0` when `m ≥ 1` is not a power of `p`;
* its radius drops: `r(Θ) ≤ |x|^{p + 1} = e^{-(p + 1)} < e^{-1} = r(θ)`.

The proofs are the book's. The value group of `K` lies in the group `G = ∑_m (1/ℓ_m) ℤ` (`Singularity.CorankOne.order_ev_mem`), and every element of `G` is `n/d` with `p ∤ d`, since `p` divides no `ℓ_m`. A root `c ∈ K` of `Z^p - Z - h` would have `|c| > 1` and `|c|^p = |h|`, that is `p v(c) = -p - 1/ℓ_0`; multiplying by `ℓ_0 d` shows that `p` divides `d`. So `|h| > 1` is not a `p`-th power of a value of `K`, and Proposition 19.3.1(c) gives the size of `z`. Since `θ(h) = h + x^{-(p + 1)} t`, the correction `Λ = -∑_j δ^{p^j}` of Proposition 18.5.4 has `δ = x^{-(p + 1)} t`. For the radius bound, the condition `|Θ_{p^j}(z)| Λ^{p^j} ≤ |z|` of Definition 18.3.2 reads `(e^{p + 1} Λ)^{p^j} ≤ |z|`, which fails for large `j` when `e^{p + 1} Λ > 1`. The book reads the same condition as `Λ ≤ e^{-(p + 1)} |z|^{1/p^j}`; the bound is the same. The exact radius of `Θ` is not computed, in the book or here.

## Main definitions

* `Singularity.CorankOne.invXPow`: the element `x^{-n}` of `K = k(x)(y)`.
* `Singularity.CorankOne.asElement`: the element `h = y / x^{p + 1}` of `K`.

## Main results

* `Singularity.HasseSchmidtMap.radius_le_inv_of_coeff_pow`: if `|θ_{p^j}(g)| = a^{p^j}` for all `j`, then `r(θ) ≤ 1/a`.
* `Singularity.HasseSchmidtMap.coeff_artinSchreierExtend_root`, `Singularity.HasseSchmidtMap.coeff_artinSchreierExtend_root_of_ne`: if `θ(h) = h + c t`, then `Θ_{p^j}(z) = -c^{p^j}`, and `Θ_m(z) = 0` for `m ≥ 1` not a power of `p`.
* `Singularity.HasseSchmidtMap.radius_artinSchreierExtend_le`: if `θ(h) = h + c t` with `c ≠ 0`, then `r(Θ) ≤ 1/|c|`.
* `Singularity.CorankOne.valuation_asElement_ne_pow`: `|h|` is not a `p`-th power of a value of `K`.
* `Singularity.CorankOne.irreducible_asElement`: Example 18.5.3, `[L : K] = p`.
* `Singularity.CorankOne.valuation_root_asElement`: Example 18.5.3, `|z|^p = |h|` and `|z| > 1`.
* `Singularity.CorankOne.radius_artinSchreierExtend_asElement`: Example 18.5.3, `r(Θ) ≤ |x|^{p + 1} < |x| = r(θ)`.
-/

open PowerSeries NNReal ENNReal

noncomputable section

namespace Singularity

namespace HasseSchmidtMap

section Bound

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {θ : HasseSchmidtMap K}

/-- Let `p ≥ 2`, `g ∈ K` and `a > 0` with `|θ_{p^j}(g)| = a^{p^j}` for all `j`. Then `r(θ) ≤ 1/a`: for `Λ` with `a Λ > 1` the numbers `|θ_{p^j}(g)| Λ^{p^j} = (a Λ)^{p^j}` are unbounded, so some of them exceed `|g|`. -/
theorem radius_le_inv_of_coeff_pow {p : ℕ} (hp : 1 < p) {g : K} {a : ℝ≥0} (ha0 : a ≠ 0)
    (ha : ∀ j, v (θ.coeff (p ^ j) g) = a ^ p ^ j) : θ.radius v ≤ (a⁻¹ : ℝ≥0) := by
  refine radius_le fun Λ _ hΛ => ENNReal.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
  have h1 : 1 < a * Λ := by
    have := mul_lt_mul_of_pos_left hlt (pos_iff_ne_zero.2 ha0)
    rwa [mul_inv_cancel₀ ha0] at this
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v g) h1
  have hle : (a * Λ) ^ p ^ n ≤ v g := by
    have := hΛ g (p ^ n)
    rwa [ha, ← mul_pow] at this
  exact (hn.trans_le ((pow_le_pow_right₀ h1.le (Nat.lt_pow_self (n := n) hp).le).trans hle)).false

end Bound

section Correction

variable {R : Type*} [CommRing R] {p : ℕ}

/-- For `δ = a t`, the coefficient of `t^{p^j}` in `Λ = -∑_i δ^{p^i}` is `-a^{p^j}`. -/
theorem coeff_artinSchreierCorrection_C_mul_X (hp : 1 < p) (a : R) (j : ℕ) :
    PowerSeries.coeff (p ^ j) (artinSchreierCorrection p (C a * X)) = -a ^ p ^ j := by
  rw [artinSchreierCorrection, PowerSeries.coeff_mk, Finset.sum_eq_single j]
  · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow,
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · intro i _ hij
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right_of_eq_false _ _
      (eq_false fun h => hij (Nat.pow_right_injective hp h).symm)]
  · exact fun hj => absurd (Finset.mem_range.2 (Nat.lt_succ_of_lt (Nat.lt_pow_self (n := j) hp))) hj

/-- For `δ = a t`, the coefficient of `t^m` in `Λ = -∑_i δ^{p^i}` is `0` when `m` is not a power of `p`. -/
theorem coeff_artinSchreierCorrection_C_mul_X_of_ne (a : R) {m : ℕ} (hm : ∀ j, m ≠ p ^ j) :
    PowerSeries.coeff m (artinSchreierCorrection p (C a * X)) = 0 := by
  rw [artinSchreierCorrection, PowerSeries.coeff_mk, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow,
    ite_eq_right_of_eq_false _ _ (eq_false (hm i))]

end Correction

section Lift

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {h : K}

local notation "z" => AdjoinRoot.root (artinSchreierPoly p h)
local notation "ι" => AdjoinRoot.of (artinSchreierPoly p h)

variable [Fact (Irreducible (artinSchreierPoly p h))] {v : Valuation K ℝ≥0}
  {w : Valuation (AdjoinRoot (artinSchreierPoly p h)) ℝ≥0} {θ : HasseSchmidtMap K} {c : K}

/-- If `θ(h) = h + c t`, then `Θ(z) = z - ∑_j c^{p^j} t^{p^j}`, so `Θ_{p^j}(z) = -c^{p^j}`. -/
theorem coeff_artinSchreierExtend_root (hθh : θ.toRingHom h = C h + C c * X) (j : ℕ) :
    (θ.artinSchreierExtend p h).coeff (p ^ j) z = -ι c ^ p ^ j := by
  rw [coeff_apply, artinSchreierExtend_root, hθh, add_sub_cancel_left, map_mul, PowerSeries.map_C,
    PowerSeries.map_X, map_add, PowerSeries.coeff_C,
    ite_eq_right_of_eq_false _ _ (eq_false (pow_ne_zero j hp.out.ne_zero)), zero_add,
    coeff_artinSchreierCorrection_C_mul_X hp.out.one_lt]

/-- If `θ(h) = h + c t`, then `Θ_m(z) = 0` when `m ≥ 1` is not a power of `p`. -/
theorem coeff_artinSchreierExtend_root_of_ne (hθh : θ.toRingHom h = C h + C c * X) {m : ℕ}
    (hm0 : m ≠ 0) (hm : ∀ j, m ≠ p ^ j) : (θ.artinSchreierExtend p h).coeff m z = 0 := by
  rw [coeff_apply, artinSchreierExtend_root, hθh, add_sub_cancel_left, map_mul, PowerSeries.map_C,
    PowerSeries.map_X, map_add, PowerSeries.coeff_C, ite_eq_right_of_eq_false _ _ (eq_false hm0),
    zero_add, coeff_artinSchreierCorrection_C_mul_X_of_ne _ hm]

/-- If `θ(h) = h + c t` with `c ≠ 0` and `w` extends `v`, then the extension `Θ` of `θ` to `L` has radius `r(Θ) ≤ 1/|c|`: the condition `|Θ_{p^j}(z)| Λ^{p^j} ≤ |z|` fails for large `j` when `|c| Λ > 1`. -/
theorem radius_artinSchreierExtend_le (hw : ∀ g, w (ι g) = v g)
    (hθh : θ.toRingHom h = C h + C c * X) (hc : c ≠ 0) :
    (θ.artinSchreierExtend p h).radius w ≤ ((v c)⁻¹ : ℝ≥0) :=
  radius_le_inv_of_coeff_pow hp.out.one_lt (v.ne_zero_iff.2 hc) fun j => by
    rw [coeff_artinSchreierExtend_root hθh, Valuation.map_neg, map_pow, hw]

end Lift

end HasseSchmidtMap

namespace CorankOne

open HahnSeries Charts

section Drop

variable (k : Type*) [Field k]

/-- The element `x^{-n}` of `K = k(x)(y)`. -/
def invXPow (n : ℕ) : RatFunc (RatFunc k) :=
  algebraMap (RatFunc k) (RatFunc (RatFunc k)) (RatFunc.X ^ n)⁻¹

/-- The element `h = y / x^{p + 1}` of `K = k(x)(y)` of Example 18.5.3. -/
def asElement (p : ℕ) : RatFunc (RatFunc k) :=
  RatFunc.X * invXPow k (p + 1)

variable {k}

/-- The translation along `y` sends `h = y / x^{p + 1}` to `h + x^{-(p + 1)} t`. -/
theorem translate_asElement (p : ℕ) :
    RatFuncTranslation.translate (asElement k p) =
      PowerSeries.C (asElement k p) + PowerSeries.C (invXPow k (p + 1)) * PowerSeries.X := by
  have hconst (a : RatFunc k) : RatFuncTranslation.translate
      (algebraMap (RatFunc k) (RatFunc (RatFunc k)) a) =
        PowerSeries.C (algebraMap (RatFunc k) (RatFunc (RatFunc k)) a) := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, RatFuncTranslation.translate_algebraMap_C]
  have hX : RatFuncTranslation.translate (RatFunc.X : RatFunc (RatFunc k)) =
      PowerSeries.C RatFunc.X + PowerSeries.X := by
    rw [← RatFunc.algebraMap_X, RatFuncTranslation.translate_algebraMap_X]
  rw [asElement, invXPow, map_mul, hconst, hX, map_mul]
  ring

variable {κ : Type*} [Field κ] [Algebra k κ] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ)
  (hprime : ∀ m, (ℓ m).Prime)

/-- The point `y` is the image of `Y`. -/
theorem ev_X : RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
    (fun _ hP => eval₂_ne_zero hℓ hprime hP) RatFunc.X = tail κ (expo_strictMono hℓ hprime) 0 := by
  rw [← RatFunc.algebraMap_X, RatFuncTranslation.ev_algebraMap, Polynomial.eval₂_X]

/-- The image of `x^{-n}` is `(t^n)⁻¹`. -/
theorem ev_invXPow (n : ℕ) :
    RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) (invXPow k n) = (single (n : ℝ) (1 : κ))⁻¹ := by
  rw [invXPow, RatFuncTranslation.ev_algebraMap_self, map_inv₀, map_pow, embed_X, single_pow,
    one_pow, nsmul_eq_mul, mul_one]

/-- The image of `h` times `x^{p + 1}` is `y`. -/
theorem ev_asElement_mul (p : ℕ) :
    RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) (asElement k p) * single ((p + 1 : ℕ) : ℝ) 1 =
      tail κ (expo_strictMono hℓ hprime) 0 := by
  rw [asElement, map_mul, ev_X hℓ hprime, ev_invXPow hℓ hprime, mul_assoc,
    inv_mul_cancel₀ (single_ne_zero (one_ne_zero : (1 : κ) ≠ 0)), mul_one]

/-- `h ≠ 0` in `Ω`, of order `v(h) = q_0 - p - 1 = -p - 1/ℓ_0`. -/
theorem order_ev_asElement (p : ℕ) :
    RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) (asElement k p) ≠ 0 ∧
    (RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) (asElement k p)).order = expo ℓ 0 - (p + 1) := by
  have hmul := ev_asElement_mul (k := k) (κ := κ) hℓ hprime p
  have h1 : (1 : κ) ≠ 0 := one_ne_zero
  have h0 : RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) (asElement k p) ≠ 0 := fun h =>
    tail_ne_zero (κ := κ) (expo_strictMono hℓ hprime) 0 (by rw [← hmul, h, zero_mul])
  refine ⟨h0, ?_⟩
  have := congrArg HahnSeries.order hmul
  rw [CorankOne.order_mul_eq_add h0 (single_ne_zero h1), order_single h1, order_tail] at this
  push_cast at this
  linarith

include hprime in
/-- If `p` divides no `ℓ_m`, every element of `G = ∑_m (1/ℓ_m) ℤ` is `n/d` with `p ∤ d`. -/
theorem exists_mul_eq_int_of_mem_valueGroup {p : ℕ} (hp : p.Prime) (hℓp : ∀ m, ¬ p ∣ ℓ m)
    {γ : ℝ} (hγ : γ ∈ valueGroup ℓ) : ∃ d : ℕ, ¬ p ∣ d ∧ ∃ n : ℤ, γ * d = n := by
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    refine ⟨ℓ m, hℓp m, 1, ?_⟩
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (hprime m).ne_zero), Int.cast_one]
  | zero => exact ⟨1, hp.not_dvd_one, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, n, hn⟩ := hx
    obtain ⟨d', hd', n', hn'⟩ := hy
    refine ⟨d * d', fun h => (hp.dvd_mul.1 h).elim hd hd', n * d' + n' * d, ?_⟩
    push_cast
    linear_combination (d' : ℝ) * hn + (d : ℝ) * hn'
  | neg x _ hx =>
    obtain ⟨d, hd, n, hn⟩ := hx
    refine ⟨d, hd, -n, ?_⟩
    push_cast
    linear_combination -hn

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] (hchar : ∀ m, (ℓ m : k) ≠ 0)
include hchar

/-- Example 18.5.3: `|h| > 1`, and `|h|` is not the `p`-th power of a value of `K`. The value `v(c)` of a nonzero `c ∈ K` lies in `G`, so it is `n/d` with `p ∤ d`, while `p v(c) = v(h) = -p - 1/ℓ_0` would give `d = -p ℓ_0 (d + n)`. -/
theorem valuation_asElement_ne_pow :
    1 < absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) (fun _ hP => eval₂_ne_zero hℓ hprime hP))
      (asElement k p) ∧
    ∀ c, absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) (fun _ hP => eval₂_ne_zero hℓ hprime hP))
      (asElement k p) ≠ absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) (fun _ hP => eval₂_ne_zero hℓ hprime hP)) c ^ p := by
  obtain ⟨h0, hord⟩ := order_ev_asElement (k := k) (κ := κ) hℓ hprime p
  set E := RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
    (fun _ hP => eval₂_ne_zero hℓ hprime hP) with hE
  have hℓp (m : ℕ) : ¬ p ∣ ℓ m := fun h => hchar m ((CharP.cast_eq_zero_iff k p (ℓ m)).2 h)
  have hl : (ℓ 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hprime 0).ne_zero
  refine ⟨?_, fun c hc => ?_⟩
  · rw [Valuation.comap_apply, ← not_le, ← (absVal (κ := κ)).map_one, absVal_le_iff, not_le,
      orderTop_one, ← order_eq_orderTop_of_ne_zero h0, hord, ← WithTop.coe_zero,
      WithTop.coe_lt_coe]
    linarith [expo_lt_one hprime 0, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  rw [Valuation.comap_apply, Valuation.comap_apply, ← map_pow, absVal_eq_iff] at hc
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [map_zero, zero_pow hp.out.ne_zero, orderTop_zero, ← order_eq_orderTop_of_ne_zero h0] at hc
    exact WithTop.coe_ne_top hc
  have hEc : E c ≠ 0 := (_root_.map_ne_zero E).2 hc0
  have hpow (n : ℕ) : (E c ^ n).order = n * (E c).order := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, CorankOne.order_mul_eq_add (pow_ne_zero n hEc) hEc, ih]
      push_cast
      ring
  rw [← order_eq_orderTop_of_ne_zero h0, ← order_eq_orderTop_of_ne_zero (pow_ne_zero p hEc),
    WithTop.coe_inj, hpow, hord, expo] at hc
  obtain ⟨d, hd, n, hn⟩ : ∃ d : ℕ, ¬ p ∣ d ∧ ∃ n : ℤ, (E c).order * d = n :=
    exists_mul_eq_int_of_mem_valueGroup hprime hp.out hℓp (order_ev_mem hℓ hprime hc0)
  have hLL : (ℓ 0 : ℝ) * (ℓ 0 : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hl
  have key : ((d : ℤ) : ℝ) = (((p : ℤ) * (-(ℓ 0 * d + ℓ 0 * n)) : ℤ) : ℝ) := by
    push_cast
    linear_combination (-((ℓ 0 : ℝ) * d)) * hc - ((p : ℝ) * ℓ 0) * hn - (d : ℝ) * hLL
  exact hd (Int.natCast_dvd_natCast.1 ⟨_, Int.cast_injective key⟩)

include hℓ hprime in
/-- **Example 18.5.3**, the degree: `Z^p - Z - h` is irreducible over `K`, so `[L : K] = p`. A root `c ∈ K` would have `v(c^p - c) = v(h)`, which `valuation_asElement_ne_pow` rules out. -/
theorem irreducible_asElement : Irreducible (artinSchreierPoly p (asElement k p)) := by
  obtain ⟨h1, hpow⟩ := valuation_asElement_ne_pow (k := k) (κ := k) hℓ hprime hchar
  refine artinSchreierPoly_irreducible p fun c hc => ?_
  exact valuation_ne_valuation_pow_sub_self _ hp.out.two_le h1 hpow c
    (by rw [sub_eq_zero.1 hc])

variable [Fact (Irreducible (artinSchreierPoly p (asElement k p)))]
  {w : Valuation (AdjoinRoot (artinSchreierPoly p (asElement k p))) ℝ≥0}

/-- **Example 18.5.3**, the size of `z`: for every valuation `w` of `L` extending `v`, `|z|^p = |h|` and `|z| > 1`. -/
theorem valuation_root_asElement
    (hw : ∀ g, w (AdjoinRoot.of _ g) = absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) (fun _ hP => eval₂_ne_zero hℓ hprime hP)) g) :
    w (AdjoinRoot.root _) ^ p = absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) (fun _ hP => eval₂_ne_zero hℓ hprime hP))
      (asElement k p) ∧ 1 < w (AdjoinRoot.root _) := by
  obtain ⟨h1, hpow⟩ := valuation_asElement_ne_pow (k := k) (κ := κ) hℓ hprime hchar
  have hz := (HasseSchmidtMap.orthogonal_of_one_lt hw h1 hpow).2
  refine ⟨hz, not_le.1 fun hle => ?_⟩
  rw [← hz] at h1
  exact not_le.2 h1 (pow_le_one₀ zero_le hle)

/-- **Example 18.5.3**, the radius drops: the extension `Θ` to `L` of the translation `θ` along `y` has radius `r(Θ) ≤ |x|^{p + 1} = e^{-(p + 1)}`, less than `r(θ) = |x| = e^{-1}`. -/
theorem radius_artinSchreierExtend_asElement [IsAlgClosed κ]
    (hw : ∀ g, w (AdjoinRoot.of _ g) = absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) (fun _ hP => eval₂_ne_zero hℓ hprime hP)) g) :
    (RatFuncTranslation.translation.artinSchreierExtend p (asElement k p)).radius w ≤
      absVal (single ((p + 1 : ℕ) : ℝ) (1 : κ)) ∧
    (absVal (single ((p + 1 : ℕ) : ℝ) (1 : κ)) : ℝ≥0∞) <
      RatFuncTranslation.translation.radius (absVal.comap (RatFuncTranslation.ev
        (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
        fun _ hP => eval₂_ne_zero hℓ hprime hP)) := by
  refine ⟨?_, ?_⟩
  · have hc : invXPow k (p + 1) ≠ 0 :=
      (map_ne_zero _).2 (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero))
    have := HasseSchmidtMap.radius_artinSchreierExtend_le (θ := RatFuncTranslation.translation)
      hw (translate_asElement p) hc
    rwa [Valuation.comap_apply, ev_invXPow hℓ hprime, map_inv₀, inv_inv] at this
  · have h1 : (1 : κ) ≠ 0 := one_ne_zero
    rw [translation_radius hℓ hprime hchar, ENNReal.coe_lt_coe, ← not_le, absVal_le_iff,
      orderTop_single h1, orderTop_single h1, WithTop.coe_le_coe, not_le]
    have : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
    push_cast
    linarith

end Drop

end CorankOne

end Singularity
