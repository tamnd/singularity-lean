/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableIdeals
import Singularity.Link.IntegralClosure

/-!
# Stability as integral closure

This file turns the norm condition of a stable ideal of a link frame (`LinkFrame.IsStable`) into integral closure memberships at the stalks. It is item PC.4s.1 of the route change for Statement P on issue #1432, the first part of the stable step (Proposition 9.3.5 for stable ideals).

Let `X` be integral and locally Noetherian, `π` an ideal sheaf, `x` a point of `V(π)` with normal local ring and `π_x = (g)` with `g ≠ 0`. Let `J` be an ideal sheaf with `J_x ≠ 0`, `q` a rational function and `γ` a real number. Then `|q|_w ≤ e^γ |J|_w` at every point `w` of the link `L(X, π)` centred at `x` exactly when, for all naturals `a`, `b`, `c` with `b > 0` and `bγ ≤ a - c`, the rational function `q^b g^a` lies in `𝒪_{X,x}` and is integral over `J_x^b g^c` (`BethPoint.normLE_iff_isIntegralOverIdeal`). The factor `g^c` is there because `γ` may be negative. For a link frame, with `γ = -m log Λ_i`, this describes stability (`LinkFrame.isStable_iff_isIntegralOverIdeal`).

## The proof

From the memberships to the norms (`BethPoint.normLE_of_isIntegralOverIdeal`), at any point `w` with `|g|_w = e⁻¹`: an element integral over an ideal has value at most the norm of the ideal (Proposition 7.1.6(3)), so `|q|^b e^(-a) ≤ |J|^b e^(-c)`, that is `|q| ≤ e^((a - c)/b) |J|`. The case `b = 1` writes `q = y₀ / g^(a₀)` with `y₀` in the local ring, and letting `(a - c)/b` tend to `γ` gives `|y₀| ≤ e^γ |J| |g^(a₀)|`. This holds also at points that are not valuative.

From the norms to the memberships (`BethPoint.isIntegralOverIdeal_of_normLE`): every discrete valuation `v` that dominates `𝒪_{X,x}` has `v(g) > 0`, so after rescaling it is a point of the link centred at `x` (`BethPoint.ofValuation`, `BethPoint.linkRetraction`, Proposition 7.3.6(3)). There `|q^b g^a| ≤ e^(bγ - a) |J|^b ≤ |J^b g^c|`, so `v(q^b g^a) ≥ v(J_x^b g^c)`. The dominating valuative criterion for elements of the fraction field of a normal Noetherian local domain (`exists_isIntegralOverIdeal_of_forall_valuation`) concludes. It reduces to Theorem 6.2.6 (`isIntegralOverIdeal_iff_forall_valuation`): for `z = r / s`, first `r` is integral over `(s)`, so `r ∈ (s)` since the ring is normal, and then `z` is integral over `I`.

A pole of `q` along a divisor through `x` that is not in `V(π)` is seen by the valuations that dominate `𝒪_{X,x}`, so only the points of the link centred at `x` are needed. The case `J = 𝒪_X`, `b = 1` says that a rational function bounded on the points of the link centred at `x` becomes regular at `x` after multiplication by a power of `g` (`BethPoint.exists_algebraMap_eq_mul_pow_of_normLE`).

## Main results

* `exists_isIntegralOverIdeal_of_forall_valuation`: the dominating valuative criterion for elements of the fraction field of a normal Noetherian local domain.
* `BethPoint.normLE_of_isIntegralOverIdeal`, `BethPoint.isIntegralOverIdeal_of_normLE`, `BethPoint.normLE_iff_isIntegralOverIdeal`: norm bounds on the link as integral closure memberships.
* `BethPoint.exists_algebraMap_eq_mul_pow_of_normLE`: bounded rational functions are regular up to a power of `g`.
* `LinkFrame.isStable_iff_isIntegralOverIdeal`: stability of an ideal of a link frame as integral closure memberships.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing PowerSeries Filter Topology
open scoped NNReal WithZero

universe u

namespace Singularity

/-- The dominating valuative criterion for elements of the fraction field. Let `R` be a normal Noetherian local domain with fraction field `K`, `I ≠ 0` an ideal and `z ∈ K`. If `v(z) ≥ v(I)` for every discrete valuation `v` of `K` that dominates `R`, then `z ∈ R` and `z` is integral over `I`. Write `z = r / s`. Then `v(r) ≥ v(s)` for every such `v`, since `v(z) ≥ v(I) ≥ 0`, so `r` is integral over `(s)` by Theorem 6.2.6, and `r ∈ (s)` because `R` is normal. So `z ∈ R`, and Theorem 6.2.6 again shows that `z` is integral over `I`. -/
theorem exists_isIntegralOverIdeal_of_forall_valuation {R K : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
    [IsFractionRing R K] {I : Ideal R} (hI : I ≠ ⊥) (z : K)
    (H : ∀ v : Valuation K ℤᵐ⁰, (∀ r, v (algebraMap R K r) ≤ 1) →
      (∀ r ∈ maximalIdeal R, v (algebraMap R K r) < 1) → ∃ g ∈ I, v z ≤ v (algebraMap R K g)) :
    ∃ y : R, algebraMap R K y = z ∧ IsIntegralOverIdeal I y := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) (K := K) z
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : algebraMap R K s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hs0
  have hr : IsIntegralOverIdeal (Ideal.span {s}) r := by
    refine (isIntegralOverIdeal_iff_forall_valuation (K := K)
      (by rwa [Ne, Ideal.span_singleton_eq_bot]) r).2 fun v h1 hm => ?_
    obtain ⟨g, -, hle⟩ := H v h1 hm
    refine ⟨s, Ideal.mem_span_singleton_self s, ?_⟩
    have hz : algebraMap R K r = algebraMap R K r / algebraMap R K s * algebraMap R K s :=
      (div_mul_cancel₀ _ hsK).symm
    rw [hz, map_mul]
    exact (mul_le_mul' (hle.trans (h1 g)) le_rfl).trans_eq (one_mul _)
  have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hr
  rw [Algebra.integralClosurePow_span_singleton hs0, pow_one] at hmem
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hmem
  have hy : algebraMap R K (y * s) / algebraMap R K s = algebraMap R K y := by
    rw [map_mul, mul_div_cancel_right₀ _ hsK]
  rw [hy] at H ⊢
  exact ⟨y, rfl, (isIntegralOverIdeal_iff_forall_valuation (K := K) hI y).2 H⟩

namespace BethPoint

variable {X : Scheme.{u}}

/-- An element integral over an ideal `I` of the local ring at the centre has value at most `|I|_w` (Proposition 7.1.6(3)). -/
theorem seminorm_le_of_isIntegralOverIdeal (w : BethPoint X)
    {I : Ideal (X.presheaf.stalk w.centre)} {f : X.presheaf.stalk w.centre}
    (hf : IsIntegralOverIdeal I f) : w.seminorm f ≤ w.norm I := by
  obtain ⟨N, hN, a, ha, hf⟩ := hf
  refine seminormIdeal_le_of_integral w.le_one hN a (fun i _ => ha i) ?_
  rw [← hf, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => a i * f ^ (N - i)) 0 N 1]
  rfl

/-- `|J^b g^c|_w = |J|_w^b e^(-c)` when `|g|_w = e⁻¹`. -/
theorem norm_pow_mul_span_pow (w : BethPoint X) {g : X.presheaf.stalk w.centre}
    (hg : w.seminorm g = Real.exp (-1)) (J : Ideal (X.presheaf.stalk w.centre)) (b c : ℕ) :
    w.norm (J ^ b * Ideal.span {g ^ c}) = w.norm J ^ b * Real.exp (-(c : ℝ)) := by
  rw [norm, seminormIdeal_mul w.le_one, seminormIdeal_pow w.le_one,
    seminormIdeal_span_singleton w.le_one, map_pow, hg, ← Real.exp_nat_mul, mul_neg_one]
  rfl

variable [IsIntegral X]

/-- **Stability as integral closure**, from the memberships to the norms. Let `w` be a point of `X^beth` and `g` an element of the local ring at its centre with `|g|_w = e⁻¹`. If `q^b g^a` lies in the local ring and is integral over `J^b g^c` whenever `b > 0` and `bγ ≤ a - c`, then `|q|_w ≤ e^γ |J|_w`. The case `b = 1` writes `q = y₀ / g^(a₀)`. For `b ≥ 1` and `d = ⌈bγ⌉`, the element `y₀^b g^(d⁺)` is `q^b g^(a₀ b + d⁺)`, integral over `J^b g^(a₀ b + d⁻)`, so `|y₀|^b e^(-d⁺) ≤ |J|^b e^(-a₀ b - d⁻)`, that is `|y₀| ≤ |J| e^(γ - a₀ + 1/b)`. Then `b → ∞`. -/
theorem normLE_of_isIntegralOverIdeal (w : BethPoint X) {g : X.presheaf.stalk w.centre}
    (hg : w.seminorm g = Real.exp (-1)) {J : Ideal (X.presheaf.stalk w.centre)}
    {q : X.functionField} {γ : ℝ}
    (h : ∀ a b c : ℕ, 0 < b → (b : ℝ) * γ ≤ a - c → ∃ y, algebraMap _ X.functionField y =
      q ^ b * algebraMap _ _ g ^ a ∧ IsIntegralOverIdeal (J ^ b * Ideal.span {g ^ c}) y) :
    w.NormLE q (Real.exp γ * w.norm J) := by
  have hJ0 : 0 ≤ w.norm J := seminormIdeal_nonneg _
  have hgpow : ∀ n : ℕ, w.seminorm (g ^ n) = Real.exp (-(n : ℝ)) := fun n => by
    rw [map_pow, hg, ← Real.exp_nat_mul, mul_neg_one]
  have hinj := IsFractionRing.injective (X.presheaf.stalk w.centre) X.functionField
  -- The case `b = 1`.
  set a₀ := (⌈γ⌉).toNat
  obtain ⟨y₀, hy₀, -⟩ := h a₀ 1 (-⌈γ⌉).toNat one_pos (by
    rw [Nat.cast_one, one_mul]
    have h1 : ((a₀ : ℤ) : ℝ) - (((-⌈γ⌉).toNat : ℤ) : ℝ) = (⌈γ⌉ : ℝ) := by
      rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
    push_cast at h1
    rw [h1]
    exact Int.le_ceil γ)
  rw [pow_one] at hy₀
  -- The bound for each `b ≥ 1`.
  have hb : ∀ b : ℕ, 0 < b →
      w.seminorm y₀ ≤ w.norm J * Real.exp (γ - a₀) * Real.exp (1 / b) := by
    intro b hb
    set d := ⌈(b : ℝ) * γ⌉
    obtain ⟨y, hy, hyI⟩ := h (a₀ * b + d.toNat) b (a₀ * b + (-d).toNat) hb (by
      have h1 : ((d.toNat : ℤ) : ℝ) - (((-d).toNat : ℤ) : ℝ) = (d : ℝ) := by
        rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
      push_cast at h1 ⊢
      linarith [Int.le_ceil ((b : ℝ) * γ)])
    have hyy : y = y₀ ^ b * g ^ d.toNat := hinj (by
      rw [hy, map_mul, map_pow, map_pow, hy₀, mul_pow, mul_assoc, ← pow_mul, ← pow_add,
        mul_comm a₀ b])
    have hle := w.seminorm_le_of_isIntegralOverIdeal hyI
    rw [norm_pow_mul_span_pow w hg, hyy, map_mul, map_pow, hgpow] at hle
    have hd : (d : ℝ) < b * γ + 1 := Int.ceil_lt_add_one _
    have h1 : ((d.toNat : ℤ) : ℝ) - (((-d).toNat : ℤ) : ℝ) = (d : ℝ) := by
      rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
    push_cast at h1 hle
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    have key : w.seminorm y₀ ^ b ≤ (w.norm J * Real.exp (γ - a₀) * Real.exp (1 / b)) ^ b := by
      have e1 : w.seminorm y₀ ^ b = w.seminorm y₀ ^ b * Real.exp (-(d.toNat : ℝ)) *
          Real.exp (d.toNat : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have e2 : (w.norm J * Real.exp (γ - a₀) * Real.exp (1 / b)) ^ b =
          w.norm J ^ b * Real.exp (b * γ + 1 - a₀ * b) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc,
          ← Real.exp_add]
        congr 2
        field_simp
        ring
      rw [e1, e2]
      calc w.seminorm y₀ ^ b * Real.exp (-(d.toNat : ℝ)) * Real.exp (d.toNat : ℝ)
          ≤ w.norm J ^ b * Real.exp (-((a₀ : ℝ) * b + ((-d).toNat : ℝ))) *
              Real.exp (d.toNat : ℝ) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = w.norm J ^ b * Real.exp (d - a₀ * b) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            linarith
        _ ≤ w.norm J ^ b * Real.exp (b * γ + 1 - a₀ * b) := by
            gcongr
    exact (pow_le_pow_iff_left₀ (apply_nonneg _ _)
      (mul_nonneg (mul_nonneg hJ0 (Real.exp_pos _).le) (Real.exp_pos _).le) hb.ne').1 key
  -- The limit `b → ∞`.
  have hlim : Tendsto (fun b : ℕ => w.norm J * Real.exp (γ - a₀) * Real.exp (1 / b)) atTop
      (𝓝 (w.norm J * Real.exp (γ - a₀) * Real.exp 0)) :=
    tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp
      tendsto_one_div_atTop_nhds_zero_nat)
  rw [Real.exp_zero, mul_one] at hlim
  have hfin : w.seminorm y₀ ≤ w.norm J * Real.exp (γ - a₀) :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun b hb1 => hb b hb1⟩)
  refine ⟨y₀, g ^ a₀, by rw [hgpow]; exact Real.exp_pos _, by rw [map_pow, hy₀], ?_⟩
  rw [hgpow]
  calc w.seminorm y₀ ≤ w.norm J * Real.exp (γ - a₀) := hfin
    _ = Real.exp γ * w.norm J * Real.exp (-(a₀ : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

omit [IsIntegral X] in
/-- At a point of the link, a generator `g` of the stalk of `π` at the centre has `|g|_w = e⁻¹`. -/
theorem _root_.Singularity.LinkPoint.seminorm_eq_exp_of_stalkIdeal_eq {π : X.IdealSheafData}
    (w : LinkPoint X π) {g : X.presheaf.stalk w.centre}
    (hg : stalkIdeal π w.centre = Ideal.span {g}) : w.seminorm g = Real.exp (-1) := by
  have h := w.idealNorm_boundary
  rwa [idealNorm, norm, hg, seminormIdeal_span_singleton w.le_one] at h

variable [IsLocallyNoetherian X]

/-- The valuative step of `isIntegralOverIdeal_of_normLE`. Let `w` be a point of the link centred at `x` whose seminorm is `|f|_w = |f|_v^t` for a discrete valuation `v` and some `t > 0`, and let `π_x = (g)`. If `|q|_w ≤ e^γ |J|_w` and `bγ ≤ a - c`, then `v(q^b g^a)` is at most the value of some element of `J_x^b g^c`. Write `q = r / s` as given by the bound and take `h₀ ∈ J_x` with `|h₀|_w = |J|_w`; then `|r^b g^a|_w ≤ |h₀^b g^c s^b|_w`, and `v(s) ≠ 0` cancels. -/
theorem exists_valuation_le_of_normLE {π J : X.IdealSheafData} (w : LinkPoint X π) {x : X}
    (hw : w.centre = x) (v : Valuation X.functionField ℤᵐ⁰) {t : ℝ} (ht : 0 < t)
    (hv : ∀ f : X.presheaf.stalk w.centre, w.seminorm f =
      (WithZeroMulInt.toNNReal (e := (2 : ℝ≥0)) two_ne_zero
        (v (algebraMap _ X.functionField f)) : ℝ) ^ t)
    {g : X.presheaf.stalk x} (hg : stalkIdeal π x = Ideal.span {g}) {q : X.functionField}
    {γ : ℝ} (hq : w.NormLE q (Real.exp γ * w.idealNorm J)) {a b c : ℕ}
    (habc : (b : ℝ) * γ ≤ a - c) :
    ∃ z ∈ stalkIdeal J x ^ b * Ideal.span {g ^ c},
      v (q ^ b * algebraMap _ X.functionField g ^ a) ≤ v (algebraMap _ X.functionField z) := by
  subst hw
  have hφ := WithZeroMulInt.toNNReal_strictMono (e := (2 : ℝ≥0)) one_lt_two
  obtain ⟨r, s, hs, hqs, hrs⟩ := hq
  have hwg : w.seminorm g = Real.exp (-1) := w.seminorm_eq_exp_of_stalkIdeal_eq hg
  obtain ⟨h₀, hh₀, hJw⟩ :=
    exists_seminormIdeal_eq w.seminorm w.le_one (IsNoetherian.noetherian (stalkIdeal J w.centre))
  have hrs' : w.seminorm r ≤ Real.exp γ * (w.seminorm h₀ * w.seminorm s) := by
    rw [← mul_assoc]
    exact hrs.trans_eq (by rw [← hJw]; rfl)
  have hE : ∀ n : ℕ, Real.exp (-1) ^ n = Real.exp (-(n : ℝ)) := fun n => by
    rw [← Real.exp_nat_mul, mul_neg_one]
  -- The inequality at `w`.
  have key : w.seminorm (r ^ b * g ^ a) ≤ w.seminorm (h₀ ^ b * g ^ c * s ^ b) := by
    simp only [map_mul, map_pow, hwg, hE]
    have hZ : 0 ≤ w.seminorm h₀ * w.seminorm s :=
      mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    calc w.seminorm r ^ b * Real.exp (-(a : ℝ))
        ≤ (Real.exp γ * (w.seminorm h₀ * w.seminorm s)) ^ b * Real.exp (-(a : ℝ)) := by
          gcongr
      _ = (w.seminorm h₀ * w.seminorm s) ^ b * Real.exp (b * γ - a) := by
          rw [mul_pow, ← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add]
          ring
      _ ≤ (w.seminorm h₀ * w.seminorm s) ^ b * Real.exp (-(c : ℝ)) := by
          gcongr
          linarith
      _ = w.seminorm h₀ ^ b * Real.exp (-(c : ℝ)) * w.seminorm s ^ b := by ring
  -- The inequality for `v`.
  have key' : v (algebraMap _ X.functionField (r ^ b * g ^ a)) ≤
      v (algebraMap _ X.functionField (h₀ ^ b * g ^ c * s ^ b)) := by
    rw [hv, hv, Real.rpow_le_rpow_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) ht] at key
    exact hφ.le_iff_le.1 (NNReal.coe_le_coe.1 key)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact lt_irrefl _ hs
  have hS : v (algebraMap _ X.functionField s ^ b) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective _ X.functionField)).2 hs0)
  refine ⟨h₀ ^ b * g ^ c,
    Ideal.mul_mem_mul (Ideal.pow_mem_pow hh₀ b) (Ideal.mem_span_singleton_self _), ?_⟩
  have e1 : algebraMap _ X.functionField (r ^ b * g ^ a) =
      q ^ b * algebraMap _ X.functionField g ^ a * algebraMap _ X.functionField s ^ b := by
    rw [map_mul, map_pow, map_pow, ← hqs]
    ring
  have e2 : algebraMap _ X.functionField (h₀ ^ b * g ^ c * s ^ b) =
      algebraMap _ X.functionField (h₀ ^ b * g ^ c) * algebraMap _ X.functionField s ^ b := by
    rw [map_mul, map_pow (algebraMap _ _) s]
  have key'' : v (q ^ b * algebraMap _ X.functionField g ^ a) *
      v (algebraMap _ X.functionField s ^ b) ≤
      v (algebraMap _ X.functionField (h₀ ^ b * g ^ c)) *
      v (algebraMap _ X.functionField s ^ b) := by
    rw [← v.map_mul, ← v.map_mul, ← e1, ← e2]
    exact key'
  calc v (q ^ b * algebraMap _ X.functionField g ^ a)
      = v (q ^ b * algebraMap _ X.functionField g ^ a) *
          v (algebraMap _ X.functionField s ^ b) * (v (algebraMap _ X.functionField s ^ b))⁻¹ :=
        (mul_inv_cancel_right₀ hS _).symm
    _ ≤ v (algebraMap _ X.functionField (h₀ ^ b * g ^ c)) *
          v (algebraMap _ X.functionField s ^ b) * (v (algebraMap _ X.functionField s ^ b))⁻¹ :=
        mul_le_mul' key'' le_rfl
    _ = v (algebraMap _ X.functionField (h₀ ^ b * g ^ c)) := mul_inv_cancel_right₀ hS _

/-- **Stability as integral closure**, from the norms to the memberships. Let `x ∈ V(π)` have a normal local ring, with `π_x = (g)` and `g ≠ 0`, and let `J_x ≠ 0`. If `|q|_w ≤ e^γ |J|_w` at every point `w` of the link centred at `x`, then `q^b g^a` lies in `𝒪_{X,x}` and is integral over `J_x^b g^c` whenever `bγ ≤ a - c`. A discrete valuation `v` that dominates `𝒪_{X,x}` has `0 < |π| < 1`, so its rescaling is a point of the link centred at `x` (Proposition 7.3.6(3)); `exists_valuation_le_of_normLE` bounds `v(q^b g^a)` there, and `exists_isIntegralOverIdeal_of_forall_valuation` concludes. -/
theorem isIntegralOverIdeal_of_normLE {π J : X.IdealSheafData} {x : X}
    (hn : IsIntegrallyClosed (X.presheaf.stalk x)) (hx : x ∈ π.support)
    {g : X.presheaf.stalk x} (hg : stalkIdeal π x = Ideal.span {g}) (hg0 : g ≠ 0)
    (hJ : stalkIdeal J x ≠ ⊥) {q : X.functionField} {γ : ℝ}
    (h : ∀ w : LinkPoint X π, w.centre = x → w.NormLE q (Real.exp γ * w.idealNorm J))
    {a b c : ℕ} (habc : (b : ℝ) * γ ≤ a - c) :
    ∃ y, algebraMap _ X.functionField y = q ^ b * algebraMap _ _ g ^ a ∧
      IsIntegralOverIdeal (stalkIdeal J x ^ b * Ideal.span {g ^ c}) y := by
  have hI : stalkIdeal J x ^ b * Ideal.span {g ^ c} ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or, Ideal.span_singleton_eq_bot, ← Ideal.zero_eq_bot]
    exact ⟨pow_ne_zero b (by rwa [Ideal.zero_eq_bot]), pow_ne_zero c hg0⟩
  refine exists_isIntegralOverIdeal_of_forall_valuation hI _ fun v h1 hm => ?_
  let w₀ := ofValuation x v h1 hm
  have hw₀g : 0 < w₀.seminorm g := by
    have hv : v (algebraMap _ X.functionField g) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ X.functionField)).2 hg0
    show (0 : ℝ) < (WithZeroMulInt.toNNReal (e := (2 : ℝ≥0)) two_ne_zero
      (v (algebraMap _ X.functionField g)) : ℝ)
    exact_mod_cast WithZeroMulInt.toNNReal_pos _ hv
  have hband : w₀ ∈ band π :=
    ⟨hw₀g.trans_le (le_seminormIdeal w₀.le_one (hg ▸ Ideal.mem_span_singleton_self g)),
      (idealNorm_lt_one_iff w₀).2 hx⟩
  exact exists_valuation_le_of_normLE (linkRetraction π ⟨w₀, hband⟩) rfl v
    (linkExponent_pos hband) (fun f => rfl) hg (h _ rfl) habc

/-- **Stability as integral closure** (item PC.4s.1, step 2). Let `x ∈ V(π)` have a normal local ring, with `π_x = (g)`, `g ≠ 0` and `J_x ≠ 0`. Then `|q|_w ≤ e^γ |J|_w` at every point `w` of the link centred at `x` if and only if, for all naturals `a`, `b`, `c` with `b > 0` and `bγ ≤ a - c`, the rational function `q^b g^a` lies in `𝒪_{X,x}` and is integral over `J_x^b g^c`. -/
theorem normLE_iff_isIntegralOverIdeal {π J : X.IdealSheafData} {x : X}
    (hn : IsIntegrallyClosed (X.presheaf.stalk x)) (hx : x ∈ π.support)
    {g : X.presheaf.stalk x} (hg : stalkIdeal π x = Ideal.span {g}) (hg0 : g ≠ 0)
    (hJ : stalkIdeal J x ≠ ⊥) (q : X.functionField) (γ : ℝ) :
    (∀ w : LinkPoint X π, w.centre = x → w.NormLE q (Real.exp γ * w.idealNorm J)) ↔
      ∀ a b c : ℕ, 0 < b → (b : ℝ) * γ ≤ a - c → ∃ y, algebraMap _ X.functionField y =
        q ^ b * algebraMap _ _ g ^ a ∧
          IsIntegralOverIdeal (stalkIdeal J x ^ b * Ideal.span {g ^ c}) y := by
  refine ⟨fun h a b c _ habc => isIntegralOverIdeal_of_normLE hn hx hg hg0 hJ h habc,
    fun h w hw => ?_⟩
  subst hw
  exact w.toBethPoint.normLE_of_isIntegralOverIdeal (w.seminorm_eq_exp_of_stalkIdeal_eq hg) h

/-- **Bounded rational functions are regular** (item PC.4s.1, step 1). Let `x ∈ V(π)` have a normal local ring, with `π_x = (g)` and `g ≠ 0`. If `|q|_w ≤ C` at every point `w` of the link centred at `x`, then `q g^a ∈ 𝒪_{X,x}` for every natural `a ≥ log C`. This is the case `J = 𝒪_X`, `b = 1`, `c = 0` of `isIntegralOverIdeal_of_normLE`. -/
theorem exists_algebraMap_eq_mul_pow_of_normLE {π : X.IdealSheafData} {x : X}
    (hn : IsIntegrallyClosed (X.presheaf.stalk x)) (hx : x ∈ π.support)
    {g : X.presheaf.stalk x} (hg : stalkIdeal π x = Ideal.span {g}) (hg0 : g ≠ 0)
    {q : X.functionField} {C : ℝ} (hC : 0 < C)
    (h : ∀ w : LinkPoint X π, w.centre = x → w.NormLE q C) {a : ℕ} (ha : Real.log C ≤ a) :
    ∃ y : X.presheaf.stalk x, algebraMap _ X.functionField y = q * algebraMap _ _ g ^ a := by
  obtain ⟨y, hy, -⟩ := isIntegralOverIdeal_of_normLE (J := ⊤) (b := 1) (c := 0)
    (γ := Real.log C) hn hx hg hg0 (by rw [stalkIdeal_top]; exact top_ne_bot)
    (fun w hw => by rw [idealNorm_top, mul_one, Real.exp_log hC]; exact h w hw)
    (by simpa using ha)
  exact ⟨y, by rw [hy, pow_one]⟩

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame k)

/-- **Stability as integral closure** for a link frame (item PC.4s.1). An ideal sheaf `J` is stable exactly when it is invariant, `V(J) ⊆ V(π)`, and for every flow `θ_i`, every point `x ∈ V(π)` at which `θ_i` is read with `π_x = (g)`, every germ `f ∈ J_x`, every `m ≥ 1` and all naturals `a`, `b`, `c` with `b > 0` and `-b m log Λ_i ≤ a - c`, the rational function `θ_{i,m}(f)^b g^a` lies in `𝒪_{X,x}` and is integral over `J_x^b g^c`. This is `BethPoint.normLE_iff_isIntegralOverIdeal` with `γ = -m log Λ_i`, since `e^γ |J|_w = |J|_w / Λ_i^m`. -/
theorem isStable_iff_isIntegralOverIdeal (J : A.X.IdealSheafData) :
    A.IsStable J ↔ A.IsInvariant J ∧ (J.support : Set A.X) ⊆ A.boundary.support ∧
      ∀ i, ∀ x ∈ A.boundary.support, x ∈ A.Dom i →
        ∀ g, stalkIdeal A.boundary x = Ideal.span {g} →
        ∀ f ∈ stalkIdeal J x, ∀ m : ℕ, 0 < m → ∀ a b c : ℕ, 0 < b →
          -((b : ℝ) * m * Real.log (A.radius i)) ≤ a - c →
          ∃ y, algebraMap _ A.X.functionField y =
              coeff m (A.flow i (algebraMap _ _ f)) ^ b * algebraMap _ _ g ^ a ∧
            IsIntegralOverIdeal (stalkIdeal J x ^ b * Ideal.span {g ^ c}) y := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have hexp : ∀ i (m : ℕ) (N : ℝ),
      Real.exp (-(m * Real.log (A.radius i))) * N = N / A.radius i ^ m := fun i m N => by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos (A.radius_pos i) m), inv_mul_eq_div]
  constructor
  · rintro ⟨hinv, hsupp, hS⟩
    refine ⟨hinv, hsupp, fun i x hx hdx g hg f hf m hm a b c hb habc => ?_⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨a', ha', ha'g⟩ := A.boundary_invertible x
      rw [hg, Ideal.span_singleton_eq_bot.2 rfl] at ha'g
      exact nonZeroDivisors.ne_zero ha' (Ideal.span_singleton_eq_bot.1 ha'g.symm)
    by_cases hJ : stalkIdeal J x = ⊥
    · rw [hJ, Ideal.mem_bot] at hf
      subst hf
      exact ⟨0, by simp [zero_pow hb.ne'], isIntegralOverIdeal_zero _⟩
    · refine BethPoint.isIntegralOverIdeal_of_normLE (A.isIntegrallyClosed x) hx hg hg0 hJ
        (γ := -(m * Real.log (A.radius i))) (fun w hw => ?_) (by linarith)
      subst hw
      rw [hexp]
      exact hS.apply (mem_dom_iff.1 hdx) f hf m hm
  · rintro ⟨hinv, hsupp, H⟩
    refine ⟨hinv, hsupp, OnDomain.of_mem fun i w hw f hf m hm => ?_⟩
    have hx : w.centre ∈ A.boundary.support := (BethPoint.idealNorm_lt_one_iff w.toBethPoint).1
      (by rw [w.idealNorm_boundary]; exact (Real.exp_lt_exp.2 (by norm_num : (-1 : ℝ) < 0)).trans_eq Real.exp_zero)
    obtain ⟨g, -, hg⟩ := A.boundary_invertible w.centre
    have h := w.toBethPoint.normLE_of_isIntegralOverIdeal (w.seminorm_eq_exp_of_stalkIdeal_eq hg)
      (J := stalkIdeal J w.centre) (q := coeff m (A.flow i (algebraMap _ _ f)))
      (γ := -(m * Real.log (A.radius i)))
      (fun a b c hb habc => H i w.centre hx (mem_dom_iff.2 hw) g hg f hf m hm a b c hb
        (by linarith))
    rw [hexp] at h
    exact h

end LinkFrame

end Singularity
