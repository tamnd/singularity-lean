/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalComplete

/-!
# The Teichmueller section along an almost orthogonal `p`-basis

Let `κ` be a field of characteristic `p` with a valuation `w`, and let `u` be a finite `p`-basis of `κ` that is almost orthogonal with constant `γ`: `w (e_β(y) ^ p u^β) ≤ γ w(y)` for the coefficients `e_β(y)` of `y = ∑_β e_β(y) ^ p u^β`. Let `R` be a ring of characteristic `p` with a valuation `N`, let `s : κ → R` be an approximate ring section and `U` a family in `R` with `N(U_i) ≤ w(u_i)`. The iterates `s_0 = s`, `s_{n+1}(y) = ∑_β s_n(e_β y) ^ p U^β` are a Cauchy sequence for `N`. Mapped by a ring map `ι : R → Ω` into a complete valued field, they converge to a ring map `j : κ → Ω` with `j(u_i) = ι(U_i)` and `|j(y) - ι(s(y))| ≤ L w(y)`. This is item T6b of the passage from Statement F to Statement T (Question 25.2.2 of Volume 10): the construction of Cohen of a coefficient field of a complete local ring with imperfect residue field, with a pair of valuations in place of the adic topology.

## Main definitions

* `Singularity.TeichmullerSection.step`: the map `ψ ↦ (y ↦ ∑_β ψ(e_β y) ^ p U^β)`.
* `Singularity.TeichmullerSection.iter`: the iterates `s_n` of `step` from `s`.
* `Singularity.TeichmullerSection.Data`: the hypotheses on `γ`, `L`, `s` and `U`.

## Main results

* `Singularity.TeichmullerSection.Data.iter_succ_sub_le`: `N(s_{n+1}(y) - s_n(y)) ≤ L q^n w(y)` with `q = γ^2 L^(p-1) < 1`.
* `Singularity.TeichmullerSection.Data.exists_ringHom`: the limit `j` is a ring map with `j(u_i) = ι(U_i)` and `|j(y) - ι(s_n(y))| ≤ L q^n w(y)`.
* `Singularity.TeichmullerSection.Data.eq_of_forall_pow`: `j` fixes the elements that have compatible `p^e`-th roots for every `e`, such as the elements of a perfect subfield.

## The proof

The difference `s_{n+2} - s_{n+1}` is `∑_β (s_{n+1} - s_n)(e_β ·) ^ p U^β`, and the bound `B ↦ γ B^p` is a contraction near `0` since `γ L^(p-1) ≤ q < 1`. The limit `j` satisfies `j(y) = ∑_β j(e_β y) ^ p ι(U^β)`. For additivity, the defect `D(y, z) = j(y + z) - j(y) - j(z)` satisfies `D(y, z) = ∑_β D(e_β y, e_β z) ^ p ι(U^β)`, so a bound `B max(w y, w z)` improves to `γ B^p max(w y, w z)`, hence `D = 0`. For multiplicativity, write `u^α u^β = (u^C)^p u^J` with digits `J` and carries `C ∈ {0, 1}`; then the defect `E(y, z) = j(y z) - j(y) j(z)` is `∑_{α, β} (E(a b, u^C) + ι(U^C) E(a, b)) ^ p ι(U^J)` with `a = e_α y` and `b = e_β z`, and a bound `B w(y) w(z)` improves to `γ^2 B^p w(y) w(z)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped NNReal Topology

open Filter

namespace Singularity

namespace TeichmullerSection

open T3RationalComplete

section Lim

variable {Ω : Type*} [Field Ω] (vΩ : Valuation Ω ℝ≥0)

/-- A sequence with `|a_{n+1} - a_n| ≤ B q^n` and `q < 1` in a complete valued field has a limit `x` with `|x - a_n| ≤ B q^n`. The completeness is the hypothesis `hΩ` that every Cauchy sequence converges. -/
theorem exists_lim_of_complete
    (hΩ : ∀ a : ℕ → Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → vΩ (a i - a j) < ε) →
      ∃ x : Ω, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → vΩ (a i - x) < ε)
    {a : ℕ → Ω} {B q : ℝ≥0} (hq : q < 1) (ha : ∀ n, vΩ (a (n + 1) - a n) ≤ B * q ^ n) :
    ∃ x, ∀ n, vΩ (x - a n) ≤ B * q ^ n := by
  have hmn : ∀ n k, vΩ (a (n + k) - a n) ≤ B * q ^ n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : a (n + (k + 1)) - a n = (a (n + k + 1) - a (n + k)) + (a (n + k) - a n) := by
        rw [← add_assoc]
        ring
      rw [e]
      refine (vΩ.map_add _ _).trans (max_le ?_ ih)
      exact (ha (n + k)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq.le (Nat.le_add_right n k))
          zero_le)
  have ht : Tendsto (fun n : ℕ => B * q ^ n) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).const_mul B
  obtain ⟨x, hx⟩ := hΩ a fun ε hε => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    refine ⟨N, fun i j hi hj => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    have e : a (N + k) - a (N + l) = (a (N + k) - a N) - (a (N + l) - a N) := by ring
    rw [e]
    exact (vΩ.map_sub _ _).trans_lt (max_lt ((hmn N k).trans_lt (hN N le_rfl))
      ((hmn N l).trans_lt (hN N le_rfl)))
  refine ⟨x, fun n => ?_⟩
  by_contra H
  push Not at H
  obtain ⟨N, hN⟩ := hx _ (zero_le.trans_lt H)
  have e : x - a n = (a (max N n) - a n) - (a (max N n) - x) := by ring
  have h1 : vΩ (a (max N n) - a n) ≤ B * q ^ n := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right N n)
    rw [hk]
    exact hmn n k
  have := (vΩ.map_sub (a (max N n) - a n) (a (max N n) - x)).trans_lt
    (max_lt (h1.trans_lt H) (hN _ (le_max_left N n)))
  rw [← e] at this
  exact this.false

/-- Two elements at a distance below a geometric sequence are equal. -/
theorem eq_of_sub_le_geometric {x y : Ω} {C q : ℝ≥0} (hq : q < 1)
    (h : ∀ n : ℕ, vΩ (x - y) ≤ C * q ^ n) : x = y := by
  have h0 := eq_zero_of_le_geometric hq h
  rwa [Valuation.zero_iff, sub_eq_zero] at h0

end Lim

section Monomial

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]

/-- A monomial with exponents below `p` is a `p`-monomial. -/
theorem mon_eq_pmon_modP {p : ℕ} [Fact p.Prime] (ζ : ι → K) {γ : ι → ℕ} (hγ : ∀ i, γ i < p) :
    mon ζ γ = pmon p ζ (modP γ) := by
  simp only [pmon, pexp, mon, modP]
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.mod_eq_of_lt (hγ i)]

omit [Fintype ι] in
/-- The carries of a sum of two digits are less than `p`. -/
theorem divP_pexp_add_lt {p : ℕ} [hp : Fact p.Prime] (α β : ι → Fin p) (i : ι) :
    divP p (pexp α + pexp β) i < p := by
  simp only [divP, pexp, Pi.add_apply]
  rw [Nat.div_lt_iff_lt_mul hp.out.pos]
  have h2 := hp.out.two_le
  have : (α i : ℕ) + β i < 2 * p := by omega
  exact this.trans_le (Nat.mul_le_mul_right p h2)

/-- The product of two `p`-monomials, with digits and carries. -/
theorem pmon_mul_pmon {p : ℕ} [Fact p.Prime] (ζ : ι → K) (α β : ι → Fin p) :
    pmon p ζ α * pmon p ζ β =
      mon ζ (divP p (pexp α + pexp β)) ^ p * pmon p ζ (modP (pexp α + pexp β)) := by
  rw [pmon_def ζ α, pmon_def ζ β, ← mon_add, mon_eq_pow_mul_pmon p ζ]

end Monomial

variable {p : ℕ} [hp : Fact p.Prime]
variable {κ : Type*} [Field κ] [CharP κ p] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]
variable {Ω : Type*} [Field Ω] [CharP Ω p]

section Step

variable {u : ι → κ} (hu : IsPBasisFamily p u) (U : ι → R)

/-- The Teichmueller step: `ψ ↦ (y ↦ ∑_β ψ(e_β y) ^ p U^β)`, for the coefficients `e_β y` of `y` along the `p`-basis `u`. -/
noncomputable def step (ψ : κ → R) (y : κ) : R :=
  ∑ β, ψ (hu.coeff y β) ^ p * pmon p U β

/-- The iterates of the Teichmueller step from `s`. -/
noncomputable def iter (s : κ → R) : ℕ → κ → R
  | 0 => s
  | n + 1 => step hu U (iter s n)

theorem iter_zero (s : κ → R) : iter hu U s 0 = s :=
  rfl

theorem iter_succ (s : κ → R) (n : ℕ) : iter hu U s (n + 1) = step hu U (iter hu U s n) :=
  rfl

/-- The coefficients of `x ^ p u^α` are `x` at `α` and `0` elsewhere. -/
theorem coeff_pow_mul_pmon (x : κ) (α β : ι → Fin p) :
    hu.coeff (x ^ p * pmon p u α) β = if α = β then x else 0 := by
  have h := hu.coeff_sum (Finset.univ : Finset Unit) (fun _ => x) (fun _ => α)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [h]
  by_cases hαβ : α = β <;> simp [Finset.filter_singleton, hαβ]

/-- The step of a function with `ψ 0 = 0` maps `x ^ p u^α` to `ψ(x) ^ p U^α`. -/
theorem step_pow_mul_pmon {ψ : κ → R} (hψ : ψ 0 = 0) (x : κ) (α : ι → Fin p) :
    step hu U ψ (x ^ p * pmon p u α) = ψ x ^ p * pmon p U α := by
  rw [step, Fintype.sum_eq_single α fun β hβ => by
    rw [coeff_pow_mul_pmon, ite_eq_right (Ne.symm hβ), hψ, zero_pow hp.out.ne_zero, zero_mul],
    coeff_pow_mul_pmon, ite_eq_left rfl]

theorem step_zero {ψ : κ → R} (hψ : ψ 0 = 0) : step hu U ψ 0 = 0 := by
  simp [step, hu.coeff_zero, hψ, zero_pow hp.out.ne_zero]

theorem step_one {ψ : κ → R} (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1) : step hu U ψ 1 = 1 := by
  have h := step_pow_mul_pmon hu U hψ0 1 (modP 0)
  simpa [pmon_modP_zero, hψ1] using h

theorem iter_zero_apply {s : κ → R} (hs : s 0 = 0) (n : ℕ) : iter hu U s n 0 = 0 := by
  induction n with
  | zero => exact hs
  | succ n ih => exact step_zero hu U ih

theorem iter_one_apply {s : κ → R} (hs0 : s 0 = 0) (hs1 : s 1 = 1) (n : ℕ) :
    iter hu U s n 1 = 1 := by
  induction n with
  | zero => exact hs1
  | succ n ih => exact step_one hu U (iter_zero_apply hu U hs0 n) ih

/-- If `π ∘ s` is the identity and `π(U_i) = u_i`, then `π ∘ s_n` is the identity. -/
theorem iter_section {s : κ → R} (π : R →+* κ) (hs : ∀ y, π (s y) = y) (hU : ∀ i, π (U i) = u i)
    (n : ℕ) (y : κ) : π (iter hu U s n y) = y := by
  induction n generalizing y with
  | zero => exact hs y
  | succ n ih =>
    rw [iter_succ, step, map_sum]
    conv_rhs => rw [hu.coeff_spec y]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, map_pow, ih]
    simp only [pmon, mon, map_prod, map_pow, hU]

end Step

variable (w : Valuation κ ℝ≥0) (N : Valuation R ℝ≥0) {u : ι → κ} (hu : IsPBasisFamily p u)
  (U : ι → R) (s : κ → R)

/-- **The hypotheses of the Teichmueller section.** `γ ≥ 1` is the constant of almost orthogonality of the `p`-basis `u` for `w`, the rate `γ ^ 2 L ^ (p - 1)` is less than `1`, `N(U_i) ≤ w(u_i)`, and `s` is a section of norm at most `w` that is additive, multiplicative and a fixed point of the step up to `L`. -/
structure Data (γ L : ℝ≥0) : Prop where
  one_le : 1 ≤ γ
  coeff_le : ∀ y β, w (hu.coeff y β ^ p * pmon p u β) ≤ γ * w y
  rate_lt : γ ^ 2 * L ^ (p - 1) < 1
  U_le : ∀ i, N (U i) ≤ w (u i)
  s_zero : s 0 = 0
  s_one : s 1 = 1
  s_le : ∀ y, N (s y) ≤ w y
  s_add : ∀ y z, N (s (y + z) - s y - s z) ≤ L * max (w y) (w z)
  s_mul : ∀ y z, N (s (y * z) - s y * s z) ≤ L * (w y * w z)
  s_step : ∀ y, N (step hu U s y - s y) ≤ L * w y

variable {w N hu U s} {γ L : ℝ≥0}

namespace Data

variable (hD : Data w N hu U s γ L)
include hD

theorem L_lt_one : L < 1 := by
  by_contra h
  push Not at h
  have h1 : 1 ≤ L ^ (p - 1) := one_le_pow₀ h
  have h2 : 1 ≤ γ ^ 2 := one_le_pow₀ hD.one_le
  exact (not_le.2 hD.rate_lt) (by simpa using mul_le_mul' h2 h1)

theorem rate_lt_one : γ ^ 2 * L ^ (p - 1) < 1 :=
  hD.rate_lt

theorem rate_ge : γ * L ^ (p - 1) ≤ γ ^ 2 * L ^ (p - 1) := by
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [sq]
  exact le_mul_of_one_le_left zero_le hD.one_le

theorem mon_le (γ' : ι → ℕ) : N (mon U γ') ≤ w (mon u γ') := by
  simp only [mon, map_prod, map_pow]
  exact Finset.prod_le_prod fun i _ => pow_le_pow_left₀ zero_le (hD.U_le i) _

theorem pmon_le (β : ι → Fin p) : N (pmon p U β) ≤ w (pmon p u β) :=
  hD.mon_le _

variable [CharP R p]

/-- The step contracts: if `N(ψ - ψ') ≤ E w`, then `N(step ψ - step ψ') ≤ γ E^p w`. -/
theorem step_sub_le {ψ ψ' : κ → R} {E : ℝ≥0} (h : ∀ y, N (ψ y - ψ' y) ≤ E * w y) (y : κ) :
    N (step hu U ψ y - step hu U ψ' y) ≤ γ * E ^ p * w y := by
  rw [step, step, ← Finset.sum_sub_distrib]
  refine N.map_sum_le fun β _ => ?_
  rw [← sub_mul, ← sub_pow_char, map_mul, map_pow]
  calc N (ψ (hu.coeff y β) - ψ' (hu.coeff y β)) ^ p * N (pmon p U β)
      ≤ (E * w (hu.coeff y β)) ^ p * w (pmon p u β) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le (h _) p) (hD.pmon_le β)
    _ = E ^ p * w (hu.coeff y β ^ p * pmon p u β) := by
        rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ E ^ p * (γ * w y) := mul_le_mul_of_nonneg_left (hD.coeff_le y β) zero_le
    _ = γ * E ^ p * w y := by ring

/-- **The iterates form a Cauchy sequence.** `N(s_{n+1}(y) - s_n(y)) ≤ L q^n w(y)`. -/
theorem iter_succ_sub_le (n : ℕ) (y : κ) :
    N (iter hu U s (n + 1) y - iter hu U s n y) ≤ L * (γ ^ 2 * L ^ (p - 1)) ^ n * w y := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, mul_one]
    exact hD.s_step y
  | succ n ih =>
    calc _ ≤ γ * (L * (γ ^ 2 * L ^ (p - 1)) ^ n) ^ p * w y := hD.step_sub_le ih y
      _ ≤ L * (γ ^ 2 * L ^ (p - 1)) ^ (n + 1) * w y :=
          mul_le_mul_of_nonneg_right
            (bound_step hp.out.ne_zero hD.rate_ge hD.rate_lt.le n) zero_le

/-- The iterates stay at distance `L w(y)` from `s(y)`. -/
theorem iter_sub_le (n : ℕ) (y : κ) : N (iter hu U s n y - s y) ≤ L * w y := by
  induction n with
  | zero =>
    rw [iter_zero, sub_self, map_zero]
    exact zero_le
  | succ n ih =>
    have e : iter hu U s (n + 1) y - s y =
        (iter hu U s (n + 1) y - iter hu U s n y) + (iter hu U s n y - s y) := by ring
    rw [e]
    refine (N.map_add _ _).trans (max_le ((hD.iter_succ_sub_le n y).trans ?_) ih)
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hD.rate_lt.le)

theorem iter_le (n : ℕ) (y : κ) : N (iter hu U s n y) ≤ w y := by
  have e : iter hu U s n y = (iter hu U s n y - s y) + s y := by ring
  rw [e]
  exact (N.map_add _ _).trans (max_le ((hD.iter_sub_le n y).trans
    (mul_le_of_le_one_left zero_le hD.L_lt_one.le)) (hD.s_le y))

end Data

variable (vΩ : Valuation Ω ℝ≥0) (ιΩ : R →+* Ω)

variable (w hu U s) in
/-- **A limit of the iterates.** `j` is the limit in `Ω` of the images of the iterates `s_n`, at the rate `q = γ ^ 2 L ^ (p - 1)`. -/
def IsLimit (γ L : ℝ≥0) (j : κ → Ω) : Prop :=
  ∀ n y, vΩ (j y - ιΩ (iter hu U s n y)) ≤ L * (γ ^ 2 * L ^ (p - 1)) ^ n * w y

namespace Data

variable {vΩ ιΩ} (hD : Data w N hu U s γ L) (hι : ∀ a, vΩ (ιΩ a) ≤ N a)
include hD hι

omit [CharP Ω p] in
/-- **The iterates converge** in a complete field. -/
theorem exists_isLimit [CharP R p]
    (hΩ : ∀ a : ℕ → Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → vΩ (a i - a j) < ε) →
      ∃ x : Ω, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → vΩ (a i - x) < ε) :
    ∃ j : κ → Ω, IsLimit w hu U s vΩ ιΩ γ L j := by
  have h : ∀ y, ∃ x, ∀ n, vΩ (x - ιΩ (iter hu U s n y)) ≤
      (L * w y) * (γ ^ 2 * L ^ (p - 1)) ^ n := fun y =>
    exists_lim_of_complete vΩ hΩ hD.rate_lt fun n => by
      rw [← map_sub]
      exact (hι _).trans ((hD.iter_succ_sub_le n y).trans (le_of_eq (by ring)))
  choose j hj using h
  exact ⟨j, fun n y => (hj y n).trans (le_of_eq (by ring))⟩

omit [CharP Ω p] in
/-- A sum `∑_β f(β) ^ p ι(U^β)` is small when each `|f(β)| ^ p w(u^β)` is. -/
theorem sum_le {f : (ι → Fin p) → Ω} {C : ℝ≥0} (h : ∀ β, vΩ (f β) ^ p * w (pmon p u β) ≤ C) :
    vΩ (∑ β, f β ^ p * ιΩ (pmon p U β)) ≤ C :=
  vΩ.map_sum_le fun β _ => by
    rw [map_mul, map_pow]
    exact (mul_le_mul_of_nonneg_left ((hι _).trans (hD.pmon_le β)) zero_le).trans (h β)

omit hι [CharP Ω p] in
/-- The bound of one term of the step. -/
theorem term_le {E M : ℝ≥0} {a : Ω} {c y : κ} {β : ι → Fin p} (hc : c = hu.coeff y β)
    (ha : vΩ a ≤ E * w c) (hM : w y ≤ M) :
    vΩ a ^ p * w (pmon p u β) ≤ γ * E ^ p * M := by
  calc vΩ a ^ p * w (pmon p u β) ≤ (E * w c) ^ p * w (pmon p u β) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le ha p) zero_le
    _ = E ^ p * w (c ^ p * pmon p u β) := by rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ E ^ p * (γ * w y) := mul_le_mul_of_nonneg_left (hc ▸ hD.coeff_le y β) zero_le
    _ ≤ γ * E ^ p * M := by
        rw [mul_left_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hM zero_le

variable {j : κ → Ω} (hj : IsLimit w hu U s vΩ ιΩ γ L j)
include hj

omit hD hι [CharP Ω p] in
theorem sub_le (y : κ) : vΩ (j y - ιΩ (s y)) ≤ L * w y := by
  have h := hj 0 y
  rw [pow_zero, mul_one, iter_zero] at h
  exact h

omit [CharP Ω p] in
theorem le (y : κ) : vΩ (j y) ≤ w y := by
  have e : j y = (j y - ιΩ (s y)) + ιΩ (s y) := by ring
  rw [e]
  exact (vΩ.map_add _ _).trans (max_le ((Data.sub_le hj y).trans
    (mul_le_of_le_one_left zero_le hD.L_lt_one.le)) ((hι _).trans (hD.s_le y)))

/-- **The fixed point equation.** `j(y) = ∑_β j(e_β y) ^ p ι(U^β)`. -/
theorem eq_sum (y : κ) : j y = ∑ β, j (hu.coeff y β) ^ p * ιΩ (pmon p U β) := by
  symm
  refine eq_of_sub_le_geometric vΩ (C := L * (γ ^ 2 * L ^ (p - 1)) * w y) hD.rate_lt
    fun n => ?_
  have h1 : vΩ (∑ β, j (hu.coeff y β) ^ p * ιΩ (pmon p U β) -
      ιΩ (iter hu U s (n + 1) y)) ≤ L * (γ ^ 2 * L ^ (p - 1)) ^ (n + 1) * w y := by
    have e : ∑ β, j (hu.coeff y β) ^ p * ιΩ (pmon p U β) - ιΩ (iter hu U s (n + 1) y) =
        ∑ β, (j (hu.coeff y β) - ιΩ (iter hu U s n (hu.coeff y β))) ^ p *
          ιΩ (pmon p U β) := by
      rw [iter_succ, step, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_pow, sub_pow_char, sub_mul]
    rw [e]
    refine hD.sum_le hι fun β => (hD.term_le rfl (hj n _) le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_right
      (bound_step hp.out.ne_zero hD.rate_ge hD.rate_lt.le n) zero_le
  have h2 := hj (n + 1) y
  have e : ∑ β, j (hu.coeff y β) ^ p * ιΩ (pmon p U β) - j y =
      (∑ β, j (hu.coeff y β) ^ p * ιΩ (pmon p U β) - ιΩ (iter hu U s (n + 1) y)) -
        (j y - ιΩ (iter hu U s (n + 1) y)) := by ring
  rw [e]
  refine (vΩ.map_sub _ _).trans (max_le (h1.trans (le_of_eq ?_)) (h2.trans (le_of_eq ?_)))
    <;> ring

omit hι [CharP Ω p] in
theorem map_zero' : j 0 = 0 := by
  refine eq_of_sub_le_geometric vΩ (C := L * w 0) hD.rate_lt fun n => ?_
  have h := hj n 0
  rw [iter_zero_apply hu U hD.s_zero, map_zero] at h
  exact h.trans (le_of_eq (by ring))

omit hι [CharP Ω p] in
theorem map_one' : j 1 = 1 := by
  refine eq_of_sub_le_geometric vΩ (C := L * w 1) hD.rate_lt fun n => ?_
  have h := hj n 1
  rw [iter_one_apply hu U hD.s_zero hD.s_one, map_one] at h
  exact h.trans (le_of_eq (by ring))

/-- `j(x ^ p u^α) = j(x) ^ p ι(U^α)`. -/
theorem pow_mul_pmon (x : κ) (α : ι → Fin p) :
    j (x ^ p * pmon p u α) = j x ^ p * ιΩ (pmon p U α) := by
  rw [hD.eq_sum hι hj, Fintype.sum_eq_single α fun β hβ => by
    rw [coeff_pow_mul_pmon, ite_eq_right (Ne.symm hβ), hD.map_zero' hj, zero_pow hp.out.ne_zero,
      zero_mul], coeff_pow_mul_pmon, ite_eq_left rfl]

/-- `j(u^C) = ι(U^C)` for exponents below `p`. -/
theorem mon_of_lt {C : ι → ℕ} (hC : ∀ i, C i < p) : j (mon u C) = ιΩ (mon U C) := by
  have h := hD.pow_mul_pmon hι hj 1 (modP C)
  rwa [one_pow, one_mul, hD.map_one' hj, one_pow, one_mul, ← mon_eq_pmon_modP _ hC,
    ← mon_eq_pmon_modP _ hC] at h

theorem map_u (i : ι) : j (u i) = ιΩ (U i) := by
  have h := hD.mon_of_lt hι hj (C := Pi.single i 1) fun l => by
    by_cases hl : l = i
    · subst hl
      simpa using hp.out.one_lt
    · simpa [Pi.single_eq_of_ne hl] using hp.out.pos
  rwa [mon_single, mon_single] at h

/-- The additive defect decays: `|D(y, z)| ≤ L q^n max(w y, w z)`. -/
theorem add_sub_le (n : ℕ) : ∀ y z, vΩ (j (y + z) - j y - j z) ≤
    L * (γ ^ 2 * L ^ (p - 1)) ^ n * max (w y) (w z) := by
  induction n with
  | zero =>
    intro y z
    have e : j (y + z) - j y - j z = ((j (y + z) - ιΩ (s (y + z))) - (j y - ιΩ (s y)) -
        (j z - ιΩ (s z))) + ιΩ (s (y + z) - s y - s z) := by
      rw [map_sub, map_sub]
      ring
    rw [e, pow_zero, mul_one]
    refine (vΩ.map_add _ _).trans (max_le ?_ ((hι _).trans (hD.s_add y z)))
    refine (vΩ.map_sub _ _).trans (max_le ((vΩ.map_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (Data.sub_le hj _).trans
        (mul_le_mul_of_nonneg_left (w.map_add y z) zero_le)
    · exact (Data.sub_le hj _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
    · exact (Data.sub_le hj _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)
  | succ n ih =>
    intro y z
    have e : j (y + z) - j y - j z = ∑ β, (j (hu.coeff y β + hu.coeff z β) -
        j (hu.coeff y β) - j (hu.coeff z β)) ^ p * ιΩ (pmon p U β) := by
      rw [hD.eq_sum hι hj (y + z), hD.eq_sum hι hj y, hD.eq_sum hι hj z, hu.coeff_add,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Pi.add_apply, sub_pow_char, sub_pow_char]
      ring
    rw [e]
    refine hD.sum_le hι fun β => ?_
    have hb := ih (hu.coeff y β) (hu.coeff z β)
    rcases le_total (w (hu.coeff y β)) (w (hu.coeff z β)) with hyz | hyz
    · rw [max_eq_right hyz] at hb
      refine (hD.term_le rfl hb (le_max_right (w y) (w z))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (bound_step hp.out.ne_zero hD.rate_ge hD.rate_lt.le n) zero_le
    · rw [max_eq_left hyz] at hb
      refine (hD.term_le rfl hb (le_max_left (w y) (w z))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (bound_step hp.out.ne_zero hD.rate_ge hD.rate_lt.le n) zero_le

theorem map_add' (y z : κ) : j (y + z) = j y + j z := by
  have h := eq_of_sub_le_geometric vΩ (C := L * max (w y) (w z)) hD.rate_lt fun n =>
    (hD.add_sub_le hι hj n y z).trans (le_of_eq (by ring))
  exact sub_eq_iff_eq_add'.mp h

/-- `j` as an additive map. -/
noncomputable def addHom : κ →+ Ω :=
  AddMonoidHom.mk' j (hD.map_add' hι hj)

theorem addHom_apply (y : κ) : hD.addHom hι hj y = j y :=
  rfl

/-- The multiplicative defect decays: `|E(y, z)| ≤ L q^n w(y) w(z)`. -/
theorem mul_sub_le (n : ℕ) : ∀ y z, vΩ (j (y * z) - j y * j z) ≤
    L * (γ ^ 2 * L ^ (p - 1)) ^ n * (w y * w z) := by
  induction n with
  | zero =>
    intro y z
    have e : j (y * z) - j y * j z = (j (y * z) - ιΩ (s (y * z))) - (j y - ιΩ (s y)) * j z -
        ιΩ (s y) * (j z - ιΩ (s z)) + ιΩ (s (y * z) - s y * s z) := by
      rw [map_sub, map_mul]
      ring
    rw [e, pow_zero, mul_one]
    refine (vΩ.map_add _ _).trans (max_le ?_ ((hι _).trans (hD.s_mul y z)))
    refine (vΩ.map_sub _ _).trans (max_le ((vΩ.map_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (Data.sub_le hj _).trans (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc vΩ (j y - ιΩ (s y)) * vΩ (j z) ≤ (L * w y) * w z :=
            mul_le_mul' (Data.sub_le hj y) (hD.le hι hj z)
        _ = _ := by ring
    · rw [map_mul]
      calc vΩ (ιΩ (s y)) * vΩ (j z - ιΩ (s z)) ≤ w y * (L * w z) :=
            mul_le_mul' ((hι _).trans (hD.s_le y)) (Data.sub_le hj z)
        _ = _ := by ring
  | succ n ih =>
    intro y z
    set q := γ ^ 2 * L ^ (p - 1)
    set C : (ι → Fin p) → (ι → Fin p) → ι → ℕ := fun α β => divP p (pexp α + pexp β)
    set J : (ι → Fin p) → (ι → Fin p) → ι → Fin p := fun α β => modP (pexp α + pexp β)
    have hyz : y * z = ∑ α, ∑ β, (hu.coeff y α * hu.coeff z β * mon u (C α β)) ^ p *
        pmon p u (J α β) := by
      conv_lhs => rw [hu.coeff_spec y, hu.coeff_spec z]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have := pmon_mul_pmon u α β
      calc hu.coeff y α ^ p * pmon p u α * (hu.coeff z β ^ p * pmon p u β)
          = (hu.coeff y α * hu.coeff z β) ^ p * (pmon p u α * pmon p u β) := by ring
        _ = _ := by rw [this, mul_pow, mul_pow]; ring
    have hjm : ∀ α β, j (mon u (C α β)) = ιΩ (mon U (C α β)) := fun α β =>
      hD.mon_of_lt hι hj (divP_pexp_add_lt α β)
    have e : j (y * z) - j y * j z = ∑ α, ∑ β,
        ((j ((hu.coeff y α * hu.coeff z β) * mon u (C α β)) -
            j (hu.coeff y α * hu.coeff z β) * j (mon u (C α β))) +
          ιΩ (mon U (C α β)) * (j (hu.coeff y α * hu.coeff z β) -
            j (hu.coeff y α) * j (hu.coeff z β))) ^ p * ιΩ (pmon p U (J α β)) := by
      have hj' : j (y * z) = ∑ α, ∑ β, j (hu.coeff y α * hu.coeff z β * mon u (C α β)) ^ p *
          ιΩ (pmon p U (J α β)) := by
        rw [hyz, ← hD.addHom_apply hι hj, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => hD.pow_mul_pmon hι hj _ _
      rw [hj', hD.eq_sum hι hj y, hD.eq_sum hι hj z, Finset.sum_mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hU := congrArg ιΩ (pmon_mul_pmon U α β)
      rw [map_mul, map_mul, map_pow] at hU
      rw [hjm α β]
      have key : ∀ A B B' M P : Ω, A ^ p * P - B ^ p * (M ^ p * P) =
          ((A - B' * M) + M * (B' - B)) ^ p * P := fun A B B' M P => by
        rw [show (A - B' * M) + M * (B' - B) = A - B * M by ring, sub_pow_char, mul_pow]
        ring
      calc j (hu.coeff y α * hu.coeff z β * mon u (C α β)) ^ p * ιΩ (pmon p U (J α β)) -
            j (hu.coeff y α) ^ p * ιΩ (pmon p U α) * (j (hu.coeff z β) ^ p * ιΩ (pmon p U β))
          = j (hu.coeff y α * hu.coeff z β * mon u (C α β)) ^ p * ιΩ (pmon p U (J α β)) -
            (j (hu.coeff y α) * j (hu.coeff z β)) ^ p *
              (ιΩ (pmon p U α) * ιΩ (pmon p U β)) := by ring
        _ = _ := by
            rw [hU]
            exact key _ _ _ _ _
    rw [e]
    refine vΩ.map_sum_le fun α _ => vΩ.map_sum_le fun β _ => ?_
    set a := hu.coeff y α
    set b := hu.coeff z β
    have hmon : vΩ (ιΩ (mon U (C α β))) ≤ w (mon u (C α β)) :=
      (hι _).trans (hD.mon_le _)
    have hinner : vΩ ((j (a * b * mon u (C α β)) - j (a * b) * j (mon u (C α β))) +
        ιΩ (mon U (C α β)) * (j (a * b) - j a * j b)) ≤
        L * q ^ n * (w a * w b * w (mon u (C α β))) := by
      refine (vΩ.map_add _ _).trans (max_le ?_ ?_)
      · exact (ih _ _).trans (le_of_eq (by rw [map_mul]))
      · rw [map_mul]
        calc vΩ (ιΩ (mon U (C α β))) * vΩ (j (a * b) - j a * j b)
            ≤ w (mon u (C α β)) * (L * q ^ n * (w a * w b)) := mul_le_mul' hmon (ih a b)
          _ = _ := by ring
    have hw : w (mon u (C α β)) ^ p * w (pmon p u (J α β)) = w (pmon p u α) * w (pmon p u β) := by
      have := congrArg w (pmon_mul_pmon u α β)
      rw [map_mul, map_mul, map_pow] at this
      exact this.symm
    rw [map_mul, map_pow]
    calc vΩ (_ + _) ^ p * vΩ (ιΩ (pmon p U (J α β)))
        ≤ (L * q ^ n * (w a * w b * w (mon u (C α β)))) ^ p * w (pmon p u (J α β)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hinner p) ((hι _).trans (hD.pmon_le _))
      _ = (L * q ^ n) ^ p * (w (a ^ p * pmon p u α) * w (b ^ p * pmon p u β)) := by
          rw [map_mul, map_mul, map_pow, map_pow, mul_mul_mul_comm (w a ^ p), ← hw]
          ring
      _ ≤ (L * q ^ n) ^ p * ((γ * w y) * (γ * w z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul' (hD.coeff_le y α) (hD.coeff_le z β)) zero_le
      _ = γ ^ 2 * (L * q ^ n) ^ p * (w y * w z) := by ring
      _ ≤ L * q ^ (n + 1) * (w y * w z) :=
          mul_le_mul_of_nonneg_right
            (bound_step (A := γ ^ 2) hp.out.ne_zero le_rfl hD.rate_lt.le n) zero_le

theorem map_mul' (y z : κ) : j (y * z) = j y * j z := by
  have h := eq_of_sub_le_geometric vΩ (C := L * (w y * w z)) hD.rate_lt fun n =>
    (hD.mul_sub_le hι hj n y z).trans (le_of_eq (by ring))
  exact h

/-- `j` as a ring map. -/
noncomputable def ringHom : κ →+* Ω where
  toFun := j
  map_zero' := hD.map_zero' hj
  map_one' := hD.map_one' hj
  map_add' := hD.map_add' hι hj
  map_mul' := hD.map_mul' hι hj

theorem ringHom_apply (y : κ) : hD.ringHom hι hj y = j y :=
  rfl

/-- **`j` fixes the elements with compatible roots.** If for every `e` there are `z` with `z ^ p ^ e = y` and `Z` with `Z ^ p ^ e = Y` and `|j(z) - Z| ≤ L w(z)`, then `j(y) = Y`. For instance, if `y` lies in a perfect subfield `k` and `ι ∘ s` is close to a ring map `k → Ω` on `k`, then `j` agrees with that map at `y`. -/
theorem eq_of_forall_pow {y : κ} {Y : Ω}
    (h : ∀ e : ℕ, ∃ z : κ, ∃ Z : Ω, z ^ p ^ e = y ∧ Z ^ p ^ e = Y ∧ vΩ (j z - Z) ≤ L * w z) :
    j y = Y := by
  refine eq_of_sub_le_geometric vΩ (C := w y) hD.L_lt_one fun e => ?_
  obtain ⟨z, Z, rfl, rfl, hz⟩ := h e
  have e' : j (z ^ p ^ e) - Z ^ p ^ e = (j z - Z) ^ p ^ e := by
    rw [sub_pow_char_pow, ← hD.ringHom_apply hι hj, map_pow, hD.ringHom_apply hι hj]
  rw [e', map_pow, map_pow]
  calc vΩ (j z - Z) ^ p ^ e ≤ (L * w z) ^ p ^ e := pow_le_pow_left₀ zero_le hz _
    _ = L ^ p ^ e * w z ^ p ^ e := mul_pow _ _ _
    _ ≤ L ^ e * w z ^ p ^ e := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one zero_le hD.L_lt_one.le (Nat.lt_pow_self hp.out.one_lt).le) zero_le
    _ = w z ^ p ^ e * L ^ e := mul_comm _ _

end Data

/-- **The Teichmueller section.** Under the hypotheses `Data`, for a ring map `ι : R → Ω` into a complete valued field with `|ι(a)| ≤ N(a)`, there is a ring map `j : κ → Ω` with `j(u_i) = ι(U_i)`, `|j(y) - ι(s_n(y))| ≤ L q^n w(y)` for the iterates `s_n` with `q = γ ^ 2 L ^ (p - 1) < 1`, and `|j(y)| ≤ w(y)`. -/
theorem Data.exists_ringHom [CharP R p] (hD : Data w N hu U s γ L) {vΩ : Valuation Ω ℝ≥0} {ιΩ : R →+* Ω}
    (hι : ∀ a, vΩ (ιΩ a) ≤ N a)
    (hΩ : ∀ a : ℕ → Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → vΩ (a i - a j) < ε) →
      ∃ x : Ω, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → vΩ (a i - x) < ε) :
    ∃ j : κ →+* Ω, (∀ i, j (u i) = ιΩ (U i)) ∧
      (∀ n y, vΩ (j y - ιΩ (iter hu U s n y)) ≤ L * (γ ^ 2 * L ^ (p - 1)) ^ n * w y) ∧
      ∀ y, vΩ (j y) ≤ w y := by
  obtain ⟨j, hj⟩ := hD.exists_isLimit hι hΩ
  exact ⟨hD.ringHom hι hj, hD.map_u hι hj, hj, hD.le hι hj⟩

end TeichmullerSection

end Singularity
