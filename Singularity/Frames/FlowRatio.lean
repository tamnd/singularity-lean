/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditions

/-!
# Ratios of flow coefficients modulo a prime

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `R` be a ring with an injective map to a field `K`, `P` a prime of `R`, and `θ : K → K⟦X⟧` a coaction of the formal group law `X + Y + c X Y` with `c ∈ P`. Suppose that every coefficient `θ_m(x)` with `m ≥ 1` of an element `x` of `R` is the image of an element of `P`. If `θ_m(g) = g ψ_m` with `ψ_m ∈ R`, then `ψ_a ψ_b ≡ binom(a + b, a) ψ_(a + b)` modulo `P`, so `ψ_m^p ≡ c ψ_(p m)` with `p` dividing `c`, and `ψ_m ∈ P` for `m ≥ 1`. Along a chain of such flows, the ratios `θ^(e)(g x) / g` then lie in `P` for every index `e ≠ 0`.

## Main results

* `Singularity.LinkFrame.coeff_X_add_X_pow`: the coefficients of `(X_0 + X_1)^m`.
* `Singularity.LinkFrame.iterCoeff_eq_self`, `Singularity.LinkFrame.iterCoeff_pi_single`, `Singularity.LinkFrame.iterCoeff_cons_zero`: the iterated coefficient at `0`, at a single index, and with a first index `0`.
* `Singularity.LinkFrame.mem_of_isGroupLawCoaction`: one flow.
* `Singularity.LinkFrame.exists_mem_iterCoeff_mul`: a chain of flows.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

/-- The coefficient of `X_0^a X_1^b` in `(X_0 + X_1)^m` is `binom(a + b, a)` if `m = a + b`, and `0` otherwise. -/
theorem coeff_X_add_X_pow {S : Type*} [CommSemiring S] (a b m : ℕ) :
    ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ m).coeff
      (Finsupp.single 0 a + Finsupp.single 1 b) = if m = a + b then ((a + b).choose a : S) else 0 := by
  rw [add_pow, MvPolynomial.coeff_sum]
  have key : ∀ k ∈ Finset.range (m + 1), ((MvPolynomial.X 0 : MvPolynomial (Fin 2) S) ^ k *
      MvPolynomial.X 1 ^ (m - k) * (m.choose k : MvPolynomial (Fin 2) S)).coeff
        (Finsupp.single 0 a + Finsupp.single 1 b) =
      if k = a ∧ m - k = b then (m.choose k : S) else 0 := by
    intro k _
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := S)), mul_comm _ (MvPolynomial.C _),
      MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    by_cases h : k = a ∧ m - k = b
    · rw [ite_eq_left (by rw [← h.2, h.1]), ite_eq_left h, mul_one]
    · rw [ite_eq_right fun he => h ⟨by simpa using DFunLike.congr_fun he 0,
        by simpa using DFunLike.congr_fun he 1⟩, ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl key]
  by_cases hm : m = a + b
  · rw [ite_eq_left hm, Finset.sum_eq_single a (fun k _ hk => ite_eq_right fun h => hk h.1)
      (fun ha => absurd (Finset.mem_range.2 (by omega)) ha), ite_eq_left ⟨rfl, by omega⟩, hm]
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun k hk =>
      ite_eq_right fun h => hm (by have := Finset.mem_range.1 hk; omega)

/-- `p` divides `binom(p m, m)`: `m binom(p m, m) = p m binom(p m - 1, m - 1)`. -/
private theorem dvd_choose_mul {p : ℕ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) : p ∣ (p * m).choose m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, p * (m' + 1) = N + 1 := ⟨p * (m' + 1) - 1, by
    have := Nat.mul_pos hp hm
    omega⟩
  have h : (N + 1) * N.choose m' = (N + 1).choose (m' + 1) * (m' + 1) := Nat.add_one_mul_choose_eq N m'
  refine ⟨N.choose m', Nat.eq_of_mul_eq_mul_right hm ?_⟩
  rw [hN, ← h, ← hN]
  ring

section Chain

variable {K : Type*} [CommRing K]

/-- The iterated coefficient at the index `0` is the identity, for flows with constant term the identity. -/
theorem iterCoeff_eq_self : ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)),
    (∀ i f, PowerSeries.constantCoeff (θ i f) = f) → ∀ f, iterCoeff θ 0 f = f
  | 0, _, _, _ => rfl
  | _ + 1, θ, h, f => by
    show PowerSeries.coeff 0 (θ 0 (iterCoeff (Fin.tail θ) 0 f)) = f
    rw [iterCoeff_eq_self (Fin.tail θ) (fun i => h i.succ), PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h]

/-- The iterated coefficient with first index `0` is the iterated coefficient of the other flows. -/
theorem iterCoeff_cons_zero {r : ℕ} (θ : Fin (r + 1) → (K →+* PowerSeries K))
    (h : ∀ f, PowerSeries.constantCoeff (θ 0 f) = f) (e : Fin r → ℕ) (f : K) :
    iterCoeff θ (Fin.cons 0 e : Fin (r + 1) → ℕ) f = iterCoeff (Fin.tail θ) e f := by
  show PowerSeries.coeff ((Fin.cons 0 e : Fin (r + 1) → ℕ) 0)
    (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail (Fin.cons 0 e : Fin (r + 1) → ℕ)) f)) = _
  rw [Fin.cons_zero, Fin.tail_cons, PowerSeries.coeff_zero_eq_constantCoeff_apply, h]

/-- The iterated coefficient at the single index `m` at `j` is the coefficient `m` of the flow `θ_j`. -/
theorem iterCoeff_pi_single : ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)),
    (∀ i f, PowerSeries.constantCoeff (θ i f) = f) →
    ∀ (j : Fin r) (m : ℕ) (f : K), iterCoeff θ (Pi.single j m) f = PowerSeries.coeff m (θ j f)
  | 0, _, _, j, _, _ => j.elim0
  | r + 1, θ, h, j, m, f => by
    cases j using Fin.cases with
    | zero =>
      have ht : Fin.tail (Pi.single 0 m : Fin (r + 1) → ℕ) = 0 :=
        funext fun i => Pi.single_eq_of_ne (Fin.succ_ne_zero i) m
      show PowerSeries.coeff ((Pi.single 0 m : Fin (r + 1) → ℕ) 0)
        (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail (Pi.single 0 m : Fin (r + 1) → ℕ)) f)) = _
      rw [ht, iterCoeff_eq_self (Fin.tail θ) (fun i => h i.succ), Pi.single_eq_same]
    | succ i =>
      have ht : Fin.tail (Pi.single i.succ m : Fin (r + 1) → ℕ) = Pi.single i m := by
        funext l
        by_cases hl : l = i
        · subst hl
          simp [Fin.tail]
        · simp [Fin.tail, hl]
      show PowerSeries.coeff ((Pi.single i.succ m : Fin (r + 1) → ℕ) 0)
        (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail (Pi.single i.succ m : Fin (r + 1) → ℕ)) f)) = _
      rw [ht, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h,
        iterCoeff_pi_single (Fin.tail θ) (fun i => h i.succ)]
      rfl

/-- A check of `iterCoeff_eq_self`: along no flows, the iterated coefficient is the identity. -/
example (θ : Fin 0 → (K →+* PowerSeries K)) (f : K) : iterCoeff θ 0 f = f := rfl

end Chain

section Ratio

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {P : Ideal R}

/-- **One flow.** Let `θ` be a coaction of `X + Y + c X Y` with `c ∈ P`, whose coefficients `θ_m(x)`, `m ≥ 1`, of elements `x` of `R` are images of elements of `P`. If `θ_m(g) = g ψ_m` for every `m`, with `g ≠ 0`, then `ψ_m ∈ P` for `m ≥ 1`. Indeed `ψ_a ψ_b ≡ binom(a + b, a) ψ_(a + b)` modulo `P`, so `ψ_m^p ≡ c ψ_(p m)` with `binom(p m, m)` dividing `c`, and `p` divides `binom(p m, m)`. -/
theorem mem_of_isGroupLawCoaction (hinj : Function.Injective (algebraMap R K)) [P.IsPrime]
    {p : ℕ} [Fact p.Prime] (hp : (p : R) = 0) {θ : K →+* PowerSeries K}
    (h0 : ∀ f, PowerSeries.constantCoeff (θ f) = f) {c : R} (hc : c ∈ P)
    (hθ : IsGroupLawCoaction θ (algebraMap R K c))
    (hinv : ∀ (x : R) (m : ℕ), 0 < m →
      ∃ y ∈ P, algebraMap R K y = PowerSeries.coeff m (θ (algebraMap R K x)))
    {g : R} (hg0 : algebraMap R K g ≠ 0) {ψ : ℕ → R}
    (hψ : ∀ m, algebraMap R K (g * ψ m) = PowerSeries.coeff m (θ (algebraMap R K g)))
    {m : ℕ} (hm : 0 < m) : ψ m ∈ P := by
  have hz : ∀ (x : R) (j : ℕ), ∃ y : R, (0 < j → y ∈ P) ∧
      algebraMap R K y = PowerSeries.coeff j (θ (algebraMap R K x)) := by
    intro x j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨x, fun h => absurd h (lt_irrefl 0), by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]⟩
    · obtain ⟨y, hy, hy'⟩ := hinv x j hj
      exact ⟨y, fun _ => hy, hy'⟩
  choose z hzP hz using hz
  have hz0 : ∀ x, z x 0 = x := fun x => hinj (by
    rw [hz, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0])
  have hcancel : ∀ u v : R, algebraMap R K (g * u) = algebraMap R K (g * v) → u = v :=
    fun u v h => hinj (mul_left_cancel₀ hg0 (by rw [← map_mul, ← map_mul, h]))
  let Q : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1
  have hQ : (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C (algebraMap R K c) *
      MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
      MvPolynomial.map (algebraMap R K) Q := by
    simp only [Q, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
  have hπQ : MvPolynomial.map (Ideal.Quotient.mk P) Q = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    simp only [Q, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
      Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero, zero_mul, add_zero]
  -- the relation `ψ_a ψ_b ≡ binom(a + b, a) ψ_(a + b)` modulo `P`
  have hrel : ∀ a b, Ideal.Quotient.mk P (ψ a) * Ideal.Quotient.mk P (ψ b) =
      ((a + b).choose a : R ⧸ P) * Ideal.Quotient.mk P (ψ (a + b)) := by
    intro a b
    have key := hθ (algebraMap R K g) a b
    rw [hQ, ← hψ b, map_mul, map_mul, PowerSeries.coeff_mul] at key
    have hL : ∑ x ∈ Finset.antidiagonal a, PowerSeries.coeff x.1 (θ (algebraMap R K g)) *
        PowerSeries.coeff x.2 (θ (algebraMap R K (ψ b))) =
        algebraMap R K (g * ∑ x ∈ Finset.antidiagonal a, ψ x.1 * z (ψ b) x.2) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hψ x.1, ← hz (ψ b) x.2, ← map_mul, mul_assoc]
    have hR : ∑ n ∈ Finset.range (a + b + 1), PowerSeries.coeff n (θ (algebraMap R K g)) *
        ((MvPolynomial.map (algebraMap R K) Q) ^ n).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        algebraMap R K (g * ∑ n ∈ Finset.range (a + b + 1),
          ψ n * (Q ^ n).coeff (Finsupp.single 0 a + Finsupp.single 1 b)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← hψ n, ← map_pow, MvPolynomial.coeff_map, ← map_mul, mul_assoc]
    have h := congrArg (Ideal.Quotient.mk P) (hcancel _ _ (hL.symm.trans (key.trans hR)))
    rw [map_sum, map_sum, Finset.sum_eq_single (a, 0) (fun x hx hx0 => by
        rw [Finset.mem_antidiagonal] at hx
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact P.mul_mem_left _ (hzP _ _ (by
          rcases Nat.eq_zero_or_pos x.2 with h2 | h2
          · exact absurd (Prod.ext (by simp only; omega) h2) hx0
          · exact h2)))
      (fun h => absurd (Finset.mem_antidiagonal.2 (add_zero a)) h),
      Finset.sum_eq_single (a + b) (fun n _ hn => by
        rw [map_mul, ← MvPolynomial.coeff_map, map_pow, hπQ, coeff_X_add_X_pow, ite_eq_right hn,
          mul_zero])
      (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h),
      map_mul, map_mul, ← MvPolynomial.coeff_map, map_pow, hπQ, coeff_X_add_X_pow,
      ite_eq_left rfl, hz0] at h
    rw [h, mul_comm]
  -- `ψ_m^(n + 1) ≡ c ψ_((n + 1) m)` with `binom((n + 1) m, m)` dividing `c`
  have hpow : ∀ n : ℕ, ∃ c : ℕ, ((n + 1) * m).choose m ∣ c ∧
      Ideal.Quotient.mk P (ψ m) ^ (n + 1) = (c : R ⧸ P) * Ideal.Quotient.mk P (ψ ((n + 1) * m)) := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨c, hcd, he⟩ := ih
      refine ⟨c * ((n + 1 + 1) * m).choose m, dvd_mul_left _ _, ?_⟩
      have h2 : (n + 1 + 1) * m = m + (n + 1) * m := by ring
      rw [pow_succ', he, h2, Nat.cast_mul, mul_assoc, ← hrel]
      ring
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨c', hcd, hc'⟩ := hpow (p - 1)
  rw [Nat.sub_add_cancel hp1] at hcd hc'
  obtain ⟨d, rfl⟩ := (dvd_choose_mul (by omega) hm).trans hcd
  have hpκ : (p : R ⧸ P) = 0 := by rw [← map_natCast (Ideal.Quotient.mk P), hp, map_zero]
  rw [Nat.cast_mul, hpκ, zero_mul, zero_mul] at hc'
  exact Ideal.Quotient.eq_zero_iff_mem.1 (pow_eq_zero_iff (by omega) |>.1 hc')

/-- **A chain of flows.** Let `θ` be a chain of flows with constant term the identity, whose iterated coefficients at indices `e ≠ 0` of elements of `R` are images of elements of `P`, and let `g ∈ R` with `θ_(i, m)(g) = g s` for some `s ∈ R`, with `s ∈ P` if `m ≥ 1`. Then for every `x ∈ R` and `e ≠ 0`, the iterated coefficient of `g x` at `e` is `g y` with `y ∈ P`. -/
theorem exists_mem_iterCoeff_mul (hinj : Function.Injective (algebraMap R K)) :
    ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K)), (∀ i f, PowerSeries.constantCoeff (θ i f) = f) →
    (∀ (x : R) (e : Fin r → ℕ), e ≠ 0 →
      ∃ y ∈ P, algebraMap R K y = iterCoeff θ e (algebraMap R K x)) →
    ∀ {g : R}, (∀ i m, ∃ s : R, (0 < m → s ∈ P) ∧
      algebraMap R K (g * s) = PowerSeries.coeff m (θ i (algebraMap R K g))) →
    ∀ (x : R) (e : Fin r → ℕ), e ≠ 0 →
      ∃ y ∈ P, algebraMap R K (g * y) = iterCoeff θ e (algebraMap R K (g * x))
  | 0, _, _, _, _, _, _, e, he => absurd (funext fun i => i.elim0) he
  | r + 1, θ, h0, hinv, g, hψ, x, e, he => by
    have hz : ∀ (x : R) (j : ℕ), ∃ y : R, (0 < j ∨ x ∈ P → y ∈ P) ∧
        algebraMap R K y = PowerSeries.coeff j (θ 0 (algebraMap R K x)) := by
      intro x j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨x, fun h => h.resolve_left (lt_irrefl 0), by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]⟩
      · obtain ⟨y, hy, hy'⟩ := hinv x (Pi.single 0 j) fun h => by
          simpa [hj.ne'] using congrFun h 0
        exact ⟨y, fun _ => hy, by rw [hy', iterCoeff_pi_single θ h0]⟩
    have hstep : ∀ (x₀ : R) (n : ℕ), 0 < n ∨ x₀ ∈ P → ∃ y ∈ P,
        algebraMap R K (g * y) = PowerSeries.coeff n (θ 0 (algebraMap R K (g * x₀))) := by
      intro x₀ n hn
      rw [map_mul, map_mul, PowerSeries.coeff_mul]
      refine Finset.sum_induction _ (fun v => ∃ y ∈ P, algebraMap R K (g * y) = v)
        (fun _ _ ⟨y, hy, hy'⟩ ⟨y', hy2, hy2'⟩ =>
          ⟨y + y', P.add_mem hy hy2, by rw [mul_add, map_add, hy', hy2']⟩)
        ⟨0, P.zero_mem, by rw [mul_zero, map_zero]⟩ fun i hi => ?_
      obtain ⟨s, hsP, hs⟩ := hψ 0 i.1
      obtain ⟨y, hyP, hy⟩ := hz x₀ i.2
      refine ⟨s * y, ?_, by rw [← mul_assoc, map_mul, hs, hy]⟩
      rw [Finset.mem_antidiagonal] at hi
      rcases Nat.eq_zero_or_pos i.2 with h2 | h2
      · rcases hn with hn | hn
        · exact P.mul_mem_right _ (hsP (by omega))
        · exact P.mul_mem_left _ (hyP (Or.inr hn))
      · exact P.mul_mem_left _ (hyP (Or.inl h2))
    show ∃ y ∈ P, algebraMap R K (g * y) = PowerSeries.coeff (e 0)
      (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail e) (algebraMap R K (g * x))))
    by_cases ht : Fin.tail e = 0
    · rw [ht, iterCoeff_eq_self (Fin.tail θ) fun i => h0 i.succ]
      refine hstep x _ (Or.inl (Nat.pos_of_ne_zero fun h => he (funext fun i => ?_)))
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact congrFun ht j
    · obtain ⟨y', hy'P, hy'⟩ := exists_mem_iterCoeff_mul hinj (Fin.tail θ) (fun i => h0 i.succ)
        (fun x e' he' => by
          obtain ⟨y, hy, hy'⟩ := hinv x (Fin.cons 0 e' : Fin (r + 1) → ℕ) fun h =>
            he' (funext fun i => by simpa using congrFun h i.succ)
          exact ⟨y, hy, by rw [hy', iterCoeff_cons_zero θ (h0 0)]⟩)
        (fun i m => hψ i.succ m) x (Fin.tail e) ht
      rw [← hy']
      exact hstep y' _ (Or.inr hy'P)

end Ratio

end LinkFrame

end Singularity
