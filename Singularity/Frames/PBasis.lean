/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Subring
import Mathlib.RingTheory.PowerSeries.Trunc
import Singularity.Flows.Taylor

/-!
# Translations along a `p`-basis

This file proves Lemma 11.1.11 of Volume 10 of the handbook. Let `K` be a field of characteristic `p` with a finite `p`-basis `B`, and let `y ∈ B`. There is a unique Hasse-Schmidt map `θ` of `K` with `θ(y) = y + ε` and `θ(b) = b` for the other `b ∈ B`. If `B` contains the image of a `p`-basis of a subfield `k` and `y` is not in it, then `θ` fixes `k`. The map `θ` is iterative, and it maps every subring `R ⊇ B` with `R = R^p[B]` into `R[[ε]]`.

The limit of truncations is Theorem 3.3.5(c), `Singularity.IsRingPBasis.existsUnique_ringHom_mvPowerSeries`, applied with one variable `ε`. Iterativity is Corollary 18.2.6(b), `Singularity.HasseSchmidtMap.isIterative_of_isRingPBasis`, with step `1`.

## Main results

* `Singularity.exists_hasseSchmidt_of_pBasis`: Lemma 11.1.11 (1), existence and uniqueness of `θ`.
* `Singularity.map_algebraMap_eq_C_of_isPBasis`: a ring map `θ : K → K[[T]]` with constant term the identity that fixes the image of a finite `p`-basis of `k` fixes `k`.
* `Singularity.isIterative_of_pBasis`: Lemma 11.1.11 (2), `θ` is iterative.
* `Singularity.HasseSchmidtMap.coeff_mem_of_forall_mem_frobeniusAdjoin`: a Hasse-Schmidt map whose values on `x` have coefficients in a subring `R = R^p[x]` maps `R` into `R[[ε]]`.
* `Singularity.coeff_mem_of_pBasis`: Lemma 11.1.11 (3), `θ(R) ⊆ R[[ε]]`.

## The proof of part 3

Write `g ∈ R` as `∑_c g_c ^ p x^c` with `g_c ∈ R`. If the coefficients of `θ(g_c)` below `n + 1` lie in `R`, then so do those of `θ(g_c) ^ p` below `n + 2`: the series is `T + ε^{n + 1} H` with `T` a polynomial over `R`, and its `p`-th power is `T ^ p + ε^{(n + 1) p} H ^ p`. So induction on `n` puts every coefficient of `θ(g)` in `R`. The book's induction on `R = R^{p^e}[B]` is the same argument.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Singularity.Algebra

namespace Singularity

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **Lemma 11.1.11 (1)** of the handbook. Let `B` be a finite `p`-basis of `K` and `y ∈ B`. There is exactly one Hasse-Schmidt map `θ` of `K` with `θ(y) = y + X` and `θ(b) = b` for `b ∈ B`, `b ≠ y`. If `B` contains the image of a `p`-basis of a subfield `k` and `y` is not in it, then `θ` fixes `k` by `Singularity.map_algebraMap_eq_C_of_isPBasis`. -/
theorem exists_hasseSchmidt_of_pBasis [DecidableEq K] {B : Finset K}
    (hB : IsPBasis (⊥ : Subfield K) p B) {y : K} (hy : y ∈ B) :
    ∃! θ : HasseSchmidtMap K, θ.toRingHom y = PowerSeries.C y + PowerSeries.X ∧
      ∀ b ∈ B, b ≠ y → θ.toRingHom b = PowerSeries.C b := by
  let P : B → PowerSeries K := fun b => if (b : K) = y then PowerSeries.C y + PowerSeries.X
    else PowerSeries.C (b : K)
  obtain ⟨θ, ⟨h₀, h₁⟩, hu⟩ := (IsPBasis.isRingPBasis hB).existsUnique_ringHom_mvPowerSeries (σ := Unit) P
    fun b => show PowerSeries.constantCoeff (P b) = b by by_cases h : (b : K) = y <;> simp [P, h]
  refine ⟨⟨θ, h₀⟩, ⟨by simpa [P] using h₁ ⟨y, hy⟩, fun b hb hby => by simpa [P, hby] using h₁ ⟨b, hb⟩⟩,
    fun θ' ⟨h₂, h₃⟩ => ?_⟩
  have h : θ'.toRingHom = θ := hu _ ⟨θ'.constantCoeff_apply', fun b => by
    by_cases hby : (b : K) = y
    · simp only [P, hby, ite_true]
      exact h₂
    · simp only [P, hby]
      exact h₃ b b.2 hby⟩
  cases θ'
  cases h
  rfl

open MvPowerSeries in
/-- A ring map `θ : K → K[[T]]` with constant term the identity that fixes the image of a finite `p`-basis of a subfield `k` fixes `k`. This is the last claim of Lemma 11.1.11 (1) of the handbook, and it extends Theorem 3.3.5(d) (`Singularity.map_eq_C_of_perfectRing`), the case of the empty `p`-basis. Write `a = ∑_c g_c ^ p x^c`: if `θ` agrees with `C` modulo `(T)^n` on `k`, then it agrees modulo `(T)^{p n}`. -/
theorem map_algebraMap_eq_C_of_isPBasis {σ k : Type*} [Field k] [Algebra k K] {Bk : Finset k}
    (hk : IsPBasis (⊥ : Subfield k) p Bk) (θ : K →+* MvPowerSeries σ K)
    (hθ : ∀ f, constantCoeff (θ f) = f)
    (h : ∀ b ∈ Bk, θ (algebraMap k K b) = C (algebraMap k K b)) (a : k) :
    θ (algebraMap k K a) = C (algebraMap k K a) := by
  classical
  have : CharP k p := (RingHom.charP_iff (algebraMap k K) (algebraMap k K).injective p).mpr ‹_›
  have : CharP (MvPowerSeries σ K) p := charP_of_injective_ringHom (C : K →+* _).injective p
  let f := θ.comp (algebraMap k K)
  let g := (C : K →+* MvPowerSeries σ K).comp (algebraMap k K)
  have key (n : ℕ) : ∀ a, f a - g a ∈ orderIdeal σ K (n + 1) := by
    induction n with
    | zero => exact fun a => by simp [mem_orderIdeal_one, f, g, hθ]
    | succ n ih =>
      intro a
      obtain ⟨c, rfl⟩ := mem_frobeniusAdjoin.mp ((IsPBasis.isRingPBasis hk).mem a)
      have hfg : ∀ e, f (taylorMonomial ((↑) : Bk → k) e) = g (taylorMonomial ((↑) : Bk → k) e) :=
        fun e => by
          rw [map_taylorMonomial, map_taylorMonomial]
          exact congrArg (taylorMonomial · e) (funext fun i => h _ i.2)
      simp only [map_sum, map_mul, map_pow, hfg, ← Finset.sum_sub_distrib, ← sub_mul,
        ← sub_pow_char]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (orderIdeal_anti ?_
        (pow_mem_orderIdeal (ih _) p))
      nlinarith [hp.out.two_le]
  exact sub_eq_zero.mp (eq_zero_of_forall_mem_orderIdeal fun n =>
    orderIdeal_anti (Nat.le_succ n) (key n a))

/-- **Lemma 11.1.11 (2)** of the handbook. The translation `θ` along a member `y` of a finite `p`-basis `B` of `K`, with `θ(y) = y + ε` and `θ(b) = b` for `b ∈ B`, `b ≠ y` (`Singularity.exists_hasseSchmidt_of_pBasis`), is iterative: `θ_l θ_m = C(l + m, l) θ_{l + m}`. -/
theorem isIterative_of_pBasis [DecidableEq K] {B : Finset K} (hB : IsPBasis (⊥ : Subfield K) p B)
    {y : K} (hy : y ∈ B) {θ : HasseSchmidtMap K}
    (h₀ : θ.toRingHom y = PowerSeries.C y + PowerSeries.X)
    (h₁ : ∀ b ∈ B, b ≠ y → θ.toRingHom b = PowerSeries.C b) : θ.IsIterative :=
  θ.isIterative_of_isRingPBasis (IsPBasis.isRingPBasis hB) ⟨y, hy⟩ 1 (by simpa using h₀)
    (fun b hb => h₁ b b.2 fun h => hb (Subtype.ext h)) (by rw [map_one, map_one])

/-- Let `θ` be a Hasse-Schmidt map of `K` and `R ⊆ K` a subring with `R = R^p[x]` for a finite family `x` in `R`, such that every coefficient of each `θ(x_i)` lies in `R`. Then every coefficient of `θ(g)` lies in `R` for `g ∈ R`, that is, `θ(R) ⊆ R[[ε]]`. This is the argument of Lemma 11.1.11 (3) of the handbook. -/
theorem HasseSchmidtMap.coeff_mem_of_forall_mem_frobeniusAdjoin {ι : Type*} [Fintype ι]
    [DecidableEq ι] (θ : HasseSchmidtMap K) {R : Subring K} {x : ι → R}
    (hR : ∀ g : R, g ∈ frobeniusAdjoin p x) (hθ : ∀ i m, θ.coeff m (x i) ∈ R) {g : K} (hg : g ∈ R)
    (m : ℕ) : θ.coeff m g ∈ R := by
  have : CharP (PowerSeries K) p := charP_of_injective_ringHom (PowerSeries.C : K →+* PowerSeries K).injective p
  -- the power series whose coefficients below `n` lie in `R`
  let S (n : ℕ) : Subring (PowerSeries K) :=
    { carrier := {F | ∀ j < n, PowerSeries.coeff j F ∈ R}
      zero_mem' := fun j _ => by simp
      one_mem' := fun j _ => by
        rw [PowerSeries.coeff_one]
        split_ifs
        exacts [R.one_mem, R.zero_mem]
      add_mem' := fun hF hG j hj => by rw [map_add]; exact R.add_mem (hF j hj) (hG j hj)
      neg_mem' := fun hF j hj => by rw [map_neg]; exact R.neg_mem (hF j hj)
      mul_mem' := fun hF hG j hj => by
        rw [PowerSeries.coeff_mul]
        refine R.sum_mem fun ab hab => R.mul_mem (hF _ ?_) (hG _ ?_) <;>
          linarith [Finset.mem_antidiagonal.mp hab] }
  have hS {n : ℕ} {F : PowerSeries K} : F ∈ S n ↔ ∀ j < n, PowerSeries.coeff j F ∈ R := Iff.rfl
  -- the `p`-th power of a series in `S (n + 1)` is in `S (n + 2)`
  have hpow {n : ℕ} {F : PowerSeries K} (hF : F ∈ S (n + 1)) : F ^ p ∈ S (n + 2) := by
    obtain ⟨T, hT₀⟩ : ∃ T : Polynomial K, T = PowerSeries.trunc (n + 1) F := ⟨_, rfl⟩
    have hT : (T : PowerSeries K) ^ p ∈ S (n + 2) := Subring.pow_mem _ (hS.mpr fun j _ => by
      rw [Polynomial.coeff_coe, hT₀, PowerSeries.coeff_trunc]
      split_ifs with h
      exacts [hF j h, R.zero_mem]) p
    obtain ⟨H, hH⟩ : (PowerSeries.X : PowerSeries K) ^ (n + 1) ∣ F - T :=
      PowerSeries.X_pow_dvd_iff.mpr fun j hj => by
        rw [map_sub, Polynomial.coeff_coe, hT₀, PowerSeries.coeff_trunc, ite_eq_left hj, sub_self]
    rw [show F = (T : PowerSeries K) + PowerSeries.X ^ (n + 1) * H by rw [← hH, add_sub_cancel], add_pow_char,
      mul_pow, ← pow_mul]
    refine fun j hj => ?_
    rw [map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith [hp.out.two_le]), add_zero]
    exact hT j hj
  have key (n : ℕ) : ∀ g ∈ R, θ.toRingHom g ∈ S (n + 1) := by
    induction n with
    | zero =>
      intro g hg j hj
      rw [Nat.lt_one_iff.mp hj, PowerSeries.coeff_zero_eq_constantCoeff_apply, θ.constantCoeff_apply']
      exact hg
    | succ n ih =>
      intro g hg
      obtain ⟨c, hc⟩ := hR ⟨g, hg⟩
      have hc' : g = ∑ e, (c e : K) ^ p * taylorMonomial (fun i => (x i : K)) fun l => (e l : ℕ) := by
        simpa [taylorMonomial] using congrArg R.subtype hc
      rw [hc', map_sum]
      refine Subring.sum_mem _ fun e _ => ?_
      rw [map_mul, map_pow, map_taylorMonomial]
      refine Subring.mul_mem _ (hpow (ih _ (c e).2)) (Subring.prod_mem _ fun i _ =>
        Subring.pow_mem _ (hS.mpr fun j _ => hθ i j) _)
  exact key m g hg m (Nat.lt_succ_self m)

/-- **Lemma 11.1.11 (3)** of the handbook. Let `θ` be the translation along a member `y` of a finite `p`-basis `B` of `K`, with `θ(y) = y + ε` and `θ(b) = b` for `b ∈ B`, `b ≠ y`. If `R ⊆ K` is a subring with `B ⊆ R` and `R = R^p[B]`, then `θ(R) ⊆ R[[ε]]`: every coefficient `θ_m(g)` of `g ∈ R` lies in `R`. So `|θ_m(g)|_w ≤ 1` for every seminorm `w` on `R` bounded by `1`. -/
theorem coeff_mem_of_pBasis [DecidableEq K] {B : Finset K} {y : K} {θ : HasseSchmidtMap K}
    (h₀ : θ.toRingHom y = PowerSeries.C y + PowerSeries.X)
    (h₁ : ∀ b ∈ B, b ≠ y → θ.toRingHom b = PowerSeries.C b) {R : Subring K}
    (hBR : ∀ b ∈ B, b ∈ R) (hR : ∀ g : R, g ∈ frobeniusAdjoin p fun b : B => (⟨b, hBR b b.2⟩ : R))
    {g : K} (hg : g ∈ R) (m : ℕ) : θ.coeff m g ∈ R := by
  refine θ.coeff_mem_of_forall_mem_frobeniusAdjoin hR (fun b j => ?_) hg m
  rw [HasseSchmidtMap.coeff_apply]
  by_cases hb : (b : K) = y
  · rw [hb, h₀, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
    refine R.add_mem ?_ ?_ <;> split_ifs
    exacts [hb ▸ hBR b b.2, R.zero_mem, R.one_mem, R.zero_mem]
  · rw [h₁ b b.2 hb, PowerSeries.coeff_C]
    split_ifs
    exacts [hBR b b.2, R.zero_mem]

end Singularity
