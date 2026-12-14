/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChartDescent
import Singularity.Frames.OneBlowupMain

/-!
# Preservation at the centre of the pushed chart: divisors of monomials and constants

Statement P (issue #1432), item PC.7f, the inputs of step (D4) that do not involve the blowup.
* In the ring `C.R` of a monomial chart, a factor of a monomial is a monomial. `C.R` is regular, so factorial, and the monomial coordinates `z_i` are pairwise distinct members of a regular system of parameters, so pairwise distinct primes; a divisor of `z^m` is a unit times a product of the `z_i`.
* Over a perfect field `k` of characteristic `p'`, a flow `θ : K → K⟦X⟧` (a ring map with constant term the identity) is `k`-linear: for `c = d^(p'^n)` one has `θ c = (d + X H)^(p'^n) = c + X^(p'^n) H^(p'^n)` for every `n`. So `θ` is a `k`-algebra map into `K⟦Unit⟧`, the shape of the Hartogs step.

## Main results

* `IsMonomialChart.isMonomial_of_mul_isMonomial`: a factor in `C.R` of a monomial is a monomial.
* `eq_C_algebraMap_of_perfectField`, `toAlgHomOfPerfectField`: a flow over a perfect field fixes `k`, and is a `k`-algebra map into `K⟦Unit⟧`.

Both inputs allow characteristic `2`: for `k = F₂`, `K = k(x, y)` and `θ(y) = y + x X`, `θ(x) = x`, the map fixes `F₂`, and in the chart `(x; y)` the factor `x` of `x^2 = x · x` is a monomial.
-/

open MvPowerSeries

universe u

namespace Singularity.Charts.ValuedField

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {v : AbsValue k L} {C : Chart k L}

/-- **Divisors of monomials.** Let `C` be a monomial chart. If `f, g` lie in the ring `R` of `C` and `f g` is a monomial of `C`, then `f` is a monomial of `C`. The ring `R` is regular, so factorial, and the monomial coordinates `z_i` are pairwise distinct members of a regular system of parameters, so pairwise distinct primes; a divisor of `z^m` is a unit times a product of the `z_i`. -/
theorem IsMonomialChart.isMonomial_of_mul_isMonomial (hC : IsMonomialChart v C) {f g : L}
    (hf : f ∈ chartRing v C) (hg : g ∈ chartRing v C) (hfg : IsMonomial v C (f * g)) :
    IsMonomial v C f := by
  classical
  have hC' := hC.toIsRegularLocalChart
  have := hC'.model.1.2
  have := hC'.isRegularLocalRing_centerRing
  set B := centerRing v.ring hC'.model.2
  have := Algebra.isDomain_of_isRegularLocalRing B
  have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing B
  have hB : ∀ x, x ∈ B ↔ x ∈ chartRing v C := fun x => hC'.mem_centerRing_iff
  obtain ⟨hzy, hcard⟩ := hC'.span_eq_and_dim
  let z : Fin C.r → B := fun i => ⟨C.z i, (hB _).2 (hC'.z_mem i)⟩
  have hzc : ∀ i, ((z i : B) : L) = C.z i := fun _ => rfl
  have hz0 := hC'.z_ne_zero
  have hprime : ∀ i, Prime (z i) := fun i => by
    have hq := Algebra.isPrime_and_height_span_image _ hzy hcard {Sum.inl i}
    rw [Set.image_singleton, Sum.elim_inl] at hq
    exact (Ideal.span_singleton_prime fun h => hz0 i (congrArg Subtype.val h)).1 hq.1
  have hzinj : Function.Injective z := fun i j h => by
    have h' : C.z i = C.z j := congrArg Subtype.val h
    exact hC.log_linearIndependent.injective (by simp only [h'])
  obtain ⟨e, he, m, hm⟩ := hfg
  let e' : B := ⟨e, (hB _).2 he.1⟩
  have he' : IsUnit e' := isUnit_iff_exists_inv.2
    ⟨⟨e⁻¹, (hB _).2 he.2.2⟩, Subtype.ext (mul_inv_cancel₀ he.2.1)⟩
  let n : Fin C.r → ℕ := fun i => (-m i).toNat
  let q : Fin C.r → ℕ := fun i => (m i).toNat
  have hkey : (⟨f, (hB _).2 hf⟩ : B) * (⟨g, (hB _).2 hg⟩ * ∏ i, z i ^ n i) =
      e' * ∏ i, z i ^ q i := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc]
    rw [← mul_assoc, hm, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hz0 i)]
    congr 1
    simp only [n, q]
    omega
  have hf0 : (⟨f, (hB _).2 hf⟩ : B) ≠ 0 := fun h0 => by
    have h := congrArg Subtype.val hkey
    rw [h0, zero_mul] at h
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc,
      ZeroMemClass.coe_zero] at h
    exact mul_ne_zero he.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz0 i)) h.symm
  let t : Finset B := Finset.univ.image z
  have ht : ∀ x ∈ t, Prime x := by
    simp only [t, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩
    exact hprime i
  have hprod : ∀ a : B → ℕ, ∏ x ∈ t, x ^ a x = ∏ i, z i ^ a (z i) := fun a =>
    Finset.prod_image fun i _ j _ h => hzinj h
  have hdvd : (⟨f, (hB _).2 hf⟩ : B) ∣ (∏ x ∈ t, x) ^ (∑ i, q i) := by
    have h1 : (⟨f, (hB _).2 hf⟩ : B) ∣ ∏ i, z i ^ q i :=
      (he'.dvd_mul_left).1 (Dvd.intro _ hkey)
    refine h1.trans ?_
    rw [← Finset.prod_pow, hprod fun _ => ∑ i, q i]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
      pow_dvd_pow _ (Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i))
  obtain ⟨a, u, hu⟩ := OneBlowup.associated_prod_pow_of_dvd ht hf0 hdvd
  have hfu : f = ((u⁻¹ : Bˣ) : B) * ∏ i, C.z i ^ a (z i) := by
    have h := (Units.eq_mul_inv_iff_mul_eq u).2 hu
    rw [hprod a, mul_comm _ ((u⁻¹ : Bˣ) : B)] at h
    have h2 := congrArg Subtype.val h
    simpa only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc]
      using h2
  have hinv : (((u⁻¹ : Bˣ) : B) : L) * ((u : B) : L) = 1 := congrArg Subtype.val u.inv_mul
  refine ⟨((u⁻¹ : Bˣ) : B), ⟨(hB _).1 ((u⁻¹ : Bˣ) : B).2, fun h => (u⁻¹).ne_zero (Subtype.ext h),
    ?_⟩, fun i => (a (z i) : ℤ), ?_⟩
  · rw [inv_eq_of_mul_eq_one_right hinv]
    exact (hB _).1 (u : B).2
  · rw [hfu]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (zpow_natCast _ _).symm)

end Singularity.Charts.ValuedField

namespace Singularity.Hartogs

open Charts.ValuedField

section Perfect

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [PerfectField k]
  {θ : K →+* PowerSeries K} (hθ0 : ∀ f, PowerSeries.constantCoeff (θ f) = f)
include hθ0

/-- **A flow over a perfect field fixes the constants.** If `k` is perfect of characteristic `p'` and `θ : K → K⟦X⟧` is a ring map with constant term the identity, then `θ c = c` for `c ∈ k`: write `c = d^(p'^n)` with `p'^n` above a given degree `e ≥ 1`; then `θ c = (d + X H)^(p'^n) = c + X^(p'^n) H^(p'^n)` has no coefficient in degree `e`. -/
theorem eq_C_algebraMap_of_perfectField (p' : ℕ) [Fact p'.Prime] [CharP k p'] (c : k) :
    θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := by
  have : CharP K p' := charP_of_injective_algebraMap (algebraMap k K).injective p'
  have : CharP (PowerSeries K) p' :=
    charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective p'
  ext e
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ0, PowerSeries.coeff_zero_C]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, e < p' ^ n :=
      ⟨e, Nat.lt_pow_self (n := e) (Fact.out : p'.Prime).one_lt⟩
    set d := (iterateFrobeniusEquiv k p' n).symm c
    have hc : c = d ^ p' ^ n := by
      rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
    obtain ⟨H, hH⟩ : PowerSeries.X ∣ θ (algebraMap k K d) - PowerSeries.C (algebraMap k K d) := by
      rw [PowerSeries.X_dvd_iff, map_sub, hθ0, PowerSeries.constantCoeff_C, sub_self]
    have hG : θ (algebraMap k K d) = PowerSeries.C (algebraMap k K d) + PowerSeries.X * H := by
      rw [← hH]
      ring
    have key : θ (algebraMap k K c) =
        PowerSeries.C (algebraMap k K c) + PowerSeries.X ^ p' ^ n * H ^ p' ^ n := by
      rw [hc, map_pow, map_pow, hG, add_pow_char_pow, mul_pow, map_pow]
    rw [key, map_add, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    exacts [absurd h (by omega), add_zero _]

/-- A flow over a perfect field of characteristic `p'`, as a `k`-algebra map into `K⟦Unit⟧`. -/
noncomputable def toAlgHomOfPerfectField (p' : ℕ) [Fact p'.Prime] [CharP k p'] :
    K →ₐ[k] MvPowerSeries Unit K :=
  { θ with
    commutes' := fun c => by
      rw [MvPowerSeries.algebraMap_apply]
      exact eq_C_algebraMap_of_perfectField hθ0 p' c }

theorem toAlgHomOfPerfectField_apply (p' : ℕ) [Fact p'.Prime] [CharP k p'] (f : K) :
    toAlgHomOfPerfectField (k := k) hθ0 p' f = θ f :=
  rfl

theorem coeff_toAlgHomOfPerfectField (p' : ℕ) [Fact p'.Prime] [CharP k p'] (f : K)
    (d : Unit →₀ ℕ) :
    coeff d (toAlgHomOfPerfectField (k := k) hθ0 p' f) = PowerSeries.coeff (d ()) (θ f) := by
  conv_lhs => rw [Finsupp.unique_single d]
  rfl

end Perfect

end Singularity.Hartogs
