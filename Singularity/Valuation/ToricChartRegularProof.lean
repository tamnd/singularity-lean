/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.MonomialInseparableStepProof
import Singularity.Valuation.EtaleGenerator
import Singularity.Algebra.ToricQuotientRegular

/-!
# Steps 7 and 8 of the toric step: the local ring of the toric chart is regular

This file is part of the milestone of Target T7 (tamnd/singularity-lean#685, item B4.3). It proves `Singularity.ToricChartRegular p n k` for each prime `p` (Steps 4b to 8 of Volume 5, Lemma 4.3.12 of the handbook). With it, the hypothesis `hchart` of `Singularity.resolutionDimFourCharP_of_problemW_toricChart` is a theorem, and so is the monomial step of degree `p` (Volume 5, Theorem 4.3.14 of the handbook), `MonomialInseparableStep p n k` for each prime `p`.

## The proof

Let `R = T_A` be the regular local ring, `x_1, ..., x_d` a regular system of parameters, and `U_1, ..., U_d` the Laurent monomials of the chart. Let `Φ : R[Y_1, ..., Y_d] → E'` send `Y_l` to `U_l`, and let `Q` be the inverse image of the maximal ideal of `W`. The binomials `g_i = x_i - Y ^ (c_i)` are in the kernel of `Φ`, so `Singularity.Algebra.isRegularLocalRing_quotient_binomials` gives that `D = R[Y]_Q / (g)` is a regular local ring.

The map `Φ` gives a surjective map `D → T_q`, where `T` is the image of `Φ` and `q` is the centre of `W` on `T`. It is injective. If `Φ(f) = 0`, then the lattice lemma (`Singularity.exists_add_nsmul_sum_eq_toricExponent`) gives `(∏ x_i) ^ N f = ∑_{k < p} a_k ζ ^ k` in `D`, with `ζ = Y ^ (c_z)` and `a_k ∈ R` (`Singularity.exists_pow_mul_eq_sum_of_binomial`). The image of `ζ` is `z`, and `1, z, ..., z ^ (p - 1)` are linearly independent over `E`, so each `a_k = 0`. The ring `D` is a domain and `x_i ≠ 0` in `D`, so `f = 0` in `D`. Thus `D ≅ T_q`, and `T_q` is regular. Then `Singularity.isRegularLocalRing_localization_iff_of_injective` gives that `T_W` is regular.

## Main results

* `Singularity.exists_pow_mul_eq_sum_of_binomial`: the spanning step (Step 7).
* `Singularity.exists_add_nsmul_sum_eq_toricExponent`: the lattice lemma (Step 7).
* `Singularity.isRegularLocalRing_centerSubring_eval₂Hom`: the abstract form of Steps 4b to 8.
* `Singularity.toricChartRegularAt_of_finrank_prime`: `ToricChartRegularAt p W A` when `A ⊆ W ∩ E`, `p` is prime and `[E' : E] = p`.
* `Singularity.toricChartRegular_of_prime`, `Singularity.toricChartRegularResidueAlgebraic_of_prime`.
* `Singularity.toricInseparableStep_of_prime`, `Singularity.toricInseparableStepResidueAlgebraic_of_prime`: the toric step of degree `p` (Lemma 4.3.12 of Volume 5) for each prime `p`, with no hypothesis.
* `Singularity.monomialInseparableStep_of_prime`, `Singularity.monomialInseparableStepResidueAlgebraic_of_prime`: the monomial step of degree `p` (Theorem 4.3.14 of Volume 5) for each prime `p`.
* `Singularity.resolutionDimFourCharP_of_problemW_toricChartProof`: the reduction of `Singularity.resolutionDimFourCharP_of_problemW_toricChart` without the hypothesis `hchart`.

## References

* Volume 5, Lemma 4.3.12, Steps 4 to 8 of the handbook.
-/

open IsLocalRing MvPolynomial Module

open scoped Matrix

universe u v

namespace Singularity

section Spanning

variable {R S : Type*} [CommRing R] [CommRing S] {d p : ℕ}

/-- **The spanning step** (Step 7 of the toric step). Let `π` be a ring map from `R[Y_1, ..., Y_d]` with `π(x_i) = π(Y ^ (c_i))` for each `i`. Assume that for each exponent `s` there are `N`, `k < p` and `m` with `s + N ∑ c_i = k c_z + ∑ m_i c_i`. Then for each `f` there are `N` and `a_0, ..., a_{p - 1} ∈ R` with `π(∏ x_i) ^ N π(f) = ∑_k π(a_k) π(Y ^ (c_z)) ^ k`. -/
theorem exists_pow_mul_eq_sum_of_binomial (π : MvPolynomial (Fin d) R →+* S) (x : Fin d → R)
    (c : Fin d → Fin d →₀ ℕ) (cz : Fin d →₀ ℕ)
    (hπ : ∀ i, π (C (x i)) = π (monomial (c i) 1))
    (hlat : ∀ s : Fin d →₀ ℕ, ∃ (N k : ℕ) (m : Fin d → ℕ), k < p ∧
      s + N • ∑ i, c i = k • cz + ∑ i, m i • c i)
    (f : MvPolynomial (Fin d) R) :
    ∃ (N : ℕ) (a : Fin p → R), π (C (∏ i, x i)) ^ N * π f =
      ∑ k : Fin p, π (C (a k)) * π (monomial cz 1) ^ (k : ℕ) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    obtain ⟨N, k, m, hk, hs⟩ := hlat s
    refine ⟨N, Pi.single (⟨k, hk⟩ : Fin p) (r * ∏ i, x i ^ m i), ?_⟩
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin p)
      (fun b _ hb => by rw [Pi.single_eq_of_ne hb, C_0, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    have hN : ∏ i, monomial (c i) (1 : R) ^ N = monomial (N • ∑ i, c i) 1 := by
      rw [Finset.smul_sum, monomial_sum_one]
      exact Finset.prod_congr rfl fun i _ => by rw [monomial_pow, one_pow]
    have hm : ∏ i, monomial (c i) (1 : R) ^ m i = monomial (∑ i, m i • c i) 1 := by
      rw [monomial_sum_one]
      exact Finset.prod_congr rfl fun i _ => by rw [monomial_pow, one_pow]
    have h1 : π (C (∏ i, x i)) ^ N = π (∏ i, monomial (c i) (1 : R) ^ N) := by
      rw [map_prod, map_prod, ← Finset.prod_pow, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hπ]
    have h2 : (∏ i, monomial (c i) (1 : R) ^ N) * monomial s r =
        C r * monomial cz 1 ^ k * ∏ i, monomial (c i) 1 ^ m i := by
      rw [hN, hm, monomial_mul_monomial, one_mul, add_comm (N • _) s, hs]
      simp only [monomial_pow, one_pow, C_mul_monomial, monomial_mul_monomial, mul_one]
    rw [h1, ← map_mul, h2]
    simp only [map_mul, map_pow, map_prod, hπ]
    ring
  | add f g hf hg =>
    obtain ⟨N1, a1, h1⟩ := hf
    obtain ⟨N2, a2, h2⟩ := hg
    refine ⟨N1 + N2, fun k => (∏ i, x i) ^ N2 * a1 k + (∏ i, x i) ^ N1 * a2 k, ?_⟩
    have hsum : ∑ k : Fin p, π (C ((∏ i, x i) ^ N2 * a1 k + (∏ i, x i) ^ N1 * a2 k)) *
        π (monomial cz 1) ^ (k : ℕ) =
        π (C (∏ i, x i)) ^ N2 * ∑ k : Fin p, π (C (a1 k)) * π (monomial cz 1) ^ (k : ℕ) +
          π (C (∏ i, x i)) ^ N1 * ∑ k : Fin p, π (C (a2 k)) * π (monomial cz 1) ^ (k : ℕ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_add, map_mul, map_pow]
      ring
    rw [hsum, ← h1, ← h2, map_add]
    ring

end Spanning

section Lattice

variable {n : ℕ}

/-- A vector with coordinate `0` at `z₀` is in the lattice that the vectors `toricParamVec p r z₀ i` span. -/
theorem mem_span_toricParamVec_of_apply_eq_zero (p : ℕ) (r : Fin n → ℕ) (z₀ : Fin n)
    {a : Fin n → ℤ} (ha : a z₀ = 0) :
    a ∈ Submodule.span ℤ (Set.range (toricParamVec p r z₀)) := by
  classical
  have hsum : a = ∑ i, a i • (Pi.single i 1 : Fin n → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i = z₀
  · subst hi
    rw [ha, zero_smul]
    exact Submodule.zero_mem _
  · rw [← toricParamVec_of_ne (p := p) (r := r) hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The lattice lemma over `ℤ`** (Step 7 of the toric step). For each `b ∈ ℤ ^ n` there is `k < p` such that `b - k e_{z₀}` is in the lattice that the vectors `toricParamVec p r z₀ i` span. -/
theorem exists_sub_mem_span_toricParamVec {p : ℕ} (hp : 0 < p) (r : Fin n → ℕ) (z₀ : Fin n)
    (b : Fin n → ℤ) : ∃ k : ℕ, k < p ∧
      b - (k : ℤ) • (Pi.single z₀ 1 : Fin n → ℤ) ∈
        Submodule.span ℤ (Set.range (toricParamVec p r z₀)) := by
  classical
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h0 := Int.emod_nonneg (b z₀) hp'.ne'
  have h1 := Int.emod_lt_of_pos (b z₀) hp'
  refine ⟨(b z₀ % p).toNat, by omega, ?_⟩
  have hk : (((b z₀ % p).toNat : ℕ) : ℤ) = b z₀ % p := Int.toNat_of_nonneg h0
  have heq : b - (((b z₀ % p).toNat : ℕ) : ℤ) • (Pi.single z₀ 1 : Fin n → ℤ) =
      (b - b z₀ • (Pi.single z₀ 1 : Fin n → ℤ)) +
        (b z₀ / p) • (p • (Pi.single z₀ 1 : Fin n → ℤ)) := by
    rw [hk]
    ext j
    by_cases hj : j = z₀
    · subst hj
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
      rw [Int.emod_def]
      ring
    · simp [Pi.single_eq_of_ne hj]
  rw [heq]
  exact Submodule.add_mem _ (mem_span_toricParamVec_of_apply_eq_zero p r z₀ (by simp))
    (Submodule.smul_mem _ _ (nsmul_mem_span_toricParamVec p r z₀ _))

/-- The exponent vector in `ℕ ^ n` of a vector in `ℤ ^ n`: the negative coordinates become `0`. -/
noncomputable def toricExponent (a : Fin n → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (a l).toNat

theorem toricExponent_apply (a : Fin n → ℤ) (l : Fin n) : toricExponent a l = (a l).toNat := by
  simp [toricExponent]

/-- **The lattice lemma** (Step 7 of the toric step). Let `B C = 1`, and let the vectors `c_z = e_{z₀} C` and `c_i = toricParamVec p r z₀ i C` have coordinates `≥ 0`. Then for each `s ∈ ℕ ^ n` there are `N`, `k < p` and `m ∈ ℕ ^ n` with `s + N ∑ c_i = k c_z + ∑ m_i c_i`. -/
theorem exists_add_nsmul_sum_eq_toricExponent {p : ℕ} (hp : 0 < p) (r : Fin n → ℕ)
    (z₀ : Fin n) {B C : Matrix (Fin n) (Fin n) ℤ} (hBC : B * C = 1)
    (hz : ∀ l, 0 ≤ ((Pi.single z₀ 1 : Fin n → ℤ) ᵥ* C) l)
    (hc : ∀ i l, 0 ≤ (toricParamVec p r z₀ i ᵥ* C) l) (s : Fin n →₀ ℕ) :
    ∃ (N k : ℕ) (m : Fin n → ℕ), k < p ∧
      s + N • ∑ i, toricExponent (toricParamVec p r z₀ i ᵥ* C) =
        k • toricExponent ((Pi.single z₀ 1 : Fin n → ℤ) ᵥ* C) +
          ∑ i, m i • toricExponent (toricParamVec p r z₀ i ᵥ* C) := by
  classical
  set a : Fin n → ℤ := fun l => (s l : ℤ) with ha
  obtain ⟨k, hk, hmem⟩ := exists_sub_mem_span_toricParamVec hp r z₀ (a ᵥ* B)
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  -- apply `ᵥ* C`
  have hvec : a = (k : ℤ) • ((Pi.single z₀ 1 : Fin n → ℤ) ᵥ* C) +
      ∑ i, m i • (toricParamVec p r z₀ i ᵥ* C) := by
    have h1 := congrArg (Matrix.vecMulLinear C) hm
    simp only [map_sum, map_smul, map_sub, Matrix.vecMulLinear_apply] at h1
    rw [Matrix.vecMul_vecMul, hBC, Matrix.vecMul_one] at h1
    rw [h1]
    abel
  set N : ℕ := ∑ i, (m i).natAbs with hN
  have hmN : ∀ i, 0 ≤ m i + N := fun i => by
    have : (m i).natAbs ≤ N := Finset.single_le_sum (f := fun i => (m i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨N, k, fun i => (m i + N).toNat, hk, ?_⟩
  ext l
  apply Nat.cast_injective (R := ℤ)
  have hl := congrFun hvec l
  simp only [ha, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hl
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, toricExponent_apply, Nat.cast_add,
    Nat.cast_mul, Nat.cast_sum]
  rw [Int.toNat_of_nonneg (hz l)]
  simp only [Int.toNat_of_nonneg (hc _ l), Int.toNat_of_nonneg (hmN _)]
  rw [hl, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Lattice

section Independence

variable {E E' : Type*} [Field E] [Field E'] [Algebra E E']

/-- If `[E' : E] = p` is prime and `z ∉ E`, then `1, z, ..., z ^ (p - 1)` are linearly independent over `E` (Step 7 of the toric step). -/
theorem linearIndependent_pow_of_finrank_prime {p : ℕ} (hp : p.Prime) (hfin : finrank E E' = p)
    {z : E'} (hz : z ∉ Set.range (algebraMap E E')) :
    LinearIndependent E (fun k : Fin p => z ^ (k : ℕ)) := by
  have : FiniteDimensional E E' := Module.finite_of_finrank_pos (hfin ▸ hp.pos)
  have hint : IsIntegral E z := IsIntegral.of_finite E z
  have hdvd : (minpoly E z).natDegree ∣ p := by
    rw [← IntermediateField.adjoin.finrank hint, ← hfin]
    exact ⟨_, (Module.finrank_mul_finrank E (IntermediateField.adjoin E {z}) E').symm⟩
  have hnd : (minpoly E z).natDegree = p := by
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · exact absurd (minpoly.natDegree_eq_one_iff.1 h) hz
    · exact h
  exact (linearIndependent_pow z).comp (Fin.cast hnd.symm) (Fin.cast_injective _)

end Independence

section Abstract

/-- **The injectivity step** (Step 8 of the toric step), for an abstract regular local ring `D`. Let `π : R[Y_1, ..., Y_d] → D` and `Φ : R[Y_1, ..., Y_d] → T` be ring maps, let `j : T → S` be injective and let `ψ : D → S` be surjective with `ψ ∘ π = j ∘ Φ`. Assume that `π(x_i) = π(Y ^ (c_i))`, `Φ(x_i) ≠ 0`, the lattice condition of `Singularity.exists_pow_mul_eq_sum_of_binomial`, that `1, ζ, ..., ζ ^ (p - 1)` are linearly independent over `R` with `ζ = Φ(Y ^ (c_z))`, and that each element of `D` is a fraction of the form `π(f) / π(s)`. Then `ψ` is bijective, so `S` is a regular local ring. -/
theorem isRegularLocalRing_of_binomials_aux {R T D S : Type*} [CommRing R] [CommRing T]
    [IsDomain T] [CommRing D] [IsRegularLocalRing D] [CommRing S] {d p : ℕ}
    (Φ : MvPolynomial (Fin d) R →+* T) (π : MvPolynomial (Fin d) R →+* D)
    (j : T →+* S) (hj : Function.Injective j) (ψ : D →+* S) (hψs : Function.Surjective ψ)
    (hψπ : ∀ f, ψ (π f) = j (Φ f)) (x : Fin d → R) (c : Fin d → Fin d →₀ ℕ)
    (cz : Fin d →₀ ℕ) (hπ : ∀ i, π (C (x i)) = π (monomial (c i) 1))
    (hx0 : ∀ i, Φ (C (x i)) ≠ 0)
    (hlat : ∀ s : Fin d →₀ ℕ, ∃ (N k : ℕ) (m : Fin d → ℕ), k < p ∧
      s + N • ∑ i, c i = k • cz + ∑ i, m i • c i)
    (hlin : ∀ a : Fin p → R,
      ∑ k : Fin p, Φ (C (a k)) * Φ (monomial cz 1) ^ (k : ℕ) = 0 → ∀ k, a k = 0)
    (hD : ∀ w : D, ∃ f s, IsUnit (π s) ∧ w * π s = π f) :
    IsRegularLocalRing S := by
  classical
  have : IsDomain D := Algebra.isDomain_of_isRegularLocalRing D
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun w hw => ?_
    obtain ⟨f, s, hs, hws⟩ := hD w
    have hΦf : Φ f = 0 := by
      apply hj
      rw [← hψπ, ← hws, map_mul, hw, zero_mul, map_zero]
    obtain ⟨N, a, hNa⟩ := exists_pow_mul_eq_sum_of_binomial π x c cz hπ hlat f
    have ha0 : ∀ k, a k = 0 := by
      apply hlin
      apply hj
      have := congrArg ψ hNa
      simp only [map_mul, map_pow, map_sum, hψπ, hΦf, map_zero, mul_zero] at this
      rw [map_zero, map_sum]
      simp only [map_mul, map_pow]
      exact this.symm
    have hπf : π f = 0 := by
      have hne : π (C (∏ i, x i)) ≠ 0 := by
        intro h0
        have h1 := congrArg ψ h0
        rw [hψπ, map_zero, ← map_zero j] at h1
        have h2 := hj h1
        rw [map_prod, map_prod] at h2
        exact Finset.prod_ne_zero_iff.2 (fun i _ => hx0 i) h2
      simp only [ha0, map_zero, zero_mul, Finset.sum_const_zero] at hNa
      exact (mul_eq_zero.1 hNa).resolve_left (pow_ne_zero _ hne)
    rw [hπf] at hws
    exact hs.mul_left_eq_zero.1 hws
  exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective ψ ⟨hinj, hψs⟩)

/-- **Steps 4b to 8 for a surjective map.** Let `R` be a regular local ring of dimension `d` with a regular system of parameters `x_1, ..., x_d`, let `Φ : R[Y_1, ..., Y_d] → T` be surjective onto a domain `T`, let `q` be a prime of `T`, and let `Q = Φ⁻¹(q)` with `Q ∩ R = m`. Assume that `Φ(x_i) = Φ(Y ^ (c_i))` and `Φ(x_i) ≠ 0` for each `i`, the lattice condition of `Singularity.exists_pow_mul_eq_sum_of_binomial`, and that `1, ζ, ..., ζ ^ (p - 1)` are linearly independent over `R`, where `ζ = Φ(Y ^ (c_z))`. Then `T_q` is a regular local ring. -/
theorem isRegularLocalRing_localization_of_binomials {R T : Type*} [CommRing R]
    [IsRegularLocalRing R] [CommRing T] [IsDomain T] {d p : ℕ}
    (Φ : MvPolynomial (Fin d) R →+* T) (hΦs : Function.Surjective Φ)
    (q : Ideal T) [q.IsPrime] (Q : Ideal (MvPolynomial (Fin d) R)) [Q.IsPrime]
    (hQ : Q = q.comap Φ) (x : Fin d → R)
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = d)
    (hQC : Q.comap C = maximalIdeal R) (c : Fin d → Fin d →₀ ℕ) (cz : Fin d →₀ ℕ)
    (hΦg : ∀ i, Φ (C (x i)) = Φ (monomial (c i) 1)) (hx0 : ∀ i, Φ (C (x i)) ≠ 0)
    (hlat : ∀ s : Fin d →₀ ℕ, ∃ (N k : ℕ) (m : Fin d → ℕ), k < p ∧
      s + N • ∑ i, c i = k • cz + ∑ i, m i • c i)
    (hlin : ∀ a : Fin p → R,
      ∑ k : Fin p, Φ (C (a k)) * Φ (monomial cz 1) ^ (k : ℕ) = 0 → ∀ k, a k = 0) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  classical
  have hg : ∀ i, C (x i) - monomial (c i) 1 ∈ Q := fun i => by
    rw [hQ, Ideal.mem_comap, map_sub, hΦg i, sub_self]
    exact q.zero_mem
  have hD := Algebra.isRegularLocalRing_quotient_binomials x hx hd c Q hQC hg
  obtain ⟨I, hI⟩ : ∃ I : Ideal (Localization.AtPrime Q), I = Ideal.span (Set.range fun i =>
      algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)
        (C (x i) - monomial (c i) 1)) := ⟨_, rfl⟩
  rw [← hI] at hD
  have hTq : Function.Injective (algebraMap T (Localization.AtPrime q)) :=
    IsLocalization.injective (M := q.primeCompl) (S := Localization.AtPrime q)
      (Ideal.primeCompl_le_nonZeroDivisors q)
  -- the map `L → T_q`
  obtain ⟨ψL, hψL⟩ : ∃ ψL : Localization.AtPrime Q →+* Localization.AtPrime q,
      ∀ f, ψL (algebraMap _ _ f) = algebraMap T (Localization.AtPrime q) (Φ f) :=
    ⟨Localization.localRingHom Q q Φ hQ, fun f => Localization.localRingHom_to_map Q q Φ hQ f⟩
  have hψI : ∀ a ∈ I, ψL a = 0 := by
    intro a ha
    rw [hI] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      rw [hψL, map_sub, hΦg i, sub_self, map_zero]
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro a b _ hb
      rw [smul_eq_mul, map_mul, hb, mul_zero]
  have hψmk' : ∀ (f : MvPolynomial (Fin d) R) (s : Q.primeCompl),
      ψL (IsLocalization.mk' (Localization.AtPrime Q) f s) *
        algebraMap T (Localization.AtPrime q) (Φ s) =
        algebraMap T (Localization.AtPrime q) (Φ f) := by
    intro f s
    rw [← hψL, ← hψL, ← map_mul, IsLocalization.mk'_spec]
  -- surjectivity of `D → T_q`
  have hsurj : Function.Surjective (Ideal.Quotient.lift I ψL hψI) := by
    intro w
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl w
    obtain ⟨f, rfl⟩ := hΦs t
    obtain ⟨f', hf'⟩ := hΦs (s : T)
    have hf'Q : f' ∈ Q.primeCompl := by
      change f' ∉ Q
      rw [hQ, Ideal.mem_comap, hf']
      exact s.2
    refine ⟨Ideal.Quotient.mk I (IsLocalization.mk' _ f ⟨f', hf'Q⟩), ?_⟩
    rw [Ideal.Quotient.lift_mk, IsLocalization.eq_mk'_iff_mul_eq, ← hf']
    exact hψmk' f ⟨f', hf'Q⟩
  refine isRegularLocalRing_of_binomials_aux (D := Localization.AtPrime Q ⧸ I) Φ
    ((Ideal.Quotient.mk I).comp (algebraMap (MvPolynomial (Fin d) R) (Localization.AtPrime Q)))
    (algebraMap T (Localization.AtPrime q)) hTq (Ideal.Quotient.lift I ψL hψI) hsurj
    (fun f => ?_) x c cz (fun i => ?_) hx0 hlat hlin (fun w => ?_)
  · rw [RingHom.comp_apply, Ideal.Quotient.lift_mk, hψL]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, ← map_sub, hI]
    exact Ideal.subset_span ⟨i, rfl⟩
  · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl u
    refine ⟨f, s, ?_, ?_⟩
    · rw [RingHom.comp_apply]
      exact (IsLocalization.map_units (Localization.AtPrime Q) s).map _
    rw [RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec, RingHom.comp_apply]

variable {K : Type*} [Field K]

/-- **The abstract form of Steps 4b to 8 of the toric step.** Let `R` be a regular local ring of dimension `d` with a regular system of parameters `x_1, ..., x_d`, and let `ι : R → K` be injective. Let `U_1, ..., U_d ∈ K` with `ι(x_i) = U ^ (c_i)`, let `z = U ^ (c_z)`, and assume the lattice condition of `Singularity.exists_pow_mul_eq_sum_of_binomial`. Assume that `1, z, ..., z ^ (p - 1)` are linearly independent over `R`. Let `V` be a valuation subring of `K` that contains `ι(R)` and the `U_l`, with centre the maximal ideal of `R` on `R`. Then the local ring `T_V` of `T = R[U_1, ..., U_d]` at the centre of `V` is regular. -/
theorem isRegularLocalRing_centerSubring_eval₂Hom {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (ι : R →+* K) (hι : Function.Injective ι) {d p : ℕ} (x : Fin d → R)
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = d)
    (hx0 : ∀ i, x i ≠ 0) (U : Fin d → K) (c : Fin d → Fin d →₀ ℕ) (cz : Fin d →₀ ℕ)
    (hU : ∀ i, ι (x i) = ∏ l, U l ^ c i l) (z : K) (hz : ∏ l, U l ^ cz l = z)
    (hlat : ∀ s : Fin d →₀ ℕ, ∃ (N k : ℕ) (m : Fin d → ℕ), k < p ∧
      s + N • ∑ i, c i = k • cz + ∑ i, m i • c i)
    (hlin : ∀ a : Fin p → R, ∑ k : Fin p, ι (a k) * z ^ (k : ℕ) = 0 → ∀ k, a k = 0)
    (V : ValuationSubring K) (hRV : ∀ r, ι r ∈ V) (hUV : ∀ l, U l ∈ V)
    (hmax : ∀ r, V.valuation (ι r) < 1 ↔ r ∈ maximalIdeal R) :
    IsRegularLocalRing (centerSubring V (eval₂Hom ι U).range) := by
  classical
  have hΦC : ∀ r, eval₂Hom ι U (C r) = ι r := fun r => eval₂Hom_C ι U r
  have hΦmon : ∀ s : Fin d →₀ ℕ, eval₂Hom ι U (monomial s 1) = ∏ l, U l ^ s l := by
    intro s
    rw [coe_eval₂Hom, eval₂_monomial, map_one, one_mul]
    exact Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have hΦV : ∀ f, eval₂Hom ι U f ∈ V := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [hΦC]; exact hRV a
    | add f g hf hg => rw [map_add]; exact V.add_mem _ _ hf hg
    | mul_X f l hf => rw [map_mul, eval₂Hom_X']; exact V.mul_mem _ _ hf (hUV l)
  -- the ring `T = Φ0(P)` and its centre `q`
  have hφinj : Function.Injective (eval₂Hom ι U).range.subtype := Subtype.val_injective
  have hV : ∀ y, (eval₂Hom ι U).range.subtype y ∈ V := by
    rintro ⟨_, f, rfl⟩
    exact hΦV f
  rw [← Subring.range_subtype (eval₂Hom ι U).range,
    ← isRegularLocalRing_localization_iff_of_injective hφinj hV]
  have hmemq : ∀ a, a ∈ (maximalIdeal V).comap ((eval₂Hom ι U).range.subtype.codRestrict V hV) ↔
      V.valuation (a : K) < 1 := fun a =>
    V.valuation_lt_one_iff ⟨_, hV a⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (MvPolynomial (Fin d) R), Q =
      ((maximalIdeal V).comap ((eval₂Hom ι U).range.subtype.codRestrict V hV)).comap
        (eval₂Hom ι U).rangeRestrict := ⟨_, rfl⟩
  have : Q.IsPrime := by rw [hQ]; infer_instance
  have hQC : Q.comap C = maximalIdeal R := by
    ext r
    rw [Ideal.mem_comap, hQ, Ideal.mem_comap, hmemq]
    change V.valuation (eval₂Hom ι U (C r)) < 1 ↔ _
    rw [hΦC, hmax]
  refine isRegularLocalRing_localization_of_binomials (eval₂Hom ι U).rangeRestrict
    (eval₂Hom ι U).rangeRestrict_surjective _ Q hQ x hx hd hQC c cz (fun i => ?_) (fun i => ?_)
    hlat (fun a ha => hlin a ?_)
  · apply Subtype.ext
    change eval₂Hom ι U (C (x i)) = eval₂Hom ι U (monomial (c i) 1)
    rw [hΦC, hΦmon, hU]
  · intro h
    apply hx0 i
    apply hι
    have := congrArg Subtype.val h
    change eval₂Hom ι U (C (x i)) = 0 at this
    rw [hΦC] at this
    rw [this, map_zero]
  · have := congrArg (eval₂Hom ι U).range.subtype ha
    simp only [map_sum, map_mul, map_pow, map_zero] at this
    change ∑ k : Fin p, eval₂Hom ι U (C (a k)) * eval₂Hom ι U (monomial cz 1) ^ (k : ℕ) = 0
      at this
    simpa only [hΦC, hΦmon, hz] using this

end Abstract

section Chart

variable {k E E' : Type*} [Field k] [Field E] [Field E'] [Algebra k E] [Algebra E E']

open scoped Classical in
/-- **Steps 4b to 8 of the toric step** (Volume 5, Lemma 4.3.12 of the handbook). Let `A ⊆ W ∩ E`, let `p` be prime, and let `[E' : E] = p`. Then `ToricChartRegularAt p W A` holds: the local ring of the toric chart at the centre of `W` is regular. -/
theorem toricChartRegularAt_of_finrank_prime {W : ValuationSubring E'} {A : Subalgebra k E}
    (hAV : ∀ a ∈ A, a ∈ W.comap (algebraMap E E')) {p : ℕ} (hp : p.Prime)
    (hfin : finrank E E' = p)
    [IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring)] :
    ToricChartRegularAt p W A := by
  intro d x hinj hs z₀ r hr z hz hrel B C hBC hCB hUW hz' hx'
  set ι : centerSubring (W.comap (algebraMap E E')) A.toSubring →+* E' :=
    (algebraMap E E').comp (centerSubring (W.comap (algebraMap E E')) A.toSubring).subtype with hι
  have hιinj : Function.Injective ι := (algebraMap E E').injective.comp Subtype.val_injective
  have himage : ((Finset.univ.image x : Finset _) : Set _) = Set.range x := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hx : Ideal.span (Set.range x) =
      maximalIdeal (centerSubring (W.comap (algebraMap E E')) A.toSubring) := himage ▸ hs.1
  have hd : ringKrullDim (centerSubring (W.comap (algebraMap E E')) A.toSubring) = d := by
    rw [← hs.2, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hx0 : ∀ i, x i ≠ 0 := fun i =>
    hs.ne_zero_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hz0 : z ≠ 0 := fun h => hz ⟨0, by rw [h, map_zero]⟩
  have hιx0 : ∀ i, ι (x i) ≠ 0 := fun i => (map_ne_zero_iff ι hιinj).2 (hx0 i)
  -- the units of Step 1
  set xu : Fin d → E'ˣ := fun i => Units.mk0 (ι (x i)) (hιx0 i) with hxu
  set zu : E'ˣ := Units.mk0 z hz0 with hzu
  have hzu' : zu ^ p = xu z₀ * ∏ j ∈ Finset.univ.erase z₀, xu j ^ r j := by
    ext
    simp only [hzu, hxu, Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_prod, Units.val_mk0]
    rw [← hrel]
    change ι (x z₀ * ∏ j ∈ Finset.univ.erase z₀, x j ^ r j) = _
    rw [map_mul, map_prod]
    simp only [map_pow]
  have hupd : ∀ i, ((Function.update xu z₀ zu i : E'ˣ) : E') =
      Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i := by
    intro i
    by_cases hi : i = z₀
    · subst hi
      simp [hzu]
    · simp [Function.update_of_ne hi, hxu, hι]
  have hUu : ∀ a : Fin d → ℤ, ((toricMonomial (Function.update xu z₀ zu) a : E'ˣ) : E') =
      ∏ i, Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i ^ a i := by
    intro a
    simp only [toricMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, hupd]
  set U : Fin d → E' := fun l =>
    ∏ i, Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i ^ B l i with hUdef
  have hUx : ∀ i, ι (x i) = ∏ l, U l ^ toricExponent (toricParamVec p r z₀ i ᵥ* C) l := by
    intro i
    have h1 := congrArg Units.val (toricMonomial_toricParamVec (r := r) hzu' i)
    rw [toricMonomial_eq_prod_pow _ hCB (hx' i), Units.coe_prod] at h1
    simp only [Units.val_pow_eq_pow_val, hUu] at h1
    rw [hxu, Units.val_mk0] at h1
    rw [← h1]
    simp only [toricExponent_apply, hUdef]
  have hUz : ∏ l, U l ^ toricExponent ((Pi.single z₀ 1 : Fin d → ℤ) ᵥ* C) l = z := by
    have h1 := congrArg Units.val (toricMonomial_single (Function.update xu z₀ zu) z₀)
    rw [toricMonomial_eq_prod_pow _ hCB hz', Units.coe_prod] at h1
    simp only [Units.val_pow_eq_pow_val, hUu] at h1
    rw [Function.update_self, hzu, Units.val_mk0] at h1
    rw [← h1]
    simp only [toricExponent_apply, hUdef]
  -- the valuation conditions
  have hRV : ∀ a, ι a ∈ W := fun a => ValuationSubring.mem_comap.1
    (mem_of_mem_centerSubring' (fun b hb => hAV b hb) a.2)
  have hmax : ∀ a, W.valuation (ι a) < 1 ↔
      a ∈ maximalIdeal (centerSubring (W.comap (algebraMap E E')) A.toSubring) := by
    intro a
    constructor
    · intro hlt
      by_contra ha
      have hu : IsUnit a := (IsLocalRing.notMem_maximalIdeal).1 ha
      have hu' := hu.map (ι.codRestrict W hRV)
      exact ((W.valuation_lt_one_iff _).2 hlt) hu'
    · intro ha
      have hne1 : W.valuation (ι a) ≠ 1 := fun h1 =>
        valuation_ne_one_of_mem_maximalIdeal ha
          ((valuation_comap_eq_one_iff W (algebraMap E E') _).2 h1)
      exact lt_of_le_of_ne ((W.valuation_le_one_iff _).2 (hRV a)) hne1
  -- linear independence of the powers of `z`
  have hli := linearIndependent_pow_of_finrank_prime hp hfin hz
  have hlin : ∀ a : Fin p → centerSubring (W.comap (algebraMap E E')) A.toSubring,
      ∑ k : Fin p, ι (a k) * z ^ (k : ℕ) = 0 → ∀ k, a k = 0 := by
    intro a ha k
    have h1 : ∑ k : Fin p, ((a k : E)) • z ^ (k : ℕ) = 0 := by
      rw [← ha]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def]
      rfl
    exact Subtype.ext ((Fintype.linearIndependent_iff.1 hli) _ h1 k)
  have hreg := isRegularLocalRing_centerSubring_eval₂Hom ι hιinj x hx hd hx0 U
    (fun i => toricExponent (toricParamVec p r z₀ i ᵥ* C))
    (toricExponent ((Pi.single z₀ 1 : Fin d → ℤ) ᵥ* C)) hUx z hUz
    (exists_add_nsmul_sum_eq_toricExponent hp.pos r z₀ hBC hz' hx') hlin W hRV hUW hmax
  -- the image of `Φ` is the subring that the chart generates
  have hrange : (eval₂Hom ι U).range = Subring.closure
      (algebraMap E E' '' (centerSubring (W.comap (algebraMap E E')) A.toSubring : Set E) ∪
        Set.range U) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      induction f using MvPolynomial.induction_on with
      | C a =>
        rw [eval₂Hom_C]
        exact Subring.subset_closure (Or.inl ⟨a, a.2, rfl⟩)
      | add f g hf hg => rw [map_add]; exact Subring.add_mem _ hf hg
      | mul_X f l hf =>
        rw [map_mul, eval₂Hom_X']
        exact Subring.mul_mem _ hf (Subring.subset_closure (Or.inr ⟨l, rfl⟩))
    · rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨MvPolynomial.C ⟨a, ha⟩, eval₂Hom_C ι U _⟩
      · exact ⟨X l, eval₂Hom_X' ι U l⟩
  rw [hrange] at hreg
  exact hreg

end Chart

section Hypothesis

variable {p n : ℕ} {k : Type v} [Field k]

/-- **Steps 4b to 8 of the toric step** (Volume 5, Lemma 4.3.12 of the handbook): `ToricChartRegular p n k` holds for each prime `p`. -/
theorem toricChartRegular_of_prime (hp : p.Prime) : ToricChartRegular.{u} p n k :=
  fun _ _ _ _ _ _ _ _ _ hfin _ _ _ hAV _ _ => toricChartRegularAt_of_finrank_prime hAV hp hfin

/-- **Steps 4b to 8 of the toric step for an algebraic residue field**: `ToricChartRegularResidueAlgebraic p n k` holds for each prime `p`. -/
theorem toricChartRegularResidueAlgebraic_of_prime (hp : p.Prime) :
    ToricChartRegularResidueAlgebraic.{u} p n k :=
  fun _ _ _ _ _ _ _ _ _ hfin _ _ _ _ hAV _ _ => toricChartRegularAt_of_finrank_prime hAV hp hfin

/-- **The toric step of degree `p`** (Volume 5, Lemma 4.3.12 of the handbook): `ToricInseparableStep p n k` holds for each prime `p`. Steps 1 to 4 and Step 9 are `Singularity.toricInseparableStep_of_toricChartRegular`, and Steps 4b to 8 are `Singularity.toricChartRegular_of_prime`. -/
theorem toricInseparableStep_of_prime (hp : p.Prime) : ToricInseparableStep.{u} p n k :=
  toricInseparableStep_of_toricChartRegular hp (toricChartRegular_of_prime hp)

/-- **The toric step of degree `p` for an algebraic residue field**: `ToricInseparableStepResidueAlgebraic p n k` holds for each prime `p`. -/
theorem toricInseparableStepResidueAlgebraic_of_prime (hp : p.Prime) :
    ToricInseparableStepResidueAlgebraic.{u} p n k :=
  toricInseparableStepResidueAlgebraic_of_toricChartRegular hp
    (toricChartRegularResidueAlgebraic_of_prime hp)

/-- **The monomial step of degree `p`** (Volume 5, Theorem 4.3.14 of the handbook): `MonomialInseparableStep p n k` holds for each prime `p` and each field `k` of characteristic `p`. -/
theorem monomialInseparableStep_of_prime [hp : Fact p.Prime] [CharP k p] :
    MonomialInseparableStep.{u} p n k :=
  monomialInseparableStep_of_toricInseparableStep (toricInseparableStep_of_prime hp.out)

/-- **The monomial step of degree `p` for an algebraic residue field**: `MonomialInseparableStepResidueAlgebraic p n k` holds for each prime `p` and each field `k` of characteristic `p`. It follows from `Singularity.toricInseparableStepResidueAlgebraic_of_prime` by `Singularity.monomialInseparableStepResidueAlgebraic_iff_toric`. -/
theorem monomialInseparableStepResidueAlgebraic_of_prime [hp : Fact p.Prime] [CharP k p] :
    MonomialInseparableStepResidueAlgebraic.{u} p n k :=
  monomialInseparableStepResidueAlgebraic_iff_toric.2
    (toricInseparableStepResidueAlgebraic_of_prime hp.out)

end Hypothesis

section Reduction

/-- **Resolution in dimension 4 from Problem W, without the toric chart hypothesis.** This is `Singularity.resolutionDimFourCharP_of_problemW_toricChart` with the hypothesis `hchart` removed: Steps 4b to 8 of the toric step are now proved (`Singularity.toricChartRegularResidueAlgebraic_of_prime`). The other hypotheses stay. The library does not prove them, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_toricChartProof
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_toricChart hW hout htem
    (fun _ hp _ _ _ _ => toricChartRegularResidueAlgebraic_of_prime hp)
    hperf htwo hthree hpatch

end Reduction

end Singularity
