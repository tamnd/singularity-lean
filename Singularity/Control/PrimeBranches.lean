/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Singularity.Control.ChartEquiv
import Singularity.Control.LogRegular
import Singularity.Scheme.StalkIdeal

/-!
# More prime branches than the dimension

This file proves the step of Proposition 9.4.2(b) of Volume 10 of the handbook at the origin: the origin of `𝔸²_k` is not in the log regular locus of `π = x y (x + y)`, because the local ring there is not log regular for `(x y (x + y))`. We prove the algebraic statement in the generality in which the book's argument works. Let `R` be a Noetherian local domain and `p_1, …, p_n` primes of `R`, none dividing another, with `dim R < n`. Then `R` is not log regular for any ideal `P` with `√P = √(p_1 ⋯ p_n)`.

The proof follows the book. Let `(Q, e)` be a chart of rank `r`, with parameters `y_1, …, y_c` and interior element `a₀`. Every monomial `e^a` divides a power of `π = p_1 ⋯ p_n`, because `e^a` divides a power of `e^a₀` and `√(e^a₀) = √π`. A divisor of a product of primes is a unit times a product of these primes, so `e^a` is associated to `∏ p_j^ℓ_j(a)`, where `ℓ_j(a)` is the multiplicity of `p_j` in `e^a`; the maps `ℓ_j : Q → ℕ` are additive. Since `p_j` divides `e^a₀`, every `ℓ_j(a₀)` is positive. A monomial `e^a` with `a ≠ 0` is not a unit, so either `ℓ(a)` is a standard basis vector `δ_j` and `e^a` is a unit times `p_j`, or `e^a ∈ m²`. Let `S` be the set of `j` with `δ_j = ℓ(b)` for some `b ∈ Q`. Then `m ⊆ (p_j : j ∈ S) + (y) + m²`, so `m = (p_j : j ∈ S) + (y)` by Nakayama's lemma, and Krull's height theorem gives `c + r = dim R ≤ |S| + c`. So `r ≤ |S|`, and `r ≤ dim R < n`. Choose `b_1, …, b_r ∈ Q` with `ℓ(b_i) = δ_{j_i}` for distinct `j_i ∈ S` and an index `j₀` outside the `j_i`. The `r + 1` vectors `a₀, b_1, …, b_r` of `ℤ^r` satisfy a non-trivial integer relation. Moving the negative coefficients to the other side gives an equation between two elements of `Q`; applying `ℓ_{j₀}` shows that the coefficient of `a₀` vanishes, and then applying `ℓ_{j_i}` shows that the coefficient of `b_i` vanishes, a contradiction. For `n = 3` and `dim R = 2` this is the book's case analysis on `r ∈ {0, 1, 2}`.

At the origin we take `R = k[x, y]_(x, y)`, which has dimension 2, and the primes `x`, `y` and `x + y`. Each vanishes at a point where the other two do not, so none divides another. The stalk of `π` at the origin is `(x y (x + y))` under `Spec.stalkIso`, and `LogChart.mapEquiv` moves a chart across that isomorphism.

## Main results

* `exists_associated_prod_pow_of_dvd`: a divisor of `∏ p_i^(n_i)`, for primes `p_i`, is associated to some `∏ p_i^(m_i)`.
* `not_isLogRegular_of_prime_branches`: a Noetherian local domain is not log regular for an ideal with the radical of `p_1 ⋯ p_n` when `p_1, …, p_n` are primes, none dividing another, and `n > dim R`. This is the step of Proposition 9.4.2(b) at the origin.
* `planeOriginIdeal`, `planeOriginIdeal_eq_span`: the maximal ideal `(x, y)` of `k[x, y]`.
* `prime_algebraMap_atPrime`, `dvd_of_algebraMap_dvd_atPrime`: primes in a prime ideal `𝔭` stay prime in the localization at `𝔭`, and divisibility between their images comes from the ring.
* `prime_X_add_X`, `not_dvd_of_eval_eq_zero`: `x + y` is prime in `k[x, y]`, and a polynomial vanishing at a point does not divide one that does not.
* `not_isLogRegular_origin`: the local ring `k[x, y]_(x, y)` is not log regular for `(x y (x + y))`.
* `originPoint`, `threeLinesIdeal`: the origin of `𝔸²_k` and the ideal sheaf `(x y (x + y))` of the three lines through it.
* `originPoint_notMem_logRegularLocus`: the origin is not in the log regular locus of `(𝔸², x y (x + y))`, the first claim of Proposition 9.4.2(b) at the origin.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe u

namespace Singularity

section Factor

variable {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α]

/-- A divisor of a product `∏ p_i^(n_i)` of powers of primes is associated to a product `∏ p_i^(m_i)`. The proof is by induction on `∑ n_i`: if `f g = p_i ∏ p_j^(n'_j)`, the prime `p_i` divides `f` or `g`, and it can be cancelled. -/
theorem exists_associated_prod_pow_of_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → α}
    (hp : ∀ i, Prime (p i)) (n : ι → ℕ) {f : α} (h : f ∣ ∏ i, p i ^ n i) :
    ∃ m : ι → ℕ, Associated f (∏ i, p i ^ m i) := by
  have key : ∀ (m : ι → ℕ) (i : ι),
      ∏ j, p j ^ (m + Pi.single i 1 : ι → ℕ) j = (∏ j, p j ^ m j) * p i := by
    intro m i
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.single_apply, pow_ite, pow_one,
      pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨N, hN⟩ : ∃ N, ∑ i, n i = N := ⟨_, rfl⟩
  induction N generalizing n f with
  | zero =>
    have h0 : ∀ i, n i = 0 := fun i => Finset.sum_eq_zero_iff.mp hN i (Finset.mem_univ i)
    simp only [h0, pow_zero, Finset.prod_const_one] at h
    exact ⟨0, by simpa [associated_one_iff_isUnit] using isUnit_of_dvd_one h⟩
  | succ N ih =>
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! h0
      simp [h0] at hN
    have hn : n = (n - Pi.single i 1 : ι → ℕ) + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hj]
    have hsum : ∑ j, (n - Pi.single i 1 : ι → ℕ) j = N := by
      have h' := hN
      rw [hn] at h'
      simp only [Pi.add_apply] at h'
      rw [Finset.sum_add_distrib] at h'
      simpa using h'
    rw [hn, key] at h
    obtain ⟨g, hg⟩ := h
    have hpi : p i ∣ f * g :=
      ⟨∏ j, p j ^ (n - Pi.single i 1 : ι → ℕ) j, by rw [← hg, mul_comm]⟩
    rcases (hp i).dvd_or_dvd hpi with ⟨f', rfl⟩ | ⟨g', rfl⟩
    · have h' : ∏ j, p j ^ (n - Pi.single i 1 : ι → ℕ) j = f' * g := by
        apply mul_right_cancel₀ (hp i).ne_zero
        rw [hg]
        ac_rfl
      obtain ⟨m, hm⟩ := ih (n - Pi.single i 1 : ι → ℕ) ⟨g, h'⟩ hsum
      refine ⟨m + Pi.single i 1, ?_⟩
      rw [key, mul_comm (p i)]
      exact hm.mul_right _
    · have h' : ∏ j, p j ^ (n - Pi.single i 1 : ι → ℕ) j = f * g' := by
        apply mul_right_cancel₀ (hp i).ne_zero
        rw [hg]
        ac_rfl
      exact ih (n - Pi.single i 1 : ι → ℕ) ⟨g', h'⟩ hsum

end Factor

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R}

/-- The step of Proposition 9.4.2(b) of Volume 10 of the handbook at the origin, in the generality of the book's argument. Let `R` be a Noetherian local domain and `p_i`, for `i` in a finite set of more than `dim R` elements, primes of `R`, none dividing another. Then `R` is not log regular for any ideal `P` with `√P = √(∏ p_i)`. For `R` the local ring of `𝔸²` at the origin and the three primes `x`, `y`, `x + y`, this says that the origin is not log regular for `x y (x + y)`. -/
theorem not_isLogRegular_of_prime_branches [IsNoetherianRing R] [IsDomain R] {ι : Type*}
    [Fintype ι] {p : ι → R} (hp : ∀ i, Prime (p i)) (hpd : ∀ i j, p i ∣ p j → i = j)
    (hdim : ringKrullDim R < Fintype.card ι)
    (hP : P.radical = (Ideal.span {∏ i, p i}).radical) : ¬ IsLogRegular R P := by
  classical
  rintro ⟨C⟩
  obtain ⟨a₀, ha₀, hrad⟩ := C.radical_eq
  set A₀ : C.monoid := ⟨a₀, ha₀.1⟩ with hA₀
  have hrad' : (Ideal.span {∏ i, p i}).radical = (Ideal.span {C.mono A₀}).radical :=
    hP.symm.trans hrad
  -- every monomial divides a power of `π`
  have hdvdπ : ∀ b : C.monoid, ∃ N, C.mono b ∣ ∏ i, p i ^ N := by
    intro b
    obtain ⟨n, hn⟩ := C.exists_pow_mem_span ha₀ b
    rw [Ideal.mem_span_singleton] at hn
    have hmem : ∏ i, p i ∈ (Ideal.span {C.mono A₀}).radical :=
      hrad' ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _)
    obtain ⟨M, hM⟩ := hmem
    rw [Ideal.mem_span_singleton] at hM
    refine ⟨M * n, ?_⟩
    rw [Finset.prod_pow, pow_mul]
    exact hn.trans (pow_dvd_pow_of_dvd hM n)
  -- every prime divides `e^a₀`
  have hpA : ∀ j, p j ∣ C.mono A₀ := by
    intro j
    have hmem : C.mono A₀ ∈ (Ideal.span {∏ i, p i}).radical :=
      hrad'.symm ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _)
    obtain ⟨M, hM⟩ := hmem
    rw [Ideal.mem_span_singleton] at hM
    exact (hp j).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem p (Finset.mem_univ j)).trans hM)
  have hne : ∀ b : C.monoid, C.mono b ≠ 0 := fun b => nonZeroDivisors.ne_zero (C.mono_mem b)
  have hfin : ∀ j (b : C.monoid), FiniteMultiplicity (p j) (C.mono b) :=
    fun j b => FiniteMultiplicity.of_not_isUnit (hp j).not_isUnit (hne b)
  -- the orders `ℓ_j` along the primes
  let ℓ : ι → C.monoid →+ ℕ := fun j =>
    { toFun := fun b => multiplicity (p j) (C.mono b)
      map_zero' := by simp only [C.mono_zero, multiplicity_one_right]
      map_add' := fun a b => by
        simp only [C.mono_add]
        exact multiplicity_mul (hp j) (by rw [← C.mono_add]; exact hfin j _) }
  have hℓ_apply : ∀ j b, ℓ j b = multiplicity (p j) (C.mono b) := fun _ _ => rfl
  have hmult : ∀ (m : ι → ℕ) (k : ι), multiplicity (p k) (∏ j, p j ^ m j) = m k := by
    intro m k
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [Finset.emultiplicity_prod (hp k)]
    simp_rw [emultiplicity_pow (hp k)]
    rw [Finset.sum_eq_single k]
    · have h1 := emultiplicity_pow_self_of_prime (hp k) 1
      rw [pow_one] at h1
      rw [h1, Nat.cast_one, mul_one]
    · intro j _ hj
      rw [emultiplicity_eq_zero.mpr (fun h => hj (hpd k j h).symm), mul_zero]
    · simp
  have hassoc : ∀ b : C.monoid, Associated (C.mono b) (∏ j, p j ^ ℓ j b) := by
    intro b
    obtain ⟨N, hN⟩ := hdvdπ b
    obtain ⟨m, hm⟩ := exists_associated_prod_pow_of_dvd hp (fun _ => N) hN
    have hm' : ∀ j, ℓ j b = m j :=
      fun j => (multiplicity_eq_of_associated_right hm).trans (hmult m j)
    simp only [hm']
    exact hm
  have hℓA : ∀ j, 0 < ℓ j A₀ := fun j => multiplicity_pos_of_dvd (hpA j) (hfin j A₀)
  have hpm : ∀ j, p j ∈ maximalIdeal R := fun j => (mem_maximalIdeal _).mpr (hp j).not_isUnit
  -- the indices `j` with `δ_j = ℓ(b)` for some `b`
  let S : Finset ι :=
    Finset.univ.filter fun j => ∃ b : C.monoid, ∀ k, ℓ k b = if k = j then 1 else 0
  have hgen : ∀ a : C.monoid, a ≠ 0 →
      C.mono a ∈ Ideal.span (p '' (S : Set ι)) ⊔ maximalIdeal R ^ 2 := by
    intro a ha
    obtain ⟨u, hu⟩ := hassoc a
    have he : C.mono a = (∏ j, p j ^ ℓ j a) * ↑u⁻¹ := by
      rw [← hu, Units.mul_inv_cancel_right]
    by_cases hS : ∃ j, ∀ k, ℓ k a = if k = j then 1 else 0
    · obtain ⟨j, hj⟩ := hS
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hj⟩
      have hprod : ∏ k, p k ^ ℓ k a = p j := by simp [hj]
      apply Ideal.mem_sup_left
      rw [he, hprod]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, hjS, rfl⟩)
    · apply Ideal.mem_sup_right
      rw [he]
      apply Ideal.mul_mem_right
      have hsum : ∀ j k, j ≠ k → ℓ j a + ℓ k a ≤ ∑ i, ℓ i a := fun j k hjk => by
        rw [← Finset.sum_pair (f := fun i => ℓ i a) hjk]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2 : 2 ≤ ∑ k, ℓ k a := by
        by_contra hlt
        push Not at hlt
        by_cases hz : ∀ k, ℓ k a = 0
        · apply C.not_isUnit a ha
          have hprod : ∏ k, p k ^ ℓ k a = 1 := by simp [hz]
          rw [he, hprod, one_mul]
          exact Units.isUnit _
        · push Not at hz
          obtain ⟨j, hj⟩ := hz
          apply hS
          refine ⟨j, fun k => ?_⟩
          have hj1 : ℓ j a ≤ ∑ i, ℓ i a :=
            Finset.single_le_sum (f := fun i => ℓ i a) (fun i _ => Nat.zero_le _)
              (Finset.mem_univ j)
          split_ifs with hkj
          · subst hkj
            omega
          · have := hsum j k (Ne.symm hkj)
            omega
      have hmem : ∏ k, p k ^ ℓ k a ∈ maximalIdeal R ^ (∑ k, ℓ k a) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Ideal.prod_mem_prod fun k _ => Ideal.pow_mem_pow (hpm k) _
      exact Ideal.pow_le_pow_right h2 hmem
  -- Nakayama: `m = (p_j : j ∈ S) + (y)`
  let N : Ideal R := Ideal.span (p '' (S : Set ι) ∪ Set.range C.param)
  have hmN : maximalIdeal R ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson ⊥) ?_
    have hle : Ideal.span (p '' (S : Set ι)) ⊔ maximalIdeal R ^ 2 ≤
        N ⊔ maximalIdeal R • maximalIdeal R := by
      rw [Ideal.smul_eq_mul, ← pow_two]
      exact sup_le_sup_right (Ideal.span_mono Set.subset_union_left) _
    conv_lhs => rw [C.maximalIdeal_eq]
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨⟨a, ha⟩, rfl⟩
      exact hle (hgen a ha)
    · rintro _ ⟨l, rfl⟩
      exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨l, rfl⟩))
  have hNm : N ≤ maximalIdeal R := by
    refine Ideal.span_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨j, -, rfl⟩
      exact hpm j
    · rintro _ ⟨l, rfl⟩
      rw [C.maximalIdeal_eq]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨l, rfl⟩)
  -- Krull's height theorem: `c + r ≤ |S| + c`
  have hheight : (maximalIdeal R).height ≤ (S.card + C.dim : ℕ) := by
    have hs :
        Ideal.span (↑(S.image p ∪ Finset.univ.image C.param) : Set R) = maximalIdeal R := by
      have hcoe : (↑(S.image p ∪ Finset.univ.image C.param) : Set R) =
          p '' (S : Set ι) ∪ Set.range C.param := by
        simp [Finset.coe_union, Finset.coe_image, Set.image_univ]
      rw [hcoe]
      exact le_antisymm hNm hmN
    have hle := Ideal.height_span_le_card_of_span_ne_top
      (s := S.image p ∪ Finset.univ.image C.param)
      (by rw [hs]; exact (maximalIdeal.isMaximal R).ne_top)
    rw [hs] at hle
    refine hle.trans ?_
    have hcard : (S.image p ∪ Finset.univ.image C.param).card ≤ S.card + C.dim :=
      (Finset.card_union_le _ _).trans
        (add_le_add Finset.card_image_le (Finset.card_image_le.trans (by simp)))
    exact_mod_cast hcard
  have hdimeq : ((C.dim + C.rank : ℕ) : ℕ∞) = (maximalIdeal R).height := by
    have h1 := C.ringKrullDim_eq
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h1
    exact_mod_cast h1
  have hrS : C.rank ≤ S.card := by
    have h1 := hdimeq ▸ hheight
    have h2 : C.dim + C.rank ≤ S.card + C.dim := by exact_mod_cast h1
    omega
  have hrι : C.rank < Fintype.card ι := by
    rw [← C.ringKrullDim_eq] at hdim
    have h1 : C.dim + C.rank < Fintype.card ι := by exact_mod_cast hdim
    omega
  -- `r` distinct indices of `S` and an index outside them
  let e : Fin C.rank → S := fun i => S.equivFin.symm (Fin.castLE hrS i)
  have he : Function.Injective e := S.equivFin.symm.injective.comp (Fin.castLE_injective hrS)
  let jj : Fin C.rank → ι := fun i => (e i).1
  have hjj : Function.Injective jj := Subtype.val_injective.comp he
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ i, jj i ≠ j₀ := by
    by_contra! h
    have h1 := Fintype.card_le_of_surjective jj h
    simp only [Fintype.card_fin] at h1
    omega
  have hb : ∀ i, ∃ b : C.monoid, ∀ k, ℓ k b = if k = jj i then 1 else 0 := fun i =>
    (Finset.mem_filter.mp (e i).2).2
  choose b hb using hb
  -- an integer relation between `a₀, b_1, …, b_r`
  let v : Option (Fin C.rank) → C.monoid := fun o => o.elim A₀ b
  have hli : ¬ LinearIndependent ℤ (fun o => (v o : Fin C.rank → ℤ)) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    simp at h1
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hli
  have hQ : ∑ o, (g o).toNat • v o = ∑ o, (-g o).toNat • v o := by
    apply Subtype.ext
    simp only [AddSubmonoid.coe_finsetSum, AddSubmonoidClass.coe_nsmul]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
  have hℓQ : ∀ k, ∑ o, (g o).toNat * ℓ k (v o) = ∑ o, (-g o).toNat * ℓ k (v o) := by
    intro k
    have h1 := congrArg (ℓ k) hQ
    simpa only [map_sum, map_nsmul, smul_eq_mul] using h1
  have hv : ∀ k i, ℓ k (v (some i)) = if k = jj i then 1 else 0 := fun k i => hb i k
  -- the coordinate `j₀` kills the coefficient of `a₀`
  have hg0 : g none = 0 := by
    have h1 := hℓQ j₀
    simp only [Fintype.sum_option] at h1
    have hz : ∀ i, ℓ j₀ (v (some i)) = 0 := fun i => by
      rw [hv]
      exact ite_eq_right_iff.mpr fun h => (hj₀ i h.symm).elim
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at h1
    have h2 : (g none).toNat = (-g none).toNat := Nat.eq_of_mul_eq_mul_right (hℓA j₀) h1
    omega
  -- the coordinate `j_i` kills the coefficient of `b_i`
  have hgs : ∀ i, g (some i) = 0 := by
    intro i
    have h1 := hℓQ (jj i)
    simp only [Fintype.sum_option, hg0, Int.toNat_zero, neg_zero, zero_mul, zero_add, hv,
      hjj.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
    omega
  apply hi₀
  cases i₀ with
  | none => exact hg0
  | some i => exact hgs i

section Origin

variable (k : Type*) [Field k]

/-- The ideal `(x, y)` of the origin of `𝔸² = Spec k[x, y]`: the kernel of the constant coefficient. -/
noncomputable def planeOriginIdeal : Ideal (MvPolynomial (Fin 2) k) :=
  RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k)

/-- The ideal of the origin is maximal, since the constant coefficient maps `k[x, y]` onto `k`. -/
instance planeOriginIdeal_isMaximal : (planeOriginIdeal k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a, constantCoeff_C _ a⟩

/-- The ideal of the origin is `(x, y)`. -/
theorem planeOriginIdeal_eq_span : planeOriginIdeal k = Ideal.span {X 0, X 1} := by
  refine le_antisymm (fun q hq => ?_) (Ideal.span_le.mpr ?_)
  · have hq' : q ∈ idealOfVars (Fin 2) k ^ 1 := by
      rw [mem_pow_idealOfVars_iff']
      intro d hd
      have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      rw [hd0, ← constantCoeff_eq]
      exact hq
    rw [pow_one] at hq'
    refine (Ideal.span_le.mpr ?_) hq'
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rintro _ (rfl | rfl) <;> simp [planeOriginIdeal]

variable {k}

/-- A prime `q` of a ring that lies in a prime ideal `𝔭` stays prime in the localization at `𝔭`. -/
theorem prime_algebraMap_atPrime {A : Type*} [CommRing A] [IsDomain A] (𝔭 : Ideal A)
    [𝔭.IsPrime] {q : A} (hq : Prime q) (hq𝔭 : q ∈ 𝔭) :
    Prime (algebraMap A (Localization.AtPrime 𝔭) q) := by
  have hinj :=
    IsLocalization.injective (Localization.AtPrime 𝔭) (𝔭.primeCompl_le_nonZeroDivisors)
  have hne : algebraMap A (Localization.AtPrime 𝔭) q ≠ 0 := fun h =>
    hq.ne_zero (hinj (h.trans (map_zero _).symm))
  rw [← Ideal.span_singleton_prime hne, ← Set.image_singleton, ← Ideal.map_span]
  refine IsLocalization.isPrime_of_isPrime_disjoint 𝔭.primeCompl _ _
    ((Ideal.span_singleton_prime hq.ne_zero).mpr hq) ?_
  refine Set.disjoint_left.mpr fun s hs hs' => hs ?_
  exact (Ideal.span_singleton_le_iff_mem _).mpr hq𝔭 hs'

/-- Divisibility in the localization at a prime `𝔭` between images of elements `q`, `q'` of a domain, with `q` prime and in `𝔭`, comes from divisibility in the domain. -/
theorem dvd_of_algebraMap_dvd_atPrime {A : Type*} [CommRing A] [IsDomain A] (𝔭 : Ideal A)
    [𝔭.IsPrime] {q q' : A} (hq : Prime q) (hq𝔭 : q ∈ 𝔭)
    (h : algebraMap A (Localization.AtPrime 𝔭) q ∣
      algebraMap A (Localization.AtPrime 𝔭) q') :
    q ∣ q' := by
  have hinj :=
    IsLocalization.injective (Localization.AtPrime 𝔭) (𝔭.primeCompl_le_nonZeroDivisors)
  obtain ⟨z, hz⟩ := h
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl z
  have hspec := IsLocalization.mk'_spec (Localization.AtPrime 𝔭) r s
  have heq : q' * s = q * r := by
    apply hinj
    rw [map_mul, map_mul, hz, mul_assoc, hspec]
  have hdvd : q ∣ q' * s := ⟨r, heq⟩
  rcases hq.dvd_or_dvd hdvd with h1 | h1
  · exact h1
  · exact absurd (Ideal.mem_of_dvd _ h1 hq𝔭) s.2

/-- The linear form `x + y` is prime in `k[x, y]`: the automorphism `x ↦ x + y`, `y ↦ y` carries `x` to it. -/
theorem prime_X_add_X : Prime (X 0 + X 1 : MvPolynomial (Fin 2) k) := by
  let φ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 0 + X 1, X 1]
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 0 - X 1, X 1]
  have h1 : φ.comp ψ = AlgHom.id k _ := by
    ext i
    fin_cases i <;> simp [φ, ψ]
  have h2 : ψ.comp φ = AlgHom.id k _ := by
    ext i
    fin_cases i <;> simp [φ, ψ]
  have hφ : φ (X 0) = X 0 + X 1 := by simp [φ]
  rw [← hφ, ← AlgEquiv.ofAlgHom_apply φ ψ h1 h2, MulEquiv.prime_iff]
  exact X_prime

/-- An element of `k[x, y]` that vanishes at a point does not divide one that does not. -/
theorem not_dvd_of_eval_eq_zero {pt : Fin 2 → k} {q q' : MvPolynomial (Fin 2) k}
    (h0 : eval pt q = 0) (h1 : eval pt q' ≠ 0) : ¬ q ∣ q' := fun ⟨c, hc⟩ =>
  h1 (by rw [hc, map_mul, h0, zero_mul])

/-- The algebraic part of Proposition 9.4.2(b) of Volume 10 of the handbook: the local ring `k[x, y]_(x, y)` of `𝔸²` at the origin is not log regular for `π = x y (x + y)`. The three lines `x`, `y` and `x + y` are pairwise non-associate primes of the local ring, which has dimension at most `2` since its maximal ideal is `(x, y)`; so `not_isLogRegular_of_prime_branches` applies. -/
theorem not_isLogRegular_origin :
    ¬ IsLogRegular (Localization.AtPrime (planeOriginIdeal k))
      (Ideal.span {algebraMap _ _ (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) k)}) := by
  classical
  set R := Localization.AtPrime (planeOriginIdeal k)
  have hmem : ∀ q : MvPolynomial (Fin 2) k, constantCoeff q = 0 → q ∈ planeOriginIdeal k :=
    fun q hq => hq
  let q : Fin 3 → MvPolynomial (Fin 2) k := ![X 0, X 1, X 0 + X 1]
  have hq : ∀ i, Prime (q i) := by
    intro i
    fin_cases i
    · exact X_prime
    · exact X_prime
    · exact prime_X_add_X
  have hqm : ∀ i, q i ∈ planeOriginIdeal k := by
    intro i
    fin_cases i <;> exact hmem _ (by simp [q])
  let pt : Fin 3 → Fin 2 → k := ![![0, 1], ![1, 0], ![1, -1]]
  have h0 : ∀ i, eval (pt i) (q i) = 0 := by
    intro i
    fin_cases i <;> simp [q, pt]
  have h1 : ∀ i j, i ≠ j → eval (pt i) (q j) ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [q, pt] at hij ⊢
  have hqd : ∀ i j, q i ∣ q j → i = j := fun i j h => by
    by_contra hij
    exact not_dvd_of_eval_eq_zero (h0 i) (h1 i j hij) h
  have hdim : ringKrullDim R < Fintype.card (Fin 3) := by
    set a := algebraMap (MvPolynomial (Fin 2) k) R
    have hmax : maximalIdeal R = Ideal.span (↑({a (X 0), a (X 1)} : Finset R) : Set R) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal,
        congrArg (Ideal.map (algebraMap _ R)) (planeOriginIdeal_eq_span k), Ideal.map_span,
        Set.image_pair]
      simp [a]
    have hle := Ideal.height_span_le_card_of_span_ne_top
      (s := ({a (X 0), a (X 1)} : Finset R))
      (by rw [← hmax]; exact (maximalIdeal.isMaximal R).ne_top)
    rw [← hmax] at hle
    have h2 : (maximalIdeal R).height ≤ 2 := hle.trans (by exact_mod_cast Finset.card_le_two)
    have h3 : (maximalIdeal R).height < ((Fintype.card (Fin 3) : ℕ) : ℕ∞) := by
      rw [Fintype.card_fin]
      exact h2.trans_lt (by norm_num)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast h3
  refine not_isLogRegular_of_prime_branches (p := fun i => algebraMap _ R (q i))
    (fun i => prime_algebraMap_atPrime _ (hq i) (hqm i))
    (fun i j h => hqd i j (dvd_of_algebraMap_dvd_atPrime _ (hq i) (hqm i) h)) hdim ?_
  simp [Fin.prod_univ_three, q, R]

/-- The origin of `𝔸²_k = Spec k[x, y]`, the point of the maximal ideal `(x, y)`. -/
noncomputable def originPoint (k : Type u) [Field k] : Spec (.of (MvPolynomial (Fin 2) k)) :=
  (⟨planeOriginIdeal k, inferInstance⟩ : PrimeSpectrum (MvPolynomial (Fin 2) k))

/-- The ideal sheaf `π = (x y (x + y))` on `𝔸²_k = Spec k[x, y]` of the three lines through the origin of Proposition 9.4.2(b). -/
noncomputable def threeLinesIdeal (k : Type u) [Field k] :
    (Spec (.of (MvPolynomial (Fin 2) k))).IdealSheafData :=
  let f : MvPolynomial (Fin 2) k := X 0 * X 1 * (X 0 + X 1)
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso _).inv.hom f})

/-- Proposition 9.4.2(b) of Volume 10 of the handbook, at the origin: the origin of `𝔸²_k = Spec k[x, y]` is not in the log regular locus of `𝔸²` for the ideal sheaf `π` generated by `x y (x + y)`. The local ring at the origin is `k[x, y]_(x, y)` (`Spec.stalkIso`), which carries the stalk of `π` to `(x y (x + y))`, and `not_isLogRegular_origin` applies. -/
theorem originPoint_notMem_logRegularLocus (k : Type u) [Field k] :
    originPoint k ∉ logRegularLocus (threeLinesIdeal k) := by
  set A := CommRingCat.of (MvPolynomial (Fin 2) k)
  set o : Spec A := originPoint k
  set f : MvPolynomial (Fin 2) k := X 0 * X 1 * (X 0 + X 1)
  intro h
  change IsLogRegular _ (stalkIdeal (Scheme.IdealSheafData.ofIdealTop
    (Ideal.span {(Scheme.ΓSpecIso A).inv.hom f})) o) at h
  obtain ⟨U, hU⟩ := exists_affineOpens_mem o
  rw [stalkIdeal_eq_map_germ _ U hU, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton, TopCat.Presheaf.germ_res_apply] at h
  obtain ⟨C⟩ := h
  have : o.asIdeal.IsPrime := o.isPrime
  let e := (Spec.stalkIso A o).commRingCatIsoToRingEquiv
  have key : (Spec.stalkIso A o).hom.hom (((Spec A).presheaf.germ ⊤ o trivial).hom
      ((Scheme.ΓSpecIso A).inv.hom f)) = algebraMap A (Localization.AtPrime o.asIdeal) f := by
    have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso A).inv.hom f))
      (Spec.germ_stalkMapIso_hom (R := A) o)
    simpa using h1
  have hC : IsLogRegular (Localization.AtPrime o.asIdeal)
      (Ideal.span {algebraMap A (Localization.AtPrime o.asIdeal) f}) := by
    refine ⟨C.mapEquiv e ?_⟩
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun g => Ideal.span {g}) key
  exact not_isLogRegular_origin (k := k) hC

end Origin

end Singularity
