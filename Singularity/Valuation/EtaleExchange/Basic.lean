/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparableDegree
import Singularity.Valuation.T5HenselInClosure

/-!
# The derivation of a completion and the étale exchange

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Volume 9, Section 9.10 of the handbook. It states and partly proves Lemma 9.10.1 (the derivation `∂` of a completion) and Theorem 9.10.3 (the étale exchange) for an arbitrary subfield `K` of the big field `𝕄 = HahnSeries ℝ k`, with the valuation `ν = orderTop`. The handbook states them for `K = K₀ = k(x)`. Its proofs use no other property of `K₀`.

## Main definitions

* `IsClosedSub L`: the subfield `L` of `𝕄` is closed, that is, it contains each limit of its elements.
* `Lsub K V`: the field `L_V`, the closure of `K(V)` in `𝕄`.
* `IsBoundedDerivation K V Λ D`: the map `D` is a derivation of `L_V` that kills `K`, has `D V = 1` and satisfies `ν(D y) ≥ ν(y) - Λ`. This is the conclusion of Lemma 9.10.1, part 1.
* The named statement `CompletionDerivation` (Lemma 9.10.1, part 1): such a derivation exists if `ν(V - a) ≤ Λ` for each `a` algebraic over `K`.
* The named statement `EtaleExchangeRoot` (Theorem 9.10.3, parts 1 and 2): if `D ℓ ≠ 0`, then there is `V'` with `L_{V'} = L_V` that is a simple root of a polynomial with coefficients in `K(ℓ)`.

## Main results

* `IsBoundedDerivation.ker`: the kernel of `D` is a subfield of `𝕄`.
* `IsBoundedDerivation.eq_zero_of_isInClosure`: `D` is continuous. If `y ∈ L_V` is a limit of elements of a subfield `B` with `D B = 0`, then `D y = 0`.
* **Lemma 9.10.1, part 2.** `IsBoundedDerivation.mem_powClosure_of_eq_zero`: in characteristic `p`, let `X ⊆ K` be finite with `K ⊆ K^p(X)`. If `ℓ ∈ L_V` and `D ℓ = 0`, then `ℓ ∈ L_V^p(X)`. This is the inclusion `ker ∂ ⊆ L^p(x)`.
* **Theorem 9.10.3, part 3.** `finite_separable_of_root`: if `V'` is as in `EtaleExchangeRoot`, then `L_V` is finite and separable over `L_ℓ`, and over each closed subfield that contains `K` and `ℓ`.

Both results use the fact (F1): a finite extension of a closed subfield of `𝕄` is closed. It is a hypothesis of the two theorems. It is the named statement `FiniteOverClosedIsClosed` of `Singularity.T5ExchangeFailureHahn`, which `finiteOverClosedIsClosed_holds` proves.

## What is not proved

* Target T5 is not proved.
* This file does not prove the named statements `CompletionDerivation` (Lemma 9.10.1, part 1) and `EtaleExchangeRoot` (Theorem 9.10.3, parts 1 and 2). They are proved as `completionDerivation_holds` in `Singularity.Valuation.EtaleExchange.Derivation` and `etaleExchangeRoot_holds` in `Singularity.Valuation.EtaleExchange.Exchange`, with the bound of Lemma 9.4.2 on derivatives, with Lemma 9.10.2 and with Hensel's lemma (Lemma 10.9.3).
* Part 3 of Lemma 9.10.1 and part 4 of Theorem 9.10.3 are not stated in Lean.

## References

* The handbook, Volume 9, Section 9.10 (Lemma 9.10.1 and Theorem 9.10.3).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5EtaleExchange

open Polynomial HahnSeries IntermediateField
open Singularity.T5TestTwoHahn Singularity.T5HenselInClosure

universe u

variable {k : Type*} [Field k]

/-! ### Closed subfields -/

section Closed

/-- The subfield `L` of `HahnSeries ℝ k` is closed: it contains each limit of its elements. -/
def IsClosedSub (L : Subfield (HahnSeries ℝ k)) : Prop :=
  ∀ y, IsInClosure L y → y ∈ L

theorem isClosedSub_closureField (B : Subfield (HahnSeries ℝ k)) : IsClosedSub (closureField B) :=
  fun _ hy => mem_closureField_of_isInClosure hy

theorem isInClosure_mono {B L : Subfield (HahnSeries ℝ k)} (h : B ≤ L) {y : HahnSeries ℝ k}
    (hy : IsInClosure B y) : IsInClosure L y := fun R => by
  obtain ⟨b, hb, hyb⟩ := hy R
  exact ⟨b, h hb, hyb⟩

/-- The closure of `B` is the smallest closed subfield that contains `B`. -/
theorem closureField_le {B L : Subfield (HahnSeries ℝ k)} (hL : IsClosedSub L) (h : B ≤ L) :
    closureField B ≤ L :=
  fun _ hy => hL _ (isInClosure_mono h hy)

/-- **The field `L_V`.** The closure of `K(V)` in `HahnSeries ℝ k`. -/
noncomputable def Lsub (K : Subfield (HahnSeries ℝ k)) (V : HahnSeries ℝ k) :
    Subfield (HahnSeries ℝ k) :=
  closureField (Subfield.closure (insert V (K : Set (HahnSeries ℝ k))))

theorem le_Lsub (K : Subfield (HahnSeries ℝ k)) (V : HahnSeries ℝ k) : K ≤ Lsub K V :=
  fun _ ha => le_closureField _ (Subfield.subset_closure (Set.mem_insert_of_mem _ ha))

theorem mem_Lsub_self (K : Subfield (HahnSeries ℝ k)) (V : HahnSeries ℝ k) : V ∈ Lsub K V :=
  le_closureField _ (Subfield.subset_closure (Set.mem_insert _ _))

theorem isClosedSub_Lsub (K : Subfield (HahnSeries ℝ k)) (V : HahnSeries ℝ k) :
    IsClosedSub (Lsub K V) :=
  isClosedSub_closureField _

/-- `L_V` is the smallest closed subfield that contains `K` and `V`. -/
theorem Lsub_le {K L : Subfield (HahnSeries ℝ k)} {V : HahnSeries ℝ k} (hL : IsClosedSub L)
    (hK : K ≤ L) (hV : V ∈ L) : Lsub K V ≤ L :=
  closureField_le hL (Subfield.closure_le.2 (Set.insert_subset hV fun _ h => hK h))

/-- An element of `HahnSeries ℝ k` with `ν(z) ≥ R` for each real `R` is zero. -/
theorem eq_zero_of_forall_le {z : HahnSeries ℝ k} (h : ∀ R : ℝ, (R : WithTop ℝ) ≤ z.orderTop) :
    z = 0 := by
  by_contra hz
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (mt orderTop_eq_top.1 hz)
  have h1 := h (g + 1)
  rw [← hg, WithTop.coe_le_coe] at h1
  linarith

/-- If `ν(w^n) > n R` with `n > 0`, then `ν(w) > R`. -/
theorem lt_orderTop_of_pow {w : HahnSeries ℝ k} {n : ℕ} (hn : 0 < n) {R : ℝ}
    (h : (((n : ℝ) * R : ℝ) : WithTop ℝ) < (w ^ n).orderTop) : (R : WithTop ℝ) < w.orderTop := by
  by_cases hw : w = 0
  · rw [hw, orderTop_zero]
    exact WithTop.coe_lt_top R
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (mt orderTop_eq_top.1 hw)
  rw [orderTop_pow hg.symm n, WithTop.coe_lt_coe] at h
  rw [← hg, WithTop.coe_lt_coe]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- An element whose `n`-th power lies in `M` is algebraic over `M`. -/
theorem isAlgebraic_of_pow_mem {M : Subfield (HahnSeries ℝ k)} {y : HahnSeries ℝ k} {n : ℕ}
    (hn : 0 < n) (h : y ^ n ∈ M) : IsAlgebraic M y := by
  refine ⟨Polynomial.X ^ n - Polynomial.C (⟨y ^ n, h⟩ : M), X_pow_sub_C_ne_zero hn _, ?_⟩
  rw [_root_.map_sub, aeval_X_pow, aeval_C]
  exact sub_eq_zero.2 rfl

/-- The field generated by `A`, `S` and `y` is the field generated by `y` over the field generated by `A` and `S`. -/
theorem closure_union_insert (A S : Set (HahnSeries ℝ k)) (y : HahnSeries ℝ k) :
    Subfield.closure (A ∪ insert y S) = (adjoin (Subfield.closure (A ∪ S)) {y}).toSubfield := by
  rw [adjoin_toSubfield]
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro z (hz | rfl | hz)
    · exact Subfield.subset_closure (Or.inl ⟨⟨z, Subfield.subset_closure (Or.inl hz)⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inr (Set.mem_singleton _))
    · exact Subfield.subset_closure (Or.inl ⟨⟨z, Subfield.subset_closure (Or.inr hz)⟩, rfl⟩)
  · rw [Subfield.closure_le]
    rintro z (⟨⟨w, hw⟩, rfl⟩ | hz)
    · exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.subset_insert _ _)) hw
    · rw [Set.mem_singleton_iff.1 hz]
      exact Subfield.subset_closure (Or.inr (Set.mem_insert _ _))

end Closed

/-! ### Bounded derivations -/

section Derivation

/-- **A bounded derivation of `L_V` over `K`.** The map `D` sends `L_V` to itself, it is additive, it satisfies the Leibniz rule on `L_V`, it kills `K`, `D V = 1`, and `ν(D y) ≥ ν(y) - Λ` for `y ∈ L_V`. This is the conclusion of Lemma 9.10.1, part 1. -/
structure IsBoundedDerivation (K : Subfield (HahnSeries ℝ k)) (V : HahnSeries ℝ k) (Λ : ℝ)
    (D : HahnSeries ℝ k → HahnSeries ℝ k) : Prop where
  map_mem : ∀ y ∈ Lsub K V, D y ∈ Lsub K V
  map_add : ∀ y ∈ Lsub K V, ∀ z ∈ Lsub K V, D (y + z) = D y + D z
  map_mul : ∀ y ∈ Lsub K V, ∀ z ∈ Lsub K V, D (y * z) = y * D z + z * D y
  map_of_mem : ∀ c ∈ K, D c = 0
  map_self : D V = 1
  bound : ∀ y ∈ Lsub K V, ∀ R : ℝ, (R : WithTop ℝ) ≤ y.orderTop →
    ((R - Λ : ℝ) : WithTop ℝ) ≤ (D y).orderTop

namespace IsBoundedDerivation

variable {K : Subfield (HahnSeries ℝ k)} {V : HahnSeries ℝ k} {Λ : ℝ}
  {D : HahnSeries ℝ k → HahnSeries ℝ k} (hD : IsBoundedDerivation K V Λ D)
include hD

theorem map_zero : D 0 = 0 := by
  have h := hD.map_add 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h
  linear_combination -h

theorem map_neg {y : HahnSeries ℝ k} (hy : y ∈ Lsub K V) : D (-y) = -D y := by
  have h := hD.map_add y hy (-y) (neg_mem hy)
  rw [add_neg_cancel, hD.map_zero] at h
  linear_combination -h

theorem map_sub {y z : HahnSeries ℝ k} (hy : y ∈ Lsub K V) (hz : z ∈ Lsub K V) :
    D (y - z) = D y - D z := by
  rw [sub_eq_add_neg, hD.map_add y hy (-z) (neg_mem hz), hD.map_neg hz, ← sub_eq_add_neg]

theorem map_one : D 1 = 0 := by
  have h := hD.map_mul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, one_mul] at h
  linear_combination -h

theorem map_pow {y : HahnSeries ℝ k} (hy : y ∈ Lsub K V) (n : ℕ) :
    D (y ^ n) = n * y ^ (n - 1) * D y := by
  induction n with
  | zero => simp [hD.map_one]
  | succ n ih =>
    rw [pow_succ, hD.map_mul _ (pow_mem hy n) _ hy, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

/-- In characteristic `p`, the derivation kills `p`-th powers. -/
theorem map_pow_char {p : ℕ} [CharP (HahnSeries ℝ k) p] {y : HahnSeries ℝ k}
    (hy : y ∈ Lsub K V) : D (y ^ p) = 0 := by
  rw [hD.map_pow hy p, CharP.cast_eq_zero (HahnSeries ℝ k) p, zero_mul, zero_mul]

/-- **The kernel of `D`**, as a subfield of `HahnSeries ℝ k`. -/
def ker : Subfield (HahnSeries ℝ k) where
  carrier := {y | y ∈ Lsub K V ∧ D y = 0}
  zero_mem' := ⟨zero_mem _, hD.map_zero⟩
  one_mem' := ⟨one_mem _, hD.map_one⟩
  add_mem' {y z} hy hz := ⟨add_mem hy.1 hz.1, by rw [hD.map_add _ hy.1 _ hz.1, hy.2, hz.2, add_zero]⟩
  neg_mem' {y} hy := ⟨neg_mem hy.1, by rw [hD.map_neg hy.1, hy.2, neg_zero]⟩
  mul_mem' {y z} hy hz := ⟨mul_mem hy.1 hz.1, by rw [hD.map_mul _ hy.1 _ hz.1, hy.2, hz.2]; ring⟩
  inv_mem' y hy := by
    refine ⟨inv_mem hy.1, ?_⟩
    by_cases h : y = 0
    · rw [h, inv_zero, hD.map_zero]
    · have h1 := hD.map_mul y hy.1 y⁻¹ (inv_mem hy.1)
      rw [mul_inv_cancel₀ h, hD.map_one, hy.2, mul_zero, add_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left h

theorem mem_ker {y : HahnSeries ℝ k} : y ∈ hD.ker ↔ y ∈ Lsub K V ∧ D y = 0 :=
  Iff.rfl

theorem le_ker : K ≤ hD.ker :=
  fun c hc => ⟨le_Lsub K V hc, hD.map_of_mem c hc⟩

/-- **`D` is continuous.** If `y ∈ L_V` is a limit of elements of a subfield `B` that `D` kills, then `D y = 0`. -/
theorem eq_zero_of_isInClosure {B : Subfield (HahnSeries ℝ k)} (hB : B ≤ hD.ker)
    {y : HahnSeries ℝ k} (hy : y ∈ Lsub K V) (hyB : IsInClosure B y) : D y = 0 := by
  refine eq_zero_of_forall_le fun R => ?_
  obtain ⟨b, hb, hyb⟩ := hyB (R + Λ)
  have hb' := hB hb
  have h1 := hD.bound (y - b) (sub_mem hy hb'.1) (R + Λ) hyb.le
  rwa [hD.map_sub hy hb'.1, hb'.2, sub_zero, add_sub_cancel_right] at h1

/-- **The chain rule for polynomials.** Let `M` be a subfield that `D` kills, let `c ∈ M[X]` and let `w ∈ L_V`. Then `c(w) ∈ L_V` and `D(c(w)) = c'(w) D w`. -/
theorem aeval_mem_and {M : Subfield (HahnSeries ℝ k)} (hM : M ≤ hD.ker) {w : HahnSeries ℝ k}
    (hw : w ∈ Lsub K V) (c : M[X]) :
    aeval w c ∈ Lsub K V ∧ D (aeval w c) = aeval w (derivative c) * D w := by
  induction c using Polynomial.induction_on' with
  | add f g hf hg =>
    refine ⟨by rw [_root_.map_add]; exact add_mem hf.1 hg.1, ?_⟩
    rw [_root_.map_add, derivative_add, _root_.map_add, add_mul, hD.map_add _ hf.1 _ hg.1, hf.2, hg.2]
  | monomial n a =>
    have ha := hM a.2
    have ha' : algebraMap M (HahnSeries ℝ k) a = (a : HahnSeries ℝ k) := rfl
    simp only [aeval_monomial, derivative_monomial, _root_.map_mul, _root_.map_natCast, ha']
    refine ⟨mul_mem ha.1 (pow_mem hw n), ?_⟩
    rw [hD.map_mul _ ha.1 _ (pow_mem hw n), ha.2, hD.map_pow hw n]
    ring

/-! ### Lemma 9.10.1, part 2 -/

/-- **Lemma 9.10.1, part 2, the inclusion `ker ∂ ⊆ L^p(x)`** (Volume 9 of the handbook). Let `𝕄 = HahnSeries ℝ k` be algebraically closed of characteristic `p`, and let `D` be a bounded derivation of `L = L_V` over `K`. Let `X ⊆ K` be finite with `K ⊆ K^p(X)`. If `ℓ ∈ L` and `D ℓ = 0`, then `ℓ ∈ L^p(X)`.

The hypothesis `hF1` is the fact (F1): a finite extension of a closed subfield is closed.

The proof follows the handbook. The field `L^p` is closed, because `𝕄` has `p`-th roots and `ν(a^p) = p ν(a)`. By (F1), the field `M(V)` is closed, where `M = L^p(X)`. It contains `K` and `V`, so it contains `L`. So `ℓ = c(V)` with `c ∈ M[X]` of degree less than `[M(V) : M] ≤ p`. Then `0 = D ℓ = c'(V)`, so `c' = 0`, and `c` is a constant, because its degree is less than `p`. -/
theorem mem_powClosure_of_eq_zero
    (hF1 : ∀ L : Subfield (HahnSeries ℝ k), IsClosedSub L →
      ∀ y : HahnSeries ℝ k, IsAlgebraic L y →
      IsClosedSub (adjoin L {y}).toSubfield)
    {p : ℕ} [Fact p.Prime] [CharP (HahnSeries ℝ k) p] [IsAlgClosed (HahnSeries ℝ k)]
    (X : Finset (HahnSeries ℝ k)) (hX : (X : Set (HahnSeries ℝ k)) ⊆ K)
    (hKX : K ≤ Subfield.closure ((fun y => y ^ p) '' (K : Set (HahnSeries ℝ k)) ∪ X))
    {ℓ : HahnSeries ℝ k} (hℓ : ℓ ∈ Lsub K V) (hDℓ : D ℓ = 0) :
    ℓ ∈ Subfield.closure ((fun y => y ^ p) '' (Lsub K V : Set (HahnSeries ℝ k)) ∪ X) := by
  classical
  have hp : p.Prime := Fact.out
  set L := Lsub K V with hLdef
  set P : Subfield (HahnSeries ℝ k) := L.map (frobenius (HahnSeries ℝ k) p) with hPdef
  have hPset : (P : Set (HahnSeries ℝ k)) = (fun y => y ^ p) '' (L : Set (HahnSeries ℝ k)) := by
    rw [hPdef, Subfield.coe_map]
    rfl
  have hpowP : ∀ y ∈ L, y ^ p ∈ P := fun y hy => by
    rw [← SetLike.mem_coe, hPset]
    exact ⟨y, hy, rfl⟩
  rw [← hPset]
  -- Step 1: `L^p` is closed.
  have hPc : IsClosedSub P := by
    intro y hy
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y hp.pos
    refine hpowP z (isClosedSub_Lsub K V z fun R => ?_)
    obtain ⟨b, hb, hzb⟩ := hy ((p : ℝ) * R)
    rw [← SetLike.mem_coe, hPset] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    refine ⟨c, hc, lt_orderTop_of_pow hp.pos ?_⟩
    rwa [sub_pow_char]
  -- Step 2: `L^p(S)` is closed for each finite `S ⊆ L`.
  have hclosed : ∀ S : Finset (HahnSeries ℝ k), (S : Set (HahnSeries ℝ k)) ⊆ L →
      IsClosedSub (Subfield.closure ((P : Set (HahnSeries ℝ k)) ∪ S)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rwa [Finset.coe_empty, Set.union_empty, Subfield.closure_eq]
    | insert y S _ ih =>
      intro hS
      rw [Finset.coe_insert] at hS ⊢
      rw [closure_union_insert]
      refine hF1 _ (ih ((Set.subset_insert _ _).trans hS)) y (isAlgebraic_of_pow_mem hp.pos ?_)
      exact Subfield.subset_closure (Or.inl (hpowP y (hS (Set.mem_insert _ _))))
  -- Step 3: `L ⊆ M(V)`, where `M = L^p(X)`.
  set M := Subfield.closure ((P : Set (HahnSeries ℝ k)) ∪ X) with hMdef
  have hXL : (X : Set (HahnSeries ℝ k)) ⊆ L := fun x hx => le_Lsub K V (hX hx)
  have hVL : V ∈ L := mem_Lsub_self K V
  have hN := hclosed (insert V X) (by
    rw [Finset.coe_insert]
    exact Set.insert_subset hVL hXL)
  rw [Finset.coe_insert, closure_union_insert] at hN
  have hKN : K ≤ (adjoin M {V}).toSubfield := by
    refine hKX.trans (Subfield.closure_le.2 ?_)
    rintro z (⟨w, hw, rfl⟩ | hz)
    · exact (adjoin M {V}).algebraMap_mem
        (⟨w ^ p, Subfield.subset_closure (Or.inl (hpowP w (le_Lsub K V hw)))⟩ : M)
    · exact (adjoin M {V}).algebraMap_mem (⟨z, Subfield.subset_closure (Or.inr hz)⟩ : M)
  have hLN : L ≤ (adjoin M {V}).toSubfield := Lsub_le hN hKN (mem_adjoin_simple_self M V)
  -- Step 4: `ℓ = c(V)` with `deg c < [M(V) : M] ≤ p`.
  have hVp : V ^ p ∈ M := Subfield.subset_closure (Or.inl (hpowP V hVL))
  have hVa : IsAlgebraic M V := isAlgebraic_of_pow_mem hp.pos hVp
  have hVi : IsIntegral M V := hVa.isIntegral
  have hℓN : ℓ ∈ (adjoin M {V}).toSubalgebra := hLN hℓ
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hVa, Algebra.adjoin_singleton_eq_range_aeval]
    at hℓN
  obtain ⟨c₀, hc₀⟩ := (AlgHom.mem_range _).1 hℓN
  have hqm : (minpoly M V).Monic := minpoly.monic hVi
  obtain ⟨c, hc⟩ : ∃ c, c = c₀ %ₘ minpoly M V := ⟨_, rfl⟩
  have hcV : aeval V c = ℓ := by
    rw [hc, aeval_modByMonic_eq_self_of_root (minpoly.aeval M V)]
    exact hc₀
  have hcq : c.natDegree < (minpoly M V).natDegree := by
    rw [hc]
    exact natDegree_modByMonic_lt _ hqm (minpoly.ne_one M V)
  have hqp : (minpoly M V).natDegree ≤ p := by
    have hdvd : minpoly M V ∣ Polynomial.X ^ p - Polynomial.C (⟨V ^ p, hVp⟩ : M) :=
      minpoly.dvd M V (by
      rw [_root_.map_sub, aeval_X_pow, aeval_C]
      exact sub_eq_zero.2 rfl)
    have := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hp.pos _)
    rwa [natDegree_X_pow_sub_C] at this
  -- Step 5: `c' = 0`, so `c` is a constant.
  have hMker : M ≤ hD.ker := by
    refine Subfield.closure_le.2 ?_
    rintro z (hz | hz)
    · rw [hPset] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hD.mem_ker.2 ⟨pow_mem hw p, hD.map_pow_char hw⟩
    · exact hD.le_ker (hX hz)
  have hc' : aeval V (derivative c) = 0 := by
    have h := (hD.aeval_mem_and hMker hVL c).2
    rwa [hcV, hDℓ, hD.map_self, mul_one, eq_comm] at h
  have hc'0 : derivative c = 0 := by
    by_contra hne
    have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero M V hne hc')
    have h2 := natDegree_derivative_le c
    omega
  have hcoeff : ∀ n, n + 1 ≤ c.natDegree → c.coeff (n + 1) = 0 := by
    intro n hn
    have h := congrArg (fun z : M => (z : HahnSeries ℝ k)) (coeff_derivative c n)
    simp only [hc'0, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at h
    push_cast at h
    have hne : ((n : HahnSeries ℝ k) + 1) ≠ 0 := by
      have : ((n + 1 : ℕ) : HahnSeries ℝ k) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff (HahnSeries ℝ k) p]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) (by omega)
      exact_mod_cast this
    have h' := (mul_eq_zero.1 h.symm).resolve_right hne
    exact_mod_cast h'
  have hc0 : c.natDegree = 0 := by
    by_contra h0
    obtain ⟨m, hm⟩ : ∃ m, c.natDegree = m + 1 := ⟨c.natDegree - 1, by omega⟩
    have hcne : c ≠ 0 := fun h => h0 (by rw [h, natDegree_zero])
    have := hcoeff m hm.ge
    rw [← hm] at this
    exact hcne (leadingCoeff_eq_zero.1 this)
  rw [← hcV, eq_C_of_natDegree_eq_zero hc0, aeval_C]
  exact (c.coeff 0).2

end IsBoundedDerivation

end Derivation

/-! ### Theorem 9.10.3, part 3 -/

section Exchange

/-- **Theorem 9.10.3, part 3** (Volume 9 of the handbook), from the root of parts 1 and 2. Let `V ∈ L_{V'}`, and let `V'` be a simple root of a polynomial `f` with coefficients in `K(ℓ)`. Let `E` be a closed subfield that contains `K` and `ℓ`, for example `E = L_ℓ`. Then `L_V` is finite and separable over `E`.

The hypothesis `hF1` is the fact (F1): a finite extension of a closed subfield is closed.

The proof is Step 8 of the handbook. The minimal polynomial of `V'` over `E` divides `f`, and `V'` is a simple root of `f`, so `V'` is separable over `E`. By (F1) the field `E(V')` is closed. It contains `K` and `V'`, so it contains `L_{V'}`, which contains `L_V`. -/
theorem finite_separable_of_root
    (hF1 : ∀ L : Subfield (HahnSeries ℝ k), IsClosedSub L →
      ∀ y : HahnSeries ℝ k, IsAlgebraic L y →
      IsClosedSub (adjoin L {y}).toSubfield)
    {K E : Subfield (HahnSeries ℝ k)} (hEc : IsClosedSub E) (hKE : K ≤ E)
    {V V' ℓ : HahnSeries ℝ k} (hℓE : ℓ ∈ E) (hVV' : V ∈ Lsub K V')
    {f : (HahnSeries ℝ k)[X]}
    (hf : ∀ i, f.coeff i ∈ Subfield.closure (insert ℓ (K : Set (HahnSeries ℝ k))))
    (hf0 : f.eval V' = 0) (hf' : f.derivative.eval V' ≠ 0) :
    FiniteDimensional E (adjoin E (Lsub K V : Set (HahnSeries ℝ k))) ∧
      ∀ y ∈ Lsub K V, IsSeparable E y := by
  have hfE : ∀ i, f.coeff i ∈ E := fun i =>
    Subfield.closure_le.2 (Set.insert_subset hℓE fun _ h => hKE h) (hf i)
  have hlift : f ∈ lifts (algebraMap E (HahnSeries ℝ k)) :=
    (lifts_iff_coeff_lifts f).2 fun n => ⟨⟨f.coeff n, hfE n⟩, rfl⟩
  obtain ⟨g, hg⟩ := (mem_lifts f).1 hlift
  have hgV : aeval V' g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hg, hf0]
  have hg'V : aeval V' (derivative g) ≠ 0 := by
    rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hg]
    exact hf'
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg'V
  have hVa : IsAlgebraic E V' := ⟨g, hg0, hgV⟩
  have hVi : IsIntegral E V' := hVa.isIntegral
  have hsep : IsSeparable E V' := by
    obtain ⟨h, hh⟩ := minpoly.dvd E V' hgV
    have hd : aeval V' (derivative (minpoly E V')) ≠ 0 := by
      intro h0
      apply hg'V
      rw [hh, derivative_mul, map_add, map_mul, map_mul, h0, minpoly.aeval, zero_mul, zero_mul,
        add_zero]
    exact (separable_iff_derivative_ne_zero (minpoly.irreducible hVi)).2 fun h0 => hd (by
      rw [h0, map_zero])
  set N := adjoin E {V'} with hN
  have hNc : IsClosedSub N.toSubfield := hF1 E hEc V' hVi.isAlgebraic
  have hKN : K ≤ N.toSubfield := fun c hc => N.algebraMap_mem (⟨c, hKE hc⟩ : E)
  have hV'N : Lsub K V' ≤ N.toSubfield := Lsub_le hNc hKN (mem_adjoin_simple_self E V')
  have hLN : ∀ y ∈ Lsub K V, y ∈ N := fun y hy =>
    hV'N (Lsub_le (isClosedSub_Lsub K V') (le_Lsub K V') hVV' hy)
  have hle : adjoin E (Lsub K V : Set (HahnSeries ℝ k)) ≤ N := adjoin_le_iff.2 hLN
  have : FiniteDimensional E N := adjoin.finiteDimensional hVi
  refine ⟨FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion_injective hle),
    fun y hy => ?_⟩
  have : Algebra.IsSeparable E N := (isSeparable_adjoin_simple_iff_isSeparable E _).2 hsep
  exact isSeparable_of_mem_isSeparable E (HahnSeries ℝ k) (hLN y hy)

end Exchange

/-! ### The named statements -/

/-- **Lemma 9.10.1, part 1** (Volume 9 of the handbook, Section 9.10): the derivation `∂` of a completion. Let `K` be a subfield of `𝕄 = HahnSeries ℝ k`, with `𝕄` algebraically closed, let `V ∈ 𝕄` and let `Λ` be a real number with `ν(V - a) ≤ Λ` for each `a` algebraic over `K`. Then there is a derivation `∂` of `L_V`, the closure of `K(V)`, with `∂ K = 0`, `∂ V = 1` and `ν(∂ y) ≥ ν(y) - Λ` for each `y ∈ L_V`.

The handbook states it for `K = K₀ = k(x)` and `Λ = Λ^{ac}(V)`, and its proof works for each subfield `K`. On `K(V)` the map `∂` is `d/dV`. The bound on `K(V)` is Lemma 9.4.2: write `y = c ∏ (V - aᵢ)^{±1}` with `aᵢ` algebraic over `K`; then `∂ y / y = ∑ ± 1/(V - aᵢ)`. The bound makes `∂` continuous, so it extends to the closure `L_V`.

This is a definition of a proposition, not an axiom. `Singularity.T5EtaleExchange.completionDerivation_holds` proves it. -/
def CompletionDerivation : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed (HahnSeries ℝ k)] (K : Subfield (HahnSeries ℝ k))
    (V : HahnSeries ℝ k) (Λ : ℝ),
    (∀ a : HahnSeries ℝ k, IsAlgebraic K a → (V - a).orderTop ≤ (Λ : WithTop ℝ)) →
      ∃ D : HahnSeries ℝ k → HahnSeries ℝ k, IsBoundedDerivation K V Λ D

/-- **Theorem 9.10.3, parts 1 and 2** (Volume 9 of the handbook, Section 9.10): the étale exchange. Let `K` be a subfield of `𝕄 = HahnSeries ℝ k` with elements of arbitrarily large value, with `𝕄` algebraically closed. Let `V ∈ 𝕄` and `Λ` with `ν(V - a) ≤ Λ` for each `a` algebraic over `K`, let `D` be a bounded derivation of `L_V` over `K` as in Lemma 9.10.1, part 1, and let `ℓ ∈ L_V` with `D ℓ ≠ 0`. Then there is `V' ∈ L_V` with `L_{V'} = L_V` (in the form `V ∈ L_{V'}`) and a polynomial `f = A - ℓ C` with coefficients in `K(ℓ)` such that `V'` is a simple root of `f`.

The handbook states it for `K = K₀ = k(x)`, and its proof works for each such subfield `K`. The proof approximates `ℓ` by `A(V)/C(V)` with `A, C ∈ K[Y]`, bounds the derivatives of `f` at `V` with Lemma 9.4.2, finds the root `V'` near `V` with Hensel's lemma (Lemma 10.9.3) in the complete field `L_V`, and gets `L_{V'} = L_V` from Lemma 9.10.2.

This is a definition of a proposition, not an axiom. `Singularity.T5EtaleExchange.etaleExchangeRoot_holds` proves it. -/
def EtaleExchangeRoot : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed (HahnSeries ℝ k)] (K : Subfield (HahnSeries ℝ k))
    (V : HahnSeries ℝ k) (Λ : ℝ) (D : HahnSeries ℝ k → HahnSeries ℝ k),
    (∀ R : ℝ, ∃ π ∈ K, π ≠ 0 ∧ (R : WithTop ℝ) ≤ π.orderTop) →
    (∀ a : HahnSeries ℝ k, IsAlgebraic K a → (V - a).orderTop ≤ (Λ : WithTop ℝ)) →
    IsBoundedDerivation K V Λ D → ∀ ℓ ∈ Lsub K V, D ℓ ≠ 0 →
      ∃ V' ∈ Lsub K V, V ∈ Lsub K V' ∧ ∃ f : (HahnSeries ℝ k)[X],
        (∀ i, f.coeff i ∈ Subfield.closure (insert ℓ (K : Set (HahnSeries ℝ k)))) ∧
          f.eval V' = 0 ∧ f.derivative.eval V' ≠ 0

end Singularity.T5EtaleExchange
