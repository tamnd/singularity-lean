/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3SplitCriterion
import Singularity.Valuation.T3OneVariableBound
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Relrank
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Polynomial.SeparableDegree

/-!
# Tame-closed fields

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, chain A, first module. It proves the facts on tame-closed fields that Theorem A of route C uses: Lemma 7.13.2, Lemma 7.13.13, Lemma 7.13.14 and Corollary 7.13.15 of Volume 9 of the handbook, with remark (R2) after Definition 7.13.12. In the route C report these are fact (E2), Lemma 1.1 and Corollary 1.2.

The fields are subfields of one algebraically closed valued field `Ω` of characteristic `p` with values in `ℝ≥0`. A field `K` is tame-closed in the sense of box K1 (`T3QuotedInputs.IsTameClosed`): each nonzero `x` that is algebraic over `K` has some `c ∈ K` with `v (x - c) < v x`. Conjugate elements over `K` have the same value (`T3AxSenTate.IsHenselianIn`). By Lemma 7.13.1, part 1, of the handbook this holds for each closed field (`T3ClosurePDegree.isHenselianIn_of_isClosed`).

## Main results

* `Singularity.T3TameClosedField.exists_isConjRoot_valuation_sub_le` and `exists_mem_forall_valuation_sub_le`: Lemma 7.13.2. If the degree `d` of `x` over `K` is prime to `p`, then the average `c` of the conjugates of `x` lies in `K`, some conjugate `y` has `v (x - c) ≤ v (x - y)`, and the distance from `x` to `K` is attained at `c`.
* `Singularity.T3TameClosedField.exists_valuation_sub_lt_of_isAlgApprox`: Lemma 7.13.13 and fact (E2) of the report. Let `K` be tame-closed, and let `E ⊇ K` be approximated by the algebraic closure of `K` (`T3QuotedInputs.IsAlgApprox`). Then for `x ∈ E` the distance from `x` to `K` is not attained.
* `Singularity.T3TameClosedField.isTameClosed_of_isAlgApprox`: Lemma 7.13.14, part 1, and remark (R2). A field `L ⊇ k` that is approximated by the algebraic closure of a tame-closed field `k`, and in which conjugates have the same value, is tame-closed.
* `Singularity.T3TameClosedField.mem_of_not_dvd_natDegree`: Lemma 7.13.14, part 2, and Lemma 1.1 of the report. An element of degree prime to `p` over a tame-closed field `K` lies in `K`.
* `Singularity.T3TameClosedField.mem_of_aeval_eq_zero_of_natDegree_lt` and `splits_of_natDegree_lt`: Lemma 7.13.14, part 3, and Corollary 1.2 (i) of the report. A polynomial over `K` of degree less than `p` is a product of linear factors over `K`.
* `Singularity.T3TameClosedField.exists_le_adjoin_finrank_eq`, `exists_le_relfinrank_eq` and `exists_relfinrank_eq_pow`: Corollary 7.13.15 and Corollary 1.2 (ii) of the report. Each element `x ∉ K` that is algebraic over `K` gives a field `E ⊆ K(x)` with `[E : K] = p`. Each field that is finite over `K` has a degree `p ^ n` over `K`.

## The proof

For Lemma 7.13.2, let `d` be the degree of the minimal polynomial `f` of `x` over `K`. The sum `s` of the roots of `f` in `Ω`, with multiplicity, is minus the next coefficient of `f`, so it lies in `K`. The integer `d` is prime to `p`, so it has the value `1`. Put `c = s / d`. Then `x - c = (1 / d) Σ (x - y)` over the roots `y`, and the ultrametric inequality gives a root `y` with `v (x - c) ≤ v (x - y)`. Each root is a conjugate of `x`, so Lemma 7.13.1, part 2 (`T3SplitCriterion.valuation_sub_le_of_isConjRoot`) gives `v (x - y) ≤ v (x - c')` for each `c' ∈ K`.

For Lemma 7.13.14, part 2, assume that `x ∉ K`. Tame-closedness applied to `x - c` gives `c' ∈ K` with `v (x - c - c') < v (x - c)`. This contradicts Lemma 7.13.2. The handbook goes through Lemma 7.13.13. In Lean, tame-closedness gives the contradiction directly.

For Lemma 7.13.14, part 1, let `x ≠ 0` be algebraic over `L`, with minimal polynomial `g` of degree `n`, and put `r = v x`. All roots of `g` have the value `r`, so the coefficients satisfy `v (g_l) r ^ l ≤ r ^ n` (`T3OneVariableBound.valuation_coeff_taylor_mul_le` at the point `0`). Each nonzero coefficient `g_l` of `g` has some `c_l ∈ k` with `v (g_l - c_l) < v (g_l)`, by the approximation and the tame-closedness of `k`. The monic polynomial `G = X ^ n + Σ c_l X ^ l` over `k` then has `v (G (x)) < r ^ n`, so some root `γ` of `G` has `v (x - γ) < r`. The root `γ` is algebraic over `k`, so some `c ∈ k` has `v (γ - c) < v γ = r`, and then `v (x - c) < r`. This replaces the argument with value groups and residue fields of the handbook.

For Corollary 7.13.15, let `x ∉ K` be algebraic over `K`, and let `n` be the least number such that `x ^ (p ^ n)` is separable over `K`. If `z = x ^ (p ^ n)` is not in `K`, let `M` be the splitting field of the minimal polynomial of `z` in `Ω`. It is Galois over `K`. The fixed field of a Sylow `p`-subgroup `P` of `Gal(M | K)` has a degree over `K` that is prime to `p`, so by Lemma 7.13.14, part 2, it is `K`. So `Gal(M | K)` is a `p`-group. Its subgroup that fixes `K(z)` has the order `p ^ k` with `p ^ k < |Gal(M | K)| = p ^ m`, so by the theorem of Sylow it lies in a subgroup of order `p ^ (m - 1)`. The fixed field of this subgroup lies in `K(z)` and has the degree `p` over `K`. If `z ∈ K`, then `y = x ^ (p ^ (n - 1))` is not in `K` and `y ^ p ∈ K`, so `X ^ p - y ^ p` is irreducible over `K` and `[K(y) : K] = p`. The degree `p ^ n` follows by induction on the degree, because each field between `K` and a finite extension is again tame-closed by Lemma 7.13.14, part 1.

## The scope

* The predicates are `T3QuotedInputs.IsTameClosed` and `T3QuotedInputs.IsAlgApprox` of box K1. This file does not define copies of them. The bridges `isTameClosed_iff` and `isAlgApprox_iff` write them with `Valued.v`.
* In place of a closed field the results ask that conjugates have the same value (`T3AxSenTate.IsHenselianIn`). For a closed field `K` with a valuation that is not trivial on `K` this holds by `T3ClosurePDegree.isHenselianIn_of_isClosed`. The fields of Corollary 7.13.15 are algebraic over `K`, and they get this property from `K` (`isHenselianIn_of_isIntegral`). So the closedness of the fields `E_i` of the handbook is not used, and this file does not prove it.
* Corollary 7.13.15 is proved in the form of one step and of the degree `p ^ n`. The tower `K = E_0 ⊆ E_1 ⊆ ... ⊆ E_n = E` is the repeated use of `exists_le_relfinrank_eq`.
* Lemma 7.13.1, part 3, and the statement that `dist(x, K)` is a real number are not used here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.13: Lemma 7.13.1, Lemma 7.13.2, Definition 7.13.12 with remark (R2), Lemma 7.13.13, Lemma 7.13.14 and Corollary 7.13.15.
* The route C report, Part 1: fact (E2), Lemma 1.1 and Corollary 1.2.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), arXiv:0804.1554, Section 3.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField Module

namespace Singularity

namespace T3TameClosedField

open T3QuotedInputs T3AxSenTate

/-! ### General facts on approximation -/

section General

variable {Ω : Type*} [Field Ω]

/-- **Approximation passes to a smaller field.** If each nonzero element of `L` is approximated by an element that is algebraic over `k`, then so is each nonzero element of a field `E ⊆ L`. -/
theorem isAlgApprox_of_le {W : ValuationSubring Ω} {k E L : Subfield Ω} (h : IsAlgApprox W k L)
    (hEL : E ≤ L) : IsAlgApprox W k E :=
  fun x hx => h x (hEL hx)

/-- **An algebraic field is approximated.** If each element of `E` is algebraic over `k`, then `E` is approximated by the algebraic closure of `k`: take `α = x`. -/
theorem isAlgApprox_of_isAlgebraic {W : ValuationSubring Ω} {k E : Subfield Ω}
    (hE : ∀ x ∈ E, IsAlgebraic k x) : IsAlgApprox W k E := fun x hx hx0 =>
  ⟨x, hE x hx, by
    rw [sub_self, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)⟩

/-- **The largest term of a sum.** For a nonempty multiset `s`, some element `a ∈ s` has `v (Σ s) ≤ v a`. -/
theorem exists_mem_valuation_multiset_sum_le (v : Valuation Ω ℝ≥0) {s : Multiset Ω} (hs : s ≠ 0) :
    ∃ a ∈ s, v s.sum ≤ v a := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.sum_cons]
    by_cases hs0 : s = 0
    · subst hs0
      exact ⟨a, Multiset.mem_cons_self a 0, by simp⟩
    · obtain ⟨b, hb, hbs⟩ := ih hs0
      rcases le_total (v a) (v b) with hab | hab
      · exact ⟨b, Multiset.mem_cons_of_mem hb, (v.map_add _ _).trans (max_le hab hbs)⟩
      · exact ⟨a, Multiset.mem_cons_self a s, (v.map_add _ _).trans (max_le le_rfl (hbs.trans hab))⟩

/-- **Conjugate values pass to an algebraic extension.** Let `K ≤ E` be subfields of `Ω` such that each element of `E` is integral over `K`. If conjugate elements over `K` have the same value, then so do conjugate elements over `E`. A conjugate over `E` is a conjugate over `K` (`T3SplitCriterion.isConjRoot_of_isScalarTower`). -/
theorem isHenselianIn_of_isIntegral [Valued Ω ℝ≥0] {K E : Subfield Ω} (hH : T3AxSenTate.IsHenselianIn K)
    (hKE : K ≤ E) (hE : ∀ x ∈ E, IsIntegral K x) : T3AxSenTate.IsHenselianIn E := by
  intro x y hx hxy
  let : Algebra K E := (Subfield.inclusion hKE).toAlgebra
  have : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral K E := ⟨fun z =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom K E Ω) Subtype.val_injective).1 (hE z z.2)⟩
  have hxK : IsIntegral K x := isIntegral_trans x hx
  exact hH x y hxK (T3SplitCriterion.isConjRoot_of_isScalarTower hxK hxy)

end General

/-! ### The bridges to `Valued.v` -/

section Bridge

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-- **Tame-closedness with `Valued.v`.** The predicate `IsTameClosed` of box K1 for the valuation ring of `Valued.v`, written with `Valued.v`. -/
theorem isTameClosed_iff {k : Subfield Ω} :
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k ↔
      ∀ x : Ω, IsAlgebraic k x → x ≠ 0 → ∃ c ∈ k, Valued.v (x - c) < Valued.v x := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr_right fun _ => he.lt_iff_lt.symm

/-- **Approximation with `Valued.v`.** The predicate `IsAlgApprox` of box K1 for the valuation ring of `Valued.v`, written with `Valued.v`. -/
theorem isAlgApprox_iff {k K : Subfield Ω} :
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K ↔
      ∀ x ∈ K, x ≠ 0 → ∃ α : Ω, IsAlgebraic k α ∧ Valued.v (x - α) < Valued.v x := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr_right fun _ => he.lt_iff_lt.symm

/-- **An approximated element is approximated by the base field** (Volume 9, Lemma 7.13.13 of the handbook, the key step). Let `k` be tame-closed and let `L` be approximated by the algebraic closure of `k`. Then each nonzero `b ∈ L` has some `c ∈ k` with `v (b - c) < v b`. Some `α` that is algebraic over `k` has `v (b - α) < v b`, so `v α = v b`, and tame-closedness gives `c ∈ k` with `v (α - c) < v α`. -/
theorem exists_valuation_sub_lt_of_mem {k L : Subfield Ω}
    (hk : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hL : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L) {b : Ω} (hb : b ∈ L)
    (hb0 : b ≠ 0) : ∃ c ∈ k, Valued.v (b - c) < Valued.v b := by
  obtain ⟨α, hα, hbα⟩ := isAlgApprox_iff.1 hL b hb hb0
  have hvα : Valued.v α = Valued.v b :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvα
    exact hb0 ((Valuation.zero_iff _).1 hvα.symm)
  obtain ⟨c, hc, hαc⟩ := isTameClosed_iff.1 hk α hα hα0
  refine ⟨c, hc, ?_⟩
  have h : b - c = (b - α) + (α - c) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hbα (hvα ▸ hαc)

/-- **The distance to a tame-closed field is not attained** (Volume 9, Lemma 7.13.13 of the handbook, and fact (E2) of the route C report). Let `K` be tame-closed, and let `E ⊇ K` be approximated by the algebraic closure of `K`. In the handbook, `E` is immediate over `K`. Let `x ∈ E` and `c ∈ K` with `x ≠ c`. Then some `c' ∈ K` has `v (x - c') < v (x - c)`. So no element of `K` is at the distance `dist(x, K)` from `x`. -/
theorem exists_valuation_sub_lt_of_isAlgApprox {K E : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hE : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring K E) (hKE : K ≤ E) {x c : Ω}
    (hx : x ∈ E) (hc : c ∈ K) (hxc : x ≠ c) : ∃ c' ∈ K, Valued.v (x - c') < Valued.v (x - c) := by
  obtain ⟨d, hd, hlt⟩ :=
    exists_valuation_sub_lt_of_mem hK hE (sub_mem hx (hKE hc)) (sub_ne_zero.2 hxc)
  exact ⟨c + d, add_mem hc hd, by rwa [sub_sub] at hlt⟩

end Bridge

/-! ### The average of the conjugates -/

section Average

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

/-- **An integer prime to `p` has the value `1`.** If `p ∤ n`, then `n` is a nonzero element of the prime field `𝔽_p`, so `n ^ (p - 1) = 1` and `v n = 1`. -/
theorem valuation_natCast_eq_one {n : ℕ} (hn : ¬ p ∣ n) : Valued.v (n : Ω) = 1 := by
  have h1 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h2 : (n : Ω) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) Ω) (ZMod.pow_card_sub_one_eq_one h1)
    simpa [map_pow, map_natCast] using this
  have h3 : Valued.v (n : Ω) ^ (p - 1) = 1 := by rw [← map_pow, h2, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.out.one_lt)).1 h3

variable [IsAlgClosed Ω]

/-- **The average of the conjugates** (Volume 9, Lemma 7.13.2 of the handbook, the computation). Let `x` be integral over `K` with a degree `d` over `K` that is prime to `p`. Then there are `c ∈ K` and a conjugate `y` of `x` over `K` with `v (x - c) ≤ v (x - y)`. The element `c` is the average of the roots of the minimal polynomial of `x`, with multiplicity. -/
theorem exists_isConjRoot_valuation_sub_le {K : Subfield Ω} {x : Ω} (hx : IsIntegral K x)
    (hd : ¬ p ∣ (minpoly K x).natDegree) :
    ∃ c ∈ K, ∃ y : Ω, IsConjRoot K x y ∧ Valued.v (x - c) ≤ Valued.v (x - y) := by
  classical
  set f := minpoly K x with hf
  set d := f.natDegree with hdd
  have hmon : (f.map (algebraMap K Ω)).Monic := (minpoly.monic hx).map _
  have hspl : (f.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  set s := f.aroots Ω with hs
  have hcard : Multiset.card s = d := by
    rw [hs, aroots_def, splits_iff_card_roots.1 hspl, natDegree_map]
  have hsum : s.sum = -(algebraMap K Ω f.nextCoeff) := by
    rw [← nextCoeff_map (algebraMap K Ω).injective, hspl.nextCoeff_eq_neg_sum_roots_of_monic hmon,
      neg_neg, hs, aroots_def]
  have hd0 : (d : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact hd
  have hpos : 0 < d := minpoly.natDegree_pos hx
  have hs0 : s ≠ 0 := Multiset.card_pos.1 (hcard ▸ hpos)
  have hc : s.sum / d ∈ K := by
    rw [hsum]
    exact div_mem (neg_mem (f.nextCoeff).2) (natCast_mem K d)
  have hxs : (s.map fun r => x - r).sum = d * x - s.sum := by
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id']
  have hxc : x - s.sum / d = (s.map fun r => x - r).sum / d := by
    rw [hxs]
    field_simp
  obtain ⟨a, ha, hle⟩ := exists_mem_valuation_multiset_sum_le (Valued.v : Valuation Ω ℝ≥0)
    (s := s.map fun r => x - r) (by rwa [Ne, Multiset.map_eq_zero])
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
  refine ⟨s.sum / d, hc, y, isConjRoot_of_aeval_eq_zero hx (mem_aroots.1 hy).2, ?_⟩
  rw [hxc, map_div₀, valuation_natCast_eq_one p hd, div_one]
  exact hle

variable {p}

/-- **The distance is attained at the average** (Volume 9, Lemma 7.13.2 of the handbook). Let conjugate elements over `K` have the same value, and let `x` be integral over `K` with a degree over `K` that is prime to `p`. Then some `c ∈ K` has `v (x - c) ≤ v (x - c')` for each `c' ∈ K`. So `dist(x, K) = v (x - c)`. -/
theorem exists_mem_forall_valuation_sub_le {K : Subfield Ω} (hH : T3AxSenTate.IsHenselianIn K) {x : Ω}
    (hx : IsIntegral K x) (hd : ¬ p ∣ (minpoly K x).natDegree) :
    ∃ c ∈ K, ∀ c' ∈ K, Valued.v (x - c) ≤ Valued.v (x - c') := by
  obtain ⟨c, hc, y, hy, hle⟩ := exists_isConjRoot_valuation_sub_le p hx hd
  refine ⟨c, hc, fun c' hc' => hle.trans ?_⟩
  rw [Valuation.map_sub_swap]
  exact T3SplitCriterion.valuation_sub_le_of_isConjRoot Valued.v hH hx hy ⟨c', hc'⟩

/-- **Elements of degree prime to `p`** (Volume 9, Lemma 7.13.14, part 2, of the handbook, and Lemma 1.1 of the route C report). Let `K` be tame-closed, and let conjugate elements over `K` have the same value. Let `x` be integral over `K` with a degree over `K` that is prime to `p`. Then `x ∈ K`. -/
theorem mem_of_not_dvd_natDegree {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {x : Ω} (hx : IsIntegral K x) (hd : ¬ p ∣ (minpoly K x).natDegree) : x ∈ K := by
  by_contra hxK
  obtain ⟨c, hc, y, hy, hle⟩ := exists_isConjRoot_valuation_sub_le p hx hd
  have hxc : x - c ≠ 0 := fun h => hxK (by rwa [sub_eq_zero.1 h])
  have halg : IsAlgebraic K (x - c) :=
    (hx.sub (isIntegral_algebraMap (x := (⟨c, hc⟩ : K)))).isAlgebraic
  obtain ⟨c', hc', hlt⟩ := isTameClosed_iff.1 hK _ halg hxc
  have h1 := T3SplitCriterion.valuation_sub_le_of_isConjRoot Valued.v hH hx hy
    ⟨c + c', add_mem hc hc'⟩
  rw [Valuation.map_sub_swap] at h1
  rw [sub_sub] at hlt
  exact (not_le.2 hlt) (hle.trans h1)

/-- **Roots of a polynomial of small degree** (Volume 9, Lemma 7.13.14, part 3, of the handbook, and Corollary 1.2 (i) of the route C report). Let `K` be as in `mem_of_not_dvd_natDegree`, and let `f ≠ 0` be a polynomial over `K` of degree less than `p`. Then each root of `f` in `Ω` lies in `K`. -/
theorem mem_of_aeval_eq_zero_of_natDegree_lt {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {f : K[X]} (hf : f ≠ 0) (hfp : f.natDegree < p) {x : Ω} (hx : aeval x f = 0) : x ∈ K := by
  have hxi : IsIntegral K x := IsAlgebraic.isIntegral ⟨f, hf, hx⟩
  refine mem_of_not_dvd_natDegree hK hH hxi fun hdvd => ?_
  have h1 := minpoly.natDegree_pos hxi
  have h2 : (minpoly K x).natDegree ≤ f.natDegree :=
    natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K x hf hx)
  exact Nat.not_dvd_of_pos_of_lt h1 (h2.trans_lt hfp) hdvd

/-- **A polynomial of small degree splits** (Volume 9, Lemma 7.13.14, part 3, of the handbook, and Corollary 1.2 (i) of the route C report). Let `K` be as in `mem_of_not_dvd_natDegree`. Each polynomial over `K` of degree less than `p` is a product of linear factors over `K`. -/
theorem splits_of_natDegree_lt {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {f : K[X]} (hfp : f.natDegree < p) : f.Splits := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact Splits.of_natDegree_eq_zero natDegree_zero
  refine Splits.of_splits_algebraMap (A := Ω) (IsAlgClosed.splits _) fun a ha => ?_
  rw [mem_rootSet] at ha
  exact RingHom.mem_range.2 ⟨⟨a, mem_of_aeval_eq_zero_of_natDegree_lt hK hH hf hfp ha.2⟩, rfl⟩

end Average

/-! ### Fields approximated by a tame-closed field -/

section Approx

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]

/-- **An approximated field is tame-closed** (Volume 9, Lemma 7.13.14, part 1, of the handbook, and remark (R2) after Definition 7.13.12). Let `k` be tame-closed, and let `L ⊇ k` be approximated by the algebraic closure of `k`. Let conjugate elements over `L` have the same value. Then `L` is tame-closed.

Let `x ≠ 0` be algebraic over `L` with the minimal polynomial `g` of degree `n`, and put `r = v x`. The coefficients of `g` are approximated by elements `c_l ∈ k`, and the polynomial `G = X ^ n + Σ c_l X ^ l` has `v (G (x)) < r ^ n`. So a root `γ` of `G` has `v (x - γ) < r`, and the tame-closedness of `k` at `γ` gives `c ∈ k` with `v (x - c) < r`. -/
theorem isTameClosed_of_isAlgApprox {k L : Subfield Ω}
    (hk : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) (hkL : k ≤ L)
    (hL : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L) (hH : T3AxSenTate.IsHenselianIn L) :
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring L := by
  classical
  rw [isTameClosed_iff]
  intro x hxa hx0
  have hx : IsIntegral L x := hxa.isIntegral
  set g := minpoly L x with hg
  set n := g.natDegree with hn
  set r := Valued.v x with hr
  have hr0 : r ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hrpos : 0 < r := pos_iff_ne_zero.2 hr0
  have hgm : g.Monic := minpoly.monic hx
  set gm := g.map (algebraMap L Ω) with hgmdef
  have hgmm : gm.Monic := hgm.map _
  have hspl : gm.Splits := IsAlgClosed.splits _
  have hroot : ∀ a ∈ gm.roots, Valued.v a = r := fun a ha =>
    hH x a hx (isConjRoot_of_aeval_eq_zero hx (mem_aroots.1 ha).2)
  have hcard : Multiset.card gm.roots = n := by
    rw [splits_iff_card_roots.1 hspl, hgmdef, natDegree_map]
  have heval0 : Valued.v (gm.eval 0) = r ^ n := by
    rw [hspl.eval_eq_prod_roots_of_monic hgmm, map_multiset_prod, Multiset.map_map,
      Multiset.map_congr rfl (g := fun _ => r) fun a ha => by
        simp only [Function.comp_apply, zero_sub, Valuation.map_neg, hroot a ha],
      Multiset.map_const', Multiset.prod_replicate, hcard]
  have hcoef : ∀ l, Valued.v (algebraMap L Ω (g.coeff l)) * r ^ l ≤ r ^ n := fun l => by
    have h := T3OneVariableBound.valuation_coeff_taylor_mul_le (w := (Valued.v : Valuation Ω ℝ≥0))
      (ε := r) (f := gm) (ζ := 0)
      (fun a ha => by rw [zero_sub, Valuation.map_neg, hroot a ha]) l
    rwa [taylor_zero, heval0, coeff_map] at h
  have hchoose : ∀ l : ℕ, ∃ c : k,
      Valued.v (algebraMap k Ω c - algebraMap L Ω (g.coeff l)) * r ^ l < r ^ n := by
    intro l
    by_cases hb : algebraMap L Ω (g.coeff l) = 0
    · refine ⟨0, ?_⟩
      rw [hb, map_zero, sub_zero, map_zero, zero_mul]
      exact pow_pos hrpos n
    · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem hk hL (g.coeff l).2 hb
      refine ⟨⟨c, hc⟩, ?_⟩
      calc Valued.v (algebraMap k Ω ⟨c, hc⟩ - algebraMap L Ω (g.coeff l)) * r ^ l
          = Valued.v (algebraMap L Ω (g.coeff l) - c) * r ^ l := by
            rw [Valuation.map_sub_swap]
            rfl
        _ < Valued.v (algebraMap L Ω (g.coeff l)) * r ^ l :=
            mul_lt_mul_of_pos_right hlt (pow_pos hrpos l)
        _ ≤ r ^ n := hcoef l
  choose c hc using hchoose
  set G : k[X] := X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i with hG
  have hGdeg : (∑ i ∈ Finset.range n, C (c i) * X ^ i).degree < (n : WithBot ℕ) := by
    have := degree_sum_fin_lt (fun i : Fin n => c i)
    rwa [Fin.sum_univ_eq_sum_range (fun i => C (c i) * X ^ i) n] at this
  have hGm : G.Monic := monic_X_pow_add hGdeg
  have hGn : G.natDegree = n := by
    rw [hG, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hgx : x ^ n + ∑ i ∈ Finset.range n, algebraMap L Ω (g.coeff i) * x ^ i = 0 := by
    have h := minpoly.aeval L x
    rw [← hg, hgm.as_sum] at h
    simpa only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] using h
  have hGx : aeval x G =
      ∑ i ∈ Finset.range n, (algebraMap k Ω (c i) - algebraMap L Ω (g.coeff i)) * x ^ i := by
    have h : aeval x G = x ^ n + ∑ i ∈ Finset.range n, algebraMap k Ω (c i) * x ^ i := by
      simp only [hG, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rw [h, Finset.sum_congr rfl fun i _ => sub_mul _ _ _, Finset.sum_sub_distrib]
    linear_combination hgx
  have hlt : Valued.v (aeval x G) < r ^ n := by
    rw [hGx]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hr0) fun i _ => ?_
    rw [map_mul, map_pow]
    exact hc i
  set Gm := G.map (algebraMap k Ω) with hGmdef
  have hGmm : Gm.Monic := hGm.map _
  have hGsp : Gm.Splits := IsAlgClosed.splits _
  have hGcard : Multiset.card Gm.roots = n := by
    rw [splits_iff_card_roots.1 hGsp, hGmdef, natDegree_map, hGn]
  obtain ⟨γ, hγ, hxγ⟩ : ∃ γ ∈ Gm.roots, Valued.v (x - γ) < r := by
    by_contra! hall
    have h1 : r ^ n ≤ Valued.v (aeval x G) := by
      rw [← eval_map_algebraMap, hGsp.eval_eq_prod_roots_of_monic hGmm, map_multiset_prod,
        Multiset.map_map, ← hGcard,
        ← Multiset.card_map ((Valued.v : Valuation Ω ℝ≥0) ∘ fun γ => x - γ) Gm.roots]
      refine Multiset.pow_card_le_prod fun a ha => ?_
      obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 ha
      exact hall γ hγ
    exact (not_lt.2 h1) hlt
  have hγa : IsAlgebraic k γ := ⟨G, hGm.ne_zero, by
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots hγ⟩
  have hvγ : Valued.v γ = r :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvγ
    exact hr0 hvγ.symm
  obtain ⟨c₀, hc₀, hγc₀⟩ := isTameClosed_iff.1 hk γ hγa hγ0
  refine ⟨c₀, hkL hc₀, ?_⟩
  have h : x - c₀ = (x - γ) + (γ - c₀) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hxγ (hvγ ▸ hγc₀)

/-- **Algebraic extensions of a tame-closed field are tame-closed** (Volume 9, Lemma 7.13.14, part 1, of the handbook, the case of a finite extension). Let `K` be tame-closed, and let conjugate elements over `K` have the same value. Let `E ⊇ K` be a field such that each element of `E` is integral over `K`. Then `E` is tame-closed, and conjugate elements over `E` have the same value. -/
theorem isTameClosed_of_isIntegral {K E : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    (hKE : K ≤ E) (hE : ∀ x ∈ E, IsIntegral K x) :
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring E :=
  isTameClosed_of_isAlgApprox hK hKE (isAlgApprox_of_isAlgebraic fun x hx => (hE x hx).isAlgebraic)
    (isHenselianIn_of_isIntegral hH hKE hE)

end Approx

/-! ### Steps of degree `p` -/

section Steps

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] (p : ℕ) [hp : Fact p.Prime]
  [CharP Ω p]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- **A separable power.** Let `x` be integral over `K`. Then `x ^ (p ^ n)` is separable over `K` for some `n`. The minimal polynomial of `x` is `g (X ^ (p ^ n))` for a separable polynomial `g`, and `x ^ (p ^ n)` is a root of `g`. -/
theorem exists_isSeparable_pow {K : Subfield Ω} {x : Ω} (hx : IsIntegral K x) :
    ∃ n : ℕ, IsSeparable K (x ^ p ^ n) := by
  have : CharP K p := Subfield.charP K p
  have : ExpChar K p := ExpChar.prime hp.out
  obtain ⟨g, hg, n, hgn⟩ := (minpoly.irreducible hx).hasSeparableContraction p
  refine ⟨n, hg.of_dvd (minpoly.dvd K _ ?_)⟩
  rw [← expand_aeval, hgn, minpoly.aeval]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- **An inseparable step of degree `p`** (Volume 9, Corollary 7.13.15, Step 2, of the handbook). If `y ∉ K` and `y ^ p ∈ K`, then `[K(y) : K] = p`. The polynomial `X ^ p - y ^ p` is irreducible over `K`, because `y ^ p` is not a `p`-th power in `K`. -/
theorem finrank_adjoin_eq_of_pow_mem {K : Subfield Ω} {y : Ω} (hyK : y ∉ K) (hyp : y ^ p ∈ K) :
    finrank K (IntermediateField.adjoin K {y}) = p := by
  set a : K := ⟨y ^ p, hyp⟩ with ha
  have hirr : Irreducible (X ^ p - C a : K[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hyK ?_
    have h1 : (b : Ω) ^ p = y ^ p := by
      have := congrArg (fun z : K => (z : Ω)) hb
      simpa [ha] using this
    have h2 : (b : Ω) = y := frobenius_inj Ω p (by rw [frobenius_def, frobenius_def]; exact h1)
    exact h2 ▸ b.2
  have haev : aeval y (X ^ p - C a : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hmon : (X ^ p - C a : K[X]).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hmin := minpoly.eq_of_irreducible_of_monic hirr haev hmon
  have hint : IsIntegral K y := IsAlgebraic.isIntegral ⟨_, hmon.ne_zero, haev⟩
  rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]

/-- **A Galois group that is a `p`-group** (Volume 9, Corollary 7.13.15, Step 1, of the handbook, the first half). Let `M | K` be a finite Galois extension such that each element of `M` whose degree over `K` is prime to `p` lies in `K`. Then `Gal(M | K)` has the order `p ^ m` for some `m`. The fixed field `F` of a Sylow `p`-subgroup `P` has the degree `[F : K] = [G : P]`, which is prime to `p`. So `F = K`, and `G = P`. -/
theorem exists_card_algEquiv_eq_pow {K M : Type*} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (h : ∀ z : M, ¬ p ∣ (minpoly K z).natDegree → z ∈ (⊥ : IntermediateField K M)) :
    ∃ m : ℕ, Nat.card (M ≃ₐ[K] M) = p ^ m := by
  obtain ⟨P⟩ : Nonempty (Sylow p (M ≃ₐ[K] M)) := inferInstance
  set F : IntermediateField K M := IntermediateField.fixedField (P : Subgroup (M ≃ₐ[K] M))
  have h1 : finrank K F * finrank F M = finrank K M := Module.finrank_mul_finrank K F M
  have h2 : finrank F M = Nat.card (P : Subgroup (M ≃ₐ[K] M)) :=
    IntermediateField.finrank_fixedField_eq_card _
  have h3 : Nat.card (M ≃ₐ[K] M) = finrank K M := IsGalois.card_aut_eq_finrank K M
  have h4 := Subgroup.card_mul_index (P : Subgroup (M ≃ₐ[K] M))
  have hFidx : finrank K F = (P : Subgroup (M ≃ₐ[K] M)).index := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (P : Subgroup (M ≃ₐ[K] M)))) ?_
    rw [← h2, h1, ← h3, ← h4, mul_comm, h2]
  have hFbot : F = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hdvd : (minpoly K (⟨z, hz⟩ : F)).natDegree ∣ finrank K F :=
      minpoly.degree_dvd (IsIntegral.of_finite K _)
    have hmin : minpoly K z = minpoly K (⟨z, hz⟩ : F) :=
      minpoly.algHom_eq F.val Subtype.val_injective (⟨z, hz⟩ : F)
    refine h z fun hpz => P.not_dvd_index ?_
    rw [← hFidx]
    exact hpz.trans (hmin ▸ hdvd)
  have hidx : (P : Subgroup (M ≃ₐ[K] M)).index = 1 := by
    rw [← hFidx, hFbot, IntermediateField.finrank_bot]
  obtain ⟨m, hPm⟩ := IsPGroup.iff_card.1 P.isPGroup'
  exact ⟨m, by rw [← h4, hidx, mul_one, hPm]⟩

/-- **A field of degree `p` in a Galois `p`-extension** (Volume 9, Corollary 7.13.15, Step 1, of the handbook, the second half). Let `M | K` be a finite Galois extension with `|Gal(M | K)| = p ^ m`, and let `E₀` be a field between `K` and `M` with `E₀ ≠ K`. Then there is a field `E₁ ⊆ E₀` with `[E₁ : K] = p`. The group that fixes `E₀` has the order `p ^ k` with `k < m`, and by the theorem of Sylow it lies in a subgroup `H` of order `p ^ (m - 1)`. The field `E₁` is the fixed field of `H`. -/
theorem exists_le_finrank_eq_of_card_eq_pow {K M : Type*} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] {m : ℕ} (hm : Nat.card (M ≃ₐ[K] M) = p ^ m)
    (E₀ : IntermediateField K M) (hE₀ : finrank K E₀ ≠ 1) :
    ∃ E₁ : IntermediateField K M, E₁ ≤ E₀ ∧ finrank K E₁ = p := by
  have h3 : Nat.card (M ≃ₐ[K] M) = finrank K M := IsGalois.card_aut_eq_finrank K M
  have htower : finrank K E₀ * finrank E₀ M = p ^ m := by
    rw [Module.finrank_mul_finrank K E₀ M, ← h3, hm]
  have hH₀ : Nat.card E₀.fixingSubgroup = finrank E₀ M :=
    IsGalois.card_fixingSubgroup_eq_finrank E₀
  obtain ⟨k, hkm, hk⟩ := (Nat.dvd_prime_pow hp.out).1
    (show Nat.card E₀.fixingSubgroup ∣ p ^ m from hH₀ ▸ Dvd.intro_left _ htower)
  have hkm' : k < m := by
    refine lt_of_le_of_ne hkm fun hkm => hE₀ ?_
    rw [← hH₀, hk, hkm] at htower
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos m) (htower.trans (one_mul _).symm)
  have hdvd : p ^ (m - 1) ∣ Nat.card (M ≃ₐ[K] M) := hm ▸ pow_dvd_pow p (Nat.sub_le m 1)
  obtain ⟨H', hH'card, hH₀H'⟩ :=
    Sylow.exists_subgroup_card_pow_prime_le p hdvd E₀.fixingSubgroup hk (by omega)
  refine ⟨IntermediateField.fixedField H', ?_, ?_⟩
  · exact (IntermediateField.fixedField_le hH₀H').trans_eq
      (IsGalois.fixedField_fixingSubgroup E₀)
  · have h1 : finrank K (IntermediateField.fixedField H') *
        finrank (IntermediateField.fixedField H') M = finrank K M :=
      Module.finrank_mul_finrank K _ M
    have h2 : finrank (IntermediateField.fixedField H') M = p ^ (m - 1) := by
      rw [IntermediateField.finrank_fixedField_eq_card, hH'card]
    have h5 : p ^ m = p * p ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h2, ← h3, hm, h5] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) h1

variable {p}

/-- **A separable step of degree `p`** (Volume 9, Corollary 7.13.15, Step 1, of the handbook, and Corollary 1.2 (ii) of the route C report). Let `K` be tame-closed, and let conjugate elements over `K` have the same value. Let `y ∉ K` be separable over `K`. Then there is a field `E ⊆ K(y)` with `[E : K] = p`.

Let `M` be the splitting field of the minimal polynomial of `y` in `Ω`. By `mem_of_not_dvd_natDegree` and `exists_card_algEquiv_eq_pow`, `Gal(M | K)` is a `p`-group, and `exists_le_finrank_eq_of_card_eq_pow` gives the field `E` inside `K(y)`. -/
theorem exists_finrank_eq_of_isSeparable {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hH : T3AxSenTate.IsHenselianIn K) {y : Ω} (hy : IsSeparable K y) (hyK : y ∉ K) :
    ∃ E : IntermediateField K Ω, E ≤ IntermediateField.adjoin K {y} ∧ finrank K E = p := by
  classical
  have hyi : IsIntegral K y := hy.isIntegral
  set M : IntermediateField K Ω := IntermediateField.adjoin K ((minpoly K y).rootSet Ω) with hM
  have : (minpoly K y).IsSplittingField K M :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K M := Polynomial.IsSplittingField.finiteDimensional M (minpoly K y)
  have : IsGalois K M := IsGalois.of_separable_splitting_field hy
  obtain ⟨m, hm⟩ := exists_card_algEquiv_eq_pow p (K := K) (M := M) fun z hz => by
    have hmin : minpoly K (z : Ω) = minpoly K z := minpoly.algHom_eq M.val Subtype.val_injective z
    have hzK : (z : Ω) ∈ K := mem_of_not_dvd_natDegree hK hH
      ((IsIntegral.of_finite K z).map M.val) (hmin ▸ hz)
    exact IntermediateField.mem_bot.2 ⟨⟨_, hzK⟩, Subtype.ext rfl⟩
  have hyM : y ∈ M :=
    IntermediateField.subset_adjoin K _ (mem_rootSet.2 ⟨minpoly.ne_zero hyi, minpoly.aeval K y⟩)
  set E₀ : IntermediateField K M := IntermediateField.adjoin K {(⟨y, hyM⟩ : M)} with hE₀
  have hE₀1 : finrank K E₀ ≠ 1 := by
    intro h
    rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff,
      IntermediateField.mem_bot] at h
    obtain ⟨a, ha⟩ := h
    have : (a : Ω) = y := congrArg Subtype.val ha
    exact hyK (this ▸ a.2)
  obtain ⟨E₁, hE₁E₀, hE₁p⟩ := exists_le_finrank_eq_of_card_eq_pow p hm E₀ hE₀1
  have hmap : E₀.map M.val = IntermediateField.adjoin K {y} := by
    rw [hE₀, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  refine ⟨E₁.map M.val, fun w hw => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hw
    rw [← hmap]
    exact (IntermediateField.mem_map _).2 ⟨z, hE₁E₀ hz, rfl⟩
  · rw [← hE₁p]
    exact (IntermediateField.equivMap E₁ M.val).toLinearEquiv.finrank_eq.symm

/-- **A step of degree `p` inside `K(x)`** (Volume 9, Corollary 7.13.15 of the handbook, and Corollary 1.2 (ii) of the route C report). Let `K` be tame-closed, and let conjugate elements over `K` have the same value. Let `x ∉ K` be integral over `K`. Then there is a field `E ⊆ K(x)` with `[E : K] = p`.

Let `n` be the least number such that `x ^ (p ^ n)` is separable over `K`. If `x ^ (p ^ n) ∉ K`, then `exists_finrank_eq_of_isSeparable` gives `E`. Otherwise `y = x ^ (p ^ (n - 1))` is not in `K` and `y ^ p ∈ K`, and `E = K(y)`. -/
theorem exists_le_adjoin_finrank_eq {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {x : Ω} (hx : IsIntegral K x) (hxK : x ∉ K) :
    ∃ E : IntermediateField K Ω, E ≤ IntermediateField.adjoin K {x} ∧ finrank K E = p := by
  classical
  have hex := exists_isSeparable_pow p hx
  have hmem : ∀ j : ℕ, x ^ p ^ j ∈ IntermediateField.adjoin K {x} := fun j =>
    pow_mem (IntermediateField.mem_adjoin_simple_self K x) _
  have hsep : IsSeparable K (x ^ p ^ Nat.find hex) := Nat.find_spec hex
  by_cases hz : x ^ p ^ Nat.find hex ∈ K
  · have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, pow_zero, pow_one] at hz
      exact hxK hz
    have hyp : (x ^ p ^ (Nat.find hex - 1)) ^ p = x ^ p ^ Nat.find hex := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    have hyK : x ^ p ^ (Nat.find hex - 1) ∉ K := by
      intro hy
      have h : IsSeparable K (algebraMap K Ω ⟨_, hy⟩) := isSeparable_algebraMap _
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos) h
    exact ⟨_, IntermediateField.adjoin_simple_le_iff.2 (hmem _),
      finrank_adjoin_eq_of_pow_mem p hyK (hyp ▸ hz)⟩
  · obtain ⟨E, hE, hEp⟩ := exists_finrank_eq_of_isSeparable hK hH hsep hz
    exact ⟨E, hE.trans (IntermediateField.adjoin_simple_le_iff.2 (hmem _)), hEp⟩

/-- **A step of degree `p` between subfields** (Volume 9, Corollary 7.13.15 of the handbook, the first step of the tower). Let `K` be tame-closed, and let conjugate elements over `K` have the same value. Let `E ⊇ K` be a field such that each element of `E` is integral over `K`, and `E ≠ K`. Then there is a field `E₁` with `K ⊆ E₁ ⊆ E` and `[E₁ : K] = p`. -/
theorem exists_le_relfinrank_eq {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {E : Subfield Ω} (hKE : K ≤ E) (hE : ∀ x ∈ E, IsIntegral K x) (hEK : ¬ E ≤ K) :
    ∃ E₁ : Subfield Ω, K ≤ E₁ ∧ E₁ ≤ E ∧ Subfield.relfinrank K E₁ = p := by
  obtain ⟨x, hxE, hxK⟩ := IsConcreteLE.not_le_iff_exists.1 hEK
  obtain ⟨E', hE', hE'p⟩ := exists_le_adjoin_finrank_eq hK hH (hE x hxE) hxK
  have hKE' : K ≤ E'.toSubfield := fun a ha => E'.algebraMap_mem ⟨a, ha⟩
  have hxE' : IntermediateField.adjoin K {x} ≤ Subfield.extendScalars hKE :=
    IntermediateField.adjoin_simple_le_iff.2 hxE
  refine ⟨E'.toSubfield, hKE', fun z hz => hxE' (hE' hz), ?_⟩
  have h : Subfield.extendScalars hKE' = E' := IntermediateField.ext fun _ => Iff.rfl
  rw [Subfield.relfinrank_eq_finrank_of_le hKE', h]
  exact hE'p

/-- **The degree of a finite extension is a power of `p`** (Volume 9, Corollary 7.13.15 of the handbook, and Corollary 1.2 (ii) of the route C report). Let `K` be tame-closed, and let conjugate elements over `K` have the same value. Let `E ⊇ K` be finite over `K`. Then `[E : K] = p ^ n` for some `n`.

The proof is an induction on the degree. A field `E₁` with `[E₁ : K] = p` from `exists_le_relfinrank_eq` is tame-closed by `isTameClosed_of_isIntegral`, and `[E : E₁] < [E : K]`. -/
theorem exists_relfinrank_eq_pow {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) (hH : T3AxSenTate.IsHenselianIn K)
    {E : Subfield Ω} (hKE : K ≤ E) (hfin : Subfield.relfinrank K E ≠ 0) :
    ∃ n : ℕ, Subfield.relfinrank K E = p ^ n := by
  obtain ⟨N, hN⟩ : ∃ N, Subfield.relfinrank K E = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing K with
  | _ N ih =>
    by_cases hEK : E ≤ K
    · exact ⟨0, by rw [pow_zero]; exact Subfield.relfinrank_eq_one_iff.2 hEK⟩
    have hint : ∀ x ∈ E, IsIntegral K x := by
      rw [Subfield.relfinrank_eq_finrank_of_le hKE] at hfin
      have : FiniteDimensional K (Subfield.extendScalars hKE) :=
        Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
      intro x hx
      exact (IsIntegral.of_finite K (⟨x, hx⟩ : Subfield.extendScalars hKE)).map
        (IntermediateField.val _)
    obtain ⟨E₁, hKE₁, hE₁E, hp₁⟩ := exists_le_relfinrank_eq hK hH hKE hint hEK
    have hmul := Subfield.relfinrank_mul_relfinrank hKE₁ hE₁E
    rw [hp₁, hN] at hmul
    have hint₁ : ∀ x ∈ E₁, IsIntegral K x := fun x hx => hint x (hE₁E hx)
    have hK₁ := isTameClosed_of_isIntegral hK hH hKE₁ hint₁
    have hH₁ := isHenselianIn_of_isIntegral hH hKE₁ hint₁
    have hne : Subfield.relfinrank E₁ E ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      exact hfin (hN.trans hmul.symm)
    have hlt : Subfield.relfinrank E₁ E < N := by
      rw [← hmul]
      exact lt_mul_left (Nat.pos_of_ne_zero hne) hp.out.one_lt
    obtain ⟨m, hm⟩ := ih _ hlt hK₁ hH₁ hE₁E hne rfl
    exact ⟨m + 1, by rw [hN, ← hmul, hm, pow_succ, mul_comm]⟩

end Steps

end T3TameClosedField

end Singularity
