/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3TameClosureDescent
import Singularity.Valuation.T3TameClosedField
import Singularity.Valuation.T3TypeFourSplit

/-!
# The closure of the tame closure is tame-closed, and `K_m` is of type 4

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, chain B. It proves the two claims that `T3TameClosureDescent.exists_kummer_generator` and `T3TameClosureDescent.exists_generator` take as the hypotheses `htame` and `htype`. The handbook text is Volume 9, Section 7.13, Lemma 7.13.32, part 1, and Lemma 7.13.33, part 3.

The fields are subfields of one algebraically closed complete valued field `Ω` of characteristic `p` with values in `ℝ≥0`. The base `k` is a closed subfield with a valuation that is not trivial on `k`, with an algebraically closed residue field (`ResidueAlgClosed`), and perfect. The field `k_t` is the tame closure `T3TameClosureDescent.tameClosure p k`, `k_m` is its closure, and `K_m` is the closure of `K ⊔ k_t`.

## Main results

* `Singularity.T3TameClosureType.exists_valuation_pow_eq`: if conjugates over `k` have the same value, then each element `α` that is algebraic over `k` has `v(α) ^ d = v(a)` for some `d > 0` and `a ∈ k`. So the value group of `k^a` is torsion over the value group of `k`.
* `Singularity.T3TameClosureType.exists_mem_tameClosure_valuation_eq`: Lemma 7.13.32, part 1, the value group. If `k` is perfect and `v(x) ^ d = v(a)` with `a ∈ k`, then some `β ∈ k_t` has `v(β) = v(x)`.
* `Singularity.T3TameClosureType.isTameClosed_closure`: Lemma 7.13.32, part 1, the first claim. The field `k_m` is tame-closed. This is the hypothesis `htame`.
* `Singularity.T3TameClosureType.exists_isAlgebraic_valuation_sub_lt`: an element that is integral over a field `K` is approximated by elements algebraic over `k`, if `K` is approximated by them and conjugates over `K` have the same value.
* `Singularity.T3TameClosureType.isAlgApprox_sup` and `isAlgApprox_closure`: Lemma 7.13.33, part 3, the first claim. If `K` is approximated by the algebraic closure of `k`, then so are `K ⊔ M` for a Kummer field `M` and `K_m`.
* `Singularity.T3TameClosureType.isOneDimTypeFour_closure`: Lemma 7.13.33, part 3. If `K` is closed and one-dimensional of type 4 over `k`, then `K_m` is one-dimensional of type 4 over `k_m`. This is the hypothesis `htype`.
* `Singularity.T3TameClosureType.tameClosedStatement_holds` and `tameTypeFourStatement_holds`: the named statements `T3TypeFourSplit.TameClosedStatement p` and `T3TypeFourSplit.TameTypeFourStatement p` hold.
* `Singularity.T3TameClosureType.temkinTypeFourSplit_of_three_parts` and `temkinSplitDiscOver_of_three_parts`: `T3TypeFourSplit.temkinTypeFourSplit_of_parts` and `temkinSplitDiscOver_of_parts` without `htame` and `htype`. The remaining named hypotheses are `hreg`, `hA` and `hdesc`.
* `Singularity.T3TameClosureType.exists_kummer_generator_of_isOneDimTypeFour` and `exists_generator_of_isOneDimTypeFour`: `T3TameClosureDescent.exists_kummer_generator` and `exists_generator` with `htame` and `htype` proved. The hypothesis `htype` is replaced by the hypothesis that `K` is one-dimensional of type 4 over `k`, which is part of the data (D) of the handbook.

## The proof

For Lemma 7.13.32, part 1, let `x ≠ 0` be algebraic over `k_m`. By Lemma 7.13.32, part 2 (`T3TameClosureDescent.isLimit_of_isAlgebraic_closure`), some `α` that is algebraic over `k` has `v(x - α) < v(x)`, so `v(α) = v(x)`. The field `k` is closed, so conjugates over `k` have the same value, and the constant coefficient `a` of the minimal polynomial of `α` has `v(a) = v(α) ^ d`. Write `d = p ^ e m` with `p ∤ m`. The field `k` is perfect, so `a = b ^ (p ^ e)` with `b ∈ k`, and a root `β` of `X ^ m - b` lies in the Kummer field `k(β)`. Then `v(β) = v(x)`. The element `y = x / β` has the value `1` and is algebraic over `k_m`. Again some `γ` that is algebraic over `k` has `v(y - γ) < 1`, and the residue field of `k` is algebraically closed, so some `c ∈ k` has `v(γ - c) < 1`. Then `v(x - β c) = v(β) v(y - c) < v(x)`. The handbook argues with the value group `ℚ Γ_k` and the residue field of `k_m`. The proof here uses the same facts in the form of approximations.

For Lemma 7.13.33, part 3, the first claim, let `y ≠ 0` be integral over `K`, with the minimal polynomial `g` of degree `n`, and put `r = v(y)`. The field `K` is closed, so all roots of `g` have the value `r`, and the coefficients of `g` satisfy `v(g_l) r ^ l ≤ r ^ n`. Each nonzero coefficient `g_l` has an element `c_l` algebraic over `k` with `v(g_l - c_l) < v(g_l)`. The monic polynomial `X ^ n + Σ c_l X ^ l` has coefficients algebraic over `k`, and its value at `y` is less than `r ^ n`. So it has a root `γ` with `v(y - γ) < r`, and `γ` is algebraic over `k`. This is the argument of `T3TameClosedField.isTameClosed_of_isAlgApprox`, with algebraic elements in place of elements of a tame-closed field. The elements of `K ⊔ M` are integral over `K`, because `K ⊔ M` has a finite degree over `K`, and each element of `K_m` is near an element of some `K ⊔ M`. In the handbook this is the computation with the value groups and the residue fields of `K_M`.

For the second claim, let `z` and `G` be as in `IsOneDimTypeFour` for `K` over `k`, and let `F` be the closure of `k_m(z)`. The field `E = F(G)` has a finite degree over the closed field `F`, so it is closed (`T3TameClosureDescent.isClosed_of_finiteDimensional`, which is (F1)). It contains `K` and `k_t`, so it contains `K_m`. The element `z` is not a limit of elements algebraic over `k_m`, because these are limits of elements algebraic over `k`.

## The scope

* The file proves `htame` and `htype` of `T3TameClosureDescent.exists_kummer_generator`. The other hypotheses `hreg` (Lemma 7.13.33, part 1, box K2), `hA` (Theorem A, chain A) and `hdesc` (Theorem 7.4.41, box K2) stay as hypotheses of the corollaries, and of `temkinTypeFourSplit_of_three_parts`.
* The corollaries ask that `K` is one-dimensional of type 4 over `k` (`IsOneDimTypeFour`). This is part of the data (D) of the handbook before Definition 7.13.30. The theorems of `T3TameClosureDescent` do not ask it, because there the type 4 property of `K_m` is the hypothesis `htype`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.13: the data (D), Lemma 7.13.32, parts 1 and 2, and Lemma 7.13.33, part 3.
* The route C report, Part 3, Section 4: Lemmas 4.2 and 4.3.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), arXiv:0804.1554, Section 3.2, Step 1 of the proof of Theorem 3.2.3.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField Module

namespace Singularity

namespace T3TameClosureType

open T3QuotedInputs T3PDegreeAtMostM T3OrthogonalPerturb T3TameClosureDescent

/-! ### The value group of `k_t` -/

section Values

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]

/-- **The value of an algebraic element is torsion** (Lemma 7.13.32, part 1, with (F4)). Let conjugates over `k` have the same value, and let `α` be algebraic over `k`. Then `v(α) ^ d = v(a)` for some `d > 0` and `a ∈ k`. The roots of the minimal polynomial of `α` all have the value of `α`, and their product is the constant coefficient up to sign. -/
theorem exists_valuation_pow_eq {k : Subfield Ω} (hH : T3AxSenTate.IsHenselianIn k) {α : Ω}
    (hα : IsAlgebraic k α) : ∃ d : ℕ, 0 < d ∧ ∃ a ∈ k, Valued.v α ^ d = Valued.v a := by
  have hint : IsIntegral k α := hα.isIntegral
  set f := minpoly k α with hf
  have hmon : (f.map (algebraMap k Ω)).Monic := (minpoly.monic hint).map _
  have hspl : (f.map (algebraMap k Ω)).Splits := IsAlgClosed.splits _
  have hcard : Multiset.card (f.map (algebraMap k Ω)).roots = f.natDegree := by
    rw [splits_iff_card_roots.1 hspl, natDegree_map]
  have hprod : Valued.v (f.map (algebraMap k Ω)).roots.prod = Valued.v α ^ f.natDegree := by
    rw [map_multiset_prod, Multiset.map_congr rfl (g := fun _ => Valued.v α) fun r hr =>
      hH α r hint (isConjRoot_of_aeval_eq_zero hint (mem_aroots.1 hr).2), Multiset.map_const',
      Multiset.prod_replicate, hcard]
  refine ⟨f.natDegree, minpoly.natDegree_pos hint, algebraMap k Ω (f.coeff 0), (f.coeff 0).2, ?_⟩
  have h1 := hspl.coeff_zero_eq_prod_roots_of_monic hmon
  rw [coeff_map] at h1
  rw [h1, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, hprod]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- In a perfect field each element has a `p ^ e`-th root. -/
theorem exists_pow_pow_eq (p : ℕ) {k : Subfield Ω} (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (e : ℕ) :
    ∀ a ∈ k, ∃ b ∈ k, b ^ p ^ e = a := by
  induction e with
  | zero => exact fun a ha => ⟨a, ha, by rw [pow_zero, pow_one]⟩
  | succ e ih =>
    intro a ha
    obtain ⟨b, hb, rfl⟩ := ih a ha
    obtain ⟨c, hc, rfl⟩ := hkp b hb
    exact ⟨c, hc, by rw [← pow_mul, pow_succ']⟩

/-- **The value group of `k_t` is divisible** (Lemma 7.13.32, part 1, the value group). Let `k` be perfect, `x ≠ 0`, and `v(x) ^ d = v(a)` with `d > 0` and `a ∈ k`. Then some nonzero `β ∈ k_t` has `v(β) = v(x)`. Write `d = p ^ e m` with `p ∤ m`, take `b ∈ k` with `b ^ (p ^ e) = a`, and let `β` be a root of `X ^ m - b`. Then `k(β)` is a Kummer field. -/
theorem exists_mem_tameClosure_valuation_eq (p : ℕ) [hp : Fact p.Prime] {k : Subfield Ω}
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) {x : Ω} (hx0 : x ≠ 0) {d : ℕ} (hd : 0 < d) {a : Ω}
    (ha : a ∈ k) (hxa : Valued.v x ^ d = Valued.v a) :
    ∃ β ∈ tameClosure p k, β ≠ 0 ∧ Valued.v β = Valued.v x := by
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.out.ne_one
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd; exact lt_irrefl 0 hd
  obtain ⟨b, hb, rfl⟩ := exists_pow_pow_eq p hkp e a ha
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq b hm
  have hvx0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero), map_zero] at hxa
    exact pow_ne_zero _ hvx0 hxa
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hβ
    exact hb0 hβ.symm
  have hK : IsKummerField p k (Subfield.closure ((k : Set Ω) ∪ (({β} : Finset Ω) : Set Ω))) :=
    ⟨m, {β}, hm, (Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm, fun α hα => by
      rw [Finset.mem_singleton.1 hα]
      refine ⟨hβ0, ?_⟩
      rw [hβ]
      exact hb, rfl⟩
  refine ⟨β, le_tameClosure_of_isKummerField hK
    (Subfield.subset_closure (Or.inr (by simp))), hβ0, ?_⟩
  have h1 : Valued.v β ^ (p ^ e * m) = Valued.v x ^ (p ^ e * m) := by
    rw [hxa, map_pow, ← hβ, map_pow, ← pow_mul, mul_comm m]
  exact (pow_left_inj₀ zero_le zero_le
    (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hm.ne')).1 h1

variable [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **`k_m` is tame-closed** (Lemma 7.13.32, part 1, the first claim). Let `k` be a perfect base with an algebraically closed residue field. Then the closure `k_m` of the tame closure `k_t` is tame-closed: each nonzero `x` that is algebraic over `k_m` has some `c ∈ k_m` with `v(x - c) < v(x)`. This is the hypothesis `htame` of `T3TameClosureDescent.exists_kummer_generator`. -/
theorem isTameClosed_closure (p : ℕ) [Fact p.Prime] {k : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) :
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  set km := (tameClosure p k).topologicalClosure with hkm
  have hlim : ∀ b ∈ km,
      IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} b :=
    fun b hb => isLimit_of_mem_closure_tameClosure hb
  rw [T3TameClosedField.isTameClosed_iff]
  intro x hx hx0
  -- An element `α` algebraic over `k` with the value of `x`.
  obtain ⟨α, hα, hxα⟩ := isLimit_of_isAlgebraic_closure hlim hx x hx0
  have hxα' : Valued.v (x - α) < Valued.v x := he.lt_iff_lt.2 hxα
  have hvα : Valued.v α = Valued.v x :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvα
    exact hx0 ((Valuation.zero_iff _).1 hvα.symm)
  -- An element `β` of `k_t` with the value of `x`.
  obtain ⟨d, hd, a, ha, hda⟩ :=
    exists_valuation_pow_eq (T3ClosurePDegree.isHenselianIn_of_isClosed hkc hkv) hα
  obtain ⟨β, hβ, hβ0, hvβ⟩ := exists_mem_tameClosure_valuation_eq p hkp hα0 hd ha hda
  have hβkm : β ∈ km := Subfield.le_topologicalClosure _ hβ
  -- The quotient `y = x / β` has the value `1`.
  set y := x / β with hy
  have hvy : Valued.v y = 1 := by
    rw [hy, map_div₀, hvβ, hvα, div_self ((Valuation.ne_zero_iff _).2 hx0)]
  have hya : IsAlgebraic km y := by
    have h := div_mem (mem_algebraicClosure_iff.2 hx)
      ((algebraicClosure km Ω).algebraMap_mem ⟨β, hβkm⟩)
    exact mem_algebraicClosure_iff.1 h
  obtain ⟨γ, hγ, hyγ⟩ := isLimit_of_isAlgebraic_closure hlim hya 1 one_ne_zero
  have hyγ' : Valued.v (y - γ) < 1 := by
    have h : Valued.v (y - γ) < Valued.v (1 : Ω) := he.lt_iff_lt.2 hyγ
    rwa [map_one] at h
  have hvγ : Valued.v γ = 1 := by
    rw [← hvy]
    exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hvy]; exact hyγ')
  -- The residue field of `k` is algebraically closed.
  have hγ1 : (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation γ ≤ 1 := by
    have h := he.le_iff_le.1 (show Valued.v γ ≤ Valued.v (1 : Ω) by rw [hvγ, map_one])
    rwa [map_one] at h
  obtain ⟨c, hc, hγc⟩ := hres γ hγ hγ1
  have hγc' : Valued.v (γ - c) < 1 := by
    have h : Valued.v (γ - c) < Valued.v (1 : Ω) := he.lt_iff_lt.2 (by rwa [map_one])
    rwa [map_one] at h
  have hyc : Valued.v (y - c) < 1 := by
    have e : y - c = (y - γ) + (γ - c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hyγ' hγc'
  refine ⟨β * c, Subfield.le_topologicalClosure _
    (mul_mem hβ (le_tameClosure_of_isKummerField (isKummerField_self p k) hc)), ?_⟩
  have e : x - β * c = β * (y - c) := by
    rw [hy]
    field_simp
  rw [e, map_mul, hvβ, hvα]
  calc Valued.v x * Valued.v (y - c) < Valued.v x * 1 :=
        mul_lt_mul_of_pos_left hyc (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx0))
    _ = Valued.v x := mul_one _

end Values

/-! ### `K_m` is immediate over `k_m` -/

section Approx

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **An integral element is approximated** (Lemma 7.13.33, part 3, the key step). Let `K` be approximated by the algebraic closure of `k`, and let conjugates over `K` have the same value. Let `x ≠ 0` be integral over `K`. Then some `α` that is algebraic over `k` has `v(x - α) < v(x)`. The coefficients of the minimal polynomial of `x` over `K` are approximated by elements algebraic over `k`, and a root of the new polynomial is near `x`. -/
theorem exists_isAlgebraic_valuation_sub_lt {k K : Subfield Ω}
    (hK : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K)
    (hH : T3AxSenTate.IsHenselianIn K) {x : Ω} (hx : IsIntegral K x) (hx0 : x ≠ 0) :
    ∃ α : Ω, IsAlgebraic k α ∧ Valued.v (x - α) < Valued.v x := by
  classical
  set A := (algebraicClosure k Ω).toSubfield with hA
  set g := minpoly K x with hg
  set n := g.natDegree with hn
  set r := Valued.v x with hr
  have hr0 : r ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hrpos : 0 < r := pos_iff_ne_zero.2 hr0
  have hgm : g.Monic := minpoly.monic hx
  set gm := g.map (algebraMap K Ω) with hgmdef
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
  have hcoef : ∀ l, Valued.v (algebraMap K Ω (g.coeff l)) * r ^ l ≤ r ^ n := fun l => by
    have h := T3OneVariableBound.valuation_coeff_taylor_mul_le
      (w := (Valued.v : Valuation Ω ℝ≥0)) (ε := r) (f := gm) (ζ := 0)
      (fun a ha => by rw [zero_sub, Valuation.map_neg, hroot a ha]) l
    rwa [taylor_zero, heval0, coeff_map] at h
  have hchoose : ∀ l : ℕ, ∃ c : A,
      Valued.v (algebraMap A Ω c - algebraMap K Ω (g.coeff l)) * r ^ l < r ^ n := by
    intro l
    by_cases hb : algebraMap K Ω (g.coeff l) = 0
    · refine ⟨0, ?_⟩
      rw [hb, map_zero, sub_zero, map_zero, zero_mul]
      exact pow_pos hrpos n
    · obtain ⟨α, hα, hlt⟩ := T3TameClosedField.isAlgApprox_iff.1 hK _ (g.coeff l).2 hb
      have hαA : α ∈ A := mem_algebraicClosure_iff.2 hα
      refine ⟨⟨α, hαA⟩, ?_⟩
      calc Valued.v (algebraMap A Ω ⟨α, hαA⟩ - algebraMap K Ω (g.coeff l)) * r ^ l
          = Valued.v (algebraMap K Ω (g.coeff l) - α) * r ^ l := by
            rw [Valuation.map_sub_swap]
            rfl
        _ < Valued.v (algebraMap K Ω (g.coeff l)) * r ^ l :=
            mul_lt_mul_of_pos_right hlt (pow_pos hrpos l)
        _ ≤ r ^ n := hcoef l
  choose c hc using hchoose
  set G : A[X] := X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i with hG
  have hGdeg : (∑ i ∈ Finset.range n, C (c i) * X ^ i).degree < (n : WithBot ℕ) := by
    have := degree_sum_fin_lt (fun i : Fin n => c i)
    rwa [Fin.sum_univ_eq_sum_range (fun i => C (c i) * X ^ i) n] at this
  have hGm : G.Monic := monic_X_pow_add hGdeg
  have hGn : G.natDegree = n := by
    rw [hG, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hgx : x ^ n + ∑ i ∈ Finset.range n, algebraMap K Ω (g.coeff i) * x ^ i = 0 := by
    have h := minpoly.aeval K x
    rw [← hg, hgm.as_sum] at h
    simpa only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] using h
  have hGx : aeval x G =
      ∑ i ∈ Finset.range n, (algebraMap A Ω (c i) - algebraMap K Ω (g.coeff i)) * x ^ i := by
    have h : aeval x G = x ^ n + ∑ i ∈ Finset.range n, algebraMap A Ω (c i) * x ^ i := by
      simp only [hG, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rw [h, Finset.sum_congr rfl fun i _ => sub_mul _ _ _, Finset.sum_sub_distrib]
    linear_combination hgx
  have hlt : Valued.v (aeval x G) < r ^ n := by
    rw [hGx]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hr0) fun i _ => ?_
    rw [map_mul, map_pow]
    exact hc i
  set Gm := G.map (algebraMap A Ω) with hGmdef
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
  have hγa : IsAlgebraic A γ := ⟨G, hGm.ne_zero, by
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots hγ⟩
  exact ⟨γ, ((isAlgebraic_toSubfield_iff _).1 hγa).restrictScalars k, hxγ⟩

/-- **`K_M` is immediate over `k`** (Lemma 7.13.33, part 3, for `K_M`). Let `k` be a base with an algebraically closed residue field, `K ⊇ k` closed and approximated by the algebraic closure of `k`, and `M` a Kummer field over `k`. Then `K ⊔ M` is approximated by the algebraic closure of `k`. The field `K ⊔ M` has a finite degree over `K`, so its elements are integral over `K`, and `K` is closed, so conjugates over `K` have the same value. -/
theorem isAlgApprox_sup (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K M : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) (hkK : k ≤ K)
    (hKc : IsClosed (K : Set Ω)) (hK : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K)
    (hM : IsKummerField p k M) :
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k (K ⊔ M) := by
  rw [T3TameClosedField.isAlgApprox_iff]
  intro y hy hy0
  obtain ⟨hfd, -⟩ := finiteDimensional_of_isKummerField p hkc hkv hres hkK hM
    (le_sup_left : K ≤ K ⊔ M) rfl
  have := hfd
  have hint : IsIntegral K y :=
    (IsIntegral.of_finite K
      (⟨y, hy⟩ : Subfield.extendScalars (le_sup_left : K ≤ K ⊔ M))).algebraMap
  exact exists_isAlgebraic_valuation_sub_lt hK
    (T3ClosurePDegree.isHenselianIn_of_isClosed hKc (hkv.imp fun _ hx => ⟨hkK hx.1, hx.2⟩))
    hint hy0

/-- **`K_m` is immediate over `k_m`** (Lemma 7.13.33, part 3, the first claim). Under the hypotheses of `isAlgApprox_sup`, the field `K_m` is approximated by the algebraic closure of `k_m`. An element of `K_m` is near an element of some `K ⊔ M`, which is near an element algebraic over `k`. -/
theorem isAlgApprox_closure (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k) (hkK : k ≤ K)
    (hKc : IsClosed (K : Set Ω)) (hK : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K) :
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring (tameClosure p k).topologicalClosure
      (K ⊔ tameClosure p k).topologicalClosure := by
  have hkkm : k ≤ (tameClosure p k).topologicalClosure := fun x hx =>
    Subfield.le_topologicalClosure _ (le_tameClosure_of_isKummerField (isKummerField_self p k) hx)
  rw [T3TameClosedField.isAlgApprox_iff]
  intro x hx hx0
  have hx' : x ∈ closure ((K ⊔ tameClosure p k : Subfield Ω) : Set Ω) := hx
  obtain ⟨y, hy, hxy⟩ := mem_closure_iff_valuation.1 hx' (Valued.v x)
    (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx0))
  have hvy : Valued.v y = Valued.v x :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvy
    exact hx0 ((Valuation.zero_iff _).1 hvy.symm)
  obtain ⟨M, hM, hyM⟩ := exists_mem_sup hy
  obtain ⟨α, hα, hyα⟩ := T3TameClosedField.isAlgApprox_iff.1
    (isAlgApprox_sup p hkc hkv hres hkK hKc hK hM) y hyM hy0
  refine ⟨α, isAlgebraic_of_le hkkm hα, ?_⟩
  have e : x - α = (x - y) + (y - α) := by ring
  rw [e]
  refine Valuation.map_add_lt _ hxy ?_
  rw [← hvy]
  exact hyα

end Approx

/-! ### `K_m` is one-dimensional of type 4 over `k_m` -/

section TypeFour

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

omit [CompleteSpace Ω] in
/-- **The distance to `k_m^a`** (Lemma 7.13.32, part 2). An element that is not a limit of elements algebraic over `k` is not a limit of elements algebraic over `k_m`. -/
theorem not_isLimit_closure {p : ℕ} {k : Subfield Ω} {z : Ω}
    (hz : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} z) :
    ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      {x | IsAlgebraic (tameClosure p k).topologicalClosure x} z := by
  intro h
  apply hz
  rw [T3BaseChangeHR.isLimit_iff_mem_closure] at h ⊢
  refine closure_minimal (fun a ha => T3BaseChangeHR.isLimit_iff_mem_closure.1 ?_) isClosed_closure h
  exact isLimit_of_isAlgebraic_closure (fun b hb => isLimit_of_mem_closure_tameClosure hb) ha

/-- **`K_m` is one-dimensional of type 4 over `k_m`** (Lemma 7.13.33, part 3). Let `k` be a base with an algebraically closed residue field, and let `K` be closed and one-dimensional of type 4 over `k`. Then `K_m` is one-dimensional of type 4 over `k_m`. This is the hypothesis `htype` of `T3TameClosureDescent.exists_kummer_generator`.

Let `z` and `G` be as in `IsOneDimTypeFour` for `K` over `k`, and let `F` be the closure of `k_m(z)`. The field `F(G)` has a finite degree over `F`, so it is closed. It contains `K` and `k_t`, so it contains `K_m`. The element `z` is not a limit of elements algebraic over `k_m` by `not_isLimit_closure`, and `K_m` is immediate over `k_m` by `isAlgApprox_closure`. -/
theorem isOneDimTypeFour_closure (p : ℕ) [Fact p.Prime] [CharP Ω p] {k K : Subfield Ω}
    (hkc : IsClosed (k : Set Ω)) (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hKc : IsClosed (K : Set Ω))
    (hK : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K) :
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (tameClosure p k).topologicalClosure (K ⊔ tameClosure p k).topologicalClosure := by
  set kt := tameClosure p k with hkt
  set km := kt.topologicalClosure with hkm
  set Km := (K ⊔ kt).topologicalClosure with hKm
  have hkkm : k ≤ km := fun x hx =>
    Subfield.le_topologicalClosure _ (le_tameClosure_of_isKummerField (isKummerField_self p k) hx)
  have hKKm : K ≤ Km := le_sup_left.trans (Subfield.le_topologicalClosure _)
  have hkmKm : km ≤ Km := Subfield.topologicalClosure_minimal _
    (le_sup_right.trans (Subfield.le_topologicalClosure _)) (Subfield.isClosed_topologicalClosure _)
  obtain ⟨z, hzK, hz, G, hG, hGK⟩ := hK.coord
  set F := (Subfield.closure (insert z (km : Set Ω))).topologicalClosure with hF
  have hFeq : {x | IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (km : Set Ω))) x} = (F : Set Ω) :=
    Set.ext fun _ => T3BaseChangeHR.isLimit_iff_mem_closure
  have hmono : ∀ x, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) x →
      IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (km : Set Ω))) x := fun x hx =>
    hx.mono (Subfield.closure_mono (Set.insert_subset_insert (SetLike.coe_subset_coe.2 hkkm)))
  have hkmF : km ≤ F := fun x hx => Subfield.le_topologicalClosure _
    (Subfield.subset_closure (Set.mem_insert_of_mem _ hx))
  have hFc : IsClosed (F : Set Ω) := Subfield.isClosed_topologicalClosure _
  have hFv : ∃ x ∈ F, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 :=
    hkv.imp fun _ hx => ⟨hkmF (hkkm hx.1), hx.2⟩
  -- The field `E = F(G)` is closed.
  set E := Subfield.closure ((G : Set Ω) ∪ (F : Set Ω)) with hE
  have hFE : F ≤ E := fun x hx => Subfield.subset_closure (Or.inr hx)
  have hGint : ∀ g ∈ (G : Set Ω), IsIntegral F g := by
    intro g hg
    obtain ⟨-, f, hf0, hfc, hfg⟩ := hG g hg
    have hlift : f ∈ Polynomial.lifts (algebraMap F Ω) :=
      (Polynomial.lifts_iff_coeff_lifts f).2 fun i =>
        ⟨⟨f.coeff i, (Set.ext_iff.1 hFeq _).1 (hmono _ (hfc i))⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts f).1 hlift
    refine IsAlgebraic.isIntegral ⟨q, fun h => hf0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hq, hfg]
  have hEI : Subfield.extendScalars hFE = IntermediateField.adjoin F (G : Set Ω) := by
    refine le_antisymm (fun x hx => ?_)
      (IntermediateField.adjoin_le_iff.2 fun g hg => Subfield.subset_closure (Or.inl hg))
    refine (Subfield.closure_le (t := (IntermediateField.adjoin F (G : Set Ω)).toSubfield)).2 ?_
      ((Subfield.mem_extendScalars hFE).1 hx)
    rintro y (hy | hy)
    · exact IntermediateField.subset_adjoin F _ hy
    · exact (IntermediateField.adjoin F (G : Set Ω)).algebraMap_mem ⟨y, hy⟩
  have hfd : FiniteDimensional F (Subfield.extendScalars hFE) := by
    rw [hEI]
    exact IntermediateField.finiteDimensional_adjoin hGint
  have hEc : IsClosed (E : Set Ω) := isClosed_of_finiteDimensional hFE hFc hFv
  -- The field `E` contains `K_m`.
  have hKE : K ≤ E := fun y hy =>
    Subfield.closure_mono (Set.union_subset_union_right _ fun x hx =>
      (Set.ext_iff.1 hFeq x).1 (hmono x hx)) (hGK y hy)
  have hktE : kt ≤ E := fun x hx => hFE (hkmF (Subfield.le_topologicalClosure _ hx))
  have hKmE : Km ≤ E := Subfield.topologicalClosure_minimal _ (sup_le hKE hktE) hEc
  refine ⟨hkmKm, ⟨z, hKKm hzK, not_isLimit_closure hz, G, fun g hg => ?_, fun y hy => ?_⟩,
    isAlgApprox_closure p hkc hkv hres hK.le hKc hK.approx⟩
  · obtain ⟨hgK, f, hf0, hfc, hfg⟩ := hG g hg
    exact ⟨hKKm hgK, f, hf0, fun i => hmono _ (hfc i), hfg⟩
  · rw [hFeq]
    exact hKmE hy

end TypeFour

/-! ### Theorem B without `htame` and `htype` -/

section TheoremB

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **Theorem B, Steps 1 to 3, under the data (D)** (Theorem 7.13.35, Steps 1 to 3). Let `k` be a perfect base with an algebraically closed residue field, and let `K ⊇ k` be closed and one-dimensional of type 4 over `k`. Assume `hreg` (Lemma 7.13.33, part 1) and `hA` (Theorem A, Theorem 7.13.29), as in `T3TameClosureDescent.exists_kummer_generator`. Then there are a Kummer field `M` and `Y ∈ K ⊔ M` such that `K ⊔ M` is the closure of `M(Y)`. The hypotheses `htame` and `htype` of `exists_kummer_generator` are `isTameClosed_closure` and `isOneDimTypeFour_closure`. -/
theorem exists_kummer_generator_of_isOneDimTypeFour (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {k K : Subfield Ω} (hkc : IsClosed (k : Set Ω))
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hKc : IsClosed (K : Set Ω))
    (hK : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K)
    (hreg : ∀ M, IsKummerField p k M → ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M)
    (hA : ∀ k' L : Subfield Ω, IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      (∀ a ∈ k', ∃ b ∈ k', b ^ p = a) →
      IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert t (k' : Set Ω))) y) :
    ∃ M, IsKummerField p k M ∧ ∃ Y ∈ K ⊔ M, K ⊔ M = adjoinClosure M Y :=
  exists_kummer_generator p hkc hkv hres hkp hK.le hKc hreg hA
    (isTameClosed_closure p hkc hkv hres hkp) (isOneDimTypeFour_closure p hkc hkv hres hKc hK)

/-- **Theorem B under the data (D)** (Theorem 7.13.35). Under the hypotheses of `exists_kummer_generator_of_isOneDimTypeFour`, and with Step 4 (Theorem 7.4.41, box K2) as the hypothesis `hdesc` of `T3TameClosureDescent.exists_generator`, there is `T ∈ K` such that `K` is the closure of `k(T)`. -/
theorem exists_generator_of_isOneDimTypeFour (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {k K : Subfield Ω} (hkc : IsClosed (k : Set Ω))
    (hkv : ∃ x ∈ k, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hKc : IsClosed (K : Set Ω))
    (hK : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K)
    (hreg : ∀ M, IsKummerField p k M → ∀ x ∈ K ⊔ M, IsAlgebraic k x → x ∈ M)
    (hA : ∀ k' L : Subfield Ω, IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      (∀ a ∈ k', ∃ b ∈ k', b ^ p = a) →
      IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' →
      IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L →
      ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert t (k' : Set Ω))) y)
    (hdesc : ∀ M, IsKummerField p k M → ∀ Y ∈ K ⊔ M, K ⊔ M = adjoinClosure M Y →
      ∃ T ∈ K, K = adjoinClosure k T) :
    ∃ T ∈ K, K = adjoinClosure k T :=
  exists_generator p hkc hkv hres hkp hK.le hKc hreg hA
    (isTameClosed_closure p hkc hkv hres hkp) (isOneDimTypeFour_closure p hkc hkv hres hKc hK) hdesc

end TheoremB

/-! ### The named statements of Theorem C -/

section Statements

universe u

open T3TypeFourSplit

/-- **Lemma 7.13.32, part 1, the first claim, for each base** (Volume 9 of the handbook). This is `T3TypeFourSplit.TameClosedStatement p`, the hypothesis `htame` of `T3TypeFourSplit.temkinTypeFourSplit_of_parts`. It follows from `isTameClosed_closure`. -/
theorem tameClosedStatement_holds (p : ℕ) : TameClosedStatement.{u} p := by
  intro hp Ω _ _ _ _ _ _ k hkc hkp hkv hres
  have : Fact p.Prime := ⟨hp⟩
  exact isTameClosed_closure p hkc hkv hres hkp

/-- **Lemma 7.13.33, part 3, for each base and each field** (Volume 9 of the handbook). This is `T3TypeFourSplit.TameTypeFourStatement p`, the hypothesis `htype` of `T3TypeFourSplit.temkinTypeFourSplit_of_parts`. It follows from `isOneDimTypeFour_closure`. The hypothesis that `k` is algebraically closed in `K` is not used. -/
theorem tameTypeFourStatement_holds (p : ℕ) : TameTypeFourStatement.{u} p := by
  intro hp Ω _ _ _ _ _ _ k K hkc _ hkv hres hKc hK _
  have : Fact p.Prime := ⟨hp⟩
  exact isOneDimTypeFour_closure p hkc hkv hres hKc hK

/-- **The theorem of Temkin on fields of type 4 from three parts of Theorem B** (Volume 9, Theorem 7.13.36 of the handbook, [Tem13, Theorem 3.2.3] with an algebraically closed residue field). This is `T3TypeFourSplit.temkinTypeFourSplit_of_parts` with `htame` and `htype` proved by `tameClosedStatement_holds` and `tameTypeFourStatement_holds`. The remaining named hypotheses are `hreg` (Lemma 7.13.33, part 1), `hA` (Theorem A, Theorem 7.13.29) and `hdesc` (Theorem 7.4.41, part 1, in the Kummer case). -/
theorem temkinTypeFourSplit_of_three_parts {p : ℕ} (hreg : KummerRegularStatement.{u} p)
    (hA : TypeFourGeneratorStatement.{u} p) (hdesc : TameKummerDescentStatement.{u} p) :
    TemkinTypeFourSplit.{u} p :=
  temkinTypeFourSplit_of_parts hreg hA (tameClosedStatement_holds p)
    (tameTypeFourStatement_holds p) hdesc

/-- **The split disc from three parts of Theorem B** (Volume 9, Theorem 7.4.47, part 2, and Theorem 7.13.36 of the handbook). This is `T3TypeFourSplit.temkinSplitDiscOver_of_parts` with `htame` and `htype` proved. The remaining named hypotheses are `hreg`, `hA` and `hdesc`, as in `temkinTypeFourSplit_of_three_parts`. -/
theorem temkinSplitDiscOver_of_three_parts {p : ℕ} (hreg : KummerRegularStatement.{u} p)
    (hA : TypeFourGeneratorStatement.{u} p) (hdesc : TameKummerDescentStatement.{u} p) :
    TemkinSplitDiscOver.{u} p :=
  temkinSplitDiscOver_of_parts hreg hA (tameClosedStatement_holds p)
    (tameTypeFourStatement_holds p) hdesc

end Statements

end T3TameClosureType

end Singularity
