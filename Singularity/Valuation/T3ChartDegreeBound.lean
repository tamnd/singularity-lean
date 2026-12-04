/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3AdaptedChart
import Singularity.Valuation.T3SettingRF

/-!
# The degree bound of the adapted chart

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes gap G4 of the design note D12-assembly-plan.md. The chart of box D7 (`T3AdaptedChart.exists_adapted_chart_principal`, A9.7 and link L4 of the note A11) takes a degree bound on the derivation `D'`: `D'` maps each `f ∈ L_0[y]` to some `f' ∈ L_0[y]` with `deg f' ≤ deg f + C`, and the level `n` of the chart has `C < d_n`. The minor derivation of link L2 (`T3MinorDerivation.minorDerivation_apply_mem_adjoin`) only gives `D'(ζ_l) ∈ k[ζ]`. This file proves the degree bound from this, and chooses the level.

## Main results

* `T3ChartDegreeBound.exists_apply_C_of_mem_adjoin`: if `D'` maps the generators `s` of `L_0` to polynomials of degree at most `C`, then the same holds for each element of `L_0`.
* `T3ChartDegreeBound.exists_apply_of_mem_liftsRing`: if `D'` maps `y` and the elements of `L_0` to polynomials of degree at most `C`, then `D'` raises the degree of each `f ∈ L_0[y]` by at most `C`.
* `T3ChartDegreeBound.exists_degree_bound`: in Setting RF for `K_0 = k(x)` and `y = w`, a derivation `D'` with `D'(w), D'(x_i) ∈ k[w, x]` has the degree bound of box D7 for some `C`.
* `T3ChartDegreeBound.exists_degree_bound_of_range`: the same for a family `ζ` with the set of values `{w, x_1, ..., x_r}`, the form of `minorDerivation_apply_mem_adjoin`.
* `T3ChartDegreeBound.exists_level`: for an infinite admissible sequence and each `C`, the level `n = C` has `C < d_n` (Proposition 7.5.19, case (A)).

## The proof

`D'` is a derivation. So `D'(c_1 c_2) = c_1 D'(c_2) + c_2 D'(c_1)` and `D'(c^{-1}) = -c^{-2} D'(c)`, and multiplication by a constant `c ∈ L_0` does not raise the degree. For `f = ∑ c_i y^i` the term `D'(c_i y^i) = c_i i y^{i-1} D'(y) + y^i D'(c_i)` has degree at most `i + C`. An element of `k[w, x]` is `f(w)` for a polynomial `f ∈ L_0[y]`, so `D'(w)` and `D'(x_i)` give the bound `C` as the sum of the degrees.

## The scope

* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5: Proposition 7.5.19 and Proposition 7.5.27, with A9.7 of the research notes (Proposition 3.47.5 of Section 3.47); Section 6.7 uses the chart.
* The research notes on Target T3: A11 (links L2 and L4) and D12-assembly-plan.md (gap G4).
-/

open Polynomial

namespace Singularity

namespace T3ChartDegreeBound

open T3SettingRF T3RFKeyChain T2ChainM T3AdmissibleSequence T3KeyPolynomials

section General

variable {k K₀ E : Type*} [Field k] [CommRing K₀] [Algebra k K₀] [Field E] [Algebra k E]
  [Algebra K₀[X] E] [IsScalarTower k K₀[X] E] {L : Subalgebra k K₀} (D' : Derivation k E E)

omit [Algebra K₀[X] E] [IsScalarTower k K₀[X] E] in
/-- A constant `c ∈ L_0` lies in `L_0[y]`. -/
theorem C_mem_liftsRing {c : K₀} (hc : c ∈ L) : C c ∈ liftsRing L.toSubring.subtype :=
  (lifts_iff_liftsRing _ _).1 (C_mem_lifts L.toSubring.subtype ⟨c, hc⟩)

omit [Algebra K₀[X] E] [IsScalarTower k K₀[X] E] in
/-- The variable `y` lies in `L_0[y]`. -/
theorem X_mem_liftsRing : (X : K₀[X]) ∈ liftsRing L.toSubring.subtype :=
  (lifts_iff_liftsRing _ _).1 (X_mem_lifts _)

/-- **The bound on the constants.** Let the generators `s ∈ S` of `L_0` have `D'(s) = a(y)` with `a ∈ L_0[y]` of degree at most `C`. Then each `c ∈ k[S]` has the same property. -/
theorem exists_apply_C_of_mem_adjoin {S : Set K₀} (hSL : S ⊆ L) {C₀ : ℕ}
    (hS : ∀ s ∈ S, ∃ a ∈ liftsRing L.toSubring.subtype, a.natDegree ≤ C₀ ∧
      D' (algebraMap K₀[X] E (C s)) = algebraMap K₀[X] E a)
    {c : K₀} (hc : c ∈ Algebra.adjoin k S) :
    ∃ a ∈ liftsRing L.toSubring.subtype, a.natDegree ≤ C₀ ∧
      D' (algebraMap K₀[X] E (C c)) = algebraMap K₀[X] E a := by
  have hle : Algebra.adjoin k S ≤ L := Algebra.adjoin_le hSL
  induction hc using Algebra.adjoin_induction with
  | mem s hs => exact hS s hs
  | algebraMap r =>
    refine ⟨0, zero_mem _, by simp, ?_⟩
    have h : algebraMap K₀[X] E (C (algebraMap k K₀ r)) = algebraMap k E r := by
      rw [← Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rw [h, D'.map_algebraMap, map_zero]
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, had, hae⟩ := hx
    obtain ⟨b, hb, hbd, hbe⟩ := hy
    refine ⟨a + b, add_mem ha hb, (natDegree_add_le _ _).trans (max_le had hbd), ?_⟩
    rw [C_add, map_add, map_add, hae, hbe, map_add]
  | mul x y hx' hy' hx hy =>
    obtain ⟨a, ha, had, hae⟩ := hx
    obtain ⟨b, hb, hbd, hbe⟩ := hy
    refine ⟨C x * b + C y * a, add_mem (mul_mem (C_mem_liftsRing (hle hx')) hb)
      (mul_mem (C_mem_liftsRing (hle hy')) ha), (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hbd) ((natDegree_C_mul_le _ _).trans had)), ?_⟩
    rw [C_mul, map_mul, Derivation.leibniz, hae, hbe, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul]

omit [IsScalarTower k K₀[X] E] in
/-- **The degree bound** (gap G4). Let `D'(y) = a_0(y)` and `D'(c) = a_c(y)` for each `c ∈ L_0`, with `a_0, a_c ∈ L_0[y]` of degree at most `C`. Then `D'` maps each `f ∈ L_0[y]` to some `f' ∈ L_0[y]` with `deg f' ≤ deg f + C`. -/
theorem exists_apply_of_mem_liftsRing {C₀ : ℕ}
    (hX : ∃ a ∈ liftsRing L.toSubring.subtype, a.natDegree ≤ C₀ ∧
      D' (algebraMap K₀[X] E X) = algebraMap K₀[X] E a)
    (hc : ∀ c ∈ L, ∃ a ∈ liftsRing L.toSubring.subtype, a.natDegree ≤ C₀ ∧
      D' (algebraMap K₀[X] E (C c)) = algebraMap K₀[X] E a)
    {f : K₀[X]} (hf : f ∈ liftsRing L.toSubring.subtype) :
    ∃ f' ∈ liftsRing L.toSubring.subtype, f'.natDegree ≤ f.natDegree + C₀ ∧
      D' (algebraMap K₀[X] E f) = algebraMap K₀[X] E f' := by
  classical
  obtain ⟨a₀, ha₀, ha₀d, ha₀e⟩ := hX
  have hcoeff : ∀ n, f.coeff n ∈ L := by
    intro n
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((lifts_iff_liftsRing _ _).2 hf) n
    rw [← hy]
    exact y.2
  have hmon : ∀ i ≤ f.natDegree, ∃ g ∈ liftsRing L.toSubring.subtype,
      g.natDegree ≤ f.natDegree + C₀ ∧
        D' (algebraMap K₀[X] E (C (f.coeff i) * X ^ i)) = algebraMap K₀[X] E g := by
    intro i hi
    obtain ⟨a, ha, had, hae⟩ := hc _ (hcoeff i)
    refine ⟨C (f.coeff i) * ((i : K₀[X]) * X ^ (i - 1) * a₀) + X ^ i * a,
      add_mem (mul_mem (C_mem_liftsRing (hcoeff i))
        (mul_mem (mul_mem (natCast_mem _ i) (pow_mem X_mem_liftsRing _)) ha₀))
        (mul_mem (pow_mem X_mem_liftsRing _) ha), (natDegree_add_le _ _).trans (max_le ?_ ?_), ?_⟩
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have := (natDegree_mul_le (p := (i : K₀[X])) (q := X ^ (i - 1))).trans
        (add_le_add (natDegree_natCast (R := K₀) i).le (natDegree_X_pow_le (R := K₀) (i - 1)))
      omega
    · have := natDegree_X_pow_le (R := K₀) i
      exact natDegree_mul_le.trans (by omega)
    · rw [map_mul, map_pow, Derivation.leibniz, Derivation.leibniz_pow, ha₀e, hae]
      simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_pow, map_natCast]
      ring
  have key : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ f.natDegree) →
      ∃ g ∈ liftsRing L.toSubring.subtype, g.natDegree ≤ f.natDegree + C₀ ∧
        D' (algebraMap K₀[X] E (∑ i ∈ s, C (f.coeff i) * X ^ i)) =
          algebraMap K₀[X] E g := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, zero_mem _, by simp, by simp⟩
    | insert i s hi ih =>
      intro hs
      obtain ⟨g₁, hg₁, hg₁d, hg₁e⟩ := hmon i (hs i (Finset.mem_insert_self _ _))
      obtain ⟨g₂, hg₂, hg₂d, hg₂e⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
      refine ⟨g₁ + g₂, add_mem hg₁ hg₂,
        (natDegree_add_le _ _).trans (max_le hg₁d hg₂d), ?_⟩
      rw [Finset.sum_insert hi, map_add, map_add, hg₁e, hg₂e, map_add]
  obtain ⟨g, hg, hgd, hge⟩ := key (Finset.range (f.natDegree + 1))
    fun i hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact ⟨g, hg, hgd,
    (congrArg (fun q => D' (algebraMap K₀[X] E q)) f.as_sum_range_C_mul_X_pow).trans hge⟩

end General

section RF

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ} {x : Fin r → K} {w : K}

/-- **The elements of `k[w, x]` are values of `L_0[y]`.** Each `e ∈ k[w, x_1, ..., x_r]` is `f(w)` for a polynomial `f ∈ L_0[y]`. -/
theorem exists_liftsRing_of_mem_adjoin (hx : ∀ i, x i ≠ 0) {e : K}
    (he : e ∈ Algebra.adjoin k (insert w (Set.range x))) :
    letI := rfAlgebra k x w
    ∃ f ∈ liftsRing (laurentSubalgebra (k := k) hx).toSubring.subtype,
      algebraMap (IntermediateField.adjoin k (Set.range x))[X] K f = e := by
  let := rfAlgebra k x w
  have : IsScalarTower k (IntermediateField.adjoin k (Set.range x))[X] K := isScalarTower_rfAlgebra
  induction he using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨i, rfl⟩
    · exact ⟨X, X_mem_liftsRing, by rw [algebraMap_rfAlgebra, aeval_X]⟩
    · refine ⟨C ⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩,
        C_mem_liftsRing (mem_laurentSubalgebra_of_mem_laurentRing hx
          (algebra_adjoin_le_laurentRing (Algebra.subset_adjoin ⟨i, rfl⟩))), ?_⟩
      rw [algebraMap_rfAlgebra, aeval_C]
      rfl
  | algebraMap c =>
    exact ⟨C (algebraMap k _ c), C_mem_liftsRing (Subalgebra.algebraMap_mem _ c), by
      rw [← Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, hf, rfl⟩ := ha
    obtain ⟨g, hg, rfl⟩ := hb
    exact ⟨f + g, add_mem hf hg, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f, hf, rfl⟩ := ha
    obtain ⟨g, hg, rfl⟩ := hb
    exact ⟨f * g, mul_mem hf hg, map_mul _ _ _⟩

/-- **The degree bound in Setting RF** (gap G4). Let `K_0 = k(x)`, `L_0 = k[x^{±1}]` and let `K_0[y] → K` be `f ↦ f(w)`. Let `D'` be a derivation of `K` over `k` with `D'(w)` and `D'(x_i)` in `k[w, x]`. Then there is `C` such that `D'` maps each `f ∈ L_0[y]` to some `f' ∈ L_0[y]` with `deg f' ≤ deg f + C`. This is the hypothesis `hD'C` of `T3AdaptedChart.exists_adapted_chart_principal`. -/
theorem exists_degree_bound (hx : ∀ i, x i ≠ 0) (D' : Derivation k K K)
    (hD : ∀ e ∈ insert w (Set.range x), D' e ∈ Algebra.adjoin k (insert w (Set.range x))) :
    letI := rfAlgebra k x w
    ∃ C₀ : ℕ, ∀ f ∈ liftsRing (laurentSubalgebra (k := k) hx).toSubring.subtype,
      ∃ f' ∈ liftsRing (laurentSubalgebra (k := k) hx).toSubring.subtype,
        f'.natDegree ≤ f.natDegree + C₀ ∧
          D' (algebraMap (IntermediateField.adjoin k (Set.range x))[X] K f) =
            algebraMap (IntermediateField.adjoin k (Set.range x))[X] K f' := by
  let := rfAlgebra k x w
  have : IsScalarTower k (IntermediateField.adjoin k (Set.range x))[X] K :=
    isScalarTower_rfAlgebra
  set L := laurentSubalgebra (k := k) hx
  obtain ⟨fX, hfX, hfXe⟩ :=
    exists_liftsRing_of_mem_adjoin (w := w) hx (hD w (Set.mem_insert _ _))
  choose fi hfi hfie using fun i =>
    exists_liftsRing_of_mem_adjoin (w := w) hx (hD (x i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  let xi : Fin r → (IntermediateField.adjoin k (Set.range x)) :=
    fun i => ⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hxi : ∀ i, algebraMap (IntermediateField.adjoin k (Set.range x))[X] K (C (xi i)) = x i :=
      fun i => by
    rw [algebraMap_rfAlgebra, aeval_C]
    rfl
  have hxi' : ∀ i,
      algebraMap (IntermediateField.adjoin k (Set.range x))[X] K (C (xi i)⁻¹) = (x i)⁻¹ :=
      fun i => by
    rw [algebraMap_rfAlgebra, aeval_C, map_inv₀]
    rfl
  have hxiL : ∀ i, xi i ∈ L := fun i => mem_laurentSubalgebra_of_mem_laurentRing hx
    (algebra_adjoin_le_laurentRing (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hxiL' : ∀ i, (xi i)⁻¹ ∈ L := fun i => mem_laurentSubalgebra_of_mem_laurentRing hx (by
    rw [IntermediateField.coe_inv]
    exact inv_mem_laurentRing i)
  set C₀ := fX.natDegree + ∑ i, (fi i).natDegree
  have hfiC : ∀ i, (fi i).natDegree ≤ C₀ := fun i =>
    (Finset.single_le_sum (f := fun j => (fi j).natDegree) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans le_add_self
  set S : Set (IntermediateField.adjoin k (Set.range x)) :=
    Set.range xi ∪ Set.range fun i => (xi i)⁻¹
  have hSL : S ⊆ L := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hxiL i
    · exact hxiL' i
  have hS : ∀ s ∈ S, ∃ a ∈ liftsRing L.toSubring.subtype, a.natDegree ≤ C₀ ∧
      D' (algebraMap (IntermediateField.adjoin k (Set.range x))[X] K (C s)) =
        algebraMap (IntermediateField.adjoin k (Set.range x))[X] K a := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨fi i, hfi i, hfiC i, by rw [hxi, hfie]⟩
    · refine ⟨-(C ((xi i)⁻¹ ^ 2) * fi i),
        neg_mem (mul_mem (C_mem_liftsRing (pow_mem (hxiL' i) 2)) (hfi i)), ?_, ?_⟩
      · rw [natDegree_neg]
        exact (natDegree_C_mul_le _ _).trans (hfiC i)
      · rw [hxi', Derivation.leibniz_inv, map_neg, map_mul, hfie, C_pow, map_pow, hxi',
          smul_eq_mul, neg_mul]
  have hLS : L ≤ Algebra.adjoin k S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    have h : ((monomialHom hx a : (IntermediateField.adjoin k (Set.range x))ˣ) :
        (IntermediateField.adjoin k (Set.range x))) =
        ∏ i, (xi i) ^ (Multiplicative.toAdd a i) := by
      simp only [monomialHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod,
        Units.val_zpow_eq_zpow_val]
      rfl
    have hm : ∀ i, xi i ∈ Algebra.adjoin k S ∧ (xi i)⁻¹ ∈ Algebra.adjoin k S := fun i =>
      ⟨Algebra.subset_adjoin (Set.mem_union_left _ ⟨i, rfl⟩),
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩
    beta_reduce
    rw [h, SetLike.mem_coe]
    exact prod_mem fun i _ => T3AdaptedChart.zpow_mem_of_inv_mem (hm i).1 (hm i).2 _
  exact ⟨C₀, fun f hf => exists_apply_of_mem_liftsRing D' ⟨fX, hfX, le_self_add, by
    rw [algebraMap_rfAlgebra, aeval_X, ← hfXe]⟩
    (fun c hc => exists_apply_C_of_mem_adjoin D' hSL hS (hLS hc)) hf⟩

/-- **The degree bound for the minor derivation** (gap G4). The same as `exists_degree_bound` for a family `ζ` whose values are `w, x_1, ..., x_r`, when `D'(ζ_l) ∈ k[ζ]` for each `l` (`T3MinorDerivation.minorDerivation_apply_mem_adjoin`). -/
theorem exists_degree_bound_of_range (hx : ∀ i, x i ≠ 0) {ι : Type*} {ζ : ι → K}
    (hζ : Set.range ζ = insert w (Set.range x)) (D' : Derivation k K K)
    (hD : ∀ l, D' (ζ l) ∈ Algebra.adjoin k (Set.range ζ)) :
    letI := rfAlgebra k x w
    ∃ C₀ : ℕ, ∀ f ∈ liftsRing (laurentSubalgebra (k := k) hx).toSubring.subtype,
      ∃ f' ∈ liftsRing (laurentSubalgebra (k := k) hx).toSubring.subtype,
        f'.natDegree ≤ f.natDegree + C₀ ∧
          D' (algebraMap (IntermediateField.adjoin k (Set.range x))[X] K f) =
            algebraMap (IntermediateField.adjoin k (Set.range x))[X] K f' := by
  refine exists_degree_bound hx D' fun e he => ?_
  rw [← hζ] at he ⊢
  obtain ⟨l, rfl⟩ := he
  exact hD l

end RF

section Level

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {ν : Valuation K[X] Γ₀} {k : Type*} [Field k] [Algebra k K] {Q : ℕ → K[X]}

/-- **The level of the chart** (Proposition 7.5.19, case (A), `d_n → ∞`). For an infinite admissible sequence and each `C`, the level `n = C` has `Q_0, ..., Q_{n+1}` admissible and `C < d_n`. These are the hypotheses `hQ` and `hlevel` of `T3AdaptedChart.exists_adapted_chart_principal`. -/
theorem exists_level (hrf : IsRF ν k) (hA : IsCaseA ν Q) (C₀ : ℕ) :
    ∃ n, IsAdmissible ν Q (n + 1) ∧ C₀ < deg ν Q n :=
  ⟨C₀, hA _, hA.lt_deg hrf C₀⟩

end Level

end T3ChartDegreeBound

end Singularity
