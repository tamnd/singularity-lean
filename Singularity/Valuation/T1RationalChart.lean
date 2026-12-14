/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1MonomialChart
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# The rational chart for `t` in Target T1

This file is part of the Lean proof of Target T1 (milestone S10), Level 6 of the plan: the charts. Target T1 is a case of local uniformization in characteristic `p`: a function field of transcendence degree `m + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ m`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file proves the chart of Volume 9, Proposition 4.6.13 of the handbook. Let `L = k(x_1, ..., x_m, t)`, where the values of `x_1, ..., x_m` are linearly independent over `ℤ` and `t` is transcendental over `k(x)`. Let `W` be a valuation subring of `L` that contains `k`. Suppose that the values of the `x_i` give all values of `L`, that the residue field of `W` is `k`, and that `t` has Taylor points over `k(x)` (Lemma 4.6.12). Then `W` has local uniformization over `k`.

## The proof

Write `v` for the valuation of `W`, and let `s` be a finite subset of `W`.

1. Each `z ∈ s` is `P(t) / Q(t)` with polynomials `P` and `Q` over `k(x)`.
2. A Taylor point `c ∈ k(x)` for all the polynomials `P` and `Q` gives the expansion `P(t) = P(c) (1 + Σ g_j e^j)`. Here `t - c = b e` with a Laurent monomial `b` in the `x_i`, `v(e) = 1`, `g_j ∈ k(x)` and `v(g_j) < 1`.
3. The residue field is `k`, so `e = c₀ + w` with `c₀ ∈ k` and `v(w) < 1`.
4. A monomial chart `u` of `x` puts the elements `P(c) / Q(c)` and `g_j` of `k(x) ∩ W` in the local ring of `k[u]` at the center of `W`.
5. The elements `u_1, ..., u_m, w` are algebraically independent over `k`, they lie in `W`, and they generate `L`. So the local ring of `k[u, w]` at the center of `W` is regular. Each `z ∈ s` is `(P(c) / Q(c)) (1 + Σ g_j e^j) / (1 + Σ h_j e^j)`, so it lies in this local ring. In this local ring `t - c = b (c₀ + w)`, so `w` is a coordinate up to the translation by the constant `c₀` and the monomial `b` in the coordinates `u`.

## Main results

* `Singularity.T1RationalChart.taylor_factor`: the expansion of step 2.
* `Singularity.T1RationalChart.hasLocalUniformization`: the rational chart. If `(x, t)` is rational chart data for `W` and the residue field of `W` is `k`, then `W` has local uniformization over `k`.

## Comparison with the handbook

The Taylor points of Lemma 4.6.12 are the hypothesis `HasTaylorPoints`. The lemma states also `v(P(c)) = v(P(t))`. This follows from the strict inequalities, so the hypothesis here has only the strict inequalities. The handbook proves Lemma 4.6.12 with the theory of distances of Kaplansky. This file does not prove it.

## What is not proved

* Lemma 4.6.12 of the handbook (the Taylor points) is a hypothesis.
* Property M of Volume 9, Section 3.45 (states and regular systems of parameters) is not formalized. The file proves the chart in the language of subrings of `L`.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 4.6, Lemma 4.6.12 and Proposition 4.6.13.
* F.-V. Kuhlmann, Valuation theoretic and model theoretic aspects of local uniformization, in Resolution of singularities (Obergurgl, 1997), Progr. Math. 181 (2000).
-/

open Polynomial

namespace Singularity

namespace T1RationalChart

variable {L : Type*} [Field L]

section Taylor

variable {E : Type*} [Field E] [Algebra E L] {W : ValuationSubring L}

/-- The Taylor expansion at `a` of a polynomial, evaluated at `x - a`. -/
theorem aeval_taylor_sub (p : E[X]) (a : E) (x : L) :
    aeval (x - algebraMap E L a) (taylor a p) = aeval x p := by
  rw [taylor_apply, aeval_comp]
  simp

/-- The Taylor expansion of `p(x)` at `a`: `p(x) = Σ_j p^{[j]}(a) (x - a)^j`. -/
theorem aeval_eq_sum_taylor (p : E[X]) (a : E) (x : L) :
    aeval x p = ∑ j ∈ Finset.range (p.natDegree + 1),
      algebraMap E L ((taylor a p).coeff j) * (x - algebraMap E L a) ^ j := by
  rw [← aeval_taylor_sub p a x, aeval_eq_sum_range, natDegree_taylor]
  simp only [Algebra.smul_def]

/-- **The expansion at a Taylor point** (Volume 9, Proposition 4.6.13 of the handbook, step 2). Let `c ∈ E` be a Taylor point of `P` for `t`: each term `P^{[j]}(c) (t - c)^j` with `j ≥ 1` has value less than `v(P(t))`. Let `t - c = b e` with `b ∈ E` and `v(e) = 1`. Then `P(t) = τ (1 + Σ_j g_j e^(j+1))` with `τ, g_j ∈ E`, `v(τ) = v(P(t))` and `v(g_j) < 1`. -/
theorem taylor_factor {t : L} {P : E[X]} {c b : E} {e : L}
    (hT : ∀ j, 1 ≤ j → W.valuation (algebraMap E L ((taylor c P).coeff j) *
      (t - algebraMap E L c) ^ j) < W.valuation (aeval t P))
    (he : t - algebraMap E L c = algebraMap E L b * e) (he1 : W.valuation e = 1) :
    ∃ (τ : E) (g : ℕ → E), W.valuation (algebraMap E L τ) = W.valuation (aeval t P) ∧
      (∀ j, W.valuation (algebraMap E L (g j)) < 1) ∧
      aeval t P = algebraMap E L τ *
        (1 + ∑ j ∈ Finset.range P.natDegree, algebraMap E L (g j) * e ^ (j + 1)) := by
  set v := W.valuation
  have hPt : aeval t P ≠ 0 := by
    intro h0
    have h1 := hT 1 le_rfl
    rw [h0, map_zero] at h1
    exact not_lt_zero h1
  have hv0 : v (aeval t P) ≠ 0 := (Valuation.ne_zero_iff v).mpr hPt
  have hsum := aeval_eq_sum_taylor P c t
  rw [Finset.sum_range_succ', taylor_coeff_zero, pow_zero, mul_one] at hsum
  have hRlt : v (∑ j ∈ Finset.range P.natDegree, algebraMap E L ((taylor c P).coeff (j + 1)) *
      (t - algebraMap E L c) ^ (j + 1)) < v (aeval t P) :=
    v.map_sum_lt hv0 fun j _ => hT (j + 1) (Nat.le_add_left 1 j)
  have hτ : v (algebraMap E L (P.eval c)) = v (aeval t P) := by
    refine Valuation.map_eq_of_sub_lt v ?_
    rw [Valuation.map_sub_swap]
    convert hRlt using 2
    rw [hsum]
    ring
  have hτ0 : algebraMap E L (P.eval c) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hτ
    exact hv0 hτ.symm
  have hb : v (algebraMap E L b) = v (t - algebraMap E L c) := by
    rw [he, map_mul, he1, mul_one]
  refine ⟨P.eval c, fun j => (taylor c P).coeff (j + 1) * b ^ (j + 1) / P.eval c, hτ,
    fun j => ?_, ?_⟩
  · have hpos : 0 < v (algebraMap E L (P.eval c)) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hτ0)
    dsimp only
    simp only [map_div₀, map_mul, map_pow]
    rw [div_lt_one₀ hpos, hb, hτ]
    have h2 := hT (j + 1) (Nat.le_add_left 1 j)
    rwa [map_mul, map_pow] at h2
  · rw [hsum, mul_add, mul_one, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [he, map_div₀, map_mul, map_pow]
    field_simp
    ring

end Taylor

variable {k : Type*} [Field k] [Algebra k L]

/-- **Taylor points** (Volume 9, Lemma 4.6.12 of the handbook). The element `t` has Taylor points over the field `E` for `W`: for each finite set of nonzero polynomials `P` over `E`, there is `c ∈ E` such that each term `P^{[j]}(c) (t - c)^j` with `j ≥ 1` has value less than `v(P(t))`. Here `P^{[j]}(c)` is the coefficient of `X^j` in the Taylor expansion of `P` at `c`. -/
def HasTaylorPoints (W : ValuationSubring L) (E : Type*) [Field E] [Algebra E L] (t : L) :
    Prop :=
  ∀ S : Finset E[X], (∀ P ∈ S, P ≠ 0) → ∃ c : E, ∀ P ∈ S, ∀ j, 1 ≤ j →
    W.valuation (algebraMap E L ((taylor c P).coeff j) * (t - algebraMap E L c) ^ j) <
      W.valuation (aeval t P)

/-- **Rational chart data** for the valuation subring `W` of `L` over `k` (the setting of Volume 9, Proposition 4.6.13 of the handbook).

* The elements `x_i` are not zero, their values are linearly independent over `ℤ`, and each value of `L` is the value of a Laurent monomial in the `x_i`.
* `L = k(x, t)`, `t` is transcendental over `k(x)`, and `t` has Taylor points over `k(x)`. -/
structure IsRationalChartData (k : Type*) [Field k] [Algebra k L] (W : ValuationSubring L)
    {ι : Type*} [Fintype ι] (x : ι → L) (t : L) : Prop where
  ne_zero : ∀ i, x i ≠ 0
  independent : ∀ a : ι → ℤ, W.valuation (laurentMonomial x a) = 1 → a = 0
  value : ∀ y : L, y ≠ 0 → ∃ a : ι → ℤ, W.valuation y = W.valuation (laurentMonomial x a)
  adjoin_eq_top : IntermediateField.adjoin k (insert t (Set.range x)) = ⊤
  transcendental : Transcendental (IntermediateField.adjoin k (Set.range x)) t
  taylor : HasTaylorPoints W (IntermediateField.adjoin k (Set.range x)) t

/-- A Laurent monomial in the `x_i` lies in `k(x)`. -/
theorem laurentMonomial_mem_adjoin {ι : Type*} [Fintype ι] (x : ι → L) (a : ι → ℤ) :
    laurentMonomial x a ∈ IntermediateField.adjoin k (Set.range x) := by
  rw [laurentMonomial]
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self i)) _

/-- **The rational chart** (Volume 9, Proposition 4.6.13 of the handbook). Let `(x, t)` be rational chart data for the valuation subring `W` of `L`. Let `W` contain `k`, and let the residue field of `W` be `k` (the hypothesis `hres`: each element of value 1 is a constant of `k` up to an element of value less than 1). Then `W` has local uniformization over `k`.

For a finite subset `s` of `W`, the proof gives a monomial chart `u` of `x` and an element `w` with `t - c = b (c₀ + w)`, where `c ∈ k(x)`, `b` is a Laurent monomial in the `x_i` and `c₀ ∈ k`. The elements `u_1, ..., u_m, w` are algebraically independent over `k`, lie in the maximal ideal of `W` and generate `L`. The set `s` lies in the local ring of `k[u, w]` at the center of `W`, and this local ring is regular. -/
theorem hasLocalUniformization {W : ValuationSubring L} (hk : ∀ c : k, algebraMap k L c ∈ W)
    (hres : ∀ y : L, W.valuation y = 1 → ∃ c : k, W.valuation (y - algebraMap k L c) < 1)
    {ι : Type*} [Fintype ι] {x : ι → L} {t : L} (h : IsRationalChartData k W x t) :
    HasLocalUniformization k W := by
  classical
  let : Algebra k W := ((algebraMap k L).codRestrict W hk).toAlgebra
  have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro s hs
  set F := IntermediateField.adjoin k (Set.range x) with hFdef
  -- Step 1: each element of `L` is `P(t) / Q(t)` with `P` and `Q` over `k(x)`.
  have hFt : ∀ z : L, ∃ P Q : F[X], z = aeval t P / aeval t Q := by
    intro z
    have hz : z ∈ (IntermediateField.adjoin F {t}).restrictScalars k := by
      rw [IntermediateField.adjoin_adjoin_left, Set.union_singleton, h.adjoin_eq_top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff F z).mp hz
  choose P Q hPQ using hFt
  set s' := s.filter (· ≠ 0) with hs'
  set S : Finset F[X] := s'.image P ∪ s'.image Q with hS
  have hS0 : ∀ R ∈ S, R ≠ 0 := by
    intro R hR
    rcases Finset.mem_union.mp hR with hR | hR
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hR
      intro h0
      have h1 := hPQ z
      rw [h0, map_zero, zero_div] at h1
      exact (Finset.mem_filter.mp hz).2 h1
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hR
      intro h0
      have h1 := hPQ z
      rw [h0, map_zero, div_zero] at h1
      exact (Finset.mem_filter.mp hz).2 h1
  -- Step 2: a Taylor point and the expansion.
  obtain ⟨c, hc⟩ := h.taylor S hS0
  have htc : t - algebraMap F L c ≠ 0 := by
    intro h0
    apply h.transcendental
    refine ⟨X - C c, X_sub_C_ne_zero c, ?_⟩
    rw [map_sub, aeval_X, aeval_C]
    exact h0
  obtain ⟨a₀, ha₀⟩ := h.value _ htc
  have hb0 : laurentMonomial x a₀ ≠ 0 := laurentMonomial_ne_zero h.ne_zero a₀
  let b : F := ⟨laurentMonomial x a₀, laurentMonomial_mem_adjoin x a₀⟩
  have hbL : algebraMap F L b = laurentMonomial x a₀ := rfl
  obtain ⟨e, he_def⟩ : ∃ e : L, e = (t - algebraMap F L c) / laurentMonomial x a₀ := ⟨_, rfl⟩
  have he : t - algebraMap F L c = algebraMap F L b * e := by
    rw [hbL, he_def]
    field_simp
  have he1 : W.valuation e = 1 := by
    rw [he_def, map_div₀, ha₀]
    exact div_self ((Valuation.ne_zero_iff W.valuation).mpr hb0)
  choose! τ g hτ hg hfac using fun R (hR : R ∈ S) => taylor_factor (hc R hR) he he1
  -- Step 3: the residue field is `k`.
  obtain ⟨c₀, hc₀⟩ := hres e he1
  obtain ⟨w, hw_def⟩ : ∃ w : L, w = e - algebraMap k L c₀ := ⟨_, rfl⟩
  have hw : W.valuation w < 1 := by
    rw [hw_def]
    exact hc₀
  have hew : e = algebraMap k L c₀ + w := by
    rw [hw_def]
    ring
  -- Step 4: a monomial chart for the elements of `k(x) ∩ W` that occur.
  set Tset : Finset L := (s'.image fun z => algebraMap F L (τ (P z) / τ (Q z))) ∪
    S.biUnion fun R => (Finset.range R.natDegree).image fun j => algebraMap F L (g R j)
    with hTset
  have hmemF : ∀ f : F, algebraMap F L f ∈ F := fun f => f.2
  have hTs : ∀ y ∈ Tset, y ∈ F ∧ y ∈ W := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨hmemF _, (W.valuation_le_one_iff _).mp ?_⟩
      have hzs := (Finset.mem_filter.mp hz).1
      have hzW := (W.valuation_le_one_iff z).mpr (hs z hzs)
      have hP := Finset.mem_union_left (s'.image Q) (Finset.mem_image_of_mem P hz)
      have hQ := Finset.mem_union_right (s'.image P) (Finset.mem_image_of_mem Q hz)
      rw [map_div₀, map_div₀, hτ _ hP, hτ _ hQ, ← map_div₀, ← hPQ z]
      exact hzW
    · obtain ⟨R, hR, hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨hmemF _, (W.valuation_le_one_iff _).mp (hg R hR j).le⟩
  obtain ⟨B, C', hBC, hCB, hpos, hmem⟩ :=
    MonomialChart.exists_chart_mem_centerSubring h.ne_zero h.independent Tset hTs
  -- Step 5: the chart `k[u, w]`.
  set u : ι → L := fun l => laurentMonomial x (B l) with hu
  set y : Option ι → L := fun o => o.elim w u with hy
  set A : Subalgebra k L := Algebra.adjoin k (Set.range y) with hA
  have hrange : Set.range u ⊆ Set.range y := by
    rintro _ ⟨l, rfl⟩
    exact ⟨some l, rfl⟩
  have hchartA : MonomialChart.chartAlgebra k x B ≤ A := Algebra.adjoin_mono hrange
  have hcenter : centerSubring W (MonomialChart.chartAlgebra k x B).toSubring ≤
      centerSubring W A.toSubring := centerSubring_mono fun z hz => hchartA hz
  have hwA : w ∈ A := Algebra.subset_adjoin ⟨none, rfl⟩
  have heA : e ∈ centerSubring W A.toSubring := by
    refine le_centerSubring _ ?_
    rw [hew]
    exact A.add_mem (A.algebraMap_mem c₀) hwA
  -- the elements `1 + Σ g_j e^(j+1)` are units of the local ring
  have hN : ∀ R ∈ S, 1 + ∑ j ∈ Finset.range R.natDegree, algebraMap F L (g R j) * e ^ (j + 1) ∈
      centerSubring W A.toSubring := by
    intro R hR
    refine add_mem (one_mem _) (sum_mem fun j hj => mul_mem ?_ (pow_mem heA _))
    exact hcenter (hmem _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨R, hR, Finset.mem_image_of_mem _ hj⟩)))
  have hNv : ∀ R ∈ S,
      W.valuation (1 + ∑ j ∈ Finset.range R.natDegree,
        algebraMap F L (g R j) * e ^ (j + 1)) = 1 := by
    intro R hR
    refine Valuation.map_one_add_of_lt W.valuation
      (W.valuation.map_sum_lt one_ne_zero fun j _ => ?_)
    rw [map_mul, map_pow, he1, one_pow, mul_one]
    exact hg R hR j
  -- the chart variables are algebraically independent
  have hu0 : ∀ l, u l ≠ 0 := fun l => MonomialChart.chart_ne_zero h.ne_zero B l
  have hu_ind : AlgebraicIndependent k u := algebraicIndependent_iff_injective_aeval.mpr
    (MonomialChart.injective_aeval hu0
      (MonomialChart.independent_chart h.ne_zero h.independent hBC))
  have hb0F : b ≠ 0 := fun h0 => hb0 (congrArg Subtype.val h0)
  have hwt : w = aeval t (C b⁻¹ * X + C (-(c * b⁻¹) - algebraMap k F c₀)) := by
    rw [hw_def, he_def, map_add, map_mul, aeval_C, aeval_C, aeval_X, map_sub, map_neg, map_mul,
      map_inv₀, ← IsScalarTower.algebraMap_apply, hbL]
    ring
  have htrF : Transcendental F w := by
    rw [hwt]
    refine h.transcendental.aeval _ ?_ ?_
    · rw [natDegree_linear (inv_ne_zero hb0F)]
      exact one_ne_zero
    · rw [leadingCoeff_linear (inv_ne_zero hb0F)]
      exact mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hb0F)
  have hle : Algebra.adjoin k (Set.range u) ≤ F.toSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l, rfl⟩
    exact laurentMonomial_mem_adjoin x (B l)
  have htr : Transcendental (Algebra.adjoin k (Set.range u)) w :=
    Transcendental.of_tower_top_of_subalgebra_le hle htrF
  have hy_ind : AlgebraicIndependent k y := (hu_ind.option_iff_transcendental w).mpr htr
  have hinj := algebraicIndependent_iff_injective_aeval.mp hy_ind
  -- the chart variables lie in the maximal ideal of `W`
  have hyW : ∀ o, y o ∈ W := by
    rintro (_ | l)
    · exact (W.valuation_le_one_iff _).mp hw.le
    · exact (W.valuation_le_one_iff _).mp (hpos l).le
  -- the chart variables generate `L`
  have hFy : F ≤ IntermediateField.adjoin k (Set.range y) := by
    rw [hFdef, ← MonomialChart.adjoin_chart h.ne_zero hCB]
    exact IntermediateField.adjoin_le_iff.mpr (hrange.trans (IntermediateField.subset_adjoin k _))
  have htop : IntermediateField.adjoin k (Set.range y) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← h.adjoin_eq_top, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with hz | ⟨i, rfl⟩
    · have htz : t = algebraMap F L c + algebraMap F L b * (algebraMap k L c₀ + w) := by
        rw [← hew, ← he]
        ring
      rw [hz, htz]
      exact add_mem (hFy (hmemF c)) (mul_mem (hFy (hmemF b))
        (add_mem (IntermediateField.algebraMap_mem _ c₀)
          (IntermediateField.subset_adjoin k _ ⟨none, rfl⟩)))
    · exact hFy (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))
  refine hasRegularCenter_of_injective_aeval hk hinj hyW htop s fun z hz => ?_
  -- each element of `s` lies in the local ring of `k[u, w]`
  by_cases hz0 : z = 0
  · rw [hz0]
    exact zero_mem _
  have hz' : z ∈ s' := Finset.mem_filter.mpr ⟨hz, hz0⟩
  have hP := Finset.mem_union_left (s'.image Q) (Finset.mem_image_of_mem P hz')
  have hQ := Finset.mem_union_right (s'.image P) (Finset.mem_image_of_mem Q hz')
  have hr : algebraMap F L (τ (P z) / τ (Q z)) ∈ centerSubring W A.toSubring :=
    hcenter (hmem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz')))
  rw [hPQ z, hfac _ hP, hfac _ hQ]
  have heq : ∀ a b' c' d : L, a * b' / (c' * d) = a / c' * b' * d⁻¹ := fun _ _ _ _ => by ring
  rw [heq, ← map_div₀]
  exact mul_mem (mul_mem hr (hN _ hP)) (inv_mem_centerSubring (hN _ hQ) (hNv _ hQ))

end T1RationalChart

end Singularity
