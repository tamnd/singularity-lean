/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# Descent of resolving charts along a Hensel root

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook, the charts up and
down of the outside case. The chart in which `ψ(U)` becomes a monomial lives over
`M = K(θ₁)`, where `K = l(U)` and `θ₁` is the residue section, which is algebraic over `l`. This
file brings such a chart down to a resolving chart of `(l, U, ψ; A, Ψ)` by the mechanism of
Lemma 15.5.2: a chart `S` of `l` from LM makes `Ψ` and the coefficients of the Hensel polynomial
adapted, the chart of `M` is taken with monomial denominators over `D₀[U, Z]` with
`D₀ = k[S] + A + B`, and Proposition 13.3.4(b) (`exists_isMonomialChart_descent`) gives a chart
`C` of `K`. The monomial coordinates of `S` are monomials of `C`, so the monomial denominators
pass from `D₀[U]` to `A[U]` by Lemma 13.2.1(a).

The chart also carries the monomial `β` of Statement 16.5.6 down. For `β ∈ K` the monomial
status is the same in both charts, and `g / β ∈ R_C` follows from `g / β ∈ R_M` because
`R_C → R_M` is faithfully flat (`div_mem_of_div_mem_localRing_adjoin_insert`).

## Main results

* `exists_isResolvingChart_of_henselDescent_of_chart`: the descent over a given chart `S` of `l`,
  where `H(0)` need only be a combination of small monomials of the chart of `K(Z)`.
* `exists_isResolvingChart_of_henselDescent`: the descent of resolving charts with the monomial
  `β` along the root of a unit Hensel datum over a subring of `l`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

set_option maxHeartbeats 400000 in
/-- Descent of resolving charts along a Hensel root over a given chart of `l`, the mechanism of
Lemma 15.5.2 of Volume 10 with Proposition 13.3.4(b), for the fourth claim after
Statement 16.5.6. Let `|U| ≤ 1`, `K = l(U)`, and let `Z` be the root of a unit Hensel datum `H`
whose coefficients lie in a finitely generated `k`-algebra `B ⊆ l` with `|B| ≤ 1`, with
`deg H = [K(Z) : K]`. Let `A` be an affine model of `l`, `Ψ ⊆ l^×` finite, and `S` a monomial
chart of `l` with monomial denominators over `A` and `B ⊆ R_S`. Let `D` be a monomial chart of
`K(Z)` with monomial denominators over `D₀[U, Z]`, `D₀ = k[S] + A + B`, in which `Ψ`, the
coordinates of `S` and `ψ(U)` are monomials, in which, when `|U| < 1`, either `U` is a monomial
or `U = v (1 + w)` with monomials `v` and `w` and `|w| < 1`, and in which `H(0)` is a
combination with coefficients in `R_D` of monomials of absolute value less than `1`. Let
`β ∈ K` be a monomial of `D` with `|β| < ε` and `g / β ∈ R_D`. Then there are a resolving chart
`C` for `(l, U, ψ; A, Ψ)` and a monomial `β` of `C` with `|β| < ε` and `g / β ∈ R_C`. -/
theorem exists_isResolvingChart_of_henselDescent_of_chart
    {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} (hU1 : absVal U ≤ 1) {ψ : l[X]}
    {B : Subalgebra k (HahnSeries ℝ κ)} (hBfg : B.FG) (hBl : (B : Set (HahnSeries ℝ κ)) ⊆ l)
    {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ} (hH : IsUnitHenselDatumRoot B H Z)
    (hdeg : H.natDegree = (adjoinOne l U).relfinrank (adjoinOne (adjoinOne l U) Z))
    {g : HahnSeries ℝ κ} (hg : g ∈ adjoinOne l U) {ε : ℝ≥0}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn l A)
    {Ψ : Finset (HahnSeries ℝ κ)} (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0)
    {S : Chart k κ} (hS : IsMonomialChart l S) (hSA : HasMonomialDenominators S A)
    (hBS : B ≤ S.ring) {D : Chart k κ} (hD : IsMonomialChart (adjoinOne (adjoinOne l U) Z) D)
    (hDden : HasMonomialDenominators D (Algebra.adjoin k (insert Z (insert U
      ((S.model ⊔ A ⊔ B : Subalgebra k (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ))))))
    (hDΨ : ∀ f ∈ Ψ, IsMonomial D f) (hDS : ∀ i, IsMonomial D (S.z i))
    (hDψ : IsMonomial D (aeval U ψ))
    (hDU : absVal U < 1 → IsMonomial D U ∨ ∃ v w : HahnSeries ℝ κ, IsMonomial D v ∧
      IsMonomial D w ∧ absVal w < 1 ∧ U = v * (1 + w))
    {T₀ : Finset (HahnSeries ℝ κ)} {r : HahnSeries ℝ κ → HahnSeries ℝ κ}
    (hT₀ : ∀ t ∈ T₀, IsMonomial D t ∧ absVal t < 1 ∧ r t ∈ D.ring)
    (hH0 : H.eval 0 = ∑ t ∈ T₀, r t * t) {β : HahnSeries ℝ κ} (hβK : β ∈ adjoinOne l U)
    (hβ : IsMonomial D β) (hβε : absVal β < ε) (hgβ : g / β ∈ D.ring) :
    ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
      IsMonomial C β ∧ absVal β < ε ∧ g / β ∈ C.ring := by
  classical
  have hlU := le_adjoinOne l U
  -- Step 1: the affine model `D₀ = k[S] + A + B` of `l`.
  have hSm : ∀ x ∈ S.model, absVal x ≤ 1 := hS.model.2.2.2
  set D₀ := S.model ⊔ A ⊔ B with hD₀def
  have hAD₀ : A ≤ D₀ := le_sup_right.trans le_sup_left
  have hSD₀ : S.model ≤ D₀ := le_sup_left.trans le_sup_left
  have hBD₀ : B ≤ D₀ := le_sup_right
  have hD₀S : D₀ ≤ S.ring := sup_le (sup_le (fun x hx => mem_localRing_of_mem hx)
    fun x hx => hSA.1 hx) hBS
  have hD₀l : D₀ ≤ l.toSubalgebra := sup_le (sup_le (fun x hx => hS.model.2.1 hx)
    fun x hx => hA.2.1 hx) fun x hx => hBl hx
  have hD₀ : IsAffineModelIn l D₀ := by
    refine ⟨(hS.model.1.sup hA.1).sup hBfg, fun x hx => hD₀l hx, fun f hf => ?_,
      fun x hx => absVal_le_one_of_mem_localRing hSm (hD₀S hx)⟩
    obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hA.2.2.1 f hf
    exact ⟨x, hAD₀ hx, y, hAD₀ hy, hy0, rfl⟩
  -- Step 2: a toric refinement of `D` in which `Ψ`, the coordinates of `S`, the monomials of
  -- `H(0)`, `ψ(U)`, `β` and, when `|U| < 1`, `U` or the factors `v` and `w` of `U` are adapted.
  obtain ⟨T, hT, hTU⟩ : ∃ T : Finset (HahnSeries ℝ κ), (∀ f ∈ T, IsMonomial D f) ∧
      (absVal U < 1 → U ∈ T ∨ ∃ v w : HahnSeries ℝ κ, v ∈ T ∧ w ∈ T ∧ absVal w < 1 ∧
        U = v * (1 + w)) := by
    by_cases hU' : absVal U < 1
    · rcases hDU hU' with hU | ⟨v, w, hv, hw, hw1, hUvw⟩
      · exact ⟨{U}, by simpa using hU, fun _ => Or.inl (Finset.mem_singleton_self _)⟩
      · refine ⟨{v, w}, fun f hf => ?_, fun _ => Or.inr ⟨v, w, by simp, by simp, hw1, hUvw⟩⟩
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hv
        · rw [Finset.mem_singleton.1 hf]
          exact hw
    · exact ⟨∅, by simp, fun h => absurd h hU'⟩
  obtain ⟨b, hD', hR, -, -, -, hmd, had, -⟩ := exists_toricRefinement hD
    (Ψ ∪ Finset.univ.image S.z ∪ T₀ ∪ insert (aeval U ψ) (insert β T)) fun f hf => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      rcases hf with ((hf | ⟨i, rfl⟩) | hf) | rfl | rfl | hf
      · exact hDΨ f hf
      · exact hDS i
      · exact (hT₀ f hf).1
      · exact hDψ
      · exact hβ
      · exact hT f hf
  have hUmon : absVal U < 1 → IsMonomial (toricChart D b) U := fun hU => by
    rcases hTU hU with hUT | ⟨v, w, hv, hw, hw1, hUvw⟩
    · exact (had U (by simp [hUT])).1
    · have hav := had v (by simp [hv])
      have haw := had w (by simp [hw])
      have hu : IsUnitIn (toricChart D b).ring (1 + w) :=
        (isUnitIn_localRing_iff hD'.model.2.2.2).2
          ⟨add_mem (one_mem _) (haw.2.1 hw1.le), Valuation.map_one_add_of_lt _ hw1⟩
      rw [hUvw]
      exact isMonomial_mul hD'.z_ne_zero hav.1 (isMonomial_of_isUnitIn hu)
  -- Step 3: descent to a chart `C` of `K` with monomial denominators over `E = D₀[U]`, by
  -- Proposition 13.3.4(b).
  have hE : IsAffineModelIn (adjoinOne l U)
      (Algebra.adjoin k (insert U (D₀ : Set (HahnSeries ℝ κ)))) :=
    isAffineModelIn_adjoin_insert hD₀ hU1
  set E := Algebra.adjoin k (insert U (D₀ : Set (HahnSeries ℝ κ))) with hEdef
  have hD₀E : D₀ ≤ E := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hden : HasMonomialDenominators (toricChart D b)
      (Algebra.adjoin k (insert Z (E : Set (HahnSeries ℝ κ)))) := by
    rw [hEdef, Algebra.adjoin_insert_adjoin]
    exact hmd (Algebra.adjoin k (insert Z (insert U (D₀ : Set (HahnSeries ℝ κ))))).toSubring hDden
  have hH0' : H.eval 0 / ∏ j, (toricChart D b).z j ∈ (toricChart D b).ring := by
    rw [hH0, Finset.sum_div]
    refine sum_mem fun t ht => ?_
    rw [mul_div_assoc]
    exact mul_mem (hR (hT₀ t ht).2.2) ((had t (by simp [ht])).2.2 (hT₀ t ht).2.1)
  obtain ⟨C, hCm, hCE, hR', hff, -, htr⟩ := exists_isMonomialChart_descent hE.1 hE.2.1
    hE.2.2.2 (hH.mono (hBD₀.trans hD₀E)) hdeg hD' hden hH0'
  -- Step 4: `C` is a resolving chart for `(l, U, ψ; A, Ψ)`, with the same `β`.
  have hCmod : ∀ x ∈ C.model, absVal x ≤ 1 := hCm.model.2.2.2
  have hz := hCm.z_ne_zero
  have haevalK : aeval U ψ ∈ adjoinOne l U := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact mul_mem (hlU (ψ.coeff i).2) (pow_mem mem_adjoinOne_self i)
  refine ⟨C, β, ⟨hCm, ?_, fun f hf => (htr f (hlU (hΨ f hf).1)).2.1.2
    (had f (by simp [hf])), (htr _ haevalK).1.2 (had _ (by simp)).1,
    fun hU => ⟨U, (htr U mem_adjoinOne_self).1.2 (hUmon hU), rfl, ?_⟩⟩,
    (htr β hβK).1.2 (had β (by simp)).1, hβε, ?_⟩
  · -- Monomial denominators over `A[U]`, through `E`.
    have hSC : S.ring ≤ C.ring := localRing_le_localRing fun x hx => hCE.1 (hD₀E (hSD₀ hx))
    have hSz : ∀ i, IsMonomial C (S.z i) := fun i =>
      (htr _ (hlU (hS.model.localRing_subset (hS.z_mem i)))).1.2 (had _ (by simp)).1
    have hAU : Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) ≤ E :=
      Algebra.adjoin_mono (Set.insert_subset_insert fun x hx => hAD₀ hx)
    refine hasMonomialDenominators_trans hz
      (A := (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))).toSubring)
      (fun x hx => hCE.1 (hAU hx)) hCE fun d hd => ?_
    have hd' : d ∈ Algebra.adjoin k (insert U (D₀ : Set (HahnSeries ℝ κ))) := hd
    clear hd
    induction hd' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨1, one_mem _, isMonomial_one, by
          rw [mul_one]
          exact Algebra.subset_adjoin (Set.mem_insert _ _)⟩
      · obtain ⟨c, hcA, hc, hxc⟩ := hSA.2 x (hD₀S hx)
        exact ⟨c, Algebra.subset_adjoin (Set.mem_insert_of_mem _ hcA),
          isMonomial_of_subchart hSm hCmod hz hSC hSz hc,
          Algebra.subset_adjoin (Set.mem_insert_of_mem _ hxc)⟩
    | algebraMap c =>
      exact ⟨1, one_mem _, isMonomial_one, by
        rw [mul_one]
        exact Subalgebra.algebraMap_mem _ c⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hcm, hxc⟩ := hx
      obtain ⟨c', hc', hcm', hyc⟩ := hy
      refine ⟨c * c', mul_mem hc hc', isMonomial_mul hz hcm hcm', ?_⟩
      rw [show (x + y) * (c * c') = x * c * c' + c * (y * c') by ring]
      exact add_mem (mul_mem hxc hc') (mul_mem hc hyc)
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc, hcm, hxc⟩ := hx
      obtain ⟨c', hc', hcm', hyc⟩ := hy
      refine ⟨c * c', mul_mem hc hc', isMonomial_mul hz hcm hcm', ?_⟩
      rw [mul_mul_mul_comm]
      exact mul_mem hxc hyc
  · by_cases hU0 : U = 0
    · rw [hU0, div_zero]
      exact zero_mem _
    · rw [div_self hU0]
      exact one_mem _
  · -- `g / β ∈ R_C`, since `R_C → R_{C'}` is faithfully flat.
    obtain ⟨x, hx, y, hy, hy0, hxy⟩ := hE.2.2.1 _ (div_mem hg hβK)
    have hxyD : x / y ∈ (toricChart D b).ring := hxy ▸ hR hgβ
    rw [hR'] at hxyD
    rw [hxy]
    exact div_mem_of_div_mem_localRing_adjoin_insert (A := C.model) hff (hCE.1 hx) (hCE.1 hy)
      hy0 hxyD

set_option maxHeartbeats 400000 in
/-- Descent of resolving charts along a Hensel root, the mechanism of Lemma 15.5.2 of Volume 10
with Proposition 13.3.4(b), for the fourth claim after Statement 16.5.6. Let `l` have LM,
`|U| ≤ 1`, `K = l(U)`, and let `Z` be the root of a unit Hensel datum `H` whose coefficients lie
in a finitely generated `k`-algebra `B ⊆ l` with `|B| ≤ 1`, with `deg H = [K(Z) : K]`. Let
`g ∈ K` and `ε ≥ 0`. Assume that for every affine model `A'` of `l` and every finite
`Ψ' ⊆ l^×` there are a monomial chart `D` of `K(Z)` with monomial denominators over
`A'[U, Z]`, in which every element of `Ψ'`, `ψ(U)` and, when `|U| < 1`, `U` are monomials, and
a monomial `β ∈ K` of `D` with `|β| < ε` and `g / β ∈ R_D`. Then for every affine model `A` of
`l` and every finite `Ψ ⊆ l^×` there are a resolving chart `C` for `(l, U, ψ; A, Ψ)` and a
monomial `β` of `C` with `|β| < ε` and `g / β ∈ R_C`. -/
theorem exists_isResolvingChart_of_henselDescent {l : IntermediateField k (HahnSeries ℝ κ)}
    {U : HahnSeries ℝ κ} (hU1 : absVal U ≤ 1) (hLM : HasLM l) {ψ : l[X]}
    {B : Subalgebra k (HahnSeries ℝ κ)} (hBfg : B.FG) (hBl : (B : Set (HahnSeries ℝ κ)) ⊆ l)
    (hB1 : ∀ b ∈ B, absVal b ≤ 1) {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ}
    (hH : IsUnitHenselDatumRoot B H Z)
    (hdeg : H.natDegree = (adjoinOne l U).relfinrank (adjoinOne (adjoinOne l U) Z))
    {g : HahnSeries ℝ κ} (hg : g ∈ adjoinOne l U) {ε : ℝ≥0}
    (h : ∀ A' : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A' →
      ∀ Ψ' : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ', f ∈ l ∧ f ≠ 0) →
        ∃ (D : Chart k κ) (β : HahnSeries ℝ κ), IsMonomialChart (adjoinOne (adjoinOne l U) Z) D ∧
          HasMonomialDenominators D
            (Algebra.adjoin k (insert Z (insert U (A' : Set (HahnSeries ℝ κ))))) ∧
          (∀ f ∈ Ψ', IsMonomial D f) ∧ IsMonomial D (aeval U ψ) ∧
          (absVal U < 1 → IsMonomial D U) ∧ β ∈ adjoinOne l U ∧ IsMonomial D β ∧
          absVal β < ε ∧ g / β ∈ D.ring)
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn l A)
    {Ψ : Finset (HahnSeries ℝ κ)} (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
      IsMonomial C β ∧ absVal β < ε ∧ g / β ∈ C.ring := by
  classical
  have hlU := le_adjoinOne l U
  -- Step 1: a chart `S` of `l` in which `Ψ` and the generators of `B` are adapted, and the
  -- affine model `D₀ = k[S] + A + B` of `l`.
  obtain ⟨sB, hsB⟩ := hBfg
  have hsB' : (sB : Set (HahnSeries ℝ κ)) ⊆ B := hsB ▸ Algebra.subset_adjoin
  obtain ⟨S, hS, hSA, hSΨ⟩ := hLM A hA (Ψ ∪ sB.filter (· ≠ 0)) (by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · exact hΨ f hf
    · obtain ⟨hf, hf0⟩ := Finset.mem_filter.1 hf
      exact ⟨hBl (hsB' hf), hf0⟩)
  have hSm : ∀ x ∈ S.model, absVal x ≤ 1 := hS.model.2.2.2
  have hBS : B ≤ S.ring := by
    rw [← hsB]
    refine Algebra.adjoin_le fun b hb => ?_
    by_cases hb0 : b = 0
    · rw [hb0]
      exact zero_mem _
    · exact (hSΨ b (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hb, hb0⟩))).2.1
        (hB1 b (hsB' hb))
  set D₀ := S.model ⊔ A ⊔ B with hD₀def
  have hD₀ : IsAffineModelIn l D₀ := by
    have hD₀S : D₀ ≤ S.ring := sup_le (sup_le (fun x hx => mem_localRing_of_mem hx)
      fun x hx => hSA.1 hx) hBS
    refine ⟨(hS.model.1.sup hA.1).sup ⟨sB, hsB⟩, fun x hx => ?_, fun f hf => ?_,
      fun x hx => absVal_le_one_of_mem_localRing hSm (hD₀S hx)⟩
    · exact (sup_le (sup_le (fun x hx => hS.model.2.1 hx) fun x hx => hA.2.1 hx)
        fun x hx => hBl hx : D₀ ≤ l.toSubalgebra) hx
    · have hAD₀ : A ≤ D₀ := le_sup_right.trans le_sup_left
      obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hA.2.2.1 f hf
      exact ⟨x, hAD₀ hx, y, hAD₀ hy, hy0, rfl⟩
  -- Step 2: a chart `D` of `K(Z)` for `D₀` and for `Ψ`, the coordinates of `S` and `H(0)`.
  have hH0l : H.eval 0 ∈ l := by
    rw [← coeff_zero_eq_eval_zero]
    exact hBl (hH.1.1 0)
  let Ψ' : Finset (HahnSeries ℝ κ) :=
    (Ψ ∪ Finset.univ.image S.z ∪ {H.eval 0}).filter (· ≠ 0)
  have hΨ' : ∀ f ∈ Ψ', f ∈ l ∧ f ≠ 0 := by
    intro f hf
    simp only [Ψ', Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hf
    refine ⟨?_, hf.2⟩
    rcases hf.1 with (h1 | ⟨i, rfl⟩) | rfl
    · exact (hΨ f h1).1
    · exact hS.model.localRing_subset (hS.z_mem i)
    · exact hH0l
  obtain ⟨D, β, hD, hDden, hDΨ, hDψ, hDU, hβK, hβ, hβε, hgβ⟩ := h D₀ hD₀ Ψ' hΨ'
  -- Step 3: the descent over the chart `S`, with `H(0)` itself as the monomial.
  refine exists_isResolvingChart_of_henselDescent_of_chart hU1 ⟨sB, hsB⟩ hBl hH hdeg hg hA hΨ
    hS hSA hBS hD hDden (fun f hf => hDΨ f (by simp [Ψ', hf, (hΨ f hf).2]))
    (fun i => hDΨ _ (by simp [Ψ', hS.z_ne_zero i])) hDψ (fun hU => Or.inl (hDU hU))
    (T₀ := ({H.eval 0} : Finset (HahnSeries ℝ κ)).filter (· ≠ 0)) (r := fun _ => 1)
    (fun t ht => ?_) ?_ hβK hβ hβε hgβ
  · obtain ⟨rfl, ht0⟩ := by simpa using ht
    exact ⟨hDΨ _ (by simp [Ψ', ht0]), hH.1.2.1, one_mem _⟩
  · by_cases h0 : H.eval 0 = 0
    · rw [h0]
      refine (Finset.sum_eq_zero fun x hx => ?_).symm
      simp at hx
    · simp [Finset.filter_singleton, h0]

end Singularity.Monomialization
