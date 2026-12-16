/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.SeparableDegree
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.ResolvingChart
import Singularity.Monomialization.OneVariable.Witness

/-!
# Smallness of resolving charts

Lemma 15.5.1 of Volume 10 of the handbook. The property `RC(l, U, ψ)` asks for resolving charts that are small for a given polynomial `h` small integral at `U`. Let `(a, j)` be a minimal power approximation of `U` over `l` at radius `ρ ≤ 1`, with `q = p^j`, and with `ρ = 1` if `|U| = 1`. If every `A` and `Ψ` have a resolving chart with a monomial `β`, `|β| < ρ^q`, dividing `U^q - a`, then these charts can be made small for `h`.

The proof divides `h` by a monic polynomial `Y^{q'} - a'`: by `Y` if `|U| < 1`, and by `Y^q - a` if `|U| = 1`. This gives `h(U) = (U^{q'} - a') h_3(U) + r(U)` with `deg r < q'`, where the coefficients of `h_3` have absolute value at most `1` and those of `r` have absolute value less than `1`. A toric refinement (Proposition 13.2.2) makes the coefficients of `h_3` and `r` and the monomial dividing `U^{q'} - a'` adapted, and then `h(U)` is a multiple of the full monomial.

The book bounds the coefficients of `r` with Proposition 15.3.7 and the Gauss norm (H10). Here the bound is read off the residues, as follows. If a coefficient of `r` had absolute value `1`, the reduction of `r` would be a non-zero polynomial of degree less than `q'` over the residue field `κ_l`, vanishing at the residue `u` of `U`. But `u^{q'}` is the residue of `a'`, and by minimality no `u^{p^i}` with `p^i < q'` lies in `κ_l`. So `u` is purely inseparable of degree `q'` over `κ_l`, a contradiction. This step uses that `p` is the characteristic exponent of `k`.

## Main definitions

* `residueField L`: the residue field `κ_L` of a subfield `L` of `Ω`, the residues of the elements `f ∈ L` with `|f| ≤ 1`.

## Main results

* `pow_le_natDegree_of_eval_eq_zero`: a non-zero polynomial over `F` vanishing at `x`, where `x^{p^j}` is the first power `x^{p^i}` in `F`, has degree at least `p^j`.
* `IsResolvingChart.exists_refine`: a refinement of a resolving chart is a resolving chart in which given monomials are adapted.
* `IsSmallIntegral.exists_eq_mul_add`: the division of `h` by `Y^{q'} - a'`.
* `exists_data_resolvingChart_isSmallFor`: Lemma 15.5.1(b) pointwise, for one `h`, `A` and `Ψ`, with the set `Ψ'` at which a chart is needed.
* `resolvingChart_isSmallFor`: Lemma 15.5.1(b).
* `resolvingChartsExist_of_absVal_lt_one`: Lemma 15.5.1(a).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

section Inseparable

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Let `p` be the characteristic exponent of `F`. If `x^{p^j}` lies in `F` and no `x^{p^i}` with `i < j` does, then every non-zero polynomial with coefficients in `F` vanishing at `x` has degree at least `p^j`: the minimal polynomial of `x` over `F` is `Y^{p^n} - y` with `n ≥ j`. -/
theorem pow_le_natDegree_of_eval_eq_zero (p : ℕ) [ExpChar F p] {x : K} {j : ℕ}
    (hj : x ^ p ^ j ∈ (algebraMap F K).range)
    (hlow : ∀ i < j, x ^ p ^ i ∉ (algebraMap F K).range) {g : K[X]}
    (hgF : g ∈ lifts (algebraMap F K)) (hg : g ≠ 0) (hgx : g.eval x = 0) :
    p ^ j ≤ g.natDegree := by
  obtain ⟨g, rfl⟩ := (mem_lifts _).1 hgF
  obtain ⟨n, y, hn⟩ := (minpoly.natSepDegree_eq_one_iff_eq_X_pow_sub_C p).1
    ((minpoly.natSepDegree_eq_one_iff_pow_mem p).2 ⟨j, hj⟩)
  have hxy : x ^ p ^ n = algebraMap F K y := by
    have h := minpoly.aeval F x
    rwa [hn, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  have hjn : j ≤ n := not_lt.1 fun hnj => hlow n hnj ⟨y, hxy.symm⟩
  have hle := minpoly.degree_le_of_ne_zero F x (p := g)
    (fun h0 => hg (by rw [h0, Polynomial.map_zero]))
    (by rwa [aeval_def, ← eval_map])
  rw [hn] at hle
  rw [natDegree_map]
  calc p ^ j ≤ p ^ n := Nat.pow_le_pow_right (expChar_pos F p) hjn
    _ = (X ^ p ^ n - C y).natDegree := natDegree_X_pow_sub_C.symm
    _ ≤ g.natDegree := natDegree_le_natDegree hle

end Inseparable

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Residue

/-- Elements of absolute value at most `1` with the same residue are at distance less than `1`. -/
theorem absVal_sub_lt_one_of_residue_eq {f g : HahnSeries ℝ κ} (hf : absVal f ≤ 1)
    (hg : absVal g ≤ 1) (h : residue f = residue g) : absVal (f - g) < 1 := by
  have h' := absVal.map_sub_lt (absVal_sub_C_residue_lt_one hf) (absVal_sub_C_residue_lt_one hg)
  rwa [h, sub_sub_sub_cancel_right] at h'

/-- The residue map on the closed unit ball `|f| ≤ 1` of `Ω`, a ring homomorphism to `κ`. -/
def integerResidueHom : (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).integer →+* κ where
  toFun f := residue (f : HahnSeries ℝ κ)
  map_one' := by simp [residue, HahnSeries.coeff_one]
  map_mul' f g := residue_mul f.2 g.2
  map_zero' := by simp [residue]
  map_add' f g := residue_add _ _

/-- The residue field `κ_L` of a subfield `L` of `Ω`: the residues of the elements `f ∈ L` with `|f| ≤ 1`, a subfield of `κ` containing `k`. -/
def residueField (L : IntermediateField k (HahnSeries ℝ κ)) : IntermediateField k κ where
  carrier := residueSet L
  mul_mem' := by
    rintro _ _ ⟨f, ⟨hf, hf1⟩, rfl⟩ ⟨g, ⟨hg, hg1⟩, rfl⟩
    exact ⟨f * g, ⟨L.mul_mem hf hg, by rw [map_mul]; exact mul_le_one' hf1 hg1⟩,
      residue_mul hf1 hg1⟩
  add_mem' := by
    rintro _ _ ⟨f, ⟨hf, hf1⟩, rfl⟩ ⟨g, ⟨hg, hg1⟩, rfl⟩
    exact ⟨f + g, ⟨L.add_mem hf hg, absVal.map_add_le hf1 hg1⟩, residue_add f g⟩
  algebraMap_mem' c := ⟨algebraMap k _ c, ⟨L.algebraMap_mem c,
    by rw [HahnSeries.algebraMap_apply]; exact absVal_C_le_one _⟩,
    by rw [HahnSeries.algebraMap_apply, residue_C]⟩
  inv_mem' := by
    rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
    by_cases h0 : residue f = 0
    · exact ⟨0, ⟨L.zero_mem, by simp⟩, by rw [h0, inv_zero]; simp [residue]⟩
    have h1 : absVal f = 1 :=
      hf1.antisymm (not_lt.1 fun h => h0 (residue_eq_zero_of_absVal_lt_one h))
    have hf0 : f ≠ 0 := fun h => by simp [h] at h1
    have hi1 : absVal f⁻¹ = 1 := by rw [map_inv₀, h1, inv_one]
    refine ⟨f⁻¹, ⟨L.inv_mem hf, hi1.le⟩, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← residue_mul hi1.le hf1, inv_mul_cancel₀ hf0]
    simp [residue, HahnSeries.coeff_one]

theorem mem_residueField {L : IntermediateField k (HahnSeries ℝ κ)} {f : HahnSeries ℝ κ}
    (hf : f ∈ L) (hf1 : absVal f ≤ 1) : residue f ∈ residueField L :=
  ⟨f, ⟨hf, hf1⟩, rfl⟩

end Residue

variable {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- A polynomial over `l` with coefficients of absolute value at most `1` has `|g(U)| ≤ 1` when `|U| ≤ 1`. -/
theorem absVal_aeval_le_one (hU : absVal U ≤ 1) {g : l[X]}
    (hg : ∀ i, absVal (g.coeff i : HahnSeries ℝ κ) ≤ 1) : absVal (aeval U g) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine absVal.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, map_pow]
  exact mul_le_one' (hg i) (pow_le_one' hU i)

/-- Proof of Lemma 15.5.1(b), the division of `h` by `Y^{q'} - a'` with `q' = p^m`: let `p` be the characteristic exponent of `k`, `|U| ≤ 1`, `h ∈ l[Y]` small integral at `U`, and `a' ∈ l` with `|U^{q'} - a'| < 1`, such that no `c ∈ l` has `|U^{p^i} - c| < 1` with `i < m`. Then `h(U) = (U^{q'} - a') h_3(U) + r(U)` with `h_3, r ∈ l[Y]`, the coefficients of `h_3` of absolute value at most `1` and those of `r` of absolute value less than `1`. -/
theorem IsSmallIntegral.exists_eq_mul_add (p : ℕ) [ExpChar k p] {h : l[X]}
    (hh : IsSmallIntegral l U h) (hU : absVal U ≤ 1) {a : HahnSeries ℝ κ} (ha : a ∈ l) {m : ℕ}
    (hUa : absVal (U ^ p ^ m - a) < 1)
    (hlow : ∀ i < m, ∀ c ∈ l, ¬ absVal (U ^ p ^ i - c) < 1) :
    ∃ h₃ r : l[X], (∀ i, absVal (h₃.coeff i : HahnSeries ℝ κ) ≤ 1) ∧
      (∀ i, absVal (r.coeff i : HahnSeries ℝ κ) < 1) ∧
      aeval U h = (U ^ p ^ m - a) * aeval U h₃ + aeval U r := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (expChar_pos k p).ne'
  have hUq : absVal (U ^ p ^ m) ≤ 1 := by rw [map_pow]; exact pow_le_one' hU _
  have ha1 : absVal a ≤ 1 := by simpa using absVal.map_sub_le hUq hUa.le
  -- The ring `O` of the elements of `l` of absolute value at most `1`.
  set O := (absVal.comap (algebraMap l (HahnSeries ℝ κ))).integer
  have hO : ∀ x : O, absVal ((x : l) : HahnSeries ℝ κ) ≤ 1 := fun x => x.2
  obtain ⟨H, hH⟩ := (mem_lifts h).1 ((lifts_iff_coeff_lifts (f := O.subtype) h).2
    fun n => ⟨⟨h.coeff n, hh.1 n⟩, rfl⟩)
  -- The monic divisor `G = Y^{q'} - a'` over `O`.
  set G : O[X] := X ^ p ^ m - C ⟨⟨a, ha⟩, ha1⟩
  have hG : G.Monic := monic_X_pow_sub_C _ hq
  have hGq : G.natDegree = p ^ m := natDegree_X_pow_sub_C
  have hG1 : G ≠ 1 := fun h1 => hq (by rw [← hGq, h1, natDegree_one])
  set R := H %ₘ G
  have heq : aeval U h = (U ^ p ^ m - a) * aeval U ((H /ₘ G).map O.subtype) +
      aeval U (R.map O.subtype) := by
    conv_lhs => rw [← hH, ← modByMonic_add_div H G]
    rw [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, add_comm]
    congr 2
    simp [G]
  refine ⟨_, _, fun i => by rw [coeff_map]; exact hO _, fun i => ?_, heq⟩
  -- The coefficients of `r` are small, by the residue argument.
  have hr : absVal (aeval U (R.map O.subtype)) < 1 := by
    rw [eq_sub_of_add_eq' heq.symm]
    refine absVal.map_sub_lt hh.2 ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right (by positivity)
      (absVal_aeval_le_one hU fun i => by rw [coeff_map]; exact hO _)).trans_lt hUa
  rw [coeff_map]
  by_contra hi
  have hRi : absVal ((R.coeff i : l) : HahnSeries ℝ κ) = 1 := (hO _).antisymm (not_lt.1 hi)
  let ι : O →+* absVal.integer :=
    ((algebraMap l (HahnSeries ℝ κ)).comp O.subtype).codRestrict _ hO
  let u : absVal.integer := ⟨U, hU⟩
  have : ExpChar (residueField l) p :=
    expChar_of_injective_algebraMap (algebraMap k (residueField l)).injective p
  have hle := pow_le_natDegree_of_eval_eq_zero (F := residueField l) p (x := residue U) (j := m)
    ⟨⟨residue a, mem_residueField ha ha1⟩, by
      rw [← residue_pow hU]; exact (residue_eq_of_absVal_sub_lt_one hUa).symm⟩
    (fun i him ⟨⟨_, c, ⟨hc, hc1⟩, rfl⟩, hci⟩ => hlow i him c hc
      (absVal_sub_lt_one_of_residue_eq (by rw [map_pow]; exact pow_le_one' hU _) hc1
        (by rw [residue_pow hU]; exact hci.symm)))
    (g := R.map (integerResidueHom.comp ι))
    ((lifts_iff_coeff_lifts _).2 fun n => by
      rw [coeff_map]
      exact ⟨⟨_, mem_residueField (R.coeff n : l).2 (hO _)⟩, rfl⟩)
    (fun h0 => residue_ne_zero_of_absVal_eq_one hRi (by
      have h0i := congrArg (coeff · i) h0
      rw [coeff_map, coeff_zero] at h0i
      exact h0i))
    (by
      have hev : ((eval₂ ι u R : absVal.integer) : HahnSeries ℝ κ) = aeval U (R.map O.subtype) := by
        rw [aeval_def, eval₂_map]
        exact hom_eval₂ R ι (Subring.subtype _) u
      change eval (integerResidueHom u) _ = 0
      rw [eval_map, ← hom_eval₂]
      change residue _ = 0
      rw [hev]
      exact residue_eq_zero_of_absVal_lt_one hr)
  exact (natDegree_map_le.trans_lt ((natDegree_modByMonic_lt H hG hG1).trans_eq
    hGq)).not_ge hle

variable {ψ : l[X]} {A : Subalgebra k (HahnSeries ℝ κ)} {Ψ : Finset (HahnSeries ℝ κ)}
  {C : Chart k κ}

/-- A resolving chart for `(l, U, ψ; A, Ψ)` is one for `(l, U, ψ; A, Ψ')` with `Ψ' ⊆ Ψ`. -/
theorem IsResolvingChart.mono {Ψ' : Finset (HahnSeries ℝ κ)}
    (hC : IsResolvingChart l U ψ A Ψ C) (h : Ψ' ⊆ Ψ) : IsResolvingChart l U ψ A Ψ' C :=
  { hC with isAdapted := fun f hf => hC.isAdapted f (h hf) }

/-- Proof of Lemma 15.5.1, improving a chart: for a resolving chart `C` for `(l, U, ψ; A, Ψ)` and a finite set `Θ` of monomials of `C`, a toric refinement `C'` of `C` (Proposition 13.2.2) is a resolving chart for `(l, U, ψ; A, Ψ)` with `R_C ⊆ R_{C'}` in which the elements of `Θ` are adapted. -/
theorem IsResolvingChart.exists_refine (hC : IsResolvingChart l U ψ A Ψ C)
    (Θ : Finset (HahnSeries ℝ κ)) (hΘ : ∀ f ∈ Θ, IsMonomial C f) :
    ∃ C' : Chart k κ, IsResolvingChart l U ψ A Ψ C' ∧ C.ring ≤ C'.ring ∧
      ∀ f ∈ Θ, IsAdapted C' f := by
  classical
  -- The monomial `β_U` of Definition 15.2.1(iv), if `|U| < 1`.
  obtain ⟨T, hT, hTU⟩ : ∃ T : Finset (HahnSeries ℝ κ), (∀ f ∈ T, IsMonomial C f) ∧
      (absVal U < 1 → ∃ β ∈ T, absVal β = absVal U ∧ U / β ∈ C.ring) := by
    by_cases hU : absVal U < 1
    · obtain ⟨β, hβ, hβU, hUβ⟩ := hC.exists_monomial hU
      exact ⟨{β}, by simpa using hβ, fun _ => ⟨β, Finset.mem_singleton_self _, hβU, hUβ⟩⟩
    · exact ⟨∅, by simp, fun h => absurd h hU⟩
  obtain ⟨b, hmc, hR, -, -, -, hden, hadapt, -⟩ := exists_toricRefinement hC.isMonomialChart
    (Θ ∪ Ψ ∪ insert (aeval U ψ) T) fun f hf => by
      simp only [Finset.mem_union, Finset.mem_insert] at hf
      rcases hf with (hf | hf) | rfl | hf
      · exact hΘ f hf
      · exact (hC.isAdapted f hf).1
      · exact hC.isMonomial_aeval
      · exact hT f hf
  refine ⟨toricChart C b, ⟨hmc, hden (Algebra.adjoin k _).toSubring hC.hasMonomialDenominators,
    fun f hf => hadapt f (by simp [hf]), (hadapt _ (by simp)).1, fun hU => ?_⟩, hR,
    fun f hf => hadapt f (by simp [hf])⟩
  obtain ⟨β, hβ, hβU, hUβ⟩ := hTU hU
  exact ⟨β, (hadapt β (by simp [hβ])).1, hβU, hR hUβ⟩

/-- Proof of Lemma 15.5.1(b), the last step: let `C` be a resolving chart for `(l, U, ψ; A, Ψ)` and `Θ` a finite set of monomials of `C`. Let `h_3, r ∈ l[Y]`, with the coefficients of `h_3` of absolute value at most `1` and those of `r` of absolute value less than `1`, and with the non-zero coefficients in `Ψ`. Let `w = β s` with `β` a monomial of `C`, `|β| < 1` and `s ∈ R_C`. Then a refinement `C'` of `C` is a resolving chart for `(l, U, ψ; A, Ψ)` with `R_C ⊆ R_{C'}`, in which the elements of `Θ` are adapted and which is small for `w h_3(U) + r(U)`. -/
theorem IsResolvingChart.exists_isSmallFor (hC : IsResolvingChart l U ψ A Ψ C)
    (Θ : Finset (HahnSeries ℝ κ)) (hΘ : ∀ f ∈ Θ, IsMonomial C f) {h₃ r : l[X]}
    (hh₃ : ∀ i, absVal (h₃.coeff i : HahnSeries ℝ κ) ≤ 1)
    (hr : ∀ i, absVal (r.coeff i : HahnSeries ℝ κ) < 1)
    (hΨ₃ : ∀ i, h₃.coeff i ≠ 0 → (h₃.coeff i : HahnSeries ℝ κ) ∈ Ψ)
    (hΨr : ∀ i, r.coeff i ≠ 0 → (r.coeff i : HahnSeries ℝ κ) ∈ Ψ) {β w : HahnSeries ℝ κ}
    (hβ : IsMonomial C β) (hβ1 : absVal β < 1) (hw : w / β ∈ C.ring) :
    ∃ C' : Chart k κ, IsResolvingChart l U ψ A Ψ C' ∧ C.ring ≤ C'.ring ∧
      (∀ f ∈ Θ, IsAdapted C' f) ∧ IsSmallFor C' (w * aeval U h₃ + aeval U r) := by
  classical
  obtain ⟨C', hC', hR, hΘ'⟩ := hC.exists_refine (insert β Θ) fun f hf =>
    (Finset.mem_insert.1 hf).elim (fun h => h ▸ hβ) (hΘ f)
  refine ⟨C', hC', hR, fun f hf => hΘ' f (Finset.mem_insert_of_mem hf), ?_⟩
  have hz : ∏ i, C'.z i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC'.isMonomialChart.z_ne_zero i
  have hβ0 : β ≠ 0 := by
    obtain ⟨e, he, m, rfl⟩ := hβ
    exact mul_ne_zero he.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hC.isMonomialChart.z_ne_zero i))
  have hU : U ∈ C'.ring := hC'.hasMonomialDenominators.1 (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hβz : β / ∏ i, C'.z i ∈ C'.ring := (hΘ' β (Finset.mem_insert_self _ _)).2.2 hβ1
  unfold IsSmallFor
  rw [add_div, show w * aeval U h₃ / ∏ i, C'.z i = (β / ∏ i, C'.z i) * (w / β) * aeval U h₃ by
    field_simp]
  refine add_mem (mul_mem (mul_mem hβz (hR hw)) ?_) ?_
  · rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    refine mul_mem ?_ (pow_mem hU _)
    by_cases h0 : h₃.coeff i = 0
    · simp [h0]
    · exact (hC'.isAdapted _ (hΨ₃ i h0)).2.1 (hh₃ i)
  · rw [aeval_eq_sum_range, Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_div_right_comm]
    refine mul_mem ?_ (pow_mem hU _)
    by_cases h0 : r.coeff i = 0
    · simp [h0]
    · exact (hC'.isAdapted _ (hΨr i h0)).2.2 (hr i)

/-- Lemma 15.5.1(b), smallness, pointwise: let `p` be the characteristic exponent of `k`, `|U| ≤ 1`, `ψ ∈ l[Y]`, and `(a, j)` a minimal power approximation of `U` over `l` at radius `ρ`, with `q = p^j`; if `|U| = 1`, assume `ρ = 1`. Then for every `h ∈ l[Y]` small integral at `U`, every `A` and every finite `Ψ ⊆ l^×` there is a finite `Ψ' ⊆ l^×` (`Ψ` with the coefficients of the quotient and the remainder of `h`) such that a resolving chart `C` for `(l, U, ψ; A, Ψ')` with a monomial `β` of `C` such that `|β| < ρ^q` and `(U^q - a) / β ∈ R_C` gives such a chart for `(l, U, ψ; A, Ψ)` that is also small for `h`, with the same `β`. -/
theorem exists_data_resolvingChart_isSmallFor (p : ℕ) [ExpChar k p] (hU : absVal U ≤ 1)
    (ψ : l[X]) {ρ : ℝ≥0} {a : HahnSeries ℝ κ} {j : ℕ}
    (ha : IsMinimalPowerApproximation p l U ρ a j) (hρU : absVal U = 1 → ρ = 1)
    {h : l[X]} (hh : IsSmallIntegral l U h) (A : Subalgebra k (HahnSeries ℝ κ))
    (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ Ψ' : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ', f ∈ l ∧ f ≠ 0) ∧
      ∀ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ' C →
        IsMonomial C β → absVal β < ρ ^ p ^ j → (U ^ p ^ j - a) / β ∈ C.ring →
        ∃ C' : Chart k κ, IsResolvingChart l U ψ A Ψ C' ∧ IsSmallFor C' (aeval U h) ∧
          IsMonomial C' β ∧ absVal β < ρ ^ p ^ j ∧ (U ^ p ^ j - a) / β ∈ C'.ring := by
  classical
  -- The divisor `Y^{q'} - a'`: `Y` if `|U| < 1`, and `Y^q - a` if `|U| = 1`, with a monomial
  -- `β'` of absolute value less than `1` dividing `U^{q'} - a'` in the charts of `hC`.
  obtain ⟨a', m, ha', hUa', hlow, hw⟩ : ∃ (a' : HahnSeries ℝ κ) (m : ℕ), a' ∈ l ∧
      absVal (U ^ p ^ m - a') < 1 ∧ (∀ i < m, ∀ c ∈ l, ¬ absVal (U ^ p ^ i - c) < 1) ∧
      ∀ (Ψ' : Finset (HahnSeries ℝ κ)) (C : Chart k κ) (β : HahnSeries ℝ κ),
        IsResolvingChart l U ψ A Ψ' C → IsMonomial C β → absVal β < ρ ^ p ^ j →
          (U ^ p ^ j - a) / β ∈ C.ring →
            ∃ β', IsMonomial C β' ∧ absVal β' < 1 ∧ (U ^ p ^ m - a') / β' ∈ C.ring := by
    by_cases hU1 : absVal U < 1
    · refine ⟨0, 0, l.zero_mem, by simpa using hU1, fun i hi => absurd hi (Nat.not_lt_zero i),
        fun Ψ' C β hC' _ _ _ => ?_⟩
      obtain ⟨β', hβ', hβU, hUβ⟩ := hC'.exists_monomial hU1
      exact ⟨β', hβ', hβU ▸ hU1, by simpa using hUβ⟩
    · obtain rfl := hρU (hU.antisymm (not_lt.1 hU1))
      exact ⟨a, j, ha.2.1.1, by simpa using ha.2.1.2,
        fun i hi c hc hlt => ha.2.2 i hi c ⟨hc, by simpa using hlt⟩,
        fun _ _ β _ hβ hβ1 hUβ => ⟨β, hβ, by simpa using hβ1, hUβ⟩⟩
  obtain ⟨h₃, r, hh₃, hr, heq⟩ := hh.exists_eq_mul_add p hU ha' hUa' hlow
  -- A chart for `Ψ` enlarged by the non-zero coefficients of `h_3` and `r`.
  set Ψ' := Ψ ∪ h₃.support.image (fun i => (h₃.coeff i : HahnSeries ℝ κ)) ∪
    r.support.image (fun i => (r.coeff i : HahnSeries ℝ κ))
  have hΨ' : ∀ f ∈ Ψ', f ∈ l ∧ f ≠ 0 := by
    intro f hf
    simp only [Ψ', Finset.mem_union, Finset.mem_image, mem_support_iff] at hf
    rcases hf with (hf | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact hΨ f hf
    · exact ⟨(h₃.coeff i).2, by simpa using hi⟩
    · exact ⟨(r.coeff i).2, by simpa using hi⟩
  refine ⟨Ψ', hΨ', fun C β hC' hβ hβρ hUβ => ?_⟩
  obtain ⟨β', hβ', hβ'1, hw'⟩ := hw Ψ' C β hC' hβ hβρ hUβ
  obtain ⟨C', hC'', hR, hΘ, hsmall⟩ := hC'.exists_isSmallFor {β} (by simpa using hβ) hh₃ hr
    (fun i hi => Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hi))))
    (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hi)))
    hβ' hβ'1 hw'
  refine ⟨C', hC''.mono fun f hf => by simp [Ψ', hf], by rw [heq]; exact hsmall,
    (hΘ β (Finset.mem_singleton_self _)).1, hβρ, hR hUβ⟩

/-- Lemma 15.5.1(b), smallness: let `p` be the characteristic exponent of `k`, `|U| ≤ 1`, `ψ ∈ l[Y]`, `ρ ≤ 1` and `(a, j)` a minimal power approximation of `U` over `l` at radius `ρ`, with `q = p^j`; if `|U| = 1`, assume `ρ = 1`. Suppose that for every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there are a resolving chart `C` for `(l, U, ψ; A, Ψ)` and a monomial `β` of `C` with `|β| < ρ^q` and `(U^q - a) / β ∈ R_C`. Then for every `h ∈ l[Y]` small integral at `U`, every `A` and every `Ψ` there is such a chart that is also small for `h`. -/
theorem resolvingChart_isSmallFor (p : ℕ) [ExpChar k p] (hU : absVal U ≤ 1) (ψ : l[X])
    {ρ : ℝ≥0} {a : HahnSeries ℝ κ} {j : ℕ} (ha : IsMinimalPowerApproximation p l U ρ a j)
    (hρU : absVal U = 1 → ρ = 1)
    (hC : ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
        ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
          IsMonomial C β ∧ absVal β < ρ ^ p ^ j ∧ (U ^ p ^ j - a) / β ∈ C.ring)
    {h : l[X]} (hh : IsSmallIntegral l U h) (A : Subalgebra k (HahnSeries ℝ κ))
    (hA : IsAffineModelIn l A) (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
      IsSmallFor C (aeval U h) ∧ IsMonomial C β ∧ absVal β < ρ ^ p ^ j ∧
      (U ^ p ^ j - a) / β ∈ C.ring := by
  obtain ⟨Ψ', hΨ', H⟩ := exists_data_resolvingChart_isSmallFor p hU ψ ha hρU hh A Ψ hΨ
  obtain ⟨C, β, hC', hβ, hβρ, hUβ⟩ := hC A hA Ψ' hΨ'
  obtain ⟨C', hC''⟩ := H C β hC' hβ hβρ hUβ
  exact ⟨C', β, hC''⟩

/-- Lemma 15.5.1(a): let `p` be the characteristic exponent of `k`, `|U| < 1` and `ψ ∈ l[Y]`. If `(l, U, ψ; A, Ψ)` has a resolving chart for every affine model `A` of `l` and every finite `Ψ ⊆ l^×`, then `RC(l, U, ψ)` holds. It is Lemma 15.5.1(b) with `(a, j) = (0, 0)` and `ρ = 1`. -/
theorem resolvingChartsExist_of_absVal_lt_one (p : ℕ) [ExpChar k p] (hU : absVal U < 1)
    {ψ : l[X]} (hC : ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
        ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C) :
    ResolvingChartsExist l U ψ := by
  intro g hg A hA Ψ hΨ
  obtain ⟨C, -, hC', hCg, -⟩ := resolvingChart_isSmallFor p hU.le ψ (ρ := 1) (a := 0) (j := 0)
    ⟨one_pos, ⟨zero_mem l, by simpa using hU⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    (fun h => absurd h hU.ne)
    (fun A hA Ψ hΨ => by
      obtain ⟨C, hC'⟩ := hC A hA Ψ hΨ
      obtain ⟨β, hβ, hβU, hUβ⟩ := hC'.exists_monomial hU
      exact ⟨C, β, hC', hβ, by simpa [hβU] using hU, by simpa using hUβ⟩)
    hg A hA Ψ hΨ
  exact ⟨C, hC', hCg⟩

end Singularity.Monomialization
