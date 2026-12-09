/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Singularity.Charts.RealExtension
import Singularity.Monomialization.Valuation.PerfectHullDefect
import Singularity.Valuation.Chevalley
import Singularity.Valuation.ExtensionComparable
import Singularity.Valuation.HenselizationClosure
import Singularity.Valuation.T1HenselExtension

/-!
# The fields of the example E3

Proposition 4.7.5 of Volume 10 of the handbook, for the fields of the book. `Valuation/PerfectHullDefect.lean` proves the proposition from the hypotheses `IsE3Datum`, from `v` henselian on `K` and from `Γ̃` archimedean. This file constructs the fields of the book and checks these hypotheses for them.

Let `k` be a field of characteristic `p` and `Ω` an algebraically closed field over `k`, with a valuation ring `W` that is trivial on `k` and has archimedean values, and let `x ∈ Ω` with `0 < w(x)`. Let `x^{1/p^m}` be compatible `p`-power roots of `x` in `Ω` (`Singularity.Monomialization.e3Root`), `L = ⋃_m k(x^{1/p^m})` (`Singularity.Monomialization.e3Union`), and `L^h` the henselization of `L` in `Ω` (`Singularity.Monomialization.e3Hens`, the field `Singularity.henselizationOver` of Target T1). For `ϑ ∈ Ω` with `ϑ^p - ϑ = x⁻¹`, the hypotheses `IsE3Datum` hold for `L^h`, so Proposition 4.7.5(a)-(d) hold for `L^h(ϑ) / L^h`, with only the named input `RamificationTheory` of `Valuation/PerfectHullDefect.lean` in (c) and (d).

The book takes `k` perfect, `Ω` an algebraic closure of `k(x)` and `w` an extension of the `x`-adic valuation. Then `L` is the perfect hull of `k(x)`. `Singularity.Monomialization.exists_e3Valuation` constructs such a `w` on the algebraic closure of `RatFunc k`, and `Singularity.Monomialization.exists_e3` states the proposition for it. The proof does not use that `k` is perfect.

## The proof

The hypotheses `IsE3Datum` are checked as in the book.

* The values of `k(x^{1/p^m})` are multiples of `w(x^{1/p^m})`: a nonzero polynomial `f` over `k` has `w(f(y)) = w(y)^n` for `0 < w(y) < 1`, where `n` is the order of `f` at `0`, since `w` is trivial on `k` (`Singularity.Monomialization.valuation_aeval_eq`).
* Each element of `L^h` is close to an element of some `k(x^{1/p^m})`. The book embeds `L^h` into the completion of `L`. Here `L^h` lies in the closure of `L` in `Ω` (`Singularity.henselizationOver_le_valuationClosure`), and `L` is the increasing union of the `k(x^{1/p^m})`.
* `v` is henselian on `L^h` in the sense of the book: each algebraic extension has a unique extension of `v`. Target T1 proves that the valuation ring of `L^h` is a henselian local ring. Conjugates over a henselian field have the same value (`Singularity.valuation_eq_of_isConjRoot_of_henselian`). So if `W'` is a valuation ring of `Ω` with the restriction of `W` to `L^h`, the coefficients of the minimal polynomial of an element of `W` algebraic over `L^h` lie in `W'`, and the element lies in `W'`. Two comparable extensions are equal (`Singularity.ValuationSubring.eq_of_le_of_comap_eq`), and each valuation ring of an algebraic extension extends to `Ω` (Chevalley). This gives `Singularity.Monomialization.isHenselian_of_henselianLocalRing`.
* `Γ̃` is archimedean if the values of `W` are (`Singularity.Monomialization.archimedean_valueHull`).

## Main results

* `Singularity.Monomialization.isHenselian_of_henselianLocalRing`: a subfield `E` of an algebraically closed field `Ω` whose valuation ring is a henselian local ring is henselian in the sense of the book.
* `Singularity.Monomialization.archimedean_valueHull`: `Γ̃` is archimedean if the values of `W` are.
* `Singularity.Monomialization.isE3Datum`: the hypotheses `IsE3Datum` hold for `L^h`.
* `Singularity.Monomialization.e3_distanceCut_eq`: Proposition 4.7.5(b) for `L^h`, `dist(ϑ, L^h) = 0^-`.
* `Singularity.Monomialization.e3_isArtinSchreierDefectExtension` and `Singularity.Monomialization.e3_isIndependentDefectExtension`: Proposition 4.7.5(c) and (d) for `L^h`.
* `Singularity.Monomialization.exists_e3Valuation` and `Singularity.Monomialization.exists_e3`: the valuation of the book on the algebraic closure of `k(x)`, and Proposition 4.7.5 for it.
-/

open Polynomial

open scoped NNReal WithZero

universe u

namespace Singularity.Monomialization

section Henselian

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]

/-- If `W ∩ E` is henselian and `W' ∩ E = W ∩ E`, each `z ∈ W` integral over `E` lies in `W'`: the conjugates of `z` have the value of `z`, so the coefficients of its minimal polynomial lie in `W ∩ E`. -/
theorem mem_of_comap_eq_of_henselian (W : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap E Ω))] {W' : ValuationSubring Ω}
    (hW' : W'.comap (algebraMap E Ω) = W.comap (algebraMap E Ω)) {z : Ω} (hint : IsIntegral E z)
    (hz : z ∈ W) : z ∈ W' := by
  set f := minpoly E z with hf
  have hmem : f.map (algebraMap E Ω) ∈ lifts W.subtype := by
    rw [(IsAlgClosed.splits (f.map (algebraMap E Ω))).eq_prod_roots_of_monic
      ((minpoly.monic hint).map _), lifts_iff_liftsRing]
    refine Subring.multiset_prod_mem _ _ fun g hg => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hg
    have hr0 : aeval r f = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots'.1 hr).2
    have hrW : r ∈ W := by
      rw [← W.valuation_le_one_iff, valuation_eq_of_isConjRoot_of_henselian W hint
        (isConjRoot_of_aeval_eq_zero hint hr0), W.valuation_le_one_iff]
      exact hz
    exact Subring.sub_mem _ ((lifts_iff_liftsRing _ _).1 (X_mem_lifts _))
      ((lifts_iff_liftsRing _ _).1 (C_mem_lifts W.subtype ⟨r, hrW⟩))
  have hcoef : ∀ n, algebraMap E Ω (f.coeff n) ∈ W' := fun n => by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).1 hmem n
    have h : f.coeff n ∈ W.comap (algebraMap E Ω) := by
      rw [ValuationSubring.mem_comap, ← coeff_map, ← hc]
      exact c.2
    rw [← hW'] at h
    exact h
  set O := W'.valuation.valuationSubring
  obtain ⟨F, hF, -, hFm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := O.subtype) (f.map (algebraMap E Ω))).2
      fun n => ⟨⟨(f.map (algebraMap E Ω)).coeff n, by
        rw [coeff_map, Valuation.mem_valuationSubring_iff, W'.valuation_le_one_iff]
        exact hcoef n⟩, rfl⟩) ((minpoly.monic hint).map _)
  have h := (Valuation.valuationSubring.integers (v := W'.valuation)).mem_of_integral
    (x := z) ⟨F, hFm, by
      rw [← eval_map]
      change eval z (F.map O.subtype) = 0
      rw [hF, eval_map_algebraMap]
      exact minpoly.aeval E z⟩
  rwa [Valuation.mem_integer_iff, W'.valuation_le_one_iff] at h

/-- **A henselian local ring is henselian in the sense of the book.** Let `Ω` be algebraically closed. If the valuation ring `W ∩ E` of a subfield `E` is a henselian local ring, then `W ∩ E` has a unique extension to each algebraic extension of `E`. -/
theorem isHenselian_of_henselianLocalRing (W : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap E Ω))] : IsHenselian (W.comap (algebraMap E Ω)) := by
  intro M _ _ _
  let ι : M →ₐ[E] Ω := IsAlgClosed.lift
  let : Algebra M Ω := ι.toRingHom.toAlgebra
  have hι : (algebraMap M Ω).comp (algebraMap E M) = algebraMap E Ω := ι.comp_algebraMap
  have key : ∀ B : ValuationSubring M, IsExtension (W.comap (algebraMap E Ω)) B →
      B = W.comap (algebraMap M Ω) := by
    intro B hB
    obtain ⟨B', hB'⟩ := ValuationSubring.exists_comap_eq (L := Ω) B
    have hcomap : B'.comap (algebraMap E Ω) = W.comap (algebraMap E Ω) := by
      have h := congrArg (fun A : ValuationSubring M => A.comap (algebraMap E M)) hB'
      simp only [ValuationSubring.comap_comap, hι] at h
      exact h.trans hB
    refine (ValuationSubring.eq_of_le_of_comap_eq (K := E) (fun z hz => ?_) ?_).symm
    · rw [← hB', ValuationSubring.mem_comap]
      exact mem_of_comap_eq_of_henselian W hcomap
        ((Algebra.IsIntegral.isIntegral (R := E) z).map ι) hz
    · rw [ValuationSubring.comap_comap, hι]
      exact Eq.symm hB
  obtain ⟨B, hB⟩ := ValuationSubring.exists_comap_eq (L := M) (W.comap (algebraMap E Ω))
  exact ⟨B, hB, fun B₂ hB₂ => (key B₂ hB₂).trans (key B hB).symm⟩

end Henselian

section Archimedean

variable {L : Type u} [Field L] {W : ValuationSubring L}

/-- If the values of `W` are archimedean, so is `Γ̃`. -/
theorem archimedean_valueHull
    (harch : ∀ e y : L, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    Archimedean (ValueHull W) := by
  refine ⟨fun x {g} hg => ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · exact ⟨0, by rwa [zero_smul]⟩
  obtain ⟨s, hs, e, he, hse⟩ := exists_nsmul_eq_hullVal g
  obtain ⟨r, hr, y, hy, hry⟩ := exists_nsmul_eq_hullVal x
  have he1 : W.valuation e < 1 := by
    rw [← map_one W.valuation, ← hullVal_lt_hullVal_iff one_ne_zero he, hullVal_one, ← hse]
    exact nsmul_pos hg hs.ne'
  obtain ⟨n, hn⟩ := harch e y he1 hy
  refine ⟨n * s, ?_⟩
  have h1 : hullVal W y < hullVal W (e ^ n) := by
    rw [hullVal_lt_hullVal_iff hy (pow_ne_zero n he), map_pow]
    exact hn
  rw [hullVal_pow he, ← hse, ← hry, smul_smul] at h1
  calc x = 1 • x := (one_nsmul x).symm
    _ ≤ r • x := nsmul_le_nsmul_left hx.le hr
    _ ≤ (n * s) • g := h1.le

/-- The values of a valuation with values in `ℝ≥0` are archimedean. -/
theorem exists_pow_valuation_lt (w : Valuation L ℝ≥0) {e y : L}
    (he : w.valuationSubring.valuation e < 1) (hy : y ≠ 0) :
    ∃ n : ℕ, w.valuationSubring.valuation e ^ n < w.valuationSubring.valuation y := by
  have hw := Valuation.isEquiv_valuation_valuationSubring w
  have he' : w e < 1 := by
    rw [← map_one w, hw.lt_iff_lt, map_one]
    exact he
  obtain ⟨n, hn⟩ := _root_.exists_pow_lt_of_lt_one ((w.pos_iff).2 hy) he'
  refine ⟨n, ?_⟩
  rw [← map_pow, ← hw.lt_iff_lt, map_pow]
  exact hn

end Archimedean

section Values

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- If `w` is trivial on `k` and `0 < w(y) < 1`, a nonzero polynomial `f` over `k` has `w(f(y)) = w(y)^n`, where `n` is the order of `f` at `0`. -/
theorem valuation_aeval_eq (hk : ∀ a : k, a ≠ 0 → W.valuation (algebraMap k Ω a) = 1) {y : Ω}
    (hy0 : y ≠ 0) (hy1 : W.valuation y < 1) {f : k[X]} (hf : f ≠ 0) :
    W.valuation (aeval y f) = W.valuation y ^ f.natTrailingDegree := by
  have hpos : 0 < W.valuation y := (W.valuation.pos_iff).2 hy0
  have hj : f.natTrailingDegree ∈ Finset.range (f.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (natTrailingDegree_le_natDegree f))
  have htr : W.valuation (f.coeff f.natTrailingDegree • y ^ f.natTrailingDegree) =
      W.valuation y ^ f.natTrailingDegree := by
    rw [Algebra.smul_def, map_mul, map_pow,
      hk (f.coeff f.natTrailingDegree) (trailingCoeff_nonzero_iff_nonzero.2 hf), one_mul]
  have hlt : ∀ i ∈ Finset.range (f.natDegree + 1) \ {f.natTrailingDegree},
      W.valuation (f.coeff i • y ^ i) <
        W.valuation (f.coeff f.natTrailingDegree • y ^ f.natTrailingDegree) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    rw [htr, Algebra.smul_def, map_mul, map_pow]
    by_cases hc : f.coeff i = 0
    · rw [hc, map_zero, map_zero, zero_mul]
      exact pow_pos hpos _
    · rw [hk _ hc, one_mul]
      exact pow_lt_pow_right_of_lt_one₀ hpos hy1
        (lt_of_le_of_ne (natTrailingDegree_le_of_ne_zero hc) (Ne.symm hi.2))
  rw [aeval_eq_sum_range, W.valuation.map_sum_eq_of_lt hj hlt, htr]

/-- If `w` is trivial on `k` and `0 < w(y) < 1`, a nonzero polynomial `f` over `k` has `f(y) ≠ 0` and `w(f(y)) = n w(y)`, where `n` is the order of `f` at `0`. -/
theorem hullVal_aeval (hk : ∀ a : k, a ≠ 0 → W.valuation (algebraMap k Ω a) = 1) {y : Ω}
    (hy0 : y ≠ 0) (hy1 : W.valuation y < 1) {f : k[X]} (hf : f ≠ 0) :
    aeval y f ≠ 0 ∧ hullVal W (aeval y f) = f.natTrailingDegree • hullVal W y := by
  have h := valuation_aeval_eq hk hy0 hy1 hf
  have h0 : aeval y f ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h
    exact pow_ne_zero _ ((W.valuation.ne_zero_iff).2 hy0) h.symm
  refine ⟨h0, ?_⟩
  rw [← hullVal_pow hy0, hullVal_eq_hullVal_iff h0 (pow_ne_zero _ hy0), map_pow, h]

end Values

section Construction

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
variable (p : ℕ) [hp : Fact p.Prime]

/-- The book's `x^{1/p^m}`: `x^{1/p^{m+1}}` is a chosen `p`-th root of `x^{1/p^m}` in `Ω`. -/
noncomputable def e3Root (x : Ω) : ℕ → Ω
  | 0 => x
  | m + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (e3Root x m) hp.out.pos)

theorem e3Root_succ_pow (x : Ω) (m : ℕ) : e3Root p x (m + 1) ^ p = e3Root p x m :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (e3Root p x m) hp.out.pos)

theorem e3Root_pow (x : Ω) (m : ℕ) : e3Root p x m ^ (p ^ m) = x := by
  induction m with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ m ih => rw [pow_succ', pow_mul, e3Root_succ_pow, ih]

variable (k) in
/-- The book's `k(x^{1/p^m})`. -/
noncomputable def e3Field (x : Ω) (m : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k {e3Root p x m}

theorem e3Field_mono (x : Ω) : Monotone (e3Field k p x) :=
  monotone_nat_of_le_succ fun m => IntermediateField.adjoin_simple_le_iff.2 (by
    rw [← e3Root_succ_pow p x m]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self k _) p)

variable (k) in
/-- The book's `L = ⋃_m k(x^{1/p^m})`, the perfect hull of `k(x)` if `k` is perfect. -/
noncomputable def e3Union (x : Ω) : IntermediateField k Ω :=
  ⨆ m, e3Field k p x m

theorem e3Root_mem_e3Union (x : Ω) (m : ℕ) : e3Root p x m ∈ e3Union k p x :=
  le_iSup (e3Field k p x) m (IntermediateField.mem_adjoin_simple_self k (e3Root p x m))

theorem exists_mem_e3Field {x d : Ω} (hd : d ∈ e3Union k p x) : ∃ m, d ∈ e3Field k p x m := by
  have hd' : d ∈ ((e3Union k p x : IntermediateField k Ω) : Set Ω) := hd
  rw [e3Union, IntermediateField.coe_iSup_of_directed (e3Field_mono p x).directed_le,
    Set.mem_iUnion] at hd'
  exact hd'

variable (k) in
/-- The book's `L^h`: the henselization `Singularity.henselizationOver` of `L` in `Ω`. -/
noncomputable abbrev e3Hens (W : ValuationSubring Ω) (x : Ω) : IntermediateField (e3Union k p x) Ω :=
  henselizationOver (F := e3Union k p x) W

variable (k) in
/-- `x^{1/p^m}` as an element of `L^h`. -/
noncomputable def e3RootH (W : ValuationSubring Ω) (x : Ω) (m : ℕ) : e3Hens k p W x :=
  ⟨e3Root p x m, (e3Hens k p W x).algebraMap_mem ⟨e3Root p x m, e3Root_mem_e3Union p x m⟩⟩

variable (k) in
/-- `k(x^{1/p^m})` as a subfield of `L^h`. -/
noncomputable def e3Subfield (W : ValuationSubring Ω) (x : Ω) (m : ℕ) : Subfield (e3Hens k p W x) :=
  (e3Field k p x m).toSubfield.comap (algebraMap (e3Hens k p W x) Ω)

variable {W : ValuationSubring Ω} {x : Ω}

theorem e3Root_ne_zero (hx0 : x ≠ 0) (m : ℕ) : e3Root p x m ≠ 0 := by
  intro h
  apply hx0
  rw [← e3Root_pow p x m, h, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

theorem valuation_e3Root_lt_one (hx1 : W.valuation x < 1) (m : ℕ) :
    W.valuation (e3Root p x m) < 1 := by
  by_contra h
  have h1 := one_le_pow₀ (n := p ^ m) (not_lt.1 h)
  rw [← map_pow, e3Root_pow] at h1
  exact not_le.2 hx1 h1

/-- **The hypotheses of Proposition 4.7.5 hold for the fields of the book.** Let `w` be trivial on `k` with archimedean values, `x ∈ Ω` with `0 < w(x)`, and `ϑ^p - ϑ = x⁻¹`. Then `L^h`, the `x^{1/p^m}` and the `k(x^{1/p^m})` satisfy `IsE3Datum`. -/
theorem isE3Datum (hk : ∀ a : k, a ≠ 0 → W.valuation (algebraMap k Ω a) = 1) (hx0 : x ≠ 0)
    (hx1 : W.valuation x < 1)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {ϑ : Ω} (hϑ : ϑ ^ p - ϑ = x⁻¹) :
    IsE3Datum (e3Hens k p W x) W p (e3RootH k p W x) (e3Subfield k p W x) ϑ where
  pow_succ_eq m := Subtype.ext (e3Root_succ_pow p x m)
  hullVal_pos := by
    change 0 < hullVal W x
    rw [← hullVal_one (W := W), hullVal_lt_hullVal_iff one_ne_zero hx0, map_one]
    exact hx1
  monotone _ _ hab _ hc := e3Field_mono p x hab hc
  mem m := IntermediateField.mem_adjoin_simple_self k (e3Root p x m)
  exists_zsmul m c hc hc0 := by
    have hy0 := e3Root_ne_zero p hx0 m
    have hy1 := valuation_e3Root_lt_one p hx1 m
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (c : Ω)).1 hc
    have hc0' : (c : Ω) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [map_zero, div_zero] at hrs
      exact hc0' hrs
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div] at hrs
      exact hc0' hrs
    obtain ⟨hrne, hrv⟩ := hullVal_aeval hk hy0 hy1 hr0
    obtain ⟨hsne, hsv⟩ := hullVal_aeval hk hy0 hy1 hs0
    refine ⟨r.natTrailingDegree - s.natTrailingDegree, ?_⟩
    change hullVal W (c : Ω) = _ • hullVal W (e3Root p x m)
    rw [hrs, div_eq_mul_inv, hullVal_mul hrne (inv_ne_zero hsne), hullVal_inv hsne, hrv, hsv,
      sub_smul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]
  exists_mem_sub c := by
    obtain ⟨d, hd⟩ := (henselizationOver_le_valuationClosure (F := e3Union k p x) W harch c.2 :
      IsValuationLimit (e3Union k p x) W c) 1 one_ne_zero
    obtain ⟨m, hm⟩ := exists_mem_e3Field p d.2
    refine ⟨m, algebraMap (e3Union k p x) (e3Hens k p W x) d, ?_, ?_⟩
    · change algebraMap (e3Hens k p W x) Ω (algebraMap (e3Union k p x) _ d) ∈ e3Field k p x m
      rw [← IsScalarTower.algebraMap_apply]
      exact hm
    · rw [map_sub, ← IsScalarTower.algebraMap_apply, ← map_one W.valuation]
      exact hd
  sub_eq := hϑ

variable [CharP k p]

/-- **Proposition 4.7.5(b) for the fields of the book.** `dist(ϑ, L^h) = 0^-`. -/
theorem e3_distanceCut_eq (hk : ∀ a : k, a ≠ 0 → W.valuation (algebraMap k Ω a) = 1)
    (hx0 : x ≠ 0) (hx1 : W.valuation x < 1)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {ϑ : Ω} (hϑ : ϑ ^ p - ϑ = x⁻¹) :
    distanceCut (e3Hens k p W x) W ϑ = LowerSet.Iio 0 := by
  have : CharP (e3Union k p x) p :=
    charP_of_injective_algebraMap (algebraMap k (e3Union k p x)).injective p
  have : CharP (e3Hens k p W x) p :=
    charP_of_injective_algebraMap (algebraMap (e3Union k p x) (e3Hens k p W x)).injective p
  have := archimedean_valueHull harch
  exact (isE3Datum p hk hx0 hx1 harch hϑ).distanceCut_eq

/-- **Proposition 4.7.5(c) for the fields of the book.** `L^h(ϑ) / L^h` is an Artin-Schreier defect extension with `d = p`. -/
theorem e3_isArtinSchreierDefectExtension (hR : RamificationTheory.{u})
    (hk : ∀ a : k, a ≠ 0 → W.valuation (algebraMap k Ω a) = 1) (hx0 : x ≠ 0)
    (hx1 : W.valuation x < 1)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {ϑ : Ω} (hϑ : ϑ ^ p - ϑ = x⁻¹) :
    IsArtinSchreierDefectExtension (e3Hens k p W x) W p ϑ ∧
      defect (e3Hens k p W x)
        (W.comap (algebraMap (IntermediateField.adjoin (e3Hens k p W x) {ϑ}) Ω)) = p := by
  have : CharP (e3Union k p x) p :=
    charP_of_injective_algebraMap (algebraMap k (e3Union k p x)).injective p
  have : CharP (e3Hens k p W x) p :=
    charP_of_injective_algebraMap (algebraMap (e3Union k p x) (e3Hens k p W x)).injective p
  have := archimedean_valueHull harch
  have := henselianLocalRing_henselizationOver (F := e3Union k p x) W
  exact (isE3Datum p hk hx0 hx1 harch hϑ).isArtinSchreierDefectExtension hR
    (isHenselian_of_henselianLocalRing W)

/-- **Proposition 4.7.5(d) for the fields of the book.** `L^h(ϑ) / L^h` is an independent Artin-Schreier defect extension. -/
theorem e3_isIndependentDefectExtension (hR : RamificationTheory.{u})
    (hk : ∀ a : k, a ≠ 0 → W.valuation (algebraMap k Ω a) = 1) (hx0 : x ≠ 0)
    (hx1 : W.valuation x < 1)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {ϑ : Ω} (hϑ : ϑ ^ p - ϑ = x⁻¹) :
    IsIndependentDefectExtension (e3Hens k p W x) W p ϑ := by
  have : CharP (e3Union k p x) p :=
    charP_of_injective_algebraMap (algebraMap k (e3Union k p x)).injective p
  have : CharP (e3Hens k p W x) p :=
    charP_of_injective_algebraMap (algebraMap (e3Union k p x) (e3Hens k p W x)).injective p
  have := archimedean_valueHull harch
  have := henselianLocalRing_henselizationOver (F := e3Union k p x) W
  exact (isE3Datum p hk hx0 hx1 harch hϑ).isIndependentDefectExtension hR
    (isHenselian_of_henselianLocalRing W)

omit [CharP k p] in
/-- `T^p - T - a` has a root in `Ω`. -/
theorem exists_pow_sub_eq [CharP Ω p] (a : Ω) : ∃ ϑ : Ω, ϑ ^ p - ϑ = a := by
  obtain ⟨ϑ, hϑ⟩ := IsAlgClosed.exists_root (artinSchreierPoly p a) (by
    rw [degree_eq_natDegree (artinSchreierPoly_monic p a).ne_zero, artinSchreierPoly_natDegree]
    exact_mod_cast hp.out.ne_zero)
  refine ⟨ϑ, ?_⟩
  rw [IsRoot.def, eval_artinSchreierPoly, sub_eq_zero] at hϑ
  exact hϑ

end Construction

section RatFunc

variable (k : Type u) [Field k]

/-- **The valuation of the book.** On the algebraic closure `Ω` of `k(x)` there is a valuation ring `W` extending the `x`-adic valuation of `k(x)`, trivial on `k`, with `w(x) > 0` and archimedean values. -/
theorem exists_e3Valuation : ∃ W : ValuationSubring (AlgebraicClosure (RatFunc k)),
    W.comap (algebraMap (RatFunc k) _) =
      ((Polynomial.idealX k).valuation (RatFunc k)).valuationSubring ∧
    (∀ a : k, a ≠ 0 → W.valuation (algebraMap k _ a) = 1) ∧
    W.valuation (algebraMap (RatFunc k) _ RatFunc.X) < 1 ∧
    ∀ e y : AlgebraicClosure (RatFunc k),
      W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y := by
  set v := (Polynomial.idealX k).valuation (RatFunc k)
  let φ : ℤᵐ⁰ →*₀o ℝ≥0 := { WithZeroMulInt.toNNReal (e := (2 : ℝ≥0)) two_ne_zero with
    monotone' := (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone }
  obtain ⟨w, hw⟩ := Charts.exists_comap_eq_of_isAlgebraic (L := AlgebraicClosure (RatFunc k))
    (v := v.map φ)
  have hwv : ∀ a, w (algebraMap (RatFunc k) _ a) = φ (v a) := fun a => by
    rw [← Valuation.comap_apply, hw]
    rfl
  have hequiv := Valuation.isEquiv_valuation_valuationSubring w
  have hmem : ∀ a : RatFunc k, v a ≤ 1 → algebraMap (RatFunc k) _ a ∈ w.valuationSubring :=
    fun a ha => by
      rw [Valuation.mem_valuationSubring_iff, hwv]
      exact (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).2 ha
  have hconst : ∀ a : k, v (algebraMap k (RatFunc k) a) ≤ 1 := fun a => by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  refine ⟨w.valuationSubring, ?_, fun a ha => ?_, ?_,
    fun e y he hy => exists_pow_valuation_lt w he hy⟩
  · ext a
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      Valuation.mem_valuationSubring_iff, hwv]
    exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two
  · have h1 : algebraMap k (AlgebraicClosure (RatFunc k)) a ∈ w.valuationSubring := by
      rw [IsScalarTower.algebraMap_apply k (RatFunc k)]
      exact hmem _ (hconst a)
    have h2 : (algebraMap k (AlgebraicClosure (RatFunc k)) a)⁻¹ ∈ w.valuationSubring := by
      rw [← map_inv₀, IsScalarTower.algebraMap_apply k (RatFunc k)]
      exact hmem _ (hconst a⁻¹)
    refine (w.valuationSubring.valuation_eq_one_iff ⟨_, h1⟩).1
      (IsUnit.of_mul_eq_one (⟨_, h2⟩ : w.valuationSubring) (Subtype.ext ?_))
    exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 ha)
  · rw [← map_one w.valuationSubring.valuation, ← hequiv.lt_iff_lt, map_one, hwv,
      Polynomial.valuation_X_eq_neg_one]
    exact (WithZeroMulInt.toNNReal_lt_one_iff one_lt_two).2 (by simp)

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **Proposition 4.7.5 for the fields of the book.** Let `k` have characteristic `p`, `Ω` the algebraic closure of `k(x)`, and `W` the valuation ring of `Singularity.Monomialization.exists_e3Valuation`, extending the `x`-adic valuation. Let `L = ⋃_m k(x^{1/p^m})`, `L^h` its henselization in `Ω`, and `ϑ` a root of `T^p - T - x⁻¹`. Then the hypotheses `IsE3Datum` hold, which give (a) and (b), `dist(ϑ, L^h) = 0^-`, `d = p` (c), and `L^h(ϑ) / L^h` is an independent Artin-Schreier defect extension (d). -/
theorem exists_e3 (hR : RamificationTheory.{u}) :
    ∃ W : ValuationSubring (AlgebraicClosure (RatFunc k)),
      W.comap (algebraMap (RatFunc k) _) =
        ((Polynomial.idealX k).valuation (RatFunc k)).valuationSubring ∧
      ∀ ϑ : AlgebraicClosure (RatFunc k),
        ϑ ^ p - ϑ = (algebraMap (RatFunc k) _ RatFunc.X)⁻¹ →
        IsE3Datum (e3Hens k p W (algebraMap (RatFunc k) _ RatFunc.X)) W p
          (e3RootH k p W (algebraMap (RatFunc k) _ RatFunc.X))
          (e3Subfield k p W (algebraMap (RatFunc k) _ RatFunc.X)) ϑ ∧
        distanceCut (e3Hens k p W (algebraMap (RatFunc k) _ RatFunc.X)) W ϑ = LowerSet.Iio 0 ∧
        defect (e3Hens k p W (algebraMap (RatFunc k) _ RatFunc.X))
          (W.comap (algebraMap (IntermediateField.adjoin
            (e3Hens k p W (algebraMap (RatFunc k) _ RatFunc.X)) {ϑ}) _)) = p ∧
        IsIndependentDefectExtension (e3Hens k p W (algebraMap (RatFunc k) _ RatFunc.X)) W p ϑ := by
  obtain ⟨W, hW, hk, hx1, harch⟩ := exists_e3Valuation k
  have hx0 : algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X ≠ 0 :=
    (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  refine ⟨W, hW, fun ϑ hϑ => ⟨isE3Datum p hk hx0 hx1 harch hϑ,
    e3_distanceCut_eq p hk hx0 hx1 harch hϑ,
    (e3_isArtinSchreierDefectExtension p hR hk hx0 hx1 harch hϑ).2,
    e3_isIndependentDefectExtension p hR hk hx0 hx1 harch hϑ⟩⟩

end RatFunc

end Singularity.Monomialization
