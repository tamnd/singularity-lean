/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.ArtinSchreierDefect

/-!
# The example E3, in part

Proposition 4.7.5 of Volume 10 of the handbook. Let `k` be a perfect field of characteristic `p`, `L = ⋃_m k(x^{1/p^m})` the perfect hull of `k(x)` with the extension `v` of the `x`-adic valuation, `L^h` its henselization, `ϑ` a root of `T^p - T - x⁻¹`, `a_m = ∑_{i=1}^m x^{-1/p^i}` and `ϑ_m = ϑ - a_m`. Then: (a) `ϑ_m^p - ϑ_m = x^{-1/p^m}`, `w(ϑ_m) = -1/p^{m+1}`, and `w(ϑ - c) ≤ -1/p^{m+1}` for `c ∈ k(x^{1/p^m})`; (b) `w(ϑ - c) < 0` for every `c ∈ L^h`, and `dist(ϑ, L^h) = 0^-`; (c) `[L^h(ϑ) : L^h] = p`, `e = f = 1` and `d = p`; (d) `L^h(ϑ) / L^h` is an independent Artin-Schreier defect extension.

## What is formalized

The proof of the book uses only the following facts about the fields, and the Lean statements take them as the hypotheses `IsE3Datum`, for a field `K` (the book's `L^h`) inside a field `L` with a valuation ring `W`:

* elements `t m ∈ K` (the book's `x^{1/p^m}`) with `t (m + 1)^p = t m` and `w(t 0) > 0`;
* subfields `F m` of `K` (the book's `k(x^{1/p^m})`), increasing, with `t m ∈ F m`, whose nonzero values are integer multiples of `w(t m)` (the book's `v(F m) = (1/p^m) ℤ`);
* each `c ∈ K` is close to some `c' ∈ F m`: `w(c - c') > 0` (the book's embedding of `L^h` into the completion of `L`);
* `ϑ^p - ϑ = (t 0)⁻¹`.

Parts (a) and (b) are proved from these hypotheses alone, and the distance in (b) needs `Γ̃` archimedean (the book's `Γ̃ = ℚ`). Parts (c) and (d) also take `v` henselian on `K` and the named input `RamificationTheory` (Theorem 4.5.3, cited in the book as Appendix A.4.12), for Theorem 4.4.4. The fields of the book satisfy these hypotheses: `Valuation/PerfectHullExample.lean` constructs `L`, its henselization and the roots `x^{1/p^m}` inside the algebraic closure of `k(x)` and proves `IsE3Datum` for them, with the density of the henselization in place of the embedding into the completion.

## Main results

* `Singularity.Monomialization.IsE3Datum`: the hypotheses above.
* `Singularity.Monomialization.IsE3Datum.sub_partialSum_pow_sub`, `Singularity.Monomialization.IsE3Datum.hullVal_sub_partialSum` and `Singularity.Monomialization.IsE3Datum.hullVal_sub_le`: Proposition 4.7.5(a).
* `Singularity.Monomialization.IsE3Datum.hullVal_sub_neg` and `Singularity.Monomialization.IsE3Datum.distanceCut_eq`: Proposition 4.7.5(b).
* `Singularity.Monomialization.IsE3Datum.isArtinSchreierDefectExtension`: Proposition 4.7.5(c).
* `Singularity.Monomialization.IsE3Datum.isIndependentDefectExtension`: Proposition 4.7.5(d).
-/

universe u

namespace Singularity.Monomialization

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

variable (K W) in
/-- **The data of Proposition 4.7.5.** `t m` is the book's `x^{1/p^m}`, `F m` is `k(x^{1/p^m})`, and `ϑ` is a root of `T^p - T - x⁻¹`. The values of `F m` are integer multiples of `w(t m)`, and each element of `K` is close to an element of some `F m`, as `L^h` embeds into the completion of `L`. -/
structure IsE3Datum (p : ℕ) (t : ℕ → K) (F : ℕ → Subfield K) (ϑ : L) : Prop where
  pow_succ_eq : ∀ m, t (m + 1) ^ p = t m
  hullVal_pos : 0 < hullVal W (algebraMap K L (t 0))
  monotone : Monotone F
  mem : ∀ m, t m ∈ F m
  exists_zsmul : ∀ m, ∀ c ∈ F m, c ≠ 0 →
    ∃ n : ℤ, hullVal W (algebraMap K L c) = n • hullVal W (algebraMap K L (t m))
  exists_mem_sub : ∀ c : K, ∃ m, ∃ c' ∈ F m, W.valuation (algebraMap K L (c - c')) < 1
  sub_eq : ϑ ^ p - ϑ = (algebraMap K L (t 0))⁻¹

/-- The partial sums `a_m = ∑_{i=1}^m t_i⁻¹` of Proposition 4.7.5, the book's `∑_{i=1}^m x^{-1/p^i}`. -/
def e3PartialSum (t : ℕ → K) (m : ℕ) : K :=
  ∑ i ∈ Finset.range m, (t (i + 1))⁻¹

theorem e3PartialSum_zero (t : ℕ → K) : e3PartialSum t 0 = 0 :=
  Finset.sum_range_zero _

theorem e3PartialSum_succ (t : ℕ → K) (m : ℕ) :
    e3PartialSum t (m + 1) = e3PartialSum t m + (t (m + 1))⁻¹ :=
  Finset.sum_range_succ _ _

namespace IsE3Datum

variable {p : ℕ} {t : ℕ → K} {F : ℕ → Subfield K} {ϑ : L}

/-- `a_m ∈ F m`. -/
theorem partialSum_mem (h : IsE3Datum K W p t F ϑ) (m : ℕ) : e3PartialSum t m ∈ F m :=
  Subfield.sum_mem _ fun i hi => Subfield.inv_mem _
    (h.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) (h.mem (i + 1)))

variable [hp : Fact p.Prime]

/-- If `u^p - u = y` with `w(y) < 0`, then `u ≠ 0` and `p w(u) = w(y)`: the value computed in Example 4.6.6. -/
theorem _root_.Singularity.Monomialization.hullVal_eq_of_pow_sub_eq {u y : L}
    (hy : hullVal W y < 0) (h : u ^ p - u = y) : u ≠ 0 ∧ p • hullVal W u = hullVal W y := by
  have hp1 := hp.out.one_lt
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hullVal] at hy
  have hy1 : 1 < W.valuation y := (hullVal_neg_iff hy0).mp hy
  have hu1 : 1 < W.valuation u := by
    by_contra hle
    push Not at hle
    have h1 : W.valuation (u ^ p - u) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hle p) hle)
    rw [h] at h1
    exact not_le.mpr hy1 h1
  have hu0 : u ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hu1
    exact not_lt.mpr zero_le hu1
  have huneg : hullVal W u < 0 := (hullVal_neg_iff hu0).mpr hu1
  have hlt : hullVal W (u ^ p) < hullVal W (-u) := by
    rw [hullVal_neg, hullVal_pow hu0]
    have h2 : (p - 1) • hullVal W u + hullVal W u = p • hullVal W u := by
      rw [← succ_nsmul]
      congr 1
      omega
    rw [← h2]
    exact add_lt_of_neg_left _ ((Left.nsmul_neg_iff (by omega)).mpr huneg)
  have h3 := (hullVal_add_eq_of_lt (pow_ne_zero p hu0) (neg_ne_zero.mpr hu0) hlt).2
  rw [← sub_eq_add_neg, h, hullVal_pow hu0] at h3
  exact ⟨hu0, h3.symm⟩

theorem ne_zero (h : IsE3Datum K W p t F ϑ) (m : ℕ) : t m ≠ 0 := by
  induction m with
  | zero =>
    intro h0
    have h1 := h.hullVal_pos
    rw [h0, map_zero] at h1
    simp [hullVal] at h1
  | succ m ih =>
    intro h0
    apply ih
    rw [← h.pow_succ_eq, h0, zero_pow hp.out.ne_zero]

/-- `p w(t_{m+1}) = w(t_m)`. -/
theorem nsmul_hullVal_succ (h : IsE3Datum K W p t F ϑ) (m : ℕ) :
    p • hullVal W (algebraMap K L (t (m + 1))) = hullVal W (algebraMap K L (t m)) := by
  rw [← hullVal_pow ((_root_.map_ne_zero _).mpr (h.ne_zero _)), ← map_pow, h.pow_succ_eq]

/-- `w(t_m) > 0`. -/
theorem hullVal_t_pos (h : IsE3Datum K W p t F ϑ) (m : ℕ) : 0 < hullVal W (algebraMap K L (t m)) := by
  induction m with
  | zero => exact h.hullVal_pos
  | succ m ih =>
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have h1 := (Left.nsmul_neg_iff hp.out.pos).mpr hlt
      rw [h.nsmul_hullVal_succ] at h1
      exact lt_asymm ih h1
    · have h1 := h.nsmul_hullVal_succ m
      rw [heq, nsmul_zero] at h1
      exact ih.ne h1

/-- `w(t_{m+1}) < w(t_m)`. -/
theorem hullVal_succ_lt (h : IsE3Datum K W p t F ϑ) (m : ℕ) :
    hullVal W (algebraMap K L (t (m + 1))) < hullVal W (algebraMap K L (t m)) := by
  rw [← h.nsmul_hullVal_succ m]
  simpa using nsmul_lt_nsmul_left (h.hullVal_t_pos (m + 1)) hp.out.one_lt

/-- `p^m w(t_m) = w(t_0)`: the book's `w(x^{1/p^m}) = 1/p^m`. -/
theorem pow_nsmul_hullVal (h : IsE3Datum K W p t F ϑ) (m : ℕ) :
    p ^ m • hullVal W (algebraMap K L (t m)) = hullVal W (algebraMap K L (t 0)) := by
  induction m with
  | zero => rw [pow_zero, one_nsmul]
  | succ m ih => rw [pow_succ', mul_nsmul, h.nsmul_hullVal_succ, ih]

variable [CharP K p]

/-- **Proposition 4.7.5(a), the equation.** `ϑ_m^p - ϑ_m = t_m⁻¹`, where `ϑ_m = ϑ - a_m`. -/
theorem sub_partialSum_pow_sub (h : IsE3Datum K W p t F ϑ) (m : ℕ) :
    (ϑ - algebraMap K L (e3PartialSum t m)) ^ p - (ϑ - algebraMap K L (e3PartialSum t m)) =
      (algebraMap K L (t m))⁻¹ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  induction m with
  | zero => rw [e3PartialSum_zero, map_zero, sub_zero, h.sub_eq]
  | succ m ih =>
    have hs : ((algebraMap K L (t (m + 1)))⁻¹) ^ p = (algebraMap K L (t m))⁻¹ := by
      rw [inv_pow, ← map_pow, h.pow_succ_eq]
    rw [e3PartialSum_succ, map_add, ← sub_sub, sub_pow_char, map_inv₀]
    linear_combination ih - hs

/-- **Proposition 4.7.5(a), the value.** `ϑ_m ≠ 0` and `w(ϑ_m) = -w(t_{m+1})`, the book's `-1/p^{m+1}`. -/
theorem hullVal_sub_partialSum (h : IsE3Datum K W p t F ϑ) (m : ℕ) :
    ϑ - algebraMap K L (e3PartialSum t m) ≠ 0 ∧
      hullVal W (ϑ - algebraMap K L (e3PartialSum t m)) =
        -hullVal W (algebraMap K L (t (m + 1))) := by
  have hτ := (_root_.map_ne_zero (algebraMap K L)).mpr (h.ne_zero m)
  have hneg : hullVal W (algebraMap K L (t m))⁻¹ < 0 := by
    rw [hullVal_inv hτ]
    exact neg_lt_zero.mpr (h.hullVal_t_pos m)
  obtain ⟨hu0, hu⟩ := hullVal_eq_of_pow_sub_eq hneg (h.sub_partialSum_pow_sub m)
  have h1 : p • hullVal W (ϑ - algebraMap K L (e3PartialSum t m)) =
      p • -hullVal W (algebraMap K L (t (m + 1))) := by
    rw [hu, hullVal_inv hτ, ← h.nsmul_hullVal_succ m, neg_nsmul]
  exact ⟨hu0, (nsmul_right_strictMono hp.out.ne_zero).injective h1⟩

/-- **Proposition 4.7.5(a).** For `c ∈ F m`, `ϑ - c ≠ 0` and `w(ϑ - c) ≤ -w(t_{m+1})`: the value `w(c - a_m)` is an integer multiple of `w(t_m) = p w(t_{m+1})`, so it differs from `w(ϑ_m) = -w(t_{m+1})`. -/
theorem hullVal_sub_le (h : IsE3Datum K W p t F ϑ) (m : ℕ) {c : K} (hc : c ∈ F m) :
    ϑ - algebraMap K L c ≠ 0 ∧
      hullVal W (ϑ - algebraMap K L c) ≤ -hullVal W (algebraMap K L (t (m + 1))) := by
  obtain ⟨hu0, hu⟩ := h.hullVal_sub_partialSum m
  set u := ϑ - algebraMap K L (e3PartialSum t m) with hudef
  have heq : ϑ - algebraMap K L c = u + -algebraMap K L (c - e3PartialSum t m) := by
    rw [hudef, map_sub]
    ring
  rcases eq_or_ne (c - e3PartialSum t m) 0 with hd0 | hd0
  · rw [heq, hd0, map_zero, neg_zero, add_zero, hu]
    exact ⟨hu0, le_rfl⟩
  have hD0 : algebraMap K L (c - e3PartialSum t m) ≠ 0 := (_root_.map_ne_zero _).mpr hd0
  have hne : hullVal W (-algebraMap K L (c - e3PartialSum t m)) ≠ hullVal W u := by
    rw [hullVal_neg]
    intro hDu
    obtain ⟨n, hn⟩ := h.exists_zsmul m _ (sub_mem hc (h.partialSum_mem m)) hd0
    rw [hDu, hu, ← h.nsmul_hullVal_succ m] at hn
    have h1 : ((n : ℚ) * p + 1) • hullVal W (algebraMap K L (t (m + 1))) = 0 := by
      rw [add_smul, one_smul, ← smul_smul, Nat.cast_smul_eq_nsmul ℚ, Int.cast_smul_eq_zsmul ℚ,
        ← hn, neg_add_cancel]
    rcases smul_eq_zero.mp h1 with h2 | h2
    · have h3 : n * (p : ℤ) + 1 = 0 := by exact_mod_cast h2
      have h4 : (p : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (Int.natCast_nonneg p) ⟨-n, by linear_combination h3⟩
      exact hp.out.one_lt.ne' (by exact_mod_cast h4)
    · exact (h.hullVal_t_pos (m + 1)).ne' h2
  rw [heq]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨h0, hv⟩ := hullVal_add_eq_of_lt (neg_ne_zero.mpr hD0) hu0 hlt
    rw [add_comm] at h0 hv
    refine ⟨h0, ?_⟩
    rw [hv, ← hu]
    exact hlt.le
  · obtain ⟨h0, hv⟩ := hullVal_add_eq_of_lt hu0 (neg_ne_zero.mpr hD0) hlt
    exact ⟨h0, (hv.trans hu).le⟩

/-- **Proposition 4.7.5(b).** For every `c ∈ K`, `ϑ - c ≠ 0` and `w(ϑ - c) < 0`. -/
theorem hullVal_sub_neg (h : IsE3Datum K W p t F ϑ) (c : K) :
    ϑ - algebraMap K L c ≠ 0 ∧ hullVal W (ϑ - algebraMap K L c) < 0 := by
  obtain ⟨m, c', hc', hcc'⟩ := h.exists_mem_sub c
  obtain ⟨h0, hle⟩ := h.hullVal_sub_le m hc'
  have hlt : hullVal W (ϑ - algebraMap K L c') < 0 :=
    hle.trans_lt (neg_lt_zero.mpr (h.hullVal_t_pos _))
  rcases eq_or_ne (c - c') 0 with hd0 | hd0
  · rw [sub_eq_zero.mp hd0]
    exact ⟨h0, hlt⟩
  have hD0 : algebraMap K L (c - c') ≠ 0 := (_root_.map_ne_zero _).mpr hd0
  have hDpos : 0 < hullVal W (-algebraMap K L (c - c')) := by
    rw [hullVal_neg, ← hullVal_one (W := W), hullVal_lt_hullVal_iff one_ne_zero hD0, map_one]
    exact hcc'
  obtain ⟨h1, hv⟩ := hullVal_add_eq_of_lt h0 (neg_ne_zero.mpr hD0) (hlt.trans hDpos)
  have heq : ϑ - algebraMap K L c = ϑ - algebraMap K L c' + -algebraMap K L (c - c') := by
    rw [map_sub]
    ring
  rw [heq]
  exact ⟨h1, hv.trans_lt hlt⟩

/-- `ϑ ∉ K`. -/
theorem not_mem_range (h : IsE3Datum K W p t F ϑ) : ϑ ∉ Set.range (algebraMap K L) :=
  fun ⟨c, hc⟩ => (h.hullVal_sub_neg c).1 (by rw [hc, sub_self])

/-- The values `w(ϑ - a_m) = -w(t_{m+1})` come arbitrarily close to `0` when `Γ̃` is archimedean. -/
theorem exists_lt_hullVal [Archimedean (ValueHull W)] (h : IsE3Datum K W p t F ϑ)
    {γ : ValueHull W} (hγ : γ < 0) :
    ∃ m, γ < hullVal W (ϑ - algebraMap K L (e3PartialSum t m)) := by
  obtain ⟨n, hn⟩ := Archimedean.arch (hullVal W (algebraMap K L (t 0))) (neg_pos.mpr hγ)
  refine ⟨n, ?_⟩
  rw [(h.hullVal_sub_partialSum n).2, lt_neg]
  refine (h.hullVal_succ_lt n).trans_le ?_
  refine (nsmul_right_strictMono (pow_ne_zero n hp.out.ne_zero)).le_iff_le.mp ?_
  change p ^ n • _ ≤ p ^ n • -γ
  rw [h.pow_nsmul_hullVal n]
  exact hn.trans (nsmul_le_nsmul_left (neg_pos.mpr hγ).le (Nat.lt_pow_self hp.out.one_lt).le)

/-- **Proposition 4.7.5(b).** If `Γ̃` is archimedean, `dist(ϑ, K) = 0^-`. -/
theorem distanceCut_eq [Archimedean (ValueHull W)] (h : IsE3Datum K W p t F ϑ) :
    distanceCut K W ϑ = LowerSet.Iio 0 := by
  ext γ
  simp only [SetLike.mem_coe, LowerSet.mem_Iio_iff, mem_distanceCut_iff h.not_mem_range]
  constructor
  · rintro ⟨c, hc⟩
    exact hc.trans_lt (h.hullVal_sub_neg c).2
  · intro hγ
    obtain ⟨m, hm⟩ := h.exists_lt_hullVal hγ
    exact ⟨_, hm.le⟩

/-- **Proposition 4.7.5(c).** If `v` is henselian on `K` and `Γ̃` is archimedean, then `K(ϑ) / K` is an Artin-Schreier defect extension: `[K(ϑ) : K] = p`, `e = f = 1`, and `d = p`. The proof is the book's: `d` is a power of `p` by Theorem 4.4.4, from the named input `RamificationTheory`, and `d = 1` would give a largest element of `w(ϑ - K)` by Corollary 4.4.8. -/
theorem isArtinSchreierDefectExtension (hR : RamificationTheory.{u})
    (hV : IsHenselian (W.comap (algebraMap K L))) [Archimedean (ValueHull W)]
    (h : IsE3Datum K W p t F ϑ) :
    IsArtinSchreierDefectExtension K W p ϑ ∧
      defect K (W.comap (algebraMap (IntermediateField.adjoin K {ϑ}) L)) = p := by
  have hϑK := h.not_mem_range
  have hsub : algebraMap K L (t 0)⁻¹ = ϑ ^ p - ϑ := by rw [map_inv₀, h.sub_eq]
  have hfin := finrank_adjoin_eq_of_sub_mem hϑK hsub
  have : FiniteDimensional K (IntermediateField.adjoin K {ϑ}) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact hp.out.pos)
  have hpV : ((p : ℕ) : W.comap (algebraMap K L)) = 0 := by
    ext
    simp
  have : CharP (IsLocalRing.ResidueField (W.comap (algebraMap K L))) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2
      (by rw [← map_natCast (IsLocalRing.residue _), hpV, map_zero])
  have : ExpChar (IsLocalRing.ResidueField (W.comap (algebraMap K L))) p := ExpChar.prime hp.out
  have hext : IsExtension (W.comap (algebraMap K L))
      (W.comap (algebraMap (IntermediateField.adjoin K {ϑ}) L)) := by
    unfold IsExtension
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have himm := isImmediate_of_defect_eq_pow hp.out.one_lt hfin
    (exists_defect_eq_pow_of_isHenselian hR _ hV p _ hext)
    (IntermediateField.mem_adjoin_simple_self K ϑ) hϑK fun c₀ => by
      obtain ⟨m, hm⟩ := h.exists_lt_hullVal (h.hullVal_sub_neg c₀).2
      exact ⟨_, hm⟩
  refine ⟨⟨hV, hfin, ⟨_, hsub⟩, himm⟩, ?_⟩
  rw [defect, hfin, himm.1, himm.2]
  simp

/-- **Proposition 4.7.5(d).** If `v` is henselian on `K` and `Γ̃` is archimedean, then `K(ϑ) / K` is an independent Artin-Schreier defect extension: its distance is `0^- = {0}^-`. -/
theorem isIndependentDefectExtension (hR : RamificationTheory.{u})
    (hV : IsHenselian (W.comap (algebraMap K L))) [Archimedean (ValueHull W)]
    (h : IsE3Datum K W p t F ϑ) : IsIndependentDefectExtension K W p ϑ := by
  refine ⟨(h.isArtinSchreierDefectExtension hR hV).1, ⊥, ?_, ?_⟩
  · rw [AddSubgroup.coe_bot]
    exact Set.ordConnected_singleton
  · rw [h.distanceCut_eq]
    ext γ
    simp [mem_convexCut]

end IsE3Datum

end Singularity.Monomialization
