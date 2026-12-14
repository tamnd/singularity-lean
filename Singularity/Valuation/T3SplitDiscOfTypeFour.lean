/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3TypeFourCoordinate
import Singularity.Valuation.T3HRSmall
import Singularity.Valuation.T5Bridge

/-!
# The split disc from the theorem of type 4

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K1 of the proof tree. It proves `temkinSplitDiscOver_of_typeFour : TemkinTypeFourSplit p → TemkinSplitDiscOver p`. So the field form `TemkinSplitDiscOver` of Proposition 7.4.15 of Volume 9 of the handbook follows from the field form `TemkinTypeFourSplit` of [Tem13, Theorem 3.2.3]. The handbook gives this proof in Theorem 7.4.47, part 2, and Remark 7.4.49.

## Main results

* `Singularity.T3SplitDiscOfTypeFour.exists_valuation_valuationSubring_eq`: a valuation subring `W` of dimension 1 is the valuation subring of a valuation `w` with values in `ℝ≥0` that is not trivial.
* `Singularity.T3SplitDiscOfTypeFour.completeSpace_of_isSeqComplete`: if `Ω` is sequentially complete for the valuation subring of its valuation, then `Ω` is complete.
* `Singularity.T3SplitDiscOfTypeFour.splitDiscOver_of_valued`: the conclusion of `TemkinSplitDiscOver` for a complete valued field `Ω` with values in `ℝ≥0`.
* `Singularity.T3SplitDiscOfTypeFour.temkinSplitDiscOver_of_typeFour`: Theorem 7.4.47, part 2, and Remark 7.4.49 of the handbook. `TemkinTypeFourSplit p` implies `TemkinSplitDiscOver p`.

## The proofs

* The valuation. By `T5Bridge.mulArchimedean_valueGroup` the value group of `W` is archimedean, and `W` is not a field. So `T3HRSmall.exists_valuation_nnreal` gives a valuation `w` with values in `ℝ≥0` that has the order of `W`. Then `w` is not trivial, its valuation subring is `W`, and `Ω` is complete for `w`.
* The hypotheses of `T3TypeFourCoordinate.exists_coordinate`. The residue field of `Ω` is `k`, and `k ⊆ K`, so the residue field of `Ω` is the residue field of `K`. Let `a ∈ F` with `a ≠ 0`. Then `a ^ m` has the value of some `b ∈ \hat K`, with `b ≠ 0`. Take `c ∈ K` with `v (b - c) < v b`. Then `v c = v b`. The element of `F` that is not a limit of elements of `\tilde K` is not in `C_K`.
* The coordinate. `T3TypeFourCoordinate.exists_coordinate` gives `n₀` and `Y` in the field that `F` and `K_{n₀}` generate such that `F` lies in the closure of `K_{n₀}(Y)`.
* The set `S`. If `\hat K` is perfect, take `S = ∅`. Then `K_{n₀} ⊆ \hat K ⊆ \hat K_n` for each `n`, because the `p ^ {n₀}`-th roots in `Ω` are unique. If `\hat K` is not perfect, take `y ∈ \hat K` with no `p`-th root in `\hat K`, and `s ∈ Ω` with `s ^ {p ^ {n₀}} = y`, and take `S = {s}`. If `s ^ {p ^ n} ∈ \hat K`, then `n ≥ n₀`, and so `K_{n₀} ⊆ \hat K_n`.
* The conclusion. Take `B = ∅` and `T = Y`. Then `T` lies in the field that `\hat F` and `\hat K_n` generate. The closure of `\hat K_n(Y)` is closed and contains `F`, so it contains `\hat F`. It also contains `\hat K_n`. So each element of the field that `\hat F` and `\hat K_n` generate is a limit of elements of `\hat K_n(Y)`.

## The scope

* The proof gives Proposition 7.4.15 with `l = \hat K_n` and with `T` in `F_{n₀}`, as the handbook says after Proposition 7.4.15.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Proposition 7.4.15, Theorem 7.4.47, part 2, Remark 7.4.49 and Remark 7.4.50.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), Theorem 3.2.3.
-/

open IntermediateField
open scoped NNReal

namespace Singularity

namespace T3SplitDiscOfTypeFour

open T3QuotedInputs T3PDegreeAtMostM T3TypeFourBase T3TypeFourCoordinate

universe u

section Valuation

variable {Ω : Type*} [Field Ω]

/-- **A valuation with real values** (Volume 9, Section 7.4 of the handbook, the Setting of Proposition 7.4.15). A valuation subring `W` of dimension 1 is the valuation subring of a valuation `w` with values in `ℝ≥0` that is not trivial. -/
theorem exists_valuation_valuationSubring_eq (W : ValuationSubring Ω) (hW : ringKrullDim W = 1) :
    ∃ w : Valuation Ω ℝ≥0, w.IsNontrivial ∧ w.valuationSubring = W := by
  have : MulArchimedean W.ValueGroup := T5Bridge.mulArchimedean_valueGroup hW
  obtain ⟨a, ha0, ha1⟩ := T3RationalDense.exists_valuation_lt_one hW
  have : W.valuation.IsNontrivial := ⟨⟨a, (map_ne_zero _).2 ha0, ha1.ne⟩⟩
  obtain ⟨w, hw⟩ := T3HRSmall.exists_valuation_nnreal W.valuation
  have hwa : w a < 1 := by
    have h := (hw a 1).2 (by rwa [map_one])
    rwa [map_one] at h
  refine ⟨w, ⟨⟨a, (map_ne_zero w).2 ha0, hwa.ne⟩⟩, ?_⟩
  ext x
  rw [Valuation.mem_valuationSubring_iff, ← ValuationSubring.valuation_le_one_iff W]
  have h := T3HRSmall.le_iff_of_lt_iff hw x 1
  rwa [map_one, map_one] at h

variable [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **Sequential completeness gives completeness** (Volume 9, Section 7.4 of the handbook, the Setting of Proposition 7.4.15). If `Ω` is sequentially complete for the valuation subring of its valuation, then `Ω` is complete. This is the converse of `T3BaseChangeHR.isSeqComplete`. -/
theorem completeSpace_of_isSeqComplete
    (hc : IsSeqComplete (Valued.v : Valuation Ω ℝ≥0).valuationSubring) : CompleteSpace Ω := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  refine T3RationalDense.completeSpace_of_isSequentiallyComplete fun s hs => ?_
  obtain ⟨x, hx⟩ := hc s fun z hz0 => by
    obtain ⟨N, hN⟩ := hs _ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0))
    exact ⟨N, fun i hi j hj => he.lt_iff_lt.1 (hN i j hi hj)⟩
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨z, hz0, hz⟩ := T3DistanceBound.exists_ne_zero_valuation_le (Ω := Ω) hε
  obtain ⟨N, hN⟩ := hx z hz0
  exact ⟨N, fun i hi => lt_of_lt_of_le (he.lt_iff_lt.2 (hN i hi)) hz⟩

end Valuation

section SplitDisc

variable {Ω : Type u} [Field Ω] {p : ℕ}

/-- If each element of `\hat K` has a `p`-th root in `\hat K`, then each element of `\hat K` has a `p ^ e`-th root in `\hat K`. -/
theorem exists_pow_pow_eq {A : Subfield Ω} (hA : ∀ y ∈ A, ∃ z ∈ A, z ^ p = y) (e : ℕ) :
    ∀ y ∈ A, ∃ z ∈ A, z ^ p ^ e = y := by
  induction e with
  | zero => exact fun y hy => ⟨y, hy, by rw [pow_zero, pow_one]⟩
  | succ e ih =>
    intro y hy
    obtain ⟨z₁, hz₁, hz₁y⟩ := ih y hy
    obtain ⟨z, hz, hzz₁⟩ := hA z₁ hz₁
    exact ⟨z, hz, by rw [pow_succ', pow_mul, hzz₁, hz₁y]⟩

variable [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω]
  [CompleteSpace Ω] [Fact p.Prime] [CharP Ω p]

omit [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] in
/-- **The set `S`** (Volume 9, Theorem 7.4.47, part 2, and Remark 7.4.49 of the handbook, in the form of `TemkinSplitDiscOver`). For each `n₀` there is a finite set `S` of elements with a power `a ^ {p ^ e}` in `\hat K` such that `K_{n₀} ⊆ \hat K_n` for each `n` with `a ^ {p ^ n} ∈ \hat K` for all `a ∈ S`. -/
theorem exists_finset_level_le {K Kc : Subfield Ω} (hKKc : K ≤ Kc) (n₀ : ℕ) :
    ∃ S : Finset Ω, (∀ a ∈ S, ∃ e : ℕ, a ^ p ^ e ∈ Kc) ∧
      ∀ n : ℕ, (∀ a ∈ S, a ^ p ^ n ∈ Kc) →
        level p K n₀ ≤ Kc.comap (iterateFrobenius Ω p n) := by
  classical
  by_cases hperf : ∀ y ∈ Kc, ∃ z ∈ Kc, z ^ p = y
  · -- The field `\hat K` is perfect: `K_{n₀} ⊆ \hat K`.
    refine ⟨∅, by simp, fun n _ x hx => ?_⟩
    have hxK : x ^ p ^ n₀ ∈ Kc := hKKc (mem_level.1 hx)
    obtain ⟨z, hz, hzx⟩ := exists_pow_pow_eq hperf n₀ _ hxK
    have hzx' : z = x :=
      iterateFrobenius_inj Ω p n₀ (by simpa only [iterateFrobenius_def] using hzx)
    rw [Subfield.mem_comap, iterateFrobenius_def, ← hzx']
    exact pow_mem hz _
  · -- The field `\hat K` is not perfect: the set `S = {s}` forces `n ≥ n₀`.
    simp only [not_forall, not_exists, not_and] at hperf
    obtain ⟨y, hy, hyp⟩ := hperf
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos (Fact.out : p.Prime).pos n₀)
    refine ⟨{s}, fun a ha => ⟨n₀, by rw [Finset.mem_singleton.1 ha, hs]; exact hy⟩,
      fun n hn x hx => ?_⟩
    have hsn : s ^ p ^ n ∈ Kc := hn s (Finset.mem_singleton_self s)
    have hle : n₀ ≤ n := by
      by_contra hlt
      obtain ⟨m, hm⟩ : ∃ m, n₀ = n + m + 1 := ⟨n₀ - n - 1, by omega⟩
      refine hyp ((s ^ p ^ n) ^ p ^ m) (pow_mem hsn _) ?_
      rw [← hs, hm]
      ring
    have hxK : x ^ p ^ n₀ ∈ Kc := hKKc (mem_level.1 hx)
    have hpn : p ^ n = p ^ n₀ * p ^ (n - n₀) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [Subfield.mem_comap, iterateFrobenius_def, hpn, pow_mul]
    exact pow_mem hxK _

/-- **The split disc over a complete valued field** (Volume 9, Theorem 7.4.47, part 2, and Remark 7.4.49 of the handbook). This is the conclusion of `TemkinSplitDiscOver` for a complete field `Ω` with a valuation with values in `ℝ≥0` that is not trivial, and for the valuation subring `W` of this valuation. The field `k` and the hypotheses on `k` enter only through `k ⊆ K` and the residue field. -/
theorem splitDiscOver_of_valued (hT : TemkinTypeFourSplit.{u} p) {k : Type*} [Field k]
    [Algebra k Ω]
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {K Kc Fc : Subfield Ω} {F : IntermediateField K Ω} {t : Ω}
    (hkK : ∀ c : k, algebraMap k Ω c ∈ K)
    (hKKc : K ≤ Kc) (hFFc : ∀ a ∈ F, a ∈ Fc)
    (hKd : ∀ y ∈ Kc, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring K y)
    (hFd : ∀ y ∈ Fc, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring F y)
    (hFfg : F.FG) (htF : t ∈ F) (ht : Transcendental K t) (hsep : ∀ a ∈ F, IsSeparable K⟮t⟯ a)
    (htor : ∀ a ∈ Fc, a ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ b ∈ Kc,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ n) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hFC : ∃ a ∈ F, ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      {z | IsAlgebraic K z} a) :
    ∃ S : Finset Ω, (∀ a ∈ S, ∃ e : ℕ, a ^ p ^ e ∈ Kc) ∧
      ∀ n : ℕ, (∀ a ∈ S, a ^ p ^ n ∈ Kc) →
        ∃ (B : Finset Ω) (T : Ω),
          (∀ b ∈ B, b ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)) ∧
            IsSeparable (Kc.comap (iterateFrobenius Ω p n)) b) ∧
          T ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)) ∧
          ∀ y ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)),
            IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring (Subfield.closure
              (insert T ((Kc.comap (iterateFrobenius Ω p n) : Set Ω) ∪ B))) y := by
  classical
  have he : (Valued.v : Valuation Ω ℝ≥0).IsEquiv
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation :=
    Valuation.isEquiv_valuation_valuationSubring _
  -- The residue field of `Ω` is the residue field of `K`.
  have hres' : ∀ a : Ω, Valued.v a ≤ 1 → ∃ c ∈ K, Valued.v (a - c) < 1 := fun a ha => by
    obtain ⟨c, hc⟩ := hres a ha
    refine ⟨algebraMap k Ω c, hkK c, ?_⟩
    have h : Valued.v (a - algebraMap k Ω c) < Valued.v (1 : Ω) :=
      he.lt_iff_lt.2 (by rwa [map_one])
    rwa [map_one] at h
  -- The value group of `F` is torsion over the value group of `K`.
  have htor' : ∀ a ∈ F, a ≠ 0 → ∃ m : ℕ, 0 < m ∧ ∃ c ∈ K, Valued.v (a ^ m) = Valued.v c :=
    fun a ha ha0 => by
      obtain ⟨m, hm, b, hb, hab⟩ := htor a (hFFc a ha) ha0
      have hab' : Valued.v (a ^ m) = Valued.v b := (Valuation.IsEquiv.eq_iff he).2 hab
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [map_zero, Valuation.zero_iff] at hab'
        exact ha0 ((pow_eq_zero_iff hm.ne').1 hab')
      obtain ⟨c, hc, hbc⟩ := hKd b hb b hb0
      have hcb : Valued.v (c - b) < Valued.v b := by
        rw [Valuation.map_sub_swap]
        exact he.lt_iff_lt.2 hbc
      exact ⟨m, hm, c, hc, hab'.trans
        ((Valued.v : Valuation Ω ℝ≥0).map_eq_of_sub_lt hcb).symm⟩
  -- Some element of `F` is not in `C_K`.
  have hnot : ∃ a ∈ F, a ∉ closureAlg K := by
    obtain ⟨a, ha, hna⟩ := hFC
    refine ⟨a, ha, fun h => hna (T3BaseChangeHR.isLimit_iff_mem_closure.2 ?_)⟩
    rw [← coe_closureAlg]
    exact h
  -- The coordinate `Y` over `K_{n₀}`.
  obtain ⟨n₀, Y, hYmem, hFY⟩ := exists_coordinate hT hres' htor' hFfg htF ht hsep hnot
  obtain ⟨S, hS, hSn⟩ := exists_finset_level_le (p := p) hKKc n₀
  refine ⟨S, hS, fun n hn => ?_⟩
  set Kn := Kc.comap (iterateFrobenius Ω p n) with hKndef
  have hlev : level p K n₀ ≤ Kn := hSn n hn
  set H := adjoinClosure Kn Y with hHdef
  have hHc : IsClosed (H : Set Ω) := isClosed_adjoinClosure _ _
  have hFH : ∀ a ∈ F, a ∈ H := fun a ha =>
    adjoinClosure_le (hlev.trans (le_adjoinClosure _ _)) (mem_adjoinClosure _ _) hHc (hFY a ha)
  have hFcH : ∀ a ∈ Fc, a ∈ H := fun a ha =>
    closure_minimal hFH hHc (T3BaseChangeHR.isLimit_iff_mem_closure.1 (hFd a ha))
  have hle : Subfield.closure ((Fc : Set Ω) ∪ Kn) ≤ H :=
    Subfield.closure_le.2 (Set.union_subset hFcH (le_adjoinClosure _ _))
  refine ⟨∅, Y, by simp, ?_, fun y hy => ?_⟩
  · exact Subfield.closure_mono (Set.union_subset_union (fun a ha => hFFc a ha) hlev) hYmem
  · rw [Finset.coe_empty, Set.union_empty, T3BaseChangeHR.isLimit_iff_mem_closure]
    exact hle hy

end SplitDisc

/-- **The split disc from the theorem of type 4** (Volume 9, Theorem 7.4.47, part 2, and Remark 7.4.49 of the handbook). The field form `TemkinTypeFourSplit p` of [Tem13, Theorem 3.2.3] implies the field form `TemkinSplitDiscOver p` of Proposition 7.4.15. The proof gives `l = \hat K_n` and `T` in `F_{n₀}`. -/
theorem temkinSplitDiscOver_of_typeFour {p : ℕ} (hT : TemkinTypeFourSplit.{u} p) :
    TemkinSplitDiscOver.{u} p := by
  intro hp k Ω _ _ _ _ _ _ _ W hW hc _ hres K Kc Fc F t hkK hKKc _ hFFc hKd hFd _ _ hFfg htF ht
    hsep htor hFC
  obtain ⟨w, hwn, rfl⟩ := exists_valuation_valuationSubring_eq W hW
  let : Valued Ω ℝ≥0 := Valued.mk' w
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := hwn
  have : CompleteSpace Ω := completeSpace_of_isSeqComplete hc
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := (expChar_prime_iff Ω hp).1 inferInstance
  exact splitDiscOver_of_valued hT hres hkK hKKc hFFc hKd hFd hFfg htF ht hsep htor hFC

end T3SplitDiscOfTypeFour

end Singularity
