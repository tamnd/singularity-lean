/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Singularity.Monomialization.Valuation.Distance
import Singularity.Monomialization.Valuation.Ostrowski
import Singularity.Monomialization.Valuation.ValuationBasis

/-!
# Kuhlmann's classification of Artin-Schreier defect extensions

Theorem 4.7.3(b) and (c) and Proposition 4.7.4 of Volume 10 of the handbook, for a valuation of any rank. Let `(K, v)` be henselian of characteristic `p` and `K(ϑ) / K` an Artin-Schreier defect extension with distance `δ = dist(ϑ, K)`. Part (b) says that the following are equivalent: (i) the extension is dependent; (ii) `p δ ≠ δ`; (iii) there is `η` with `η^p ∈ K` such that `K(η) / K` is immediate of degree `p` and `w(ϑ - η) > δ`. Part (c) builds a dependent Artin-Schreier defect extension from an immediate purely inseparable extension `K(η) / K` of degree `p`.

## Main results

* `Singularity.Monomialization.cutNSMul_eq_iff`: the step (i) ⇔ (ii) of the proof of (b), for an ordered `ℚ`-vector space: a cut `δ ≤ 0^-` has `n δ = δ`, with `n ≥ 2`, if and only if `δ = H^-` for a convex subgroup `H`.
* `Singularity.Monomialization.IsArtinSchreierDefectExtension.tfae`: Theorem 4.7.3(b), for `L` algebraically closed.
* `Singularity.Monomialization.IsArtinSchreierDefectExtension.isDependentDefectExtension_iff` and `Singularity.Monomialization.IsArtinSchreierDefectExtension.cutNSMul_ne_of_pow_mem`: the steps (i) ⇔ (ii) and (iii) ⇒ (ii), for any `L`.
* `Singularity.Monomialization.isDependentDefectExtension_of_pow_mem`: Theorem 4.7.3(c).
* `Singularity.Monomialization.IsArtinSchreierDefectExtension.isIndependentDefectExtension_of_perfectRing`: Proposition 4.7.4, a perfect field has only independent defect.
* `Singularity.Monomialization.IsArtinSchreierDefectExtension.distanceCut_eq_Iio_of_perfectRing`: Proposition 4.7.4 in rank one, the distance is `0^-`.

## The proof

The proof is the book's. Two inputs of the book come from earlier sections. In (ii) ⇒ (iii) and in (c) the book shows that a degree `p` extension `K(x) / K` is immediate: `w(x - K)` has no largest element, so the extension is not defectless (Corollary 4.4.8, `exists_forall_valuation_sub_le_of_isDefectlessExtension`), and since `d` is a power of `p` (Theorem 4.4.4), `d = p` and `e = f = 1` (`isImmediate_of_defect_eq_pow`). For the purely inseparable `K(η) / K` of (b), Theorem 4.4.4 is Step 1 of its proof, which needs no input (`exists_defect_eq_pow_of_isPurelyInseparable`). For the separable `K(ϑ) / K` of (c), Theorem 4.4.4 is proved from Theorem 4.5.3, which the book cites as Appendix A.4.12, so part (c) takes the named input `RamificationTheory`.

## Choices

As in `Valuation/Distance.lean`, the book's `K̄` is a field `L` with a valuation ring `W`, and the hypothesis that `v` is henselian is part of `IsArtinSchreierDefectExtension`, or, in (c), the hypothesis `IsHenselian (W.comap (algebraMap K L))`. Only (ii) ⇒ (iii) needs a `p`-th root of an element of `K` in `L`, so only `tfae` assumes `L` algebraically closed. In (iii) and (c) the element `ϑ - η` is not `0`, since `ϑ ∉ K`, so `hullVal W (ϑ - η)` is its value `w(ϑ - η)`. The condition `(p - 1) v(b) + w(η) > p ε` of (c) is `(p - 1) • hullVal W (algebraMap K L b) + hullVal W η ∉ cutNSMul p ε`.
-/

open Polynomial IsLocalRing

universe u

namespace Singularity.Monomialization

section Cut

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  [PosSMulMono ℚ Γ]

omit [IsOrderedAddMonoid Γ] in
theorem nsmul_mem_cutNSMul_iff {n : ℕ} (hn : n ≠ 0) {δ : LowerSet Γ} {μ : Γ} :
    n • μ ∈ cutNSMul n δ ↔ μ ∈ δ := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  change ((n : ℚ)⁻¹) • (n • μ) ∈ δ ↔ _
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- `n (δ + β) = n δ + n β`. -/
theorem cutNSMul_cutAdd {n : ℕ} (hn : n ≠ 0) (δ : LowerSet Γ) (β : Γ) :
    cutNSMul n (cutAdd δ β) = cutAdd (cutNSMul n δ) (n • β) := by
  refine SetLike.ext fun γ => ?_
  obtain ⟨μ, rfl⟩ := exists_nsmul_eq hn γ
  rw [nsmul_mem_cutNSMul_iff hn, mem_cutAdd, mem_cutAdd, ← nsmul_sub, nsmul_mem_cutNSMul_iff hn]

/-- If `δ ≤ 0^-` and `n ≥ 1`, then `n δ ≤ δ`. -/
theorem cutNSMul_le {N : LowerSet Γ} (hN : N ≤ LowerSet.Iio 0) {n : ℕ} (hn : 1 ≤ n) :
    cutNSMul n N ≤ N := by
  intro γ hγ
  obtain ⟨μ, hμ, rfl⟩ := (mem_cutNSMul_iff (by omega)).mp hγ
  have hμ0 : μ ≤ 0 := (show μ < 0 by simpa using hN hμ).le
  exact N.lower (by simpa using nsmul_le_nsmul_left_of_nonpos hμ0 hn) hμ

/-- **Theorem 4.7.3(b), (i) ⇔ (ii).** Let `δ ≤ 0^-` be a cut of an ordered `ℚ`-vector space and `n ≥ 2`. Then `n δ = δ` if and only if `δ = H^-` for a convex subgroup `H`. -/
theorem cutNSMul_eq_iff {N : LowerSet Γ} (hN : N ≤ LowerSet.Iio 0) {n : ℕ} (hn : 2 ≤ n) :
    cutNSMul n N = N ↔ ∃ H : AddSubgroup Γ, (H : Set Γ).OrdConnected ∧ N = convexCut H := by
  have hn0 : n ≠ 0 := by omega
  have hneg : ∀ γ ∈ N, γ < 0 := fun γ hγ => by simpa using hN hγ
  constructor
  · intro hNN
    have hmem : ∀ μ : Γ, n • μ ∈ N ↔ μ ∈ N := fun μ => by
      have := nsmul_mem_cutNSMul_iff hn0 (δ := N) (μ := μ)
      rwa [hNN] at this
    have hmax : ∀ a b : Γ, -|a| ∉ N → -|b| ∉ N → -max |a| |b| ∉ N := fun a b ha hb => by
      rcases max_choice |a| |b| with h | h <;> rw [h]
      exacts [ha, hb]
    -- `H` is the set of `x` with `-|x| ∉ N`, the elements between `N` and `-N`
    let H : AddSubgroup Γ :=
      { carrier := {x | -|x| ∉ N}
        add_mem' := fun {a b} ha hb hab => by
          have hm := hmax a b ha hb
          have h0 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
          have hle : |a + b| ≤ n • max |a| |b| :=
            calc |a + b| ≤ |a| + |b| := abs_add_le a b
              _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
              _ = 2 • max |a| |b| := (two_nsmul _).symm
              _ ≤ n • max |a| |b| := nsmul_le_nsmul_left h0 hn
          refine hm ((hmem _).mp (N.lower ?_ hab))
          rw [smul_neg]
          exact neg_le_neg hle
        zero_mem' := by
          change -|(0 : Γ)| ∉ N
          rw [abs_zero, neg_zero]
          exact fun h => lt_irrefl 0 (hneg 0 h)
        neg_mem' := fun {x} hx => by
          change -|-x| ∉ N
          rwa [abs_neg] }
    have hH : ∀ x : Γ, x ∈ H ↔ -|x| ∉ N := fun _ => Iff.rfl
    refine ⟨H, ⟨fun x hx y hy z hz => ?_⟩, SetLike.ext fun γ => ?_⟩
    · rw [SetLike.mem_coe, hH] at hx hy ⊢
      exact fun hzN => hmax x y hx hy (N.lower (neg_le_neg (abs_le_max_abs_abs hz.1 hz.2)) hzN)
    · rw [mem_convexCut]
      constructor
      · intro hγ k hk
        by_contra hkγ
        exact (hH k).mp hk (N.lower ((neg_abs_le k).trans (not_lt.mp hkγ)) hγ)
      · intro hγ
        by_contra hγN
        have h0 : γ < 0 := hγ 0 H.zero_mem
        have hγH : γ ∈ H := by rwa [hH, abs_of_neg h0, neg_neg]
        exact lt_irrefl γ (hγ γ hγH)
  · rintro ⟨H, hH, rfl⟩
    refine SetLike.ext fun γ => ?_
    obtain ⟨μ, rfl⟩ := exists_nsmul_eq hn0 γ
    rw [nsmul_mem_cutNSMul_iff hn0, mem_convexCut_iff_of_ordConnected hH,
      mem_convexCut_iff_of_ordConnected hH, Left.nsmul_neg_iff (by omega)]
    refine and_congr_right fun hμ => not_congr ⟨fun h => H.nsmul_mem h n, fun h => ?_⟩
    have hle : n • μ ≤ μ := by
      simpa using nsmul_le_nsmul_left_of_nonpos hμ.le (show 1 ≤ n by omega)
    exact hH.out h H.zero_mem ⟨hle, hμ.le⟩

end Cut

section Defect

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

/-- Let `a ∉ K` and let `b` be closer to `a` than `K` is: `w(b - a) > dist(a, K)`. Then `w(b - c) = w(a - c)` for every `c ∈ K` (`(*)` in the proof of Theorem 4.7.3(b)). -/
theorem hullVal_sub_eq_of_not_mem {a b : L} (ha : a ∉ Set.range (algebraMap K L)) (hab : b ≠ a)
    (h : hullVal W (b - a) ∉ distanceCut K W a) (c : K) :
    b - algebraMap K L c ≠ 0 ∧ hullVal W (b - algebraMap K L c) = hullVal W (a - algebraMap K L c) := by
  have hlt : hullVal W (a - algebraMap K L c) < hullVal W (b - a) := by
    by_contra hle
    exact h ((distanceCut K W a).lower (not_lt.mp hle) (hullVal_sub_mem_distanceCut ha c))
  have := hullVal_add_eq_of_lt (sub_algebraMap_ne_zero ha c) (sub_ne_zero.mpr hab) hlt
  rwa [show a - algebraMap K L c + (b - a) = b - algebraMap K L c by ring] at this

/-- Under the hypotheses of `hullVal_sub_eq_of_not_mem`, `dist(b, K) = dist(a, K)`. -/
theorem distanceCut_eq_of_not_mem {a b : L} (ha : a ∉ Set.range (algebraMap K L)) (hab : b ≠ a)
    (h : hullVal W (b - a) ∉ distanceCut K W a) :
    b ∉ Set.range (algebraMap K L) ∧ distanceCut K W b = distanceCut K W a := by
  have hstar := hullVal_sub_eq_of_not_mem ha hab h
  have hb : b ∉ Set.range (algebraMap K L) := fun ⟨d, hd⟩ => (hstar d).1 (by rw [hd, sub_self])
  refine ⟨hb, SetLike.ext fun γ => ?_⟩
  simp only [mem_distanceCut_iff hb, mem_distanceCut_iff ha, (hstar _).2]

/-- A finite extension `F / K` of prime degree `p` inside `L`, with `d(F / K)` a power of `p`, is immediate if `w(x - K)` has no largest element for some `x ∈ F` outside `K`: otherwise `d = 1`, and Corollary 4.4.8 gives a largest element. This is the end of the proofs of Theorem 4.7.3(b), (ii) ⇒ (iii), and of Theorem 4.7.3(c). -/
theorem isImmediate_of_defect_eq_pow {p : ℕ} (hp : 1 < p) {F : IntermediateField K L}
    [FiniteDimensional K F] (hfin : Module.finrank K F = p)
    (hd : ∃ ν : ℕ, defect K (W.comap (algebraMap F L)) = (p : ℚ) ^ ν) {x : L} (hx : x ∈ F)
    (hxK : x ∉ Set.range (algebraMap K L))
    (hnb : ∀ c₀ : K, ∃ c : K, hullVal W (x - algebraMap K L c₀) < hullVal W (x - algebraMap K L c)) :
    IsImmediate K (W.comap (algebraMap F L)) := by
  obtain ⟨ν, hν⟩ := hd
  have he := ramificationIndex_pos (K := K) (W.comap (algebraMap F L))
  have hf := inertiaDegree_pos (K := K) (W.comap (algebraMap F L))
  rcases ν with _ | ν
  · exfalso
    have hdl : IsDefectlessExtension K (W.comap (algebraMap F L)) := by
      rw [IsDefectlessExtension, hν, pow_zero]
    obtain ⟨c₀, hc₀⟩ :=
      exists_forall_valuation_sub_le_of_isDefectlessExtension _ hdl (⟨x, hx⟩ : F)
    obtain ⟨c, hc⟩ := hnb c₀
    have hxc : ∀ c : K, algebraMap F L (⟨x, hx⟩ - algebraMap K F c) = x - algebraMap K L c :=
      fun c => by
        rw [map_sub, ← IsScalarTower.algebraMap_apply]
        rfl
    have h1 := (valuation_comap_le_iff W (algebraMap F L) _ _).mp (hc₀ c)
    rw [hxc, hxc] at h1
    rw [hullVal_lt_hullVal_iff (sub_algebraMap_ne_zero hxK c₀) (sub_algebraMap_ne_zero hxK c)] at hc
    exact absurd h1 (not_le.mpr hc)
  · have hpos : (0 : ℚ) < (ramificationIndex K (W.comap (algebraMap F L)) : ℚ) *
        inertiaDegree K (W.comap (algebraMap F L)) := by
      exact_mod_cast Nat.mul_pos he hf
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    have hle : (p : ℚ) ≤ (p : ℚ) ^ (ν + 1) := le_self_pow₀ hp'.le (Nat.succ_ne_zero ν)
    rw [← hν, defect, hfin, le_div_iff₀ hpos] at hle
    have hle' : (ramificationIndex K (W.comap (algebraMap F L)) : ℚ) *
        inertiaDegree K (W.comap (algebraMap F L)) ≤ 1 := by nlinarith
    have hle'' : ramificationIndex K (W.comap (algebraMap F L)) *
        inertiaDegree K (W.comap (algebraMap F L)) ≤ 1 := by exact_mod_cast hle'
    exact mul_eq_one.mp (le_antisymm hle'' (Nat.mul_pos he hf))

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The identity of the proof of Theorem 4.7.3(b): if `ϑ^p - ϑ = a` and `η^p = e` with `a, e ∈ K`, then `(ϑ - η)^p = ϑ - (e - a)`. -/
theorem sub_pow_eq_sub_algebraMap {ϑ η : L} {a e : K} (ha : algebraMap K L a = ϑ ^ p - ϑ)
    (he : η ^ p = algebraMap K L e) : (ϑ - η) ^ p = ϑ - algebraMap K L (e - a) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [sub_pow_char, he, map_sub, ha]
  ring

namespace IsArtinSchreierDefectExtension

variable {ϑ : L}

omit [CharP K p] in
/-- If `η^p ∈ K`, then `ϑ ≠ η`, since `ϑ ∉ K`. -/
theorem sub_ne_zero_of_pow_mem (h : IsArtinSchreierDefectExtension K W p ϑ) {η : L}
    (hη : η ^ p ∈ Set.range (algebraMap K L)) : ϑ - η ≠ 0 := by
  intro h0
  obtain rfl := sub_eq_zero.mp h0
  obtain ⟨a, ha⟩ := h.sub_mem
  obtain ⟨e, he⟩ := hη
  exact h.not_mem_range ⟨e - a, by rw [map_sub, he, ha]; ring⟩

/-- **Theorem 4.7.3(b), (i) ⇔ (ii).** An Artin-Schreier defect extension is dependent if and only if `p δ ≠ δ` for its distance `δ`. -/
theorem isDependentDefectExtension_iff (h : IsArtinSchreierDefectExtension K W p ϑ) :
    IsDependentDefectExtension K W p ϑ ↔ cutNSMul p (distanceCut K W ϑ) ≠ distanceCut K W ϑ := by
  rw [IsDependentDefectExtension, ne_eq, cutNSMul_eq_iff h.distanceCut_le_Iio hp.out.two_le]
  exact ⟨fun hd => hd.2, fun hd => ⟨h, hd⟩⟩

/-- **Theorem 4.7.3(b), (iii) ⇒ (ii).** If `η^p ∈ K` and `w(ϑ - η) > δ`, then `p δ ≠ δ`. -/
theorem cutNSMul_ne_of_pow_mem (h : IsArtinSchreierDefectExtension K W p ϑ) {η : L}
    (hη : η ^ p ∈ Set.range (algebraMap K L)) (hηδ : hullVal W (ϑ - η) ∉ distanceCut K W ϑ) :
    cutNSMul p (distanceCut K W ϑ) ≠ distanceCut K W ϑ := by
  intro hNN
  obtain ⟨a, ha⟩ := h.sub_mem
  obtain ⟨e, he⟩ := hη
  have hne := h.sub_ne_zero_of_pow_mem ⟨e, he⟩
  apply hηδ
  rw [← nsmul_mem_cutNSMul_iff hp.out.ne_zero, hNN, ← hullVal_pow hne,
    sub_pow_eq_sub_algebraMap ha he.symm]
  exact hullVal_sub_mem_distanceCut h.not_mem_range _

/-- **Theorem 4.7.3(b), (ii) ⇒ (iii).** If `p δ ≠ δ` and `L` is algebraically closed, then there is `η ∈ L` with `η^p ∈ K` such that `K(η) / K` is immediate of degree `p` and `w(ϑ - η) > δ`. -/
theorem exists_of_cutNSMul_ne [IsAlgClosed L] (h : IsArtinSchreierDefectExtension K W p ϑ)
    (hN : cutNSMul p (distanceCut K W ϑ) ≠ distanceCut K W ϑ) :
    ∃ η : L, η ^ p ∈ Set.range (algebraMap K L) ∧
      Module.finrank K (IntermediateField.adjoin K {η}) = p ∧
      IsImmediate K (W.comap (algebraMap (IntermediateField.adjoin K {η}) L)) ∧
      hullVal W (ϑ - η) ∉ distanceCut K W ϑ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hp0 := hp.out.ne_zero
  -- an element `w(ϑ - c)` of `N` outside `p N`
  obtain ⟨γ, hγN, hγ⟩ : ∃ γ ∈ distanceCut K W ϑ, γ ∉ cutNSMul p (distanceCut K W ϑ) := by
    by_contra hcon
    push Not at hcon
    exact hN (le_antisymm (cutNSMul_le h.distanceCut_le_Iio hp.out.one_lt.le) hcon)
  obtain ⟨c, hc⟩ := (mem_distanceCut_iff h.not_mem_range).mp hγN
  have hcN : hullVal W (ϑ - algebraMap K L c) ∉ cutNSMul p (distanceCut K W ϑ) :=
    fun h' => hγ ((cutNSMul p (distanceCut K W ϑ)).lower hc h')
  -- `η^p = a + c`
  obtain ⟨a, ha⟩ := h.sub_mem
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L (a + c)) hp.out.pos
  have hpow : (ϑ - η) ^ p = ϑ - algebraMap K L c := by
    rw [sub_pow_eq_sub_algebraMap ha hη, add_sub_cancel_left]
  have hne : ϑ - η ≠ 0 := h.sub_ne_zero_of_pow_mem ⟨a + c, hη.symm⟩
  have hηN : hullVal W (ϑ - η) ∉ distanceCut K W ϑ := fun h' => hcN (by
    rw [← hpow, hullVal_pow hne]
    exact (nsmul_mem_cutNSMul_iff hp0).mpr h')
  have hηN' : hullVal W (η - ϑ) ∉ distanceCut K W ϑ := by
    rwa [← neg_sub ϑ η, hullVal_neg]
  have hηϑ : η ≠ ϑ := fun h' => hne (by rw [h', sub_self])
  -- `(*)`: `w(η - c') = w(ϑ - c')`
  have hstar := hullVal_sub_eq_of_not_mem h.not_mem_range hηϑ hηN'
  have hηK : η ∉ Set.range (algebraMap K L) :=
    (distanceCut_eq_of_not_mem h.not_mem_range hηϑ hηN').1
  -- `[K(η) : K] = p`
  have hirr : Irreducible (X ^ p - C (a + c)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun d hd => hηK ⟨d, ?_⟩
    have h0 : (η - algebraMap K L d) ^ p = 0 := by
      rw [sub_pow_char, hη, ← map_pow, hd, sub_self]
    exact (sub_eq_zero.mp (pow_eq_zero_iff hp0 |>.mp h0)).symm
  have hroot : aeval η (X ^ p - C (a + c)) = 0 := by simp [hη]
  have hmon : (X ^ p - C (a + c)).Monic := monic_X_pow_sub_C _ hp0
  have hint : IsIntegral K η := ⟨_, hmon, by rwa [← aeval_def]⟩
  have hmin : minpoly K η = X ^ p - C (a + c) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hfin : Module.finrank K (IntermediateField.adjoin K {η}) = p := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  -- `K(η) / K` is immediate
  have : FiniteDimensional K (IntermediateField.adjoin K {η}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : ExpChar K p := ExpChar.prime hp.out
  have : IsPurelyInseparable K (IntermediateField.adjoin K {η}) :=
    (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem K L p).mpr
      ⟨1, by rw [pow_one]; exact ⟨a + c, hη.symm⟩⟩
  have himm := isImmediate_of_defect_eq_pow hp.out.one_lt hfin
    (exists_defect_eq_pow_of_isPurelyInseparable p _)
    (IntermediateField.mem_adjoin_simple_self K η) hηK fun c₀ => by
      obtain ⟨c', hc'⟩ := h.exists_hullVal_sub_lt c₀
      exact ⟨c', by rwa [(hstar c₀).2, (hstar c').2]⟩
  exact ⟨η, ⟨a + c, hη.symm⟩, hfin, himm, hηN⟩

/-- **Theorem 4.7.3(b) (Kuhlmann).** Let `K(ϑ) / K` be an Artin-Schreier defect extension inside an algebraically closed field `L`, with distance `δ = dist(ϑ, K)`. The following are equivalent: (i) the extension is dependent; (ii) `p δ ≠ δ`; (iii) there is `η ∈ L` with `η^p ∈ K` such that `K(η) / K` is immediate of degree `p` and `w(ϑ - η) > δ`. -/
theorem tfae [IsAlgClosed L] (h : IsArtinSchreierDefectExtension K W p ϑ) :
    List.TFAE [IsDependentDefectExtension K W p ϑ,
      cutNSMul p (distanceCut K W ϑ) ≠ distanceCut K W ϑ,
      ∃ η : L, η ^ p ∈ Set.range (algebraMap K L) ∧
        Module.finrank K (IntermediateField.adjoin K {η}) = p ∧
        IsImmediate K (W.comap (algebraMap (IntermediateField.adjoin K {η}) L)) ∧
        hullVal W (ϑ - η) ∉ distanceCut K W ϑ] := by
  tfae_have 1 ↔ 2 := h.isDependentDefectExtension_iff
  tfae_have 3 → 2 := fun ⟨_, hη, _, _, hηδ⟩ => h.cutNSMul_ne_of_pow_mem hη hηδ
  tfae_have 2 → 3 := h.exists_of_cutNSMul_ne
  tfae_finish

end IsArtinSchreierDefectExtension

/-- **Theorem 4.7.3(c) (Kuhlmann).** Let `v` be henselian, `K(η) / K` an immediate purely inseparable extension of degree `p` with distance `ε = dist(η, K)`, and `b ∈ K^×` with `(p - 1) v(b) + w(η) > p ε`. Let `ϑ` be a root of `T^p - T - (η / b)^p`. Then `K(ϑ) / K` is a dependent Artin-Schreier defect extension, `w(ϑ) = w(η) - v(b)`, `dist(ϑ, K) = ε - v(b)`, and `w(ϑ - η / b) > dist(ϑ, K)`. The proof uses Theorem 4.4.4 for `K(ϑ) / K`, from the named input `RamificationTheory`. -/
theorem isDependentDefectExtension_of_pow_mem (hR : RamificationTheory.{u})
    (hV : IsHenselian (W.comap (algebraMap K L))) {η : L} (hη : η ^ p ∈ Set.range (algebraMap K L))
    (hfin : Module.finrank K (IntermediateField.adjoin K {η}) = p)
    (himm : IsImmediate K (W.comap (algebraMap (IntermediateField.adjoin K {η}) L))) {b : K}
    (hb : b ≠ 0)
    (hbε : (p - 1) • hullVal W (algebraMap K L b) + hullVal W η ∉ cutNSMul p (distanceCut K W η))
    {ϑ : L} (hϑ : ϑ ^ p - ϑ = (η / algebraMap K L b) ^ p) :
    IsDependentDefectExtension K W p ϑ ∧
      hullVal W ϑ = hullVal W η - hullVal W (algebraMap K L b) ∧
      distanceCut K W ϑ = cutAdd (distanceCut K W η) (-hullVal W (algebraMap K L b)) ∧
      hullVal W (ϑ - η / algebraMap K L b) ∉ distanceCut K W ϑ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hp0 := hp.out.ne_zero
  have hp1 := hp.out.one_lt
  obtain ⟨e, he⟩ := hη
  have hηK : η ∉ Set.range (algebraMap K L) := by
    intro hd
    have h1 : IntermediateField.adjoin K {η} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.mem_bot.mpr hd)
    rw [h1, IntermediateField.finrank_bot] at hfin
    exact hp1.ne hfin
  have hη0 : η ≠ 0 := fun h0 => hηK ⟨0, by rw [map_zero, h0]⟩
  have hB : algebraMap K L b ≠ 0 := (_root_.map_ne_zero _).mpr hb
  -- `ζ = η / b`
  set ζ := η / algebraMap K L b with hζdef
  have hζmul : ζ = algebraMap K L b⁻¹ * η := by rw [hζdef, map_inv₀, div_eq_inv_mul]
  have hζK : ζ ∉ Set.range (algebraMap K L) := fun ⟨d, hd⟩ => hηK ⟨d * b, by
    rw [map_mul, hd, div_mul_cancel₀ η hB]⟩
  have hζ0 : ζ ≠ 0 := div_ne_zero hη0 hB
  have hζpow : ζ ^ p = algebraMap K L (e / b ^ p) := by
    rw [div_pow, ← he, map_div₀, map_pow]
  have hdistζ : distanceCut K W ζ = cutAdd (distanceCut K W η) (-hullVal W (algebraMap K L b)) := by
    rw [hζmul, distanceCut_algebraMap_mul hηK (inv_ne_zero hb), map_inv₀, hullVal_inv hB]
  have hvζ : hullVal W ζ = hullVal W η - hullVal W (algebraMap K L b) := by
    rw [hζmul, map_inv₀, hullVal_mul (inv_ne_zero hB) hη0, hullVal_inv hB]
    abel
  -- `w(ζ) > p dist(ζ, K)`
  have hζN : hullVal W ζ ∉ cutNSMul p (distanceCut K W ζ) := by
    have key : ∀ x y : ValueHull W, y - x - p • -x = (p - 1) • x + y := fun x y => by
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel, neg_nsmul, succ_nsmul]
      abel
    rwa [hdistζ, cutNSMul_cutAdd hp0, mem_cutAdd, hvζ, key]
  have hζmem : hullVal W ζ ∈ distanceCut K W ζ := by
    simpa using hullVal_sub_mem_distanceCut (W := W) hζK 0
  -- `w(ζ) < 0`
  have hζneg : hullVal W ζ < 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨μ, hμ⟩ := exists_nsmul_eq hp0 (hullVal W ζ)
    have hμ0 : 0 ≤ μ := by
      by_contra hμ'
      push Not at hμ'
      exact (not_lt.mpr h0) (hμ ▸ (Left.nsmul_neg_iff hp.out.pos).mpr hμ')
    have hμle : μ ≤ hullVal W ζ := by
      rw [← hμ]
      simpa using nsmul_le_nsmul_left hμ0 hp1.le
    exact hζN (hμ ▸ (nsmul_mem_cutNSMul_iff hp0).mpr ((distanceCut K W ζ).lower hμle hζmem))
  -- `w(ϑ) = w(ζ)`
  have hζ1 : 1 < W.valuation ζ := (hullVal_neg_iff hζ0).mp hζneg
  have hϑ1 : 1 < W.valuation ϑ := by
    by_contra hle
    push Not at hle
    have h1 : W.valuation (ϑ ^ p - ϑ) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hle p) hle)
    rw [hϑ, map_pow] at h1
    exact not_le.mpr (one_lt_pow' hζ1 hp0) h1
  have hϑ0 : ϑ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϑ1
    exact not_lt.mpr zero_le hϑ1
  have hϑneg : hullVal W ϑ < 0 := (hullVal_neg_iff hϑ0).mpr hϑ1
  have hlt : hullVal W (ϑ ^ p) < hullVal W (-ϑ) := by
    rw [hullVal_neg, hullVal_pow hϑ0]
    have h2 : (p - 1) • hullVal W ϑ + hullVal W ϑ = p • hullVal W ϑ := by
      rw [← succ_nsmul]
      congr 1
      omega
    rw [← h2]
    exact add_lt_of_neg_left _ ((Left.nsmul_neg_iff (by omega)).mpr hϑneg)
  have hϑv : hullVal W ϑ = hullVal W ζ := by
    have h3 := (hullVal_add_eq_of_lt (pow_ne_zero p hϑ0) (neg_ne_zero.mpr hϑ0) hlt).2
    rw [← sub_eq_add_neg, hϑ, hullVal_pow hζ0, hullVal_pow hϑ0] at h3
    exact ((nsmul_right_strictMono hp0).injective h3).symm
  -- `(ϑ - ζ)^p = ϑ`, so `w(ϑ - ζ) > dist(ζ, K)`
  have hϑζ : (ϑ - ζ) ^ p = ϑ := by
    rw [sub_pow_char, ← hϑ]
    ring
  have hϑζ0 : ϑ - ζ ≠ 0 := fun h0 => hϑ0 (by rw [← hϑζ, h0, zero_pow hp0])
  have hϑζN : hullVal W (ϑ - ζ) ∉ distanceCut K W ζ := fun h' => hζN (by
    rw [← hϑv, ← hϑζ, hullVal_pow hϑζ0]
    exact (nsmul_mem_cutNSMul_iff hp0).mpr h')
  have hϑζ' : ϑ ≠ ζ := sub_ne_zero.mp hϑζ0
  have hstar := hullVal_sub_eq_of_not_mem hζK hϑζ' hϑζN
  obtain ⟨hϑK, hdist⟩ := distanceCut_eq_of_not_mem hζK hϑζ' hϑζN
  -- `[K(ϑ) : K] = p`
  have hfinϑ := finrank_adjoin_eq_of_sub_mem hϑK (hϑ.trans hζpow).symm
  -- `K(ϑ) / K` is immediate
  have : FiniteDimensional K (IntermediateField.adjoin K {ϑ}) :=
    Module.finite_of_finrank_pos (by rw [hfinϑ]; exact hp.out.pos)
  have hpV : ((p : ℕ) : W.comap (algebraMap K L)) = 0 := by
    ext
    simp
  have : CharP (ResidueField (W.comap (algebraMap K L))) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue _), hpV, map_zero])
  have : ExpChar (ResidueField (W.comap (algebraMap K L))) p := ExpChar.prime hp.out
  have hext : IsExtension (W.comap (algebraMap K L))
      (W.comap (algebraMap (IntermediateField.adjoin K {ϑ}) L)) := by
    unfold IsExtension
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hζF : ζ ∈ IntermediateField.adjoin K {η} := by
    rw [hζmul]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self K η)
  have himmϑ := isImmediate_of_defect_eq_pow hp1 hfinϑ
    (exists_defect_eq_pow_of_isHenselian hR _ hV p _ hext)
    (IntermediateField.mem_adjoin_simple_self K ϑ) hϑK fun c₀ => by
      obtain ⟨c', hc'⟩ := exists_hullVal_sub_lt_of_isImmediate himm hζF hζK c₀
      exact ⟨c', by rwa [(hstar c₀).2, (hstar c').2]⟩
  have hAS : IsArtinSchreierDefectExtension K W p ϑ :=
    ⟨hV, hfinϑ, ⟨e / b ^ p, (hϑ.trans hζpow).symm⟩, himmϑ⟩
  have hϑδ : hullVal W (ϑ - ζ) ∉ distanceCut K W ϑ := by
    rw [hdist]
    exact hϑζN
  refine ⟨hAS.isDependentDefectExtension_iff.mpr
    (hAS.cutNSMul_ne_of_pow_mem ⟨e / b ^ p, hζpow.symm⟩ hϑδ), hϑv.trans hvζ,
    hdist.trans hdistζ, hϑδ⟩

/-- Over a perfect field `K` of characteristic `p`, an element `η` with `η^p ∈ K` is in `K`. -/
theorem mem_range_of_pow_mem [PerfectRing K p] {η : L}
    (hη : η ^ p ∈ Set.range (algebraMap K L)) : η ∈ Set.range (algebraMap K L) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨e, he⟩ := hη
  refine ⟨(frobeniusEquiv K p).symm e, frobenius_inj L p ?_⟩
  rw [frobenius_def, frobenius_def, ← map_pow, ← frobenius_def,
    frobenius_apply_frobeniusEquiv_symm, he]

/-- **Proposition 4.7.4 (perfect fields have only independent defect).** Let `K` be a perfect field of characteristic `p`, and let `L` be algebraically closed. Then every Artin-Schreier defect extension `K(ϑ) / K` is independent. The proof is the book's: by Theorem 4.7.3(b), a dependent extension has `η` with `η^p ∈ K` and `[K(η) : K] = p`, but `η ∈ K` since `K` is perfect. -/
theorem IsArtinSchreierDefectExtension.isIndependentDefectExtension_of_perfectRing [IsAlgClosed L]
    [PerfectRing K p] {ϑ : L} (h : IsArtinSchreierDefectExtension K W p ϑ) :
    IsIndependentDefectExtension K W p ϑ := by
  by_contra hind
  have hdep : IsDependentDefectExtension K W p ϑ := ⟨h, fun hH => hind ⟨h, hH⟩⟩
  obtain ⟨η, hη, hfin, -, -⟩ := (h.tfae.out 1 3).1 hdep
  obtain ⟨c, rfl⟩ := mem_range_of_pow_mem hη
  rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.mem_bot.mpr ⟨c, rfl⟩),
    IntermediateField.finrank_bot] at hfin
  exact hp.out.one_lt.ne hfin

/-- **Proposition 4.7.4, rank one.** If moreover `Γ̃` has rank one, that is, its only convex subgroups are `0` and `Γ̃`, then the distance of every Artin-Schreier defect extension of `K` is `0^-`. The convex subgroup `Γ̃` gives the empty cut, which is not a distance. -/
theorem IsArtinSchreierDefectExtension.distanceCut_eq_Iio_of_perfectRing [IsAlgClosed L]
    [PerfectRing K p] {ϑ : L} (h : IsArtinSchreierDefectExtension K W p ϑ)
    (hrank : ∀ H : AddSubgroup (ValueHull W), (H : Set (ValueHull W)).OrdConnected →
      H = ⊥ ∨ H = ⊤) :
    distanceCut K W ϑ = LowerSet.Iio 0 := by
  obtain ⟨-, H, hH, hd⟩ := h.isIndependentDefectExtension_of_perfectRing
  rcases hrank H hH with rfl | rfl
  · rw [hd]
    ext γ
    simp [mem_convexCut]
  · have hmem := hullVal_sub_mem_distanceCut (W := W) h.not_mem_range 0
    rw [hd, mem_convexCut] at hmem
    exact absurd (hmem _ (AddSubgroup.mem_top _)) (lt_irrefl _)

end Defect

end Singularity.Monomialization
