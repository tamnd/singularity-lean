/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.MonomialFiniteExtAlgMax
import Singularity.Valuation.T2CharZeroMaximal
import Singularity.Valuation.T3QuotedInputs

/-!
# The henselization of a monomial base is defectless

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box L2, module M3. It proves the named hypothesis `Singularity.T3QuotedInputs.AbhyankarDefectless` (Volume 9, Corollary 5.12.4, part 1, of the handbook) in characteristic `0` and for a valuation of rank one. It reduces the remaining case, characteristic `p > 0` and a valuation of rank more than one, to a smaller named hypothesis `AbhyankarDefectlessHigherRank`.

## The setting

Let `k` be algebraically closed, and let `Ω` be algebraically closed with a valuation ring `W` that is trivial on `k` and has the residue field `k`. Let `z_1, ..., z_m ∈ Ω` be nonzero with values that are linearly independent over `ℤ` (`HasFreeValues`). Let `H = h_Ω(k(z))` be the henselization of `k(z)` inside `Ω`.

## Main results

* `isDefectlessIn_of_mulArchimedean`: Theorem 5.11.9, part 1, in the form of Corollary 5.12.4, part 1. Let `k` have the characteristic `p > 0`, and let the valuation have rank one. Then `H` is defectless.
* `isDefectlessIn_of_charZero`: let `k` have the characteristic `0`. Then `H` is defectless.
* `AbhyankarDefectlessHigherRank`: the named hypothesis for the remaining case, characteristic `p > 0` and a value group that is not archimedean.
* `abhyankarDefectless_of_mulArchimedean`: the statement of `AbhyankarDefectless` for an archimedean value group.
* `abhyankarDefectless_of_higherRank`: `AbhyankarDefectlessHigherRank → AbhyankarDefectless`.
* `knafKuhlmannTrivialBase_of_higherRank`: `AbhyankarDefectlessHigherRank → KnafKuhlmannTrivialBase`.

## The proof

The field `H` is henselian, and its residue field is `k`, the residue field of `W`. Lemma 5.11.7, part 2, of Volume 9 of the handbook, in the form of Remark 5.11.8 and of `Singularity.DefectlessOfAlgMaxFinite.isDefectlessIn_of_isAlgebraicallyMaximalIn` (box L2, module M1), says: a henselian field whose finite extensions are all algebraically maximal is defectless. Remark 5.11.8 proves this without the theorem of Ostrowski: a step of prime degree is defectless because the residue field is algebraically closed, and Sylow chains and the inseparable chain reduce a finite extension to steps of prime degree.

* For a valuation of rank one and characteristic `p > 0`, the finite extensions of `H` are algebraically maximal by Proposition 5.11.6 (`Singularity.MonomialFiniteExtAlgMax.isAlgebraicallyMaximalIn_of_le_henselization`, module M2), which uses Lemma 5.11.1, parts 1 and 2. This is the proof of Theorem 5.11.9, part 1.
* In characteristic `0` the residue field `k` has the characteristic `0`. A finite extension of `H` is henselian, and a henselian field of residue characteristic `0` is algebraically maximal (`Singularity.isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin` with `Singularity.isAlgebraicallyMaximalWithin_of_charZero`). This case needs no condition on the rank.

## The gap

The statement `AbhyankarDefectless` has no condition on the rank of the valuation. The handbook proves Corollary 5.12.4 only for a valuation of rank one, which is the case of Target T3. The Lean proof of Lemma 5.11.1, part 2 (`Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`) uses a model in locally finite Hahn series, and these series need an archimedean value group. So the case of characteristic `p > 0` and a value group of rank more than one stays a named hypothesis, `AbhyankarDefectlessHigherRank`. In the literature, it is [Kuh10, Theorem 1.1] in the Abhyankar case. So this file does not prove `AbhyankarDefectless` itself without a hypothesis. For Target T3 the valuation has rank one, and `abhyankarDefectless_of_mulArchimedean` is the statement that applies there.

## References

* The handbook, Volume 9, Section 5.11: Lemma 5.11.1, parts 1 and 2, Proposition 5.11.6, Lemma 5.11.7, part 2, Remark 5.11.8 and Theorem 5.11.9, part 1. Section 5.12: Corollary 5.12.4, part 1.
* The handbook, Volume 9, Theorem 7.4.14.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Ann. Sci. École Norm. Sup. (4) 38 (2005), 833-846, Theorem 3.4.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010), Theorem 1.1.
-/

open IntermediateField

namespace Singularity

namespace T3MonomialBaseDefectless

open T1DescentAssembly T3QuotedInputs UnionLevels MonomialFiniteExtAlgMax

universe u

section Defectless

variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω}

omit [IsAlgClosed k] [IsAlgClosed Ω] in
/-- **The residue field of `h_Ω(K)` is the residue field of `W`.** Let the residue field of `W` be `k`, and let `k ⊆ K`. Then each `y` with `v(y) = 1` has `c` in the henselization `h_Ω(K)` with `v(y - c) < 1`. -/
theorem exists_sub_lt_one (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    (K : IntermediateField k Ω) (y : Ω) (hy : W.valuation y = 1) :
    ∃ c ∈ (henselization W.valuation K).toSubfield, W.valuation (y - c) < 1 := by
  obtain ⟨c, hc⟩ := hres y ((W.valuation_le_one_iff y).1 hy.le)
  exact ⟨algebraMap k Ω c, (henselization W.valuation K).algebraMap_mem c, hc⟩

/-- **The henselization of a monomial base is defectless in rank one** (Volume 9, Theorem 5.11.9, part 1, and Corollary 5.12.4, part 1, of the handbook). Let `k` be algebraically closed of characteristic `p > 0`, let the valuation have rank one and be trivial on `k` with the residue field `k`, and let `z_1, ..., z_m` be nonzero with free values. Then `H = h_Ω(k(z))` is defectless. The field `H` is henselian with the residue field `k`, and its finite extensions are algebraically maximal (Proposition 5.11.6). So Lemma 5.11.7, part 2, in the form of Remark 5.11.8, applies. -/
theorem isDefectlessIn_of_mulArchimedean (p : ℕ) [Fact p.Prime] [CharP k p]
    [MulArchimedean W.ValueGroupˣ] (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {m : ℕ}
    {z : Fin m → Ω} (hz0 : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) :
    IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield := by
  have := henselianLocalRing_henselization (W := W) (adjoin k (Set.range z))
  exact DefectlessOfAlgMaxFinite.isDefectlessIn_of_isAlgebraicallyMaximalIn W
    (exists_sub_lt_one hres _) fun _ hHF hfin =>
      isAlgebraicallyMaximalIn_of_le_henselization p hk hres hz0 hfree hHF hfin

omit [IsAlgClosed k] in
/-- **The henselization of a monomial base is defectless in characteristic `0`.** Let `k` be algebraically closed of characteristic `0`, and let the valuation be trivial on `k` with the residue field `k`. Then for each intermediate field `K` of `Ω / k`, the henselization `h_Ω(K)` is defectless. A finite extension of `h_Ω(K)` is henselian, and a henselian field of residue characteristic `0` is algebraically maximal. So Lemma 5.11.7, part 2, in the form of Remark 5.11.8, applies. -/
theorem isDefectlessIn_of_charZero [CharZero k]
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) (K : IntermediateField k Ω) :
    IsDefectlessIn W (henselization W.valuation K).toSubfield := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := henselianLocalRing_henselization (W := W) K
  refine DefectlessOfAlgMaxFinite.isDefectlessIn_of_isAlgebraicallyMaximalIn W
    (exists_sub_lt_one hres K) fun F hHF hfin => ?_
  have : HenselianLocalRing (W.comap (algebraMap F Ω)) :=
    DefectlessOfAlgMaxFinite.henselianLocalRing_of_le W hHF hfin
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap F Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    infer_instance
  exact isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin W F
    (isAlgebraicallyMaximalWithin_of_charZero W F (valuation_natCast_eq_one_of_charZero _ hk))

end Defectless

/-- **The named hypothesis for a valuation of higher rank** (Volume 9, Corollary 5.12.4, part 1, of the handbook, for a value group that is not archimedean, and [Kuh10, Theorem 1.1] in the Abhyankar case). This is `Singularity.T3QuotedInputs.AbhyankarDefectless` for `k` of characteristic `p > 0` and a value group that is not archimedean.

Status of the source: quoted from [Kuh10, Theorem 1.1]. The handbook proves Corollary 5.12.4 only for a valuation of rank one, which is the case of Target T3. It is not proved in Lean. -/
def AbhyankarDefectlessHigherRank : Prop :=
  ∀ (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (W : ValuationSubring Ω) (p : ℕ) [Fact p.Prime] [CharP k p], ¬MulArchimedean W.ValueGroupˣ →
    (∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) →
    (∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) →
    ∀ (m : ℕ) (z : Fin m → Ω), (∀ i, z i ≠ 0) → HasFreeValues W z →
      IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield

/-- **The named hypothesis `AbhyankarDefectless` for a valuation of rank one** (Volume 9, Corollary 5.12.4, part 1, of the handbook). The statement of `AbhyankarDefectless` with the extra condition that the value group is archimedean is true. In characteristic `0` it is `isDefectlessIn_of_charZero`, and in characteristic `p > 0` it is `isDefectlessIn_of_mulArchimedean`. -/
theorem abhyankarDefectless_of_mulArchimedean (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] (W : ValuationSubring Ω) [MulArchimedean W.ValueGroupˣ]
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) (m : ℕ) (z : Fin m → Ω)
    (hz0 : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) :
    IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield := by
  have hc := ringChar.charP k
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    exact isDefectlessIn_of_mulArchimedean (ringChar k) hk hres hz0 hfree
  · rw [hp] at hc
    have := CharP.charP_to_charZero k
    exact isDefectlessIn_of_charZero hk hres _

/-- **The named hypothesis `AbhyankarDefectless` from the case of higher rank** (Volume 9, Corollary 5.12.4, part 1, of the handbook). For an archimedean value group it is `abhyankarDefectless_of_mulArchimedean`. In characteristic `0` it is `isDefectlessIn_of_charZero`. The remaining case is the hypothesis `AbhyankarDefectlessHigherRank`. -/
theorem abhyankarDefectless_of_higherRank (h : AbhyankarDefectlessHigherRank.{u}) :
    AbhyankarDefectless.{u} := by
  intro k Ω _ _ _ _ _ W hk hres m z hz0 hfree
  by_cases hW : MulArchimedean W.ValueGroupˣ
  · exact abhyankarDefectless_of_mulArchimedean k Ω W hk hres m z hz0 hfree
  have hc := ringChar.charP k
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    exact h k Ω W (ringChar k) hW hk hres m z hz0 hfree
  · rw [hp] at hc
    have := CharP.charP_to_charZero k
    exact isDefectlessIn_of_charZero hk hres _

/-- **The theorem of Knaf and Kuhlmann from the case of higher rank** (Volume 9, Theorem 7.4.14 of the handbook, [KK05, Theorem 3.4]). The quoted input `KnafKuhlmannTrivialBase` follows from the named hypothesis `AbhyankarDefectlessHigherRank`, by `abhyankarDefectless_of_higherRank` and `Singularity.T3KnafKuhlmannFromStability.knafKuhlmannTrivialBase_of_abhyankarDefectless`. -/
theorem knafKuhlmannTrivialBase_of_higherRank (h : AbhyankarDefectlessHigherRank.{u}) :
    KnafKuhlmannTrivialBase.{u} :=
  T3KnafKuhlmannFromStability.knafKuhlmannTrivialBase_of_abhyankarDefectless
    (abhyankarDefectless_of_higherRank h)

end T3MonomialBaseDefectless

end Singularity
