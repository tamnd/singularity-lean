/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Fidelity.LocalUniformization
import Singularity.Valuation.OpenCaseRankOne
import Singularity.Valuation.T6Coarsening
import Singularity.Valuation.T6RankReductionSteps

/-!
# The reduction to rank one

This file is part of the Lean work on Target T6 (milestone S15, issue #687). It proves the reduction to rank one, arrow (a) of the target, in the form `RankOneReductionInDim` (boxes B5 and A1). It also proves Theorem 3.43.9 and Corollaries 3.43.10 and 3.43.11 of Volume 9 of the handbook. These results reduce local uniformization in transcendence degree `n` to the core case: valuations of rank one with residue transcendence degree zero. The core case in characteristic `p > 0` and dimension at least 4 stays open. This file does not prove it.

## Main results

* `Singularity.T6RankReduction.hasLocalUniformization_of_two_le_ringKrullDim`: Proposition 3.43.8. If local uniformization holds in each transcendence degree `m < n`, then it holds for each valuation of rank at least 2 of a function field of transcendence degree `n`.
* `Singularity.T6RankReduction.hasLocalUniformization_of_ringKrullDim_eq_one_imp`: under the same hypothesis, local uniformization for the valuations of rank one gives it for all valuations.
* `Singularity.T6RankReduction.rankOneReductionInDim_holds`: `RankOneReductionInDim p n` holds for each `p` and `n`.
* `Singularity.T6RankReduction.localUniformizationInDim_iff_rankOneAlgebraic`: Theorem 3.43.9.
* `Singularity.T6RankReduction.forall_localUniformizationInDim_iff`: Corollary 3.43.11.
* `Singularity.T6RankReduction.localUniformizationInDim_four_iff`: Corollary 3.43.10.

## The proof

Let `V` have rank at least 2. Box B2 gives the smallest nontrivial convex subgroup `Δ` of the value group, and the coarsening `V₁ = V_Δ` is a valuation ring of rank `rk V - 1`. Box B3 gives local uniformization of `V₁` from the induction on the rank. The rank of `V₁` is not zero, so the Abhyankar inequality gives `trdeg_k κ₁ < n`. Steps (i) and (ii) (the file `Singularity.Valuation.T6RankReductionSteps`) give an affine model `A₂ ⊆ V` with two regular local rings. The gluing lemma (box B4) shows that the local ring of `A₂` at the center of `V` is regular.

A valuation ring of Krull dimension zero is the field `K`, and `K` has local uniformization. So a case split on the Krull dimension of `V` gives the reduction to rank one. A strong induction on `n` gives `RankOneReductionInDim p n`. For Theorem 3.43.9, a valuation of rank one with positive residue transcendence degree has local uniformization by Lemma 3.43.5.

## References

* The handbook, Volume 9, Section 3.43: Proposition 3.43.8, Theorem 3.43.9, Corollaries 3.43.10 and 3.43.11.
-/

open IsLocalRing

universe u

namespace Singularity

namespace T6RankReduction

variable {p n : ℕ}

/-- **Proposition 3.43.8.** Assume local uniformization in each transcendence degree `m < n`. Let `K/k` be a function field of transcendence degree `n`. Then each valuation ring `V ⊇ k` of `K` of Krull dimension at least 2 has local uniformization. -/
theorem hasLocalUniformization_of_two_le_ringKrullDim
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m) {k K : Type u} [Field k] [CharP k p]
    [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (h2 : 2 ≤ ringKrullDim V) :
    HasLocalUniformization k V := by
  obtain ⟨-, Δ, hΔ, hΔtop, hΔarch⟩ :=
    T6Coarsening.exists_isSmallestNontrivialConvexSubgroup_of_two_le_ringKrullDim V htr h2
  have hLU : HasLocalUniformization k (coarsening V Δ) :=
    T6Coarsening.hasLocalUniformization_coarsening hlow hK htr V hΔ.1 hΔ.2.1
  obtain ⟨w, γ, hγΔ, hγ1, hwγ⟩ := T6Coarsening.exists_valuation_eq_lt_one V hΔ.2.1
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hwγ
    exact Units.ne_zero γ hwγ.symm
  have hwV : w ∈ V := by
    refine (V.valuation_le_one_iff w).mp ?_
    rw [hwγ, ← Units.val_one]
    exact Units.val_le_val.mpr hγ1.le
  have hw : (coarsening V Δ).valuation w = 1 :=
    (ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ hw0).mpr
      ((mem_coarsening_and_inv_mem_iff V hΔ.1 hw0).mpr ⟨γ, hγΔ, hwγ⟩)
  have hN : ∀ s : Finset K, (∀ c ∈ s, c ∈ coarsening V Δ) → ∃ N : ℕ, ∀ c ∈ s, c * w ^ N ∈ V :=
    fun s hs => T6Coarsening.exists_pow_mul_mem V hγΔ hγ1 hwγ s hs
  have hrr : rationalRank (coarsening V Δ) ≠ 0 := by
    intro h0
    rw [rationalRank_eq_rank_int, rank_zero_iff] at h0
    have hsub : Subsingleton (coarsening V Δ).ValueGroupˣ := h0
    obtain ⟨δ, hδ⟩ : ∃ δ, δ ∉ Δ := by
      by_contra hc
      exact hΔtop (eq_top_iff.mpr fun x _ => not_not.mp fun hx => hc ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := V.valuation_surjective (δ : V.ValueGroup)
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hx
      exact Units.ne_zero δ hx.symm
    have hall : ∀ z : K, z ≠ 0 → z ∈ coarsening V Δ := fun z hz => by
      have hv : (coarsening V Δ).valuation z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
      have h1 : Units.mk0 _ hv = 1 := Subsingleton.elim _ _
      refine ((coarsening V Δ).valuation_le_one_iff z).mp ?_
      rw [← Units.val_mk0 hv, h1, Units.val_one]
    obtain ⟨γ', hγ', hxγ'⟩ :=
      (mem_coarsening_and_inv_mem_iff V hΔ.1 hx0).mp ⟨hall x hx0, hall _ (inv_ne_zero hx0)⟩
    rw [hx] at hxγ'
    exact hδ (Units.ext hxγ' ▸ hγ')
  have htr₁ : Algebra.trdeg k (ResidueField (coarsening V Δ)) < n := by
    have hab := abhyankar_inequality (coarsening V Δ) (k := k)
    rw [htr] at hab
    have hle : Algebra.trdeg k (ResidueField (coarsening V Δ)) ≤ n := le_add_self.trans hab
    obtain ⟨j, hj⟩ := Cardinal.lt_aleph0.mp (hle.trans_lt (Cardinal.natCast_lt_aleph0))
    have h1 := Cardinal.one_le_iff_ne_zero.mpr hrr
    have hjn : ((1 + j : ℕ) : Cardinal) ≤ n := by
      push_cast
      rw [← hj]
      exact (add_le_add h1 le_rfl).trans hab
    have hjn' : 1 + j ≤ n := by exact_mod_cast hjn
    rw [hj]
    exact_mod_cast (by omega : j < n)
  intro Z hZ
  obtain ⟨A₁, hA₁V, hA₁, hZA₁, hreg₁⟩ :=
    exists_isRegularLocalRing_center_coarsening (le_coarsening V Δ) hK hLU hwV hw hN Z hZ
  obtain ⟨A₂, hA₂V, hA₁A₂, hA₂, himp, hreg₂⟩ :=
    exists_regular_quotient hlow (le_coarsening V Δ) htr₁ hA₁V hA₁
  exact T6Gluing.hasRegularCenter_of_gluing (le_coarsening V Δ) hA₂V hA₂ (himp hreg₁) hreg₂
    fun z hz => hA₁A₂ (hZA₁ hz)

/-- Assume local uniformization in each transcendence degree `m < n`. Let `K/k` be a function field of transcendence degree `n`, and let `V ⊇ k` be a valuation ring of `K`. If `V` has local uniformization when its Krull dimension is 1, then `V` has local uniformization. -/
theorem hasLocalUniformization_of_ringKrullDim_eq_one_imp
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m) {k K : Type u} [Field k] [CharP k p]
    [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (h1 : ringKrullDim V = 1 → HasLocalUniformization k V) : HasLocalUniformization k V := by
  obtain ⟨-, -, -, -, hdim⟩ := rank_le_and_ringKrullDim_le_trdeg V (k := k) htr
  have hnn : 0 ≤ ringKrullDim V := ringKrullDim_nonneg_of_nontrivial
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ringKrullDim V = j := by
    induction h : ringKrullDim V using WithBot.recBotCoe with
    | bot => rw [h] at hnn; exact absurd hnn (by simp)
    | coe d =>
      induction d using ENat.recTopCoe with
      | top =>
        rw [h] at hdim
        have h2 : (n : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) := by
          exact_mod_cast ENat.natCast_lt_top n
        exact absurd (hdim.trans_lt h2) (lt_irrefl _)
      | coe j => exact ⟨j, rfl⟩
  rcases j with _ | _ | j
  · have : Ring.KrullDimLE 0 V := Ring.krullDimLE_iff.mpr (by simp [hj])
    have hfield : IsField V := Ring.KrullDimLE.isField_of_isDomain
    have htop : V = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ?_
      by_cases hx : x ∈ V
      · exact hx
      have hxi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hx
      have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ V.zero_mem)
      obtain ⟨y, hy⟩ := hfield.mul_inv_cancel (a := ⟨x⁻¹, hxi⟩)
        (fun h => inv_ne_zero hx0 (congrArg Subtype.val h))
      have hy' : x⁻¹ * (y : K) = 1 := congrArg Subtype.val hy
      have : (y : K) = x := by
        rw [← inv_inv x]
        exact eq_inv_of_mul_eq_one_right hy'
      exact this ▸ y.2
    subst htop
    exact Fidelity.hasLocalUniformization_top hK
  · exact h1 (by simp [hj])
  · refine hasLocalUniformization_of_two_le_ringKrullDim hlow hK htr V ?_
    rw [hj]
    exact_mod_cast (by omega : 2 ≤ j + 2)

/-- **The reduction to rank one.** For each `p` and `n`, local uniformization for valuations of rank one in each transcendence degree `m ≤ n` gives local uniformization in transcendence degree `n`. -/
theorem rankOneReductionInDim_holds (p n : ℕ) : RankOneReductionInDim.{u} p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hrk
    have hlow : ∀ m < n, LocalUniformizationInDim.{u} p m := fun m hm =>
      ih m hm fun m' hm' => hrk m' (hm'.trans hm.le)
    intro k K _ _ _ _ hK htr V _ _
    exact hasLocalUniformization_of_ringKrullDim_eq_one_imp hlow hK htr V
      (hrk n le_rfl k K hK htr V)

/-- **Theorem 3.43.9.** Assume local uniformization in each transcendence degree `m < n`. Then local uniformization in transcendence degree `n` is equivalent to the core case: valuations of rank one with residue transcendence degree zero. -/
theorem localUniformizationInDim_iff_rankOneAlgebraic
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m) :
    LocalUniformizationInDim.{u} p n ↔ LocalUniformizationRankOneAlgebraicInDim.{u} p n := by
  refine ⟨fun h k K _ _ _ _ hK htr V _ _ _ _ => h k K hK htr V,
    fun h k K _ _ _ _ hK htr V _ _ => ?_⟩
  refine hasLocalUniformization_of_ringKrullDim_eq_one_imp hlow hK htr V fun hV => ?_
  by_cases h0 : residueTrdeg k V = 0
  · exact h k K hK htr V hV h0
  · exact hasLocalUniformization_of_residueTrdeg_ne_zero hlow hK htr V h0

/-- **Corollary 3.43.11.** Local uniformization in characteristic `p` holds in each transcendence degree if and only if the core case holds in each transcendence degree `n ≥ 1`. -/
theorem forall_localUniformizationInDim_iff (p : ℕ) :
    (∀ n, LocalUniformizationInDim.{u} p n) ↔
      ∀ n, 1 ≤ n → LocalUniformizationRankOneAlgebraicInDim.{u} p n := by
  refine ⟨fun h n _ => (localUniformizationInDim_iff_rankOneAlgebraic fun m _ => h m).mp (h n),
    fun h n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact localUniformizationInDim_zero p
    · exact (localUniformizationInDim_iff_rankOneAlgebraic ih).mpr (h n hn)

/-- **Corollary 3.43.10, rank at least 2.** Assume local uniformization in transcendence degree 2 and 3. Then for `p` prime, each valuation of Krull dimension at least 2 of a function field of transcendence degree 4 in characteristic `p` has local uniformization. -/
theorem hasLocalUniformization_of_two_le_ringKrullDim_four (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) {p : ℕ} (hp : p.Prime) {k K : Type u} [Field k]
    [CharP k p] [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 4)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (h2 : 2 ≤ ringKrullDim V) :
    HasLocalUniformization k V :=
  hasLocalUniformization_of_two_le_ringKrullDim (localUniformizationInDim_lt_four p hp htwo hthree)
    hK htr V h2

/-- **Corollary 3.43.10.** Assume local uniformization in transcendence degree 2 and 3. Then for `p` prime, local uniformization in characteristic `p` and transcendence degree 4 is equivalent to the core case in transcendence degree 4. -/
theorem localUniformizationInDim_four_iff (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) {p : ℕ} (hp : p.Prime) :
    LocalUniformizationInDim.{u} p 4 ↔ LocalUniformizationRankOneAlgebraicInDim.{u} p 4 :=
  localUniformizationInDim_iff_rankOneAlgebraic (localUniformizationInDim_lt_four p hp htwo hthree)

end T6RankReduction

end Singularity
