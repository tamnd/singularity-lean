/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.RankOne
import Singularity.Algebra.Regular
import Singularity.Monomialization.Abhyankar.RankOne
import Singularity.Monomialization.Valuation.ZariskiModel
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T6RankReductionSteps

/-!
# The reduction to rank one for local uniformization

Theorem 13.5.2(a) of Volume 10 of the handbook, the reduction to rank one of Novacoski and Spivakovsky [NS14, Theorem 1.1], Appendix A.4.18. Let `k` be a field and `n ≥ 0`. If every valuation ring of rank one over `k` of every function field over `k` of transcendence degree at most `n` has local uniformization, then every valuation ring over `k` of these function fields has local uniformization. The book cites this statement. This file proves it.

## The proof

The proof is the proof of Proposition 3.43.8 of Volume 9 of the handbook over the fixed field `k`, by induction on the transcendence degree `m ≤ n` and, for a fixed function field `K` with `trdeg_k K = m`, on the number of valuation rings of `K` above `V`. This number is finite (`Singularity.Monomialization.finite_overring`).

If `V = K`, then `V` has local uniformization (`Singularity.hasLocalUniformization_top`). Otherwise the Krull dimension `r` of `V` is a natural number with `r ≥ 1` (Proposition 13.5.1(a), `Singularity.Monomialization.exists_rank_of_ne_top`). If `r = 1`, then `V` has rank one (`Singularity.Monomialization.nonempty_rankOne_of_ringKrullDim_eq_one`), and the hypothesis applies. If `r ≥ 2`, let `Δ` be the smallest nontrivial convex subgroup of the value group, and let `V₁ = V_Δ` be the coarsening. It lies strictly above `V`, so fewer valuation rings lie above it (`Singularity.Monomialization.natCard_overring_lt`), and it has local uniformization by induction. The residue field of `V₁` has transcendence degree less than `m`, so local uniformization in lower transcendence degree over `k` gives Step (ii), and Proposition 3.43.8 gives local uniformization of `V` (`Singularity.T6RankReduction.hasLocalUniformization_of_coarsening`).

In Volume 9 the coarsening is handled by local uniformization over another field (`Singularity.T6Coarsening.hasLocalUniformization_coarsening`), so the reduction there (`Singularity.T6RankReduction.rankOneReductionInDim_holds`) has its hypothesis over every field of characteristic `p`. Here the induction on the number of valuation rings above `V` handles the coarsening, and the field `k` stays fixed.

## Main results

* `Singularity.Monomialization.nonempty_rankOne_of_ringKrullDim_eq_one`: a valuation ring of Krull dimension one has rank one.
* `Singularity.Monomialization.natCard_overring_lt`: a strictly larger valuation ring has fewer valuation rings above it.
* `Singularity.Monomialization.localUniformizationOverInDim_of_ringKrullDim_eq_one`: the induction, with the hypothesis on the valuation rings of Krull dimension one.
* `Singularity.Monomialization.hasLocalUniformization_of_rankOne`: Theorem 13.5.2(a).

## References

* [NS14] J. Novacoski and M. Spivakovsky, *Reduction of local uniformization to the rank one case*, in: Valuation theory in interaction, EMS Series of Congress Reports (2014), 404 to 431. arXiv:1204.4751.
-/

open IsLocalRing

universe u

namespace Singularity.Monomialization

section Overring

variable {K : Type*} [Field K]

/-- **A valuation ring of Krull dimension one has rank one.** Its value group is archimedean: for `v(a) < 1` and `b ≠ 0` some power `v(a) ^ n` is less than `v(b)` (`Singularity.exists_valuation_pow_lt_of_ringKrullDim_eq_one`), as in `Singularity.T5Bridge.mulArchimedean_valueGroup`. The valuation is not trivial, because `V` is not a field, so its maximal ideal has a nonzero element. -/
theorem nonempty_rankOne_of_ringKrullDim_eq_one {V : ValuationSubring K}
    (hV : ringKrullDim V = 1) : Nonempty V.valuation.RankOne := by
  have hA : MulArchimedean V.ValueGroup := by
    refine ⟨fun γ g hg => ?_⟩
    obtain ⟨a, rfl⟩ := V.valuation_surjective γ
    obtain ⟨b, rfl⟩ := V.valuation_surjective g
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by simp⟩
    have hb : b ≠ 0 := by
      rintro rfl
      simp at hg
    have hb' : V.valuation b⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hg
    obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV hb' (inv_ne_zero ha)
    refine ⟨n, ?_⟩
    rw [map_inv₀, map_inv₀, inv_pow] at hn
    have ha0 : 0 < V.valuation a := zero_lt_iff.2 ((V.valuation.ne_zero_iff).2 ha)
    have hbn : 0 < V.valuation b ^ n := pow_pos (zero_lt_one.trans hg) n
    exact ((inv_lt_inv₀ hbn ha0).1 hn).le
  have : V.valuation.IsNontrivial := by
    have hm : maximalIdeal V ≠ ⊥ := fun h =>
      Algebra.not_isField_of_ringKrullDim_eq_one hV (isField_iff_maximalIdeal_eq.mpr h)
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    refine (Valuation.isNontrivial_iff_exists_lt_one _).2 ⟨a, by simpa using ha0, ?_⟩
    exact (V.valuation_lt_one_iff a).mp ha
  exact Valuation.nonempty_rankOne_iff_mulArchimedean.2
    (MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono)

/-- **A larger valuation ring has fewer valuation rings above it.** Let `V ⊊ W` be valuation rings of `K`, with finitely many valuation rings above `V`. Then fewer valuation rings lie above `W` than above `V`: each ring above `W` lies above `V`, and `V` itself does not lie above `W`. -/
theorem natCard_overring_lt {V W : ValuationSubring K} (hVW : V ≤ W) (hne : V ≠ W)
    [Finite {S : ValuationSubring K // V ≤ S}] :
    Nat.card {S : ValuationSubring K // W ≤ S} < Nat.card {S : ValuationSubring K // V ≤ S} := by
  let f : {S : ValuationSubring K // W ≤ S} → {S : ValuationSubring K // V ≤ S} :=
    fun S => ⟨S.1, hVW.trans S.2⟩
  have hf : Function.Injective f := fun S T h =>
    Subtype.ext (congrArg (fun x : {S : ValuationSubring K // V ≤ S} => x.1) h)
  have : Finite {S : ValuationSubring K // W ≤ S} := Finite.of_injective f hf
  have : Fintype {S : ValuationSubring K // V ≤ S} := Fintype.ofFinite _
  have : Fintype {S : ValuationSubring K // W ≤ S} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f hf (b := ⟨V, le_rfl⟩) ?_
  rintro ⟨⟨S, hWS⟩, hS⟩
  have h : S = V := congrArg (fun x : {S : ValuationSubring K // V ≤ S} => x.1) hS
  exact hne (le_antisymm hVW (by rw [← h]; exact hWS))

end Overring

section Reduction

variable {k : Type u} [Field k]

/-- The coarsening along the smallest nontrivial convex subgroup lies strictly above `V`: an element `w` with `v(w) < 1` in `Δ` is a unit of the coarsening, but not of `V`. -/
theorem ne_coarsening {K : Type*} [Field K] (V : ValuationSubring K)
    {Δ : Subgroup V.ValueGroupˣ} (hΔ : T6Coarsening.IsSmallestNontrivialConvexSubgroup Δ) :
    V ≠ coarsening V Δ := by
  intro hVC
  obtain ⟨w, γ, hγΔ, hγ1, hwγ⟩ := T6Coarsening.exists_valuation_eq_lt_one V hΔ.2.1
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hwγ
    exact Units.ne_zero γ hwγ.symm
  have hmem := (mem_coarsening_and_inv_mem_iff V hΔ.1 hw0).mpr ⟨γ, hγΔ, hwγ⟩
  rw [← hVC] at hmem
  have h1 := (ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem V hw0).mpr hmem
  rw [hwγ] at h1
  exact hγ1.ne (Units.ext h1)

/-- **The induction of Theorem 13.5.2(a).** Assume that every valuation ring of Krull dimension one over `k` of every function field over `k` of transcendence degree at most `n` has local uniformization. Then local uniformization over `k` holds in each transcendence degree `m ≤ n`. The outer induction is on `m`, the inner one on the number of valuation rings above `V`. -/
theorem localUniformizationOverInDim_of_ringKrullDim_eq_one {n : ℕ}
    (h1 : ∀ (L : Type u) [Field L] [Algebra k L], IsFunctionField k L → Algebra.trdeg k L ≤ n →
      ∀ V : ValuationSubring L, ringKrullDim V = 1 → (∀ c : k, algebraMap k L c ∈ V) →
        HasLocalUniformization k V) :
    ∀ m ≤ n, T6RankReduction.LocalUniformizationOverInDim k m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro hmn K _ _ hK htr V _ _
  have hlow : ∀ m' < m, T6RankReduction.LocalUniformizationOverInDim k m' :=
    fun m' hm' => ihm m' hm' (hm'.le.trans hmn)
  have hkV : ∀ c : k, algebraMap k K c ∈ V := fun c =>
    IsScalarTower.algebraMap_apply k V K c ▸ (algebraMap k V c).2
  have hcard : ∀ c : ℕ, ∀ W : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ W) →
      Nat.card {S : ValuationSubring K // W ≤ S} = c → HasLocalUniformization k W := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ihc =>
    intro W hkW hc
    rcases eq_or_ne W ⊤ with rfl | hW
    · exact hasLocalUniformization_top hK
    let _ : Algebra k W := ((algebraMap k K).codRestrict W hkW).toAlgebra
    have : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Finite {S : ValuationSubring K // W ≤ S} := finite_overring hK (ZariskiRiemann.mk W hkW)
    obtain ⟨r, hr1, -, hrdim, -, -⟩ := exists_rank_of_ne_top hK (ZariskiRiemann.mk W hkW) hW
    have hdim : ringKrullDim W = r := hrdim
    rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | h2
    · exact h1 K hK (by rw [htr]; exact_mod_cast hmn) W (hdim.trans Nat.cast_one) hkW
    obtain ⟨-, Δ, hΔ, hΔtop, hΔarch⟩ :=
      T6Coarsening.exists_isSmallestNontrivialConvexSubgroup_of_two_le_ringKrullDim W htr
        (by rw [hdim]; exact_mod_cast h2)
    exact T6RankReduction.hasLocalUniformization_of_coarsening hlow hK htr W hΔ hΔtop
      (ihc _ ((natCard_overring_lt (le_coarsening W Δ) (ne_coarsening W hΔ)).trans_eq hc)
        (coarsening W Δ) (fun a => le_coarsening W Δ (hkW a)) rfl)
  exact hcard _ V hkV rfl

/-- **Theorem 13.5.2(a)**, the reduction to rank one of Novacoski and Spivakovsky [NS14, Theorem 1.1], Appendix A.4.18 of Volume 10 of the handbook. Let `k` be a field and `n ≥ 0`. Assume that every valuation ring of rank one over `k` of every function field over `k` of transcendence degree at most `n` has local uniformization. Let `K/k` be a function field with `trdeg_k K ≤ n` and `V` a valuation ring of `K` with `k ⊆ V`, of any rank. Then `V` has local uniformization.

The proof is in the docstring of the file. A valuation ring of rank one is one with `Nonempty V.valuation.RankOne`, as in `Singularity.Monomialization.ReductionToRankOne`, and function fields over `k` are taken in the universe of `k`. -/
theorem hasLocalUniformization_of_rankOne {n : ℕ}
    (h1 : ∀ (L : Type u) [Field L] [Algebra k L], IsFunctionField k L → Algebra.trdeg k L ≤ n →
      ∀ V : ValuationSubring L, Nonempty V.valuation.RankOne → (∀ c : k, algebraMap k L c ∈ V) →
        HasLocalUniformization k V)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K) (hn : Algebra.trdeg k K ≤ n)
    (V : ValuationSubring K) (hkV : ∀ c : k, algebraMap k K c ∈ V) :
    HasLocalUniformization k V := by
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (hn.trans_lt (Cardinal.natCast_lt_aleph0))
  let _ : Algebra k V := ((algebraMap k K).codRestrict V hkV).toAlgebra
  have : IsScalarTower k V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact localUniformizationOverInDim_of_ringKrullDim_eq_one
    (fun L _ _ hL hLn W hW hkW => h1 L hL hLn W (nonempty_rankOne_of_ringKrullDim_eq_one hW) hkW) m
    (by rw [hm] at hn; exact_mod_cast hn) K hK hm V

end Reduction

end Singularity.Monomialization
