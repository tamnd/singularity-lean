/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.CenterRing
import Singularity.Monomialization.Main.Monomialization
import Singularity.Statements.LocalUniformization

/-!
# Local uniformization of rank one valuations over perfect fields

Corollary 17.5.2(a) of Volume 10 of the handbook, for one `n`: over a perfect field `k` of characteristic `p`, under the hypotheses of Theorem 17.5.1, every valuation ring `V` of rank one of a function field `K/k` with `trdeg_k K ≤ n` and `k ⊆ V` has local uniformization.

The proof follows the book. A finite subset `S ⊆ V` lies in an affine model `A ⊆ V`, the algebra `k[S, γ'_1, ..., γ'_m]` with `γ'_i` the generator `γ_i` of `K/k` or its inverse, whichever lies in `V` (`exists_isAffineModel_subset_of_mem`). An isometric embedding of `(K, |·|_V)` into the big field `Ω`, LM in `Ω` and Theorem 13.1.11 with this `A` and `Ψ = ∅` give an affine model `B ⊇ A` in `V` whose local ring at the center of `V` is regular. This is Corollary 13.1.12, and Corollary 17.5.2(a) is Corollary 13.1.12 in the big field where Corollary 17.4.2 gives LM.

## Main results

* `exists_isAffineModel_subset_of_mem`: a finite subset of a valuation ring `V ⊇ k` of a function field lies in an affine model inside `V`.
* `Monomialization.hasLocalUniformization_of_lmInDim`: Corollary 13.1.12, LM in `Ω` in transcendence degree at most `n` gives local uniformization of every rank one valuation ring of a function field over `k` of transcendence degree at most `n`.
* `Monomialization.localUniformization_of_perfect`: Corollary 17.5.2(a) for one `n`.
* `Monomialization.localUniformization_of_perfect_of_statementT`: item M1, the same from `T_n` alone, with Statements O and X from `statementO_of_perfect` and `statementX_of_perfect`.

## Choices

Statement M gives the local ring at the center as a subring `R` of `K`, and local uniformization (`HasLocalUniformization`) asks for the localization of `B` at the center. The two rings are isomorphic (`isRegularLocalRing_localization_of_coe_eq_centerLocalRing`), through the local ring `centerRing` of `MainTheorem/CenterRing.lean`.

Part (b) of Corollary 17.5.2, for valuations of every rank, rests on the reduction to rank one of Novacoski and Spivakovsky (Theorem 13.5.2), which the book cites and does not prove. It is not formalized here.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

section Model

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Let `B ⊆ V` be an affine model, and let `R` be a subring of `K` with the elements of the local ring of `B` at the center of `V`. If `R` is a regular local ring, then so is the localization of `B` at the center `m_V ∩ B`. -/
theorem isRegularLocalRing_localization_of_coe_eq_centerLocalRing {V : ValuationSubring K}
    {B : Subalgebra k K} [IsFractionRing B K] (hBV : ∀ b : B, (b : K) ∈ V) {R : Subring K}
    (hR : (R : Set K) = centerLocalRing V B) [IsRegularLocalRing R] :
    IsRegularLocalRing (Localization.AtPrime (valuationCenter V B hBV)) := by
  have hRc : R = (centerRing V hBV).toSubring :=
    SetLike.ext' (hR.trans (coe_centerRing V hBV).symm)
  let e : Localization.AtPrime (valuationCenter V B hBV) ≃ₐ[B] centerRing V hBV :=
    IsLocalization.algEquiv (valuationCenter V B hBV).primeCompl _ _
  exact .of_ringEquiv ((RingEquiv.subringCongr hRc).trans e.symm.toRingEquiv)

/-- Let `V ⊇ k` be a valuation ring of a function field `K/k`, and let `S ⊆ V` be finite. Then `S` lies in an affine model `A ⊆ V`: write `K = k(γ_1, ..., γ_m)`, replace `γ_i` by `γ_i⁻¹` when `γ_i ∉ V`, and take `A = k[S, γ']`. -/
theorem exists_isAffineModel_subset_of_mem (hK : IsFunctionField k K) {V : ValuationSubring K}
    (hkV : ∀ c : k, algebraMap k K c ∈ V) (s : Finset K) (hs : ∀ x ∈ s, x ∈ V) :
    ∃ A : Subalgebra k K, IsAffineModel A ∧ (∀ a ∈ A, a ∈ V) ∧ (s : Set K) ⊆ A := by
  classical
  obtain ⟨t, ht⟩ := hK
  set t' : Finset K := t.image fun x => if x ∈ V then x else x⁻¹
  have hgen : IntermediateField.adjoin k (t' : Set K) = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_le_iff]
    intro x hx
    have hx' : (if x ∈ V then x else x⁻¹) ∈ IntermediateField.adjoin k (t' : Set K) :=
      IntermediateField.subset_adjoin k _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))
    split_ifs at hx' with hxV
    · exact hx'
    · simpa using inv_mem hx'
  let Vk : Subalgebra k K := { V.toSubring.toSubsemiring with algebraMap_mem' := hkV }
  have hle : Algebra.adjoin k (t' : Set K) ≤ Algebra.adjoin k ((s ∪ t' : Finset K) : Set K) :=
    Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_right)
  refine ⟨Algebra.adjoin k ((s ∪ t' : Finset K) : Set K), ⟨⟨s ∪ t', rfl⟩, ?_⟩, fun a ha => ?_,
    fun x hx => Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left t' hx))⟩
  · refine IsFractionRing.of_field _ K fun z => ?_
    have hz : z ∈ IntermediateField.adjoin k (t' : Set K) := hgen ▸ IntermediateField.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x, hle hx⟩, ⟨y, hle hy⟩, rfl⟩
  · refine (Algebra.adjoin_le (S := Vk) fun x hx => ?_) ha
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · exact hs x hx
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      split_ifs with hy
      · exact hy
      · exact (V.mem_or_inv_mem y).resolve_left hy

end Model

namespace Monomialization

/-- **Corollary 13.1.12**, local uniformization of rank one valuations. Assume that every function field over `k` with a real absolute value trivial on `k` embeds isometrically into `Ω = κ((t^ℝ))` (Proposition 13.1.10(a), the named input `hE`), and that every function field in `Ω` of transcendence degree at most `n` has LM (`LM_m(Ω)` for `1 ≤ m ≤ n`). Let `K/k` be a function field with `trdeg_k K ≤ n`, and let `V` be a valuation ring of `K` of rank one with `k ⊆ V`. Then every finite subset `S ⊆ V` lies in a finitely generated `k`-subalgebra `B ⊆ V` with fraction field `K` whose local ring at the center `m_V ∩ B` is regular.

The proof is the book's. The set `S` lies in an affine model `A = k[S, γ'_1, ..., γ'_m] ⊆ V` (`exists_isAffineModel_subset_of_mem`), and Theorem 13.1.11 with this `A` and `Ψ = ∅`, through the isometric embedding of `(K, |·|_V)` into `Ω` (`rankOneMonomializationOver_of_lmInDim`), gives `B`. -/
theorem hasLocalUniformization_of_lmInDim {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    {n : ℕ} (hE : HasIsometricEmbeddings k κ) (hLM : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (hn : Algebra.trdeg k K ≤ n) (V : ValuationSubring K) (hV : Nonempty V.valuation.RankOne)
    (hkV : ∀ c : k, algebraMap k K c ∈ V) : HasLocalUniformization k V := by
  intro s hs
  obtain ⟨A, hA, hAV, hsA⟩ := exists_isAffineModel_subset_of_mem hK hkV s hs
  obtain ⟨B, R, hAB, hB, hBV, hR, hreg, -⟩ :=
    rankOneMonomializationOver_of_lmInDim hE hLM K hK hn V hV hkV A hA hAV ∅ (by simp)
  have := hB.2
  exact ⟨B, fun b => hBV b b.2, hB, hsA.trans fun x hx => hAB hx,
    isRegularLocalRing_localization_of_coe_eq_centerLocalRing _ hR⟩

/-- **Corollary 17.5.2(a)**, local uniformization, for one `n`. Let `k` be a perfect field of characteristic `p`, and assume Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n`. Let `K/k` be a function field with `trdeg_k K ≤ n`, and let `V` be a valuation ring of `K` of rank one with `k ⊆ V`. Then `V` has local uniformization: every finite subset `S ⊆ V` lies in a finitely generated `k`-subalgebra `B ⊆ V` with fraction field `K` whose local ring at the center `m_V ∩ B` is regular.

This is Corollary 13.1.12 (`hasLocalUniformization_of_lmInDim`) in the big field of the proof of Theorem 17.5.1, where Corollary 17.4.2 gives `LM_m(Ω)` for `1 ≤ m ≤ n` (`exists_lmInDim_of_perfect`). -/
theorem localUniformization_of_perfect {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementO k p d ∧ StatementX k p d)
    (hT : StatementT k n) {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (hn : Algebra.trdeg k K ≤ n) (V : ValuationSubring K)
    (hV : Nonempty V.valuation.RankOne) (hkV : ∀ c : k, algebraMap k K c ∈ V) :
    HasLocalUniformization k V := by
  obtain ⟨κ, _, _, hE, hLM⟩ := exists_lmInDim_of_perfect k hOX hT
  exact hasLocalUniformization_of_lmInDim hE hLM hK hn V hV hkV

/-- **Item M1**, Corollary 17.5.2(a) for one `n` from Statement `T_n` alone. Let `k` be a perfect field of characteristic `p`. Statements O and X come from `statementO_of_perfect` and `statementX_of_perfect`. If Statement `T_n` holds, then every valuation ring `V` of rank one of a function field `K/k` with `trdeg_k K ≤ n` and `k ⊆ V` has local uniformization. -/
theorem localUniformization_of_perfect_of_statementT (p : ℕ) {n : ℕ} [Fact p.Prime]
    (k : Type u) [Field k] [PerfectField k] [CharP k p] (hT : StatementT k n) {K : Type u}
    [Field K] [Algebra k K] (hK : IsFunctionField k K) (hn : Algebra.trdeg k K ≤ n)
    (V : ValuationSubring K) (hV : Nonempty V.valuation.RankOne)
    (hkV : ∀ c : k, algebraMap k K c ∈ V) : HasLocalUniformization k V :=
  localUniformization_of_perfect k
    (fun d _ _ => ⟨statementO_of_perfect k d, statementX_of_perfect k d⟩) hT hK hn V hV hkV

end Monomialization

end Singularity
