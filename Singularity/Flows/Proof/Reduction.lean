/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Embedding
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.PBasis.Perfect

/-!
# The reduction of Statement F over a perfect field to the internal statement

The proof of Statement F over a perfect field `k` (`Singularity.ApproximateAdditiveFlowPerfectInDim`) proves an internal statement, `Singularity.SeparatingFlowOver`. It is phrased relative to `k`. The absolute value is trivial on `k`, the derivations over `k` are bounded (Definition 17.1.1, `Singularity.IsThick`), the flow is a `k`-algebra map, and it is polynomial on a separating transcendence basis of `K` over `k`. This file shows that the internal statement implies Statement F.

## Main definitions

* `Singularity.HasSeparatingFlow k v`: the conclusion of the internal statement for one valued field.
* `Singularity.SeparatingFlowOver p k n`: the internal statement over `k`, for function fields of transcendence degree at most `n`.
* `Singularity.SeparatingFlowPerfectInDim p n`: the internal statement over every perfect field of characteristic `p`.

## Main results

* `Singularity.approximateAdditiveFlowOver_of_separatingFlowOver`: over a perfect field `k`, the internal statement implies `Singularity.ApproximateAdditiveFlowOver p k n`.
* `Singularity.approximateAdditiveFlowPerfectInDim_of_separatingFlowPerfectInDim`: the same for every perfect field.

## The proof

The proof translates each hypothesis and each conclusion.

* The valuation ring of `v` contains `k`, so `v` is trivial on `k` (`Singularity.valuation_algebraMap_eq_one_of_isScalarTower`).
* Over a perfect field every additive derivation kills `k`, so absolute thickness is thickness over `k` (`Singularity.Monomialization.isThick_iff_isAbsolutelyThick`, item F1).
* A `k`-algebra map `K → K⟦X⟧` is a ring map.
* Over a perfect field a finite separating transcendence basis is a `p`-basis (`Singularity.isPBasis_of_algebraicIndependent_of_isSeparable`, item F2), so it is an absolute `p`-basis (`Singularity.isAbsolutePBasis_iff_isPBasis`). It is indexed by `Fin d` along an enumeration.
-/

open PowerSeries NNReal TensorProduct Filter Topology

universe u

namespace Singularity

/-- The conclusion of the internal statement for one valued field `(K, v)` over `k`: there are a `k`-algebra map `θ : K → K⟦X⟧` that is an approximate flow of radius `Λ` with `|θ_m g| Λ^m → 0`, and a separating transcendence basis `B` of `K` over `k` on which `θ` is polynomial. -/
def HasSeparatingFlow (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (v : Valuation K ℝ≥0) : Prop :=
  ∃ (θ : K →ₐ[k] K⟦X⟧) (Λ : ℝ≥0), IsApproximateFlow v (θ : K →+* K⟦X⟧) Λ ∧
    (∀ g : K, Tendsto (fun m : ℕ => v (coeff m (θ g)) * Λ ^ m) atTop (𝓝 0)) ∧
    ∃ B : Finset K, IsTranscendenceBasis k ((↑) : B → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (B : Set K)) K ∧
      ∀ b ∈ B, ∃ P : Polynomial K, θ b = (P : K⟦X⟧)

/-- **The internal statement of the proof of Statement F** over `k`, for function fields of transcendence degree at most `n`. Let `K` be a function field of characteristic `p` over `k` with `trdeg_k K ≤ n`, and `v` a nontrivial rank one valuation of `K` whose valuation ring contains `k`. The hypotheses are relative to `k`: `v` is trivial on `k`, every derivation of `K` over `k` is bounded (`Singularity.IsThick`), and `rr(v) + s(v) < trdeg_k K`. Then `(K, v)` has a separating flow (`Singularity.HasSeparatingFlow`). -/
def SeparatingFlowOver (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K ≤ n →
    ∀ (v : Valuation K ℝ≥0), v.IsNontrivial →
      ∀ [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K],
        (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) → IsThick k v →
        Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
            Algebra.trdeg k (IsLocalRing.ResidueField v.valuationSubring) < Algebra.trdeg k K →
          HasSeparatingFlow k v

/-- The internal statement of the proof of Statement F over every perfect field of characteristic `p`, for function fields of transcendence degree at most `n`. -/
def SeparatingFlowPerfectInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], SeparatingFlowOver p k n

/-- **The reduction of Statement F to the internal statement** over a perfect field `k` of characteristic `p`. The valuation ring contains `k`, so `v` is trivial on `k`. An absolutely thick valuation is thick over `k`. The `k`-algebra map `θ` is a ring map, and the separating transcendence basis on which it is polynomial is a `p`-basis of `K`. -/
theorem approximateAdditiveFlowOver_of_separatingFlowOver (p : ℕ) [Fact p.Prime] {k : Type u}
    [Field k] [CharP k p] [PerfectRing k p] {n : ℕ} (h : SeparatingFlowOver p k n) :
    ApproximateAdditiveFlowOver p k n := by
  intro K _ _ _ hK hn v hv _ _ hthick hrank
  have : PerfectField k := PerfectRing.toPerfectField k p
  have hthick' : IsThick k v := (Monomialization.isThick_iff_isAbsolutelyThick k p v).2 hthick
  have htriv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1 := fun _ hc =>
    valuation_algebraMap_eq_one_of_isScalarTower v hc
  obtain ⟨θ, Λ, hθ, htend, B, hBt, hBs, hBP⟩ := h K hK hn v hv htriv hthick' hrank
  have hBP' : Algebra.IsPBasis (⊥ : Subfield K) p B :=
    isPBasis_of_algebraicIndependent_of_isSeparable (k := k) hBt.1
  have hB : IsAbsolutePBasis p ((↑) : B → K) := (isAbsolutePBasis_iff_isPBasis p B).2 hBP'
  have htend' : ∀ g : K, Tendsto (fun m : ℕ => v (coeff m ((θ : K →+* K⟦X⟧) g)) * Λ ^ m) atTop
      (𝓝 0) := fun g => by simpa only [AlgHom.coe_toRingHom] using htend g
  let τ : Fin B.card → K := fun i => ((B.equivFin.symm i : B) : K)
  have hτ : IsAbsolutePBasis p τ := hB.comp_equiv B.equivFin.symm
  have hpoly : ∀ i : Fin B.card, ∃ P : Polynomial K, (θ : K →+* K⟦X⟧) (τ i) = (P : K⟦X⟧) :=
    fun i => by
      obtain ⟨P, hP⟩ := hBP _ (B.equivFin.symm i).2
      exact ⟨P, by rw [AlgHom.coe_toRingHom]; exact hP⟩
  exact ⟨(θ : K →+* K⟦X⟧), Λ,
    { toIsApproximateFlow := hθ
      tendsto := htend'
      polynomial := ⟨B.card, τ, hτ, hpoly⟩ }⟩

/-- **The reduction of Statement F over perfect fields to the internal statement**: if the internal statement holds over every perfect field of characteristic `p`, for function fields of transcendence degree at most `n`, then so does Statement F. -/
theorem approximateAdditiveFlowPerfectInDim_of_separatingFlowPerfectInDim (p n : ℕ)
    [Fact p.Prime] (h : SeparatingFlowPerfectInDim.{u} p n) :
    ApproximateAdditiveFlowPerfectInDim.{u} p n := fun k _ _ _ =>
  approximateAdditiveFlowOver_of_separatingFlowOver p (h k)

end Singularity
