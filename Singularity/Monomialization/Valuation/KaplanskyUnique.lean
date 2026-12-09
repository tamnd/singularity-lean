/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.KaplanskyLift

/-!
# Kaplansky's uniqueness theorem

Appendix A.4.15 of Volume 10 of the handbook [Kap42, Theorem 5], the first statement of Theorem 5.2.4: under hypothesis A, two maximal immediate extensions `(M₁, w₁)` and `(M₂, w₂)` of `(E, v)` are isomorphic over `E` as valued fields. Valuations are multiplicative.

## Main results

* `Singularity.Monomialization.IsValuedLift`: an embedding over `E` of an intermediate field of `M₁ / E` into `M₂` that pulls `w₂` back to `w₁`.
* `Singularity.Monomialization.exists_isValuedLift_top`: Step 4, Zorn's lemma. There is such an embedding of all of `M₁`.
* `Singularity.Monomialization.kaplanskyUniqueness`: Step 5, the theorem `KaplanskyUniqueness`.
* `Singularity.Monomialization.exists_algHom_of_isImmediate`: Theorem 5.2.4, second statement, from the first statement and Corollary 4.6.5(c).

## The proof

The book builds a tower of pairs of isomorphic subfields of `M₁` and `M₂`. Here only `M₁` is filled: the embeddings over `E` of intermediate fields of `M₁ / E` into `M₂` that pull `w₂` back to `w₁` are ordered by extension (Mathlib's `IntermediateField.Lifts`). The union of a chain is such an embedding, so by Zorn's lemma there is a maximal one, defined on `K ⊆ M₁`. Both `M₁` and `M₂` satisfy hypothesis A by Step 1 (`SatisfiesHypothesisA.of_isImmediate`), and `M₁ / K` is immediate. If `K ≠ M₁`, Steps 2 and 3 (`exists_algHom_compatible`) extend the embedding to a larger field, a contradiction. So `M₁` embeds into `M₂` by some `φ`, and `(M₂, w₂)` is an immediate extension of `(φ(M₁), w₁)`, since it is immediate over `E`. As `(M₁, w₁)` is maximal, `φ` is onto.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Theorem 5.
-/

open IntermediateField

universe u

namespace Singularity.Monomialization

section Immediate

/-- An extension `(L, w)` that is immediate over `E` is immediate over every intermediate field `K` of `L / E`. -/
theorem IsImmediate.of_isScalarTower {E K L : Type*} [Field E] [Field K] [Field L] [Algebra E K]
    [Algebra K L] [Algebra E L] [IsScalarTower E K L] {W : ValuationSubring L}
    (hi : IsImmediate E W) : IsImmediate K W :=
  isImmediate_iff.2 fun y hy =>
    let ⟨c, hc⟩ := isImmediate_iff.1 hi y hy
    ⟨algebraMap E K c, by rwa [← IsScalarTower.algebraMap_apply]⟩

end Immediate

section Lift

variable {E M₁ M₂ : Type u} [Field E] [Field M₁] [Field M₂] [Algebra E M₁] [Algebra E M₂]
  (W₁ : ValuationSubring M₁) (W₂ : ValuationSubring M₂)

/-- An embedding `σ : K → M₂` over `E` of an intermediate field `K` of `M₁ / E` pulls `w₂` back to `w₁`: `σ(z) ∈ O_{w₂}` if and only if `z ∈ O_{w₁}`. -/
def IsValuedLift (σ : Lifts E M₁ M₂) : Prop :=
  ∀ z : σ.carrier, σ.emb z ∈ W₂ ↔ (z : M₁) ∈ W₁

variable {W₁ W₂}

/-- If `w₁` and `w₂` extend the same valuation ring of `E`, the embedding of `E` is a valued lift. -/
theorem isValuedLift_bot {V : ValuationSubring E} (h₁ : IsExtension V W₁) (h₂ : IsExtension V W₂) :
    IsValuedLift W₁ W₂ (⊥ : Lifts E M₁ M₂) := by
  intro z
  obtain ⟨c, rfl⟩ := (botEquiv E M₁).symm.surjective z
  show Algebra.ofId E M₂ (botEquiv E M₁ ((botEquiv E M₁).symm c)) ∈ W₂ ↔ _
  rw [AlgEquiv.apply_symm_apply, Algebra.ofId_apply, botEquiv_symm]
  exact SetLike.ext_iff.1 ((show W₂.comap (algebraMap E M₂) = V from h₂).trans h₁.symm) c

/-- The union of a nonempty chain of valued lifts is a valued lift. -/
theorem isValuedLift_union {c : Set (Lifts E M₁ M₂)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (h : ∀ σ ∈ c, IsValuedLift W₁ W₂ σ) : IsValuedLift W₁ W₂ (Lifts.union c hc) := by
  intro z
  have : Nonempty c := hne.to_subtype
  have hdir : Directed (· ≤ ·) fun i : c => i.1.carrier := fun i j =>
    (hc.total i.2 j.2).elim (fun h => ⟨j, h.1, le_rfl⟩) fun h => ⟨i, le_rfl, h.1⟩
  have hz : (z : M₁) ∈ ((⨆ i : c, i.1.carrier : IntermediateField E M₁) : Set M₁) := by
    rw [SetLike.mem_coe, ← Lifts.carrier_union c hc]
    exact z.2
  rw [coe_iSup_of_directed hdir, Set.mem_iUnion] at hz
  obtain ⟨⟨σ, hσ⟩, hzσ⟩ := hz
  have hle := Lifts.le_union c hc hσ
  rw [show z = inclusion hle.1 ⟨z, hzσ⟩ from rfl, hle.2]
  exact h σ hσ ⟨z, hzσ⟩

variable {V : ValuationSubring E} {p : ℕ} [Fact p.Prime] [CharP E p]

/-- **Step 4 of the proof of A.4.15.** Let `(M₁, w₁)` and `(M₂, w₂)` be maximal immediate extensions of `(E, v)`, which satisfies hypothesis A. Some embedding of all of `M₁` into `M₂` over `E` pulls `w₂` back to `w₁`. -/
theorem exists_isValuedLift_top (hA : SatisfiesHypothesisA V p) (h₁ : IsMaximalImmediateExtension V W₁)
    (h₂ : IsMaximalImmediateExtension V W₂) :
    ∃ σ : Lifts E M₁ M₂, IsValuedLift W₁ W₂ σ ∧ σ.carrier = ⊤ := by
  obtain ⟨σ, -, hσ⟩ := zorn_le_nonempty₀ {σ | IsValuedLift W₁ W₂ σ}
    (fun c hcs hc y hy => ⟨Lifts.union c hc, isValuedLift_union hc ⟨y, hy⟩ hcs,
      fun z hz => Lifts.le_union c hc hz⟩) ⊥ (isValuedLift_bot h₁.1 h₂.1)
  refine ⟨σ, hσ.prop, eq_top_iff.2 fun s _ => ?_⟩
  by_contra hs
  let _ : Algebra σ.carrier M₂ := σ.emb.toRingHom.toAlgebra
  have : CharP σ.carrier p := charP_of_injective_algebraMap (algebraMap E σ.carrier).injective p
  have hc : W₂.comap (algebraMap σ.carrier M₂) = W₁.comap (algebraMap σ.carrier M₁) := by
    ext z
    exact hσ.prop z
  have hs' : s ∉ Set.range (algebraMap σ.carrier M₁) := fun ⟨z, hz⟩ => hs (hz ▸ z.2)
  obtain ⟨F, ⟨t, htF, ht⟩, ψ, hψ⟩ := exists_algHom_compatible hc
    (IsImmediate.of_isScalarTower h₁.2.1) h₁.2.2 h₂.2.2 (hA.of_isImmediate h₁.1 h₁.2.1)
    (hA.of_isImmediate h₂.1 h₂.2.1) hs'
  let carrier := F.restrictScalars E
  let _ : Algebra σ.carrier carrier := F.toSubalgebra.algebra
  let τ : Lifts E M₁ M₂ := ⟨carrier, (@algHomEquivSigma E σ.carrier carrier M₂ _ _ _ _ _ _ _ _
    (IsScalarTower.of_algebraMap_eq fun _ => rfl)).symm ⟨σ.emb, ψ⟩⟩
  have hle : σ ≤ τ := ⟨fun z hz => IntermediateField.algebraMap_mem F ⟨z, hz⟩, ψ.commutes⟩
  have hτ : IsValuedLift W₁ W₂ τ := fun z => hψ z
  have heq := hσ.eq_of_le hτ hle
  exact ht ⟨⟨t, heq ▸ htF⟩, rfl⟩

/-- **Kaplansky's uniqueness theorem**, Appendix A.4.15 [Kap42, Theorem 5], the first statement of Theorem 5.2.4. Under hypothesis A, two maximal immediate extensions of `(E, v)` are isomorphic over `E` as valued fields. -/
theorem kaplanskyUniqueness : KaplanskyUniqueness.{u} := by
  intro E _ p _ _ V hA M₁ M₂ _ _ _ _ W₁ W₂ h₁ h₂
  obtain ⟨σ, hσ, htop⟩ := exists_isValuedLift_top hA h₁ h₂
  let φ : M₁ →ₐ[E] M₂ :=
    σ.emb.comp ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).symm.toAlgHom
  have hφ : ∀ x, φ x ∈ W₂ ↔ x ∈ W₁ := fun x => hσ _
  let _ : Algebra M₁ M₂ := φ.toRingHom.toAlgebra
  have himm : IsImmediate M₁ W₂ := isImmediate_iff.2 fun y hy => by
    obtain ⟨c, hc⟩ := isImmediate_iff.1 h₂.2.1 y hy
    exact ⟨algebraMap E M₁ c, by rwa [show algebraMap M₁ M₂ (algebraMap E M₁ c) =
      algebraMap E M₂ c from φ.commutes c]⟩
  have hsurj := h₁.2.2 M₂ W₂ (by ext x; exact hφ x) himm
  refine ⟨AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, hsurj⟩, ?_⟩
  ext x
  exact hφ x

end Lift

section Embedding

variable {E : Type u} [Field E]

/-- **Theorem 5.2.4, second statement**, from Kaplansky's uniqueness theorem (the first statement, `kaplanskyUniqueness`) and Corollary 4.6.5(c). Let `(E, v)` be a valued field of characteristic `p` that satisfies hypothesis A. Then every immediate extension `(L, w)` of `E` embeds over `E`, as a valued field, into every maximal immediate extension `(M, u)` of `E`: there is `φ : L → M` over `E` with `u ∘ φ` having valuation ring that of `w`. As in the book, `L` has a maximal immediate extension `M'` by Corollary 4.6.5(c), `M' / E` is immediate and maximal, and uniqueness gives an isomorphism `M' → M` over `E`, whose restriction to `L` is `φ`. -/
theorem exists_algHom_of_isImmediate {p : ℕ} [Fact p.Prime] [CharP E p] {V : ValuationSubring E}
    (hA : SatisfiesHypothesisA V p)
    {L M : Type u} [Field L] [Algebra E L] [Field M] [Algebra E M] {W : ValuationSubring L}
    {W' : ValuationSubring M} (hW : IsExtension V W) (hiW : IsImmediate E W)
    (hW' : IsMaximalImmediateExtension V W') :
    ∃ φ : L →ₐ[E] M, W'.comap (φ : L →+* M) = W := by
  obtain ⟨N, _, _, U, hU, hiU, hmU⟩ := exists_isMaximalImmediateExtension W
  have hU' : U.comap (algebraMap L N) = W := hU
  let _ : Algebra E N := ((algebraMap L N).comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hextN : IsExtension V U := by
    rw [IsExtension, IsScalarTower.algebraMap_eq E L N, ← ValuationSubring.comap_comap, hU']
    exact hW
  obtain ⟨σ, hσ⟩ := kaplanskyUniqueness E p V hA N M U W' ⟨hextN, hiW.trans hU hiU, hmU⟩ hW'
  refine ⟨σ.toAlgHom.comp (IsScalarTower.toAlgHom E L N), ?_⟩
  ext x
  exact (Iff.of_eq (congrArg (fun S => algebraMap L N x ∈ S) hσ)).trans
    (Iff.of_eq (congrArg (fun S => x ∈ S) hU'))

end Embedding

end Singularity.Monomialization
