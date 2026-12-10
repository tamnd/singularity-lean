/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ClassO
import Singularity.Valuation.T5PerturbSeparable

/-!
# The descent from the henselization when `τ = 2`, and the split of (N2), for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes three results of the handbook (Volume 9).

* Corollary 9.60.7, parts 2 and 3. When `τ(F) = 2`, no field of (O2) has a henselian good pair, and (TERM) on the data with `τ = 2` gives that (O2) is empty.
* Step 1 of the proof of Theorem 9.60.4. A henselian good pair `(t₁', t₂')` of `N₂ = F^h` gives an exchange pair `(s₁, t₂')` with `s₁ ∈ F`.
* Theorem 9.62.12, part 1. The statement (N2) is equivalent to the two statements (N2-disc) and (N2-cont).

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `ι : F → Ω` be the embedding, `X = ι(x)`, and `K₀(a) = k(X, a)` for `a ∈ Ω`. The invariant `τ(F) = 2` is the statement `¬ HasTauOne` of `Singularity.T5ClassO`.

## The proof of Corollary 9.60.7

1. **Two against one** (`TwoAgainstOne`, Theorem 9.8.4, a case of [Te, Theorem 3.2.1]). If `s₁` and `s₂` lie in `cl(u)`, then `s₁ ∈ cl(s₂)` or `s₂ ∈ cl(s₁)`. This is the only input from the literature, and the file states it as a named proposition. It is proved in `Singularity.T5TwoAgainstOne` (`twoAgainstOne_holds`).
2. **Two generators** (`hasTauOne_of_isInClosure`, Lemma 9.8.5). If `F ⊆ cl(a)` for some `a ∈ Ω`, then `τ(F) = 1`. Theorem 9.8.4 gives `t₁ ∈ cl(t₂)` or `t₂ ∈ cl(t₁)`, and Lemma 9.11.8 (`Singularity.T5ClassO.isInClosure_of_not_hasFiniteAlgebraicDistance`) gives `F ⊆ cl(t₂)` or `F ⊆ cl(t₁)`.
3. **Finite cross distances** (`hasFiniteAlgebraicDistance_of_not_hasTauOne`, Lemma 9.60.2). If `τ(F) = 2` and `F ⊆ h(K₀(a)(b))`, then the distance of `b` from `K₀(a)^ac` is finite. If not, Lemma 9.11.8 gives `F ⊆ cl(a)`, and Lemma 9.8.5 gives `τ(F) = 1`.
4. **Step 1 of Theorem 9.60.4** (`exists_isExchangePair`). Let `N₂ = h(K₀(t₁', t₂'))` and let `t₂'` be good over `h(K₀(t₁'))`. Put `A = K₀(t₂')`. Lemma 9.60.2 gives `y ≠ 0` with `w(y) ≤ w(t₁' - a)` for each `a` algebraic over `A`. By the density of `F` in `N₂` there is `s₁ ∈ F` with `w(ι s₁ - t₁') < w(y)`. Lemma 9.4.4 (`Singularity.T5PerturbSeparable.relativePerturbation_holds`) gives `h_A(A(ι s₁)) = h_A(A(t₁'))`, so `F ⊆ h(K₀(s₁, t₂'))`. Lemma 9.60.2 again gives the finite distance of `t₂'` from `K₀(s₁)^ac`. Lemma 9.4.3 gives a valued `A`-isomorphism `A(t₁') ≃ A(ι s₁)` with `t₁' ↦ ι s₁`. It maps `K₀(t₁')` onto `K₀(s₁)` and keeps the values `w(t₂' - c)`, so `t₂'` is good over `K₀(s₁)` (`isGoodOver_insert_of_perturbation`). So `(s₁, t₂')` is an exchange pair of case (a).
5. **Corollary 9.60.7** (`not_exists_termination_of_isClassOTwo` and `classOTwoEmpty_of_algebraicTypeTerminationTauTwo`). No field of (O) has an exchange pair (Proposition 9.46.1, part 3). So no field of (O2) has a henselian good pair, and (TERM) on the data with `τ = 2` gives that (O2) is empty.

## The split of (N2)

The handbook splits (O1-bi) by the continuity of the derivations `∂₁ = d/dt₁` and `∂₂ = d/dt₂`. By Remark 9.62.2, part 1, `∂ᵢ` is not continuous if and only if `Pᵢ` is dense in `F`, where `P₁ = K₀(t₁^p, t₂)` and `P₂ = K₀(t₁, t₂^p)`. The file uses this form (`IsDiscontinuous`). The part (O1-bi, disc) is `IsClassOOneBiDisc`, and (O1-bi, cont) is `IsClassOOneBiCont`.

## Main definitions

* `TwoAgainstOne`: Theorem 9.8.4 of the handbook, a case of [Te, Theorem 3.2.1]. This is a named statement, not an axiom.
* `AlgebraicTypeTerminationTauTwo`: the statement (TERM) on cell 4 for the data with `τ = 2`. This is a named statement, not an axiom. It is open.
* `RestrictedHenselianSkeleton`: the skeleton of T5-HR with the live forms of (TERM), that is, `AlgebraicTypeTerminationTauTwo` and `Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne`. This is a named statement, not an axiom. It is open. The full (TERM) is false at `τ = 1` (handbook Theorem 9.71.8), so the old skeleton `Singularity.T5Assembly.HenselianSkeleton` is true with no content.
* `IsDiscontinuous`, `IsClassOOneBiDisc`, `IsClassOOneBiCont`: the parts (O1-bi, disc) and (O1-bi, cont) of Section 9.62.
* `ClassONTwoDisc`, `ClassONTwoCont`: the statements (N2-disc) and (N2-cont). These are named statements, not axioms. They are open.

## Main results

* `hasTauOne_of_isInClosure`: Lemma 9.8.5, from `TwoAgainstOne`.
* `hasFiniteAlgebraicDistance_of_not_hasTauOne`: Lemma 9.60.2, from `TwoAgainstOne`.
* `isGoodOver_insert_of_perturbation`: the transport of goodness by the perturbation of Lemma 9.4.3.
* `exists_isExchangePair`: Theorem 9.60.4, Step 1, with Proposition 9.24.20. A henselian good pair of `N₂` gives an exchange pair `(s₁, t₂')` with `s₁ ∈ F`.
* `not_exists_termination_of_isClassOTwo`: Corollary 9.60.7, part 2. No field of (O2) has a henselian good pair.
* `classOTwoEmpty_of_algebraicTypeTerminationTauTwo` and `classOTwoEmpty_of_algebraicTypeTermination`: Corollary 9.60.7, part 3. (TERM) on the data with `τ = 2` gives that (O2) is empty. The full (TERM) is false (handbook Theorem 9.71.8), so the second one is vacuous.
* `classONTwo_iff`: Theorem 9.62.12, part 1. (N2) holds if and only if (N2-disc) and (N2-cont) hold.
* `isDiscontinuous_comm`: the part (O1-bi, disc) does not depend on the order of `t₁` and `t₂`.

## What is not proved

* `TwoAgainstOne` (Theorem 9.8.4) is a hypothesis of some results of this file. It is proved in `Singularity.T5TwoAgainstOne` (`twoAgainstOne_holds`), and `Singularity.T5Unconditional` states the results of this file with no such hypothesis.
* (TERM) on cell 4 with `τ = 2` (`AlgebraicTypeTerminationTauTwo`) is open. So "(O2) is empty" (`Singularity.T5ClassO.ClassOTwoEmpty`) stays open.
* The restricted skeleton (`RestrictedHenselianSkeleton`) is open.
* (N2-disc) and (N2-cont) are open. Lemma 9.62.3 and the `p`-degree of a completion (Lemma 9.62.1) are not in Lean, so Theorem 9.62.12, parts 2 to 4, are not proved.
* Theorem 9.60.4, Steps 2 and 3, and Corollary 9.60.7, part 1, are not in this file.

## References

* The handbook, Volume 9, Section 9.60 (Lemma 9.60.2, Theorem 9.60.4, Corollary 9.60.7), Section 9.8 (Theorem 9.8.4, Lemma 9.8.5), Section 9.62 (Remark 9.62.2, Theorem 9.62.12), Lemmas 9.4.3, 9.4.4 and 9.11.8, Propositions 9.24.20 and 9.46.1.
* [Te] M. Temkin, Topological transcendence degree, Theorem 3.2.1.
-/

universe u

open IntermediateField Polynomial

namespace Singularity

namespace T5HenselDescent

open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree T5ClassO

/-! ### Fields generated by one more element -/

section Adjoin

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Adjoining one more element is the join with the simple extension. -/
theorem adjoin_insert_eq_sup (b : Ω) (S : Set Ω) :
    adjoin k (insert b S) = adjoin k S ⊔ adjoin k {b} := by
  rw [Set.insert_eq, adjoin_union, sup_comm]

/-- If `A = k(S)`, then `A(a)`, as a field over `k`, is `k(S, a)`. -/
theorem restrictScalars_adjoin_simple (S : Set Ω) (a : Ω) :
    (adjoin (adjoin k S) {a}).restrictScalars k = adjoin k (insert a S) := by
  rw [restrictScalars_adjoin_eq_sup, adjoin_insert_eq_sup]

variable [IsAlgClosed Ω] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀)

/-- The henselization over `k` of an intermediate field `S` of `Ω/B` is contained in the henselization over `B` of `S`. This is the converse of `Singularity.T5Perturb.henselization_le_restrictScalars`. -/
theorem mem_henselization_of_restrictScalars {B : IntermediateField k Ω}
    (S : IntermediateField B Ω) {z : Ω} (hz : z ∈ henselization w (S.restrictScalars k)) :
    z ∈ henselization w S := by
  have hB := isHenselizationIn_henselization w S
  have hH : IsHenselianIn w ((henselization w S).restrictScalars k) := hB.isHenselianIn
  exact (isHenselizationIn_henselization w (S.restrictScalars k)).le_of_isHenselianIn _ hH
    (fun y hy => hB.le hy) hz

end Adjoin

/-! ### Goodness under a valued isomorphism -/

section Good

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **Goodness under a ring isomorphism.** Let `ψ : E ≃ E'` keep the values `w(t - c)` and the values of the elements. If `t` is good over `E`, then `t` is good over `E'`. -/
theorem isGoodOver_of_ringEquiv {E E' : IntermediateField k Ω} (ψ : E ≃+* E') {t : Ω}
    (hdiff : ∀ c : E, W.valuation (t - (ψ c : Ω)) = W.valuation (t - (c : Ω)))
    (hval : ∀ c : E, W.valuation (ψ c : Ω) = W.valuation (c : Ω)) (h : IsGoodOver W E t) :
    IsGoodOver W E' t := by
  rcases h with hd | ht
  · refine Or.inl fun hd' => hd ?_
    obtain ⟨y, hy, hle⟩ := hd'
    exact ⟨y, hy, fun c hc => (hle _ (ψ ⟨c, hc⟩).2).trans_eq (hdiff ⟨c, hc⟩)⟩
  · refine Or.inr ?_
    exact (hasTranscendentalApproximationType_iff_of_ringEquiv (W' := W) (t' := t) ψ
      (fun c c₀ => by rw [hdiff, hdiff]) (fun a b => by rw [hval, hval])).1 ht

variable [IsAlgClosed Ω]

/-- **Goodness under the perturbation** (Volume 9, Lemma 9.4.3 of the handbook, used in Step 1 of the proof of Theorem 9.60.4). Let `A` be a field that contains the elements `b i` and `t`. Let `w(y) ≤ w(η - a)` for each `a` algebraic over `A`, and let `w(η' - η) < w(y)`. The perturbation `A(η) ≃ A(η')` with `η ↦ η'` keeps the values, it fixes `A`, and it maps `k(b, η)` onto `k(b, η')`. So if `t` is good over `k(b, η)`, then `t` is good over `k(b, η')`. -/
theorem isGoodOver_insert_of_perturbation {A : IntermediateField k Ω} {n : ℕ} (b : Fin n → Ω)
    (hb : ∀ i, b i ∈ A) {η η' y t : Ω} (ht : t ∈ A) (hy0 : y ≠ 0)
    (hdist : ∀ a : Ω, IsAlgebraic A a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y)
    (hg : IsGoodOver W (adjoin k (insert η (Set.range b))) t) :
    IsGoodOver W (adjoin k (insert η' (Set.range b))) t := by
  have hη := T5Perturb.transcendental_of_valuation_le W hy0 hdist
  have hη' := T5Perturb.transcendental_of_valuation_sub_lt W hdist hz
  -- the two maps `A(η) → Ω`: the inclusion and the perturbation
  let gP : A⟮η⟯ →ₐ[k] Ω := (A⟮η⟯.val).restrictScalars k
  let G : A⟮η⟯ →ₐ[k] Ω := ((A⟮η'⟯.val).restrictScalars k).comp
    ((T5Perturb.perturbationEquiv A hη hη').restrictScalars k).toAlgHom
  let xs : Fin n → A⟮η⟯ := fun i => algebraMap A A⟮η⟯ ⟨b i, hb i⟩
  let Eres : IntermediateField k A⟮η⟯ :=
    adjoin k (insert (AdjoinSimple.gen A η) (Set.range xs))
  have h1 : Eres.map gP = adjoin k (insert η (Set.range b)) :=
    (map_adjoin_insert_range gP xs (AdjoinSimple.gen A η)).trans rfl
  have hGx : (fun i => G (xs i)) = b :=
    funext fun i => congrArg Subtype.val ((T5Perturb.perturbationEquiv A hη hη').commutes ⟨b i, hb i⟩)
  have hG₁ : G (AdjoinSimple.gen A η) = η' := T5Perturb.perturbationEquiv_gen hη hη'
  have h2 : Eres.map G = adjoin k (insert η' (Set.range b)) :=
    (map_adjoin_insert_range G xs (AdjoinSimple.gen A η)).trans (by rw [hGx, hG₁])
  -- the isomorphism `k(b, η) ≃ k(b, η')`
  obtain ⟨ψ, key⟩ : ∃ ψ : adjoin k (insert η (Set.range b)) ≃+* adjoin k (insert η' (Set.range b)),
      ∀ c : adjoin k (insert η (Set.range b)), ∃ e : A⟮η⟯, (e : Ω) = c ∧
        (ψ c : Ω) = (T5Perturb.perturbationEquiv A hη hη' e : Ω) :=
    ⟨((equivOfEq h1.symm).trans ((equivMap Eres gP).symm.trans
      ((equivMap Eres G).trans (equivOfEq h2)))).toRingEquiv, fun c =>
      ⟨((equivMap Eres gP).symm (equivOfEq h1.symm c) : A⟮η⟯),
        congrArg Subtype.val ((equivMap Eres gP).apply_symm_apply (equivOfEq h1.symm c)), rfl⟩⟩
  refine isGoodOver_of_ringEquiv ψ (fun c => ?_) (fun c => ?_) hg
  · obtain ⟨e, he, hψ⟩ := key c
    have ht' : t - (T5Perturb.perturbationEquiv A hη hη' e : Ω) =
        (T5Perturb.perturbationEquiv A hη hη' (algebraMap A A⟮η⟯ ⟨t, ht⟩ - e) : Ω) := by
      rw [map_sub, AlgEquiv.commutes]
      rfl
    rw [hψ, ← he, ht']
    exact T5Perturb.valuation_perturbationEquiv W hdist hz hη hη' (algebraMap A A⟮η⟯ ⟨t, ht⟩ - e)
  · obtain ⟨e, he, hψ⟩ := key c
    rw [hψ, ← he]
    exact T5Perturb.valuation_perturbationEquiv W hdist hz hη hη' e

end Good

/-! ### Theorem 9.8.4: two against one -/

section Statement

/-- **Two against one** (Volume 9, Theorem 9.8.4 of the handbook, a case of [Te, Theorem 3.2.1]). Let `s₁, s₂ ∈ cl(u)`. Then `s₁ ∈ cl(s₂)` or `s₂ ∈ cl(s₁)`. Here `s ∈ cl(u)` means that the distance of `s` from `K₀(u)^ac` is infinite, with `K₀(u) = k(X, u)`. The handbook proves the theorem in a big field. By Lemma 9.8.2, part 2, of the handbook, the closures of elements of `Ω` do not depend on the big field, so the statement in `Ω` is a case of the theorem.

This is a definition of a proposition, not an axiom. It is a result of the literature. It is proved in `Singularity.T5TwoAgainstOne.twoAgainstOne_holds`. -/
def TwoAgainstOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (s₁ s₂ u : Ω),
        ¬ HasFiniteAlgebraicDistance W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) s₁ →
        ¬ HasFiniteAlgebraicDistance W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) s₂ →
        ¬ HasFiniteAlgebraicDistance W (adjoin k (insert s₂ (Set.range (algebraMap F Ω ∘ x)))) s₁ ∨
          ¬ HasFiniteAlgebraicDistance W
            (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) s₂

/-- **(TERM) on cell 4 when `τ = 2`** (Volume 9, Definition 9.24.17, part 1, and Corollary 9.60.7, part 3, of the handbook). The statement `Singularity.T5Termination.AlgebraicTypeTerminationCellFour` for the data with `τ(F) = 2`: if `F` lies in cell 4 and `τ(F) = 2`, then `N₂` has a henselian good pair. This is a definition of a proposition, not an axiom. It is open. -/
def AlgebraicTypeTerminationTauTwo (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
        (∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) → ¬ HasTauOne k W x t₁ t₂ →
          ∃ t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
            ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
              IsHenselizationIn W.valuation
                (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
                (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
              IsGoodOver W
                (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
                t₂'

/-- **The restricted skeleton of T5-HR** (the steps HR1, HR2, HR3a, HR3b, HR3d and HR3e of the plan, with the live forms of (TERM)). The approximate Frobenius grading, (TERM) on cell 4 with `τ = 2`, (TERM) on the fields of (O) with `τ = 1` and the purely inseparable step give T5-HR.

This is a definition of a proposition, not an axiom. It is open, and it is not vacuous. It replaces `Singularity.T5Assembly.HenselianSkeleton`, whose hypothesis `Singularity.T5Assembly.AlgebraicTypeTermination` is false at `τ = 1` (handbook Theorem 9.71.8), so that `HenselianSkeleton` is true with no content. The paper route (Theorem 9.51.5, parts 2 and 3) does not prove this statement at `τ = 1`, because it uses (TERM) on new data that need not lie in (O). For the fields with `τ = 1` of pure Type I, such as the field `F_ex` of Theorem 9.71.8, the statement contains (HR-R) as an open claim. -/
def RestrictedHenselianSkeleton (p : ℕ) : Prop :=
  ApproximateFrobeniusGrading.{u} p → AlgebraicTypeTerminationTauTwo.{u} p →
    AlgebraicTypeTerminationClassOTauOne.{u} p → PurelyInseparableSecondLevel.{u} p →
      HenselianRationalSecondLevel.{u} p

end Statement

/-! ### Lemmas 9.8.5 and 9.60.2, and Step 1 of Theorem 9.60.4 -/

section TauTwo

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Lemma 9.8.5** (two generators, Volume 9 of the handbook). Let `F = k(x, t₁, t₂)`, and let `F ⊆ cl(a)` for some `a ∈ Ω`. Then `τ(F) = 1`: `F ⊆ cl(t₁)` or `F ⊆ cl(t₂)`. Theorem 9.8.4 gives `t₁ ∈ cl(t₂)` or `t₂ ∈ cl(t₁)`, and Lemma 9.11.8 moves this to `F`. -/
theorem hasTauOne_of_isInClosure (hTA : TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (htop : adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤)
    {a : Ω} (ha : IsInClosure k F W (adjoin k (insert a (Set.range (algebraMap F Ω ∘ x))))) :
    HasTauOne k W x t₁ t₂ := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  rcases hTA hp k F Ω V W hW hk hV m x (algebraMap F Ω t₁) (algebraMap F Ω t₂) a (ha t₁) (ha t₂)
    with h | h
  · refine Or.inr (isInClosure_of_not_hasFiniteAlgebraicDistance harch
      (η := algebraMap F Ω t₁) ?_ ?_)
    · have htop' : adjoin k (insert t₁ (insert t₂ (Set.range x))) = ⊤ := by
        rw [Set.insert_comm]
        exact htop
      rw [← fieldRange_eq_baseIn_sup (Ω := Ω) htop']
      exact T5SettingS.le_henselization W _
    · rw [T5SettingS.baseIn_eq]
      exact h
  · refine Or.inl (isInClosure_of_not_hasFiniteAlgebraicDistance harch
      (η := algebraMap F Ω t₂) ?_ ?_)
    · rw [← fieldRange_eq_baseIn_sup (Ω := Ω) htop]
      exact T5SettingS.le_henselization W _
    · rw [T5SettingS.baseIn_eq]
      exact h

/-- **Lemma 9.60.2** (finite cross distances, Volume 9 of the handbook). Let `τ(F) = 2`, and let `a, b ∈ Ω` with `F ⊆ h(K₀(a)(b))`. Then the distance of `b` from `K₀(a)^ac` is finite. If it is infinite, then Lemma 9.11.8 gives `F ⊆ cl(a)`, and Lemma 9.8.5 gives `τ(F) = 1`. -/
theorem hasFiniteAlgebraicDistance_of_not_hasTauOne (hTA : TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (htop : adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤)
    (hτ : ¬ HasTauOne k W x t₁ t₂) {a b : Ω}
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert a (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {b})) :
    HasFiniteAlgebraicDistance W (adjoin k (insert a (Set.range (algebraMap F Ω ∘ x)))) b := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  by_contra h
  exact hτ (hasTauOne_of_isInClosure hTA hp hW hk hV htop
    (isInClosure_of_not_hasFiniteAlgebraicDistance harch hle h))

/-- **Theorem 9.60.4, Step 1, with Proposition 9.24.20** (Volume 9 of the handbook). Let `τ(F) = 2`, let `t₁', t₂' ∈ N₂` with `N₂ = h(K₀(t₁', t₂'))`, and let `t₂'` be good over `h(K₀(t₁'))`. Then there is `s₁ ∈ F` such that `(s₁, t₂')` is an exchange pair of case (a). Lemma 9.60.2 gives the finite distance `Λ₁` of `t₁'` from `K₀(t₂')^ac`. The density of `F` in `N₂` gives `s₁ ∈ F` with `w(ι s₁ - t₁') < Λ₁`. Lemma 9.4.4 gives `F ⊆ h(K₀(s₁, t₂'))`, Lemma 9.60.2 gives the finite distance of `t₂'` from `K₀(s₁)^ac`, and Lemma 9.4.3 moves the goodness of `t₂'` from `K₀(t₁')` to `K₀(s₁)`. -/
theorem exists_isExchangePair (hTA : TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (htop : adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤)
    (hτ : ¬ HasTauOne k W x t₁ t₂) {t₁' t₂' : Ω}
    (h₁ : t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (h₂ : t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hH : IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange))
    (hg : IsGoodOver W
      (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) t₂') :
    ∃ s₁ : F, IsExchangePair k W x s₁ t₂' := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by
    rw [hW]
    exact hV
  -- `F ⊆ N₂ = h(K₀(t₁', t₂'))`
  have hFN : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) :=
    (T5SettingS.le_henselization W _).trans
      (hH.unique (isHenselizationIn_henselization W.valuation _)).le
  -- Lemma 9.60.2: the distance of `t₁'` from `K₀(t₂')^ac` is finite
  obtain ⟨y, hy0, hdist⟩ := hasFiniteAlgebraicDistance_of_not_hasTauOne hTA hp hW hk hV htop hτ
    (a := t₂') (b := t₁') (by rw [← adjoin_insert_eq_sup, Set.insert_comm]; exact hFN)
  -- the density of `F` in `N₂`: an element `s₁ ∈ F` near `t₁'`
  obtain ⟨c, hcF, hc⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ h₁ hy0
  obtain ⟨s₁, rfl⟩ := AlgHom.mem_fieldRange.1 hcF
  have hz : W.valuation (algebraMap F Ω s₁ - t₁') < W.valuation y := by
    rw [Valuation.map_sub_swap]
    exact hc
  -- Lemma 9.4.4: `h_A(A(ι s₁)) = h_A(A(t₁'))` for `A = K₀(t₂')`
  have hP : ∀ a : Ω,
      (adjoin (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) {a}).restrictScalars k =
        adjoin k (insert t₂' (insert a (Set.range (algebraMap F Ω ∘ x)))) := fun a => by
    rw [restrictScalars_adjoin_simple, Set.insert_comm]
  have hmem : algebraMap F Ω s₁ ∈ henselization W.valuation
      (adjoin (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) {t₁'}) := by
    refine mem_henselization_of_restrictScalars W.valuation _ ?_
    rw [hP]
    exact hFN (AlgHom.mem_fieldRange.2 ⟨s₁, rfl⟩)
  have hhens := T5PerturbSeparable.relativePerturbation_holds
    (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) Ω W harch t₁' (algebraMap F Ω s₁) y
    hdist hz hmem
  -- `F ⊆ h(K₀(s₁, t₂'))`
  have hle₂ : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω s₁) (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {t₂'}) := by
    intro z hz'
    rw [← adjoin_insert_eq_sup, ← hP]
    refine T5Perturb.henselization_le_restrictScalars W.valuation _ ?_
    rw [hhens]
    refine mem_henselization_of_restrictScalars W.valuation _ ?_
    rw [hP]
    exact hFN hz'
  -- Lemma 9.60.2: the distance of `t₂'` from `K₀(s₁)^ac` is finite
  have hfin : HasFiniteAlgebraicDistance W (baseIn k Ω x s₁) t₂' := by
    rw [T5SettingS.baseIn_eq]
    exact hasFiniteAlgebraicDistance_of_not_hasTauOne hTA hp hW hk hV htop hτ hle₂
  -- Lemma 9.4.3: `t₂'` is good over `K₀(s₁)`
  have hgood : IsGoodOver W (baseIn k Ω x s₁) t₂' := by
    rw [T5SettingS.baseIn_eq]
    exact isGoodOver_insert_of_perturbation
      (A := adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω ∘ x)
      (fun i => subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      (subset_adjoin _ _ (Set.mem_insert _ _)) hy0 hdist hz
      ((isGoodOver_henselization_iff hdim _ _).2 hg)
  refine ⟨s₁, h₂, T5SettingS.transcendental_of_hasFiniteAlgebraicDistance hfin, ?_, Or.inl hgood,
    fun _ => hfin⟩
  rw [T5SettingS.baseIn_eq]
  exact hle₂

/-- **Corollary 9.60.7, part 2** (Volume 9 of the handbook). No field of (O2) has a henselian good pair. Step 1 of Theorem 9.60.4 makes a henselian good pair into an exchange pair (`exists_isExchangePair`), and no field of (O) has an exchange pair (Proposition 9.46.1, part 3). -/
theorem not_exists_termination_of_isClassOTwo (hTA : TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) :
    ¬ ∃ t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        IsHenselizationIn W.valuation
          (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
          (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
        IsGoodOver W
          (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
          t₂' := by
  rintro ⟨t₁', h₁, t₂', h₂, hH, hg⟩
  obtain ⟨s₁, hpair⟩ :=
    exists_isExchangePair hTA hp hW hk hV hO.1.1.2.2.2.2.2.2 hO.2 h₁ h₂ hH hg
  exact not_isExchangePair_of_isClassO hp hW hk hV hO.1 s₁ t₂' hpair

end TauTwo

/-! ### Corollary 9.60.7, part 3 -/

section Corollary

variable {p : ℕ}

/-- (TERM) on cell 4 gives (TERM) on cell 4 for the data with `τ = 2`.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). -/
theorem algebraicTypeTerminationTauTwo_of_cellFour
    (h : AlgebraicTypeTerminationCellFour.{u} p) : AlgebraicTypeTerminationTauTwo.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam ha hno _
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam ha hno

/-- (TERM) gives (TERM) on cell 4 for the data with `τ = 2`.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). -/
theorem algebraicTypeTerminationTauTwo_of_algebraicTypeTermination
    (h : AlgebraicTypeTermination.{u} p) : AlgebraicTypeTerminationTauTwo.{u} p :=
  algebraicTypeTerminationTauTwo_of_cellFour (algebraicTypeTermination_iff_cellFour.1 h)

/-- **Corollary 9.60.7, part 3** (Volume 9 of the handbook). (TERM) on the data with `τ = 2` gives that (O2) is empty. A field of (O2) lies in cell 4 with `τ(F) = 2`, so (TERM) gives a henselian good pair, and Corollary 9.60.7, part 2, says that it has none. The only input from the literature is Theorem 9.8.4 (`TwoAgainstOne`). -/
theorem classOTwoEmpty_of_algebraicTypeTerminationTauTwo (hTA : TwoAgainstOne.{u} p)
    (hT : AlgebraicTypeTerminationTauTwo.{u} p) : ClassOTwoEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  exact not_exists_termination_of_isClassOTwo hTA hp hW hk hV hO
    (hT hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 hO.1.2.1 hO.1.2.2.1 hO.1.2.2.2.1 hO.2)

/-- **Corollary 9.60.7, part 3, with (TERM)** (Volume 9 of the handbook). (TERM) gives that (O2) is empty.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `classOTwoEmpty_of_algebraicTypeTerminationTauTwo`. -/
theorem classOTwoEmpty_of_algebraicTypeTermination (hTA : TwoAgainstOne.{u} p)
    (hT : AlgebraicTypeTermination.{u} p) : ClassOTwoEmpty.{u} p :=
  classOTwoEmpty_of_algebraicTypeTerminationTauTwo hTA
    (algebraicTypeTerminationTauTwo_of_algebraicTypeTermination hT)

end Corollary

/-! ### Theorem 9.62.12, part 1: the split of (N2) -/

section Split

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **A derivation is not continuous** (Volume 9, Section 9.62 of the handbook). The field `P₁ = K₀(t₁^p, t₂)` or the field `P₂ = K₀(t₁, t₂^p)` is dense in `F`. Since `F = Pᵢ(tᵢ)`, the field `Pᵢ` is dense in `F` if and only if `tᵢ` is a limit of elements of `Pᵢ`, that is, if and only if the distance of `tᵢ` from `Pᵢ` is infinite. By Remark 9.62.2, part 1, and Lemma 9.13.6, part 3, this is the statement that `∂₁ = d/dt₁` or `∂₂ = d/dt₂` is not continuous. By Lemma 9.11.11, part 2, it is the statement `[F̂ : F̂^p] < p^(m+2)`. -/
def IsDiscontinuous (p : ℕ) (V : ValuationSubring F) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) :
    Prop :=
  ¬ HasFiniteDistance V (adjoin k (insert t₂ (insert (t₁ ^ p) (Set.range x)))) t₁ ∨
    ¬ HasFiniteDistance V (adjoin k (insert (t₂ ^ p) (insert t₁ (Set.range x)))) t₂

/-- The condition `IsDiscontinuous` does not depend on the order of `t₁` and `t₂`. -/
theorem isDiscontinuous_comm {p : ℕ} {V : ValuationSubring F} {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} : IsDiscontinuous k p V x t₁ t₂ ↔ IsDiscontinuous k p V x t₂ t₁ := by
  unfold IsDiscontinuous
  rw [Set.insert_comm t₁ (t₂ ^ p), Set.insert_comm (t₁ ^ p) t₂]
  exact Or.comm

variable (k) in
/-- **The class (O1-bi, disc)** (Volume 9, Section 9.62 of the handbook). The fields of (O1-bi) on which `∂₁` or `∂₂` is not continuous. -/
def IsClassOOneBiDisc (p : ℕ) (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ}
    (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  IsClassOOneBi k V W x t₁ t₂ ∧ IsDiscontinuous k p V x t₁ t₂

variable (k) in
/-- **The class (O1-bi, cont)** (Volume 9, Section 9.62 of the handbook). The fields of (O1-bi) on which `∂₁` and `∂₂` are both continuous. By Lemma 9.11.11, part 2, these are the fields of (O1-bi) with `[F̂ : F̂^p] = p^(m+2)`. -/
def IsClassOOneBiCont (p : ℕ) (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ}
    (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  IsClassOOneBi k V W x t₁ t₂ ∧ ¬ IsDiscontinuous k p V x t₁ t₂

end Split

section SplitStatements

/-- **The statement (N2-disc)** (Volume 9, Section 9.62 of the handbook). M(`F`) holds for each field `F` of (O1-bi, disc). This is a definition of a proposition, not an axiom. It is open. -/
def ClassONTwoDisc (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneBiDisc k p V W x t₁ t₂ →
        HasPropertyM k V

/-- **The statement (N2-cont)** (Volume 9, Section 9.62 of the handbook). M(`F`) holds for each field `F` of (O1-bi, cont). This is a definition of a proposition, not an axiom. `Singularity.T5TauOnePDegree.classONTwoCont_holds` proves it, because (O1-bi, cont) is empty. -/
def ClassONTwoCont (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneBiCont k p V W x t₁ t₂ →
        HasPropertyM k V

variable {p : ℕ}

/-- **Theorem 9.62.12, part 1** (the split of (N2), Volume 9 of the handbook). (N2) holds if and only if (N2-disc) and (N2-cont) hold. The class (O1-bi) is the union of (O1-bi, disc) and (O1-bi, cont). -/
theorem classONTwo_iff : ClassONTwo.{u} p ↔ ClassONTwoDisc.{u} p ∧ ClassONTwoCont.{u} p := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
      exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
      exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1
  · rintro ⟨hd, hc⟩ hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
    by_cases h : IsDiscontinuous k p V x t₁ t₂
    · exact hd hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, h⟩
    · exact hc hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, h⟩

end SplitStatements

end T5HenselDescent

end Singularity
