/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FullGoodRing
import Singularity.Valuation.T5TauAlgebraic

/-!
# M on the pairs of kind (K1) of the class (O)_G (Target T5, Theorem 9.66.6)

This module serves Target T5 of issue #678. It proves Theorem 9.66.6, part 3, of the handbook (Volume 9): under (N1) and (N2), M holds on each pair of (O)_G of kind (K1). With it, Corollary 9.77.4, part 4, holds on (O)_G without the hypothesis `hK1` of `Singularity.T5FullGoodRing.hasPropertyM_iff_isKindOne`.

Let `(F, x)` be a pair of (O)_G, let `ι : F → Ω` be the embedding and let `N₂ = h(ι F)`. For a henselian presentation `(t₁', t₂')` of `N₂`, the field `K' = k(ι x, t₁', t₂')` is `Singularity.T5TermSepHR.fieldIn`.

* `hasPresentationM_of_isClassO`: Theorem 9.66.6, part 1, in the form that Lean needs. If `K'` is not in (O), then M(`K'`) holds. A transcendental type of `t₂'` gives a henselian good pair (Proposition 9.74.4, part 1), a good pair that generates `K'` gives cell 3, and the other fields of cell 4 outside (O) have (C) or a datum of Theorem 9.4.6 (Theorem 9.10.16, part 1).
* `hasPresentationM_of_classONOne_of_classONTwo`: if `K'` is in (O), then `τ(K') = 1` (Lemma 9.74.3, part 1, by Lemma 9.60.1, `Singularity.T5TauAlgebraic.isTauOneIn_fieldIn`), (N1) makes the data bi-closed, and (N2) gives M(`K'`).
* `hasPresentationM_of_isBiClosedPresentation`: for a bi-closed presentation, (N2) alone gives M(`K'`).
* `isHenselianPresentation_of_le` and `hasPropertyM_of_hasPresentationM_of_le`: for `a, b ∈ F` with `F ⊆ h(K₀(a, b))`, the pair `(ι a, ι b)` is a henselian presentation, and M(`K₀(a, b)`) gives M(`F`) (Theorem 9.66.6, part 2, by Lemma 3.45.8).
* `hasPropertyM_of_isKindOne`: Theorem 9.66.6, part 3.
* `hasPropertyM_iff_isKindOne_of_isClassOG`: Corollary 9.77.4, part 4.
* `propertyMClassOG_iff`: Corollary 9.77.4, part 1. GAP`_m` for each `m` holds if and only if (N1), (N2) and `KindOneClassOG` for each `m` hold.

The open inputs are the named statements (N1) in the form of Definition 9.8.1 (`Singularity.T5TauAlgebraic.ClassONOneCl`) and (N2) (`Singularity.T5ClassO.ClassONTwo`). `Singularity.T5Unconditional.KindOneM` states the main results with (N1) (`Singularity.T5ClassO.ClassONOne`) and (N2-disc) (`Singularity.T5HenselDescent.ClassONTwoDisc`). Lemma 9.60.1 gives `τ(K') = 1`, so Theorem 9.8.4 [Te] (`Singularity.T5HenselDescent.TwoAgainstOne`) is not used. The statement `ClassONOneCl` gives `Singularity.T5ClassO.ClassONOne`, and the two are equivalent under Theorem 9.8.4 (`Singularity.T5TauAlgebraic.classONOneCl_iff_classONOne`). The bi-closed form does not use (N1). Each of these statements is a definition of a proposition, not an axiom. The module does not use `Singularity.T5Termination.AlgebraicTypeTermination`, `SecondLevelExchange` or `AlgebraicTypeTerminationCellFour`.
-/

open IntermediateField

namespace Singularity

namespace T5KindOneM

open T5Exchange T5Termination T5CellThree T5ClassO T5ExchangeTauOne T5TermSepHR T5KindsTwoToFour
  T5TauAlgebraic

universe u

/-! ### The statement that each pair of (O)_G has kind (K1) -/

section Statements

/-- **Each pair of (O)_G has kind (K1)** (Volume 9, Corollary 9.77.4, part 1, of the handbook). For each pair `(F, x)` of (O)_G with this `m`, there are `a, b ∈ F` with `F ⊆ h(K₀(a, b))`. This is a definition of a proposition, not an axiom. -/
def KindOneClassOG (p m : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ x : Fin m → F, IsClassOG k V W x → IsKindOne k W x

end Statements

/-! ### Theorem 9.66.6 -/

section Main

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- **Theorem 9.66.6, part 1, in the reduced form** (Volume 9 of the handbook). Let `(F, x)` be a pair of (O)_G, and let `(t₁', t₂')` be a henselian presentation. If M(`K'`) holds when `K'` is in (O), then M(`K'`) holds. A transcendental type of `t₂'` over `K₀(t₁')` gives a henselian good pair with M (Proposition 9.74.4, part 1). A good pair that generates `K'` gives M (cell 3). A field of cell 4 outside (O) has (C) or a datum of Theorem 9.4.6, so it has M (Theorem 9.10.16, part 1). -/
theorem hasPresentationM_of_isClassO (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x)
    {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂')
    (hO : IsClassO k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W
        (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
        (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') →
      HasPresentationM k W x t₁' t₂') :
    HasPresentationM k W x t₁' t₂' := by
  obtain ⟨-, hX, hF, htr, -, -, hC, -⟩ := hG
  have := isAlgebraic_fieldIn hP
  have hd := isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP
  have hk' := mem_comap_fieldIn hW hk (x := x) t₁' t₂'
  have hV' := ringKrullDim_comap_fieldIn hW hk hV hX hF t₁' t₂'
  by_contra hM
  have hA := not_not.1 fun hA => hM (hasPresentationM_of_isHenselianGoodPair hp hW hk hV hX hF htr
    hC (isHenselianGoodPair_of_not_isAlgebraicApproximationType hW hk hV hX hF htr hC hP hA))
  exact hM (hO (isClassO_of_not_hasPropertyM hp rfl hk' hV' hd
    (hasFiniteDistance_firstIn hW hV hX hF hC hP) hA
    (fun u v huv => hM (hasPropertyM_of_isGeneratingGoodPair hp hk' hV' hd huv)) hM))

/-- **Theorem 9.66.6, part 3, at `K'`** (Volume 9 of the handbook). Assume (N1) and (N2). Let `(F, x)` be a pair of (O)_G, and let `(t₁', t₂')` be a henselian presentation. Then M(`K'`) holds. If `K'` is in (O), then `τ(K') = 1` (Lemma 9.74.3, part 1, by Lemma 9.60.1), (N1) makes the data of `K'` bi-closed, and (N2) gives M(`K'`). -/
theorem hasPresentationM_of_classONOne_of_classONTwo (h1 : ClassONOneCl.{u} p) (h2 : ClassONTwo.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') : HasPresentationM k W x t₁' t₂' := by
  have := isAlgebraic_fieldIn hP
  have hk' := mem_comap_fieldIn hW hk (x := x) t₁' t₂'
  have hV' := ringKrullDim_comap_fieldIn hW hk hV hG.2.1 hG.2.2.1 t₁' t₂'
  refine hasPresentationM_of_isClassO hp hW hk hV hG hP fun hO => ?_
  exact h2 hp k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω _ W rfl hk' hV' m _ _ _
    ⟨hO, h1 hp k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω _ W rfl hk' hV' m _ _ _ hO
      (isTauOneIn_fieldIn hG hP)⟩

/-- **Theorem 9.66.6, part 3, at `K'`, the bi-closed case** (Volume 9 of the handbook). Assume (N2). Let `(F, x)` be a pair of (O)_G, and let `(t₁', t₂')` be a bi-closed henselian presentation. Then M(`K'`) holds. The data of `K'` are bi-closed (Theorem 9.74.8, part 2), so (N1) is not necessary. -/
theorem hasPresentationM_of_isBiClosedPresentation (h2 : ClassONTwo.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') (hb : IsBiClosedPresentation k W x t₁' t₂') :
    HasPresentationM k W x t₁' t₂' := by
  have := isAlgebraic_fieldIn hP
  have hk' := mem_comap_fieldIn hW hk (x := x) t₁' t₂'
  have hV' := ringKrullDim_comap_fieldIn hW hk hV hG.2.1 hG.2.2.1 t₁' t₂'
  refine hasPresentationM_of_isClassO hp hW hk hV hG hP fun hO => ?_
  exact h2 hp k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω _ W rfl hk' hV' m _ _ _
    ⟨hO, isBiClosed_fieldIn hb⟩

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **A henselian presentation from kind (K1)** (Volume 9, Theorem 9.66.6, part 1, of the handbook). Let `a, b ∈ F` with `F ⊆ h(K₀(a, b))`. Then `(ι a, ι b)` is a henselian presentation of `N₂`: `K₀(a, b) ⊆ F` gives `h(K₀(a, b)) = h(F) = N₂`. -/
theorem isHenselianPresentation_of_le (a b : F)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω b) (insert (algebraMap F Ω a)
        (Set.range (algebraMap F Ω ∘ x)))))) :
    IsHenselianPresentation k W x (algebraMap F Ω a) (algebraMap F Ω b) := by
  refine ⟨algebraMap_mem_henselization' a, algebraMap_mem_henselization' b,
    isHenselizationIn_of_le (isHenselizationIn_henselization W.valuation _) ?_ hle⟩
  rw [adjoin_le_iff, Set.insert_subset_iff, Set.insert_subset_iff]
  refine ⟨algebraMap_mem_henselization' b, algebraMap_mem_henselization' a, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact algebraMap_mem_henselization' (x i)

omit [IsAlgClosed k] [CharP k p] in
/-- **Theorem 9.66.6, part 2, M goes up** (Volume 9 of the handbook). Let `F` be a function field over `k`, and let `a, b ∈ F` with `F ⊆ h(K₀(a, b))`. If M(`K₀(ι a, ι b)`) holds in `Ω`, then M(`F`) holds. The map `ι` is a valued isomorphism from `K₀(a, b) ⊆ F` onto `K₀(ι a, ι b)`, and Lemma 3.45.8 (`Singularity.T9Tower.hasPropertyM_of_le_henselization`) takes M from `K₀(a, b)` to `F`. -/
theorem hasPropertyM_of_hasPresentationM_of_le (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hF : IsFunctionField k F) (a b : F)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω b) (insert (algebraMap F Ω a)
        (Set.range (algebraMap F Ω ∘ x))))))
    (hM : HasPresentationM k W x (algebraMap F Ω a) (algebraMap F Ω b)) : HasPropertyM k V := by
  have hK : fieldIn k (algebraMap F Ω ∘ x) (algebraMap F Ω a) (algebraMap F Ω b) =
      (adjoin k (insert b (insert a (Set.range x)))).map (IsScalarTower.toAlgHom k F Ω) := by
    rw [adjoin_map, Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]
    rfl
  let e : ↥(adjoin k (insert b (insert a (Set.range x)))) ≃ₐ[k]
      ↥(fieldIn k (algebraMap F Ω ∘ x) (algebraMap F Ω a) (algebraMap F Ω b)) :=
    (equivMap _ (IsScalarTower.toAlgHom k F Ω)).trans (equivOfEq hK.symm)
  have hME : HasPropertyM k
      (V.comap (algebraMap (adjoin k (insert b (insert a (Set.range x)))) F)) := by
    refine T5Perturb.hasPropertyM_of_algEquiv e.symm (fun z => ?_) hM
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [AlgEquiv.symm_apply_apply]
    have hw : ((e w : ↥(fieldIn k (algebraMap F Ω ∘ x) (algebraMap F Ω a) (algebraMap F Ω b))) :
        Ω) = algebraMap F Ω (w : F) := rfl
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, hw, ← hW, ValuationSubring.mem_comap]
  have hle' : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      ((adjoin k (insert b (insert a (Set.range x)))).map (IsScalarTower.toAlgHom k F Ω)) := by
    rw [← hK]
    exact hle
  exact (T9Tower.hasPropertyM_of_le_henselization hW hV hF hle' hME).1

/-- **Theorem 9.66.6, part 3** (Volume 9 of the handbook). Assume (N1) and (N2). Then M holds on each pair of (O)_G of kind (K1). Let `a, b ∈ F` with `F ⊆ h(K₀(a, b))`. Then `(ι a, ι b)` is a henselian presentation, M(`K₀(a, b)`) holds by (N1) and (N2), and Lemma 3.45.8 gives M(`F`). -/
theorem hasPropertyM_of_isKindOne (h1 : ClassONOneCl.{u} p) (h2 : ClassONTwo.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (hK : IsKindOne k W x) :
    HasPropertyM k V := by
  obtain ⟨a, b, hle⟩ := hK
  exact hasPropertyM_of_hasPresentationM_of_le hW hV hG.1 a b hle
    (hasPresentationM_of_classONOne_of_classONTwo h1 h2 hp hW hk hV hG
      (isHenselianPresentation_of_le a b hle))

/-- **Theorem 9.66.6, part 3, the bi-closed case** (Volume 9 of the handbook). Assume (N2). Let `(F, x)` be a pair of (O)_G, and let `a, b ∈ F` with `F ⊆ h(K₀(a, b))` such that `(ι a, ι b)` is bi-closed. Then M(`F`) holds. -/
theorem hasPropertyM_of_isBiClosedPresentation (h2 : ClassONTwo.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (a b : F)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω b) (insert (algebraMap F Ω a)
        (Set.range (algebraMap F Ω ∘ x))))))
    (hb : IsBiClosedPresentation k W x (algebraMap F Ω a) (algebraMap F Ω b)) :
    HasPropertyM k V :=
  hasPropertyM_of_hasPresentationM_of_le hW hV hG.1 a b hle
    (hasPresentationM_of_isBiClosedPresentation h2 hp hW hk hV hG
      (isHenselianPresentation_of_le a b hle) hb)

/-- **Corollary 9.77.4, part 4** (Volume 9 of the handbook). Assume (N1) and (N2). Then a pair `(F, x)` of (O)_G has M if and only if it has kind (K1). Theorem 9.77.2 gives one direction, and Theorem 9.66.6, part 3, gives the other. -/
theorem hasPropertyM_iff_isKindOne_of_isClassOG (h1 : ClassONOneCl.{u} p) (h2 : ClassONTwo.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) :
    HasPropertyM k V ↔ IsKindOne k W x :=
  ⟨T5FullGoodRing.isKindOne_of_isClassOG_of_hasPropertyM hp hW hk hV hG,
    hasPropertyM_of_isKindOne h1 h2 hp hW hk hV hG⟩

/-- **Corollary 9.77.4, part 4, for a pair of `𝒫_m`** (Volume 9 of the handbook). This is `Singularity.T5FullGoodRing.hasPropertyM_iff_isKindOne` with the hypothesis `hK1` replaced by (N1), (N2) and the condition that the pair is in (O)_G. -/
theorem hasPropertyM_iff_isKindOne (h1 : ClassONOneCl.{u} p) (h2 : ClassONTwo.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : T1DescentAssembly.HasFreeValues V x) (hfull : T5KindOne.HasFullValues V x)
    (hG : IsClassOG k V W x) : HasPropertyM k V ↔ IsKindOne k W x :=
  T5FullGoodRing.hasPropertyM_iff_isKindOne hp hW hk hV hres hfg hm htr hx hfree hfull
    (hasPropertyM_of_isKindOne h1 h2 hp hW hk hV hG)

end Main

/-! ### Corollary 9.77.4, part 1 -/

section Corollary

variable {p : ℕ}

/-- **Corollary 9.77.4, part 1** (Volume 9 of the handbook). GAP`_m` holds for each `m` if and only if (N1) and (N2) hold and each pair of (O)_G has kind (K1). Here (N1) has `τ` as in Definition 9.8.1. GAP`_m` gives (N1) and (N2) (Proposition 9.66.7, part 3) and kind (K1) (Theorem 9.77.2). Conversely, Theorem 9.66.6, part 3, gives M on each pair of kind (K1). -/
theorem propertyMClassOG_iff :
    (∀ m, PropertyMClassOG.{u} p m) ↔
      ClassONOneCl.{u} p ∧ ClassONTwo.{u} p ∧ ∀ m, KindOneClassOG.{u} p m := by
  refine ⟨fun h => ⟨classONOneCl_of_propertyMClassOG h,
    (classONOne_and_classONTwo_of_propertyMClassOG h).2,
    fun m hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV x hG =>
      T5FullGoodRing.isKindOne_of_isClassOG_of_hasPropertyM hp hW hk hV hG
        (h m hp k F Ω V W hW hk hV x hG)⟩, fun ⟨h1, h2, hK⟩ => ?_⟩
  intro m hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV x hG
  exact hasPropertyM_of_isKindOne h1 h2 hp hW hk hV hG (hK m hp k F Ω V W hW hk hV x hG)

end Corollary

end T5KindOneM

end Singularity
