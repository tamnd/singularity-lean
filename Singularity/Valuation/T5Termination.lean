/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Descent
import Singularity.Valuation.T5SettingSDescent

/-!
# The termination of the algebraic type from the second level exchange

This file is a step to Target T5 of the milestone S13 (issue #678), box H8 of Part T5-HR. It proves reductions between the named hypotheses of `Singularity/Valuation/T5Assembly.lean`, from the research note H8. It proves no named hypothesis.

* Lemma H8.2 (goodness over `B` and over `h(B)`). In rank one, an element is dense or of transcendental type over a subfield `B` of `Ω` if and only if it is so over the henselization `h(B)` (`isGoodOver_henselization_iff`). The transcendental part is Volume 9, Lemma 3.58.5, part 2, of the handbook, in the form of `Singularity.T9ApproximationType.hasTranscendentalApproximationType_henselization_iff`.
* Proposition H8.4, part 1. In the data of Part T5-R, the approximation type of `t₂` over the henselization `N₁` of `k(x, t₁)` is algebraic if and only if it is algebraic over `k(x, t₁)` (`isAlgebraicApproximationType_henselization_iff`).
* Proposition H8.5 (SLE implies HR4). The statement SLE (`Singularity.T5Assembly.SecondLevelExchange`) gives the statement HR4 (`Singularity.T5Assembly.AlgebraicTypeTermination`). Both statements are false at `τ = 1` (handbook Theorem 9.71.8), so this implication is vacuous.
* Proposition H8.4, parts 2 and 3. A good pair of `F` that generates `F` (cell 3) gives the conclusion of HR4, so HR4 is equivalent to its restriction to the data of cell 4 (`algebraicTypeTermination_iff_cellFour`).

## Main results

* `Singularity.T5Termination.isGoodOver_henselization_iff`: Lemma H8.2.
* `Singularity.T5Termination.isAlgebraicApproximationType_henselization_iff`: Proposition H8.4, part 1.
* `Singularity.T5Termination.exists_termination_of_isExchangePair`: an exchange pair gives the conclusion of HR4.
* `Singularity.T5Termination.algebraicTypeTermination_of_secondLevelExchange`: Proposition H8.5.
* `Singularity.T5Termination.t5Hypotheses_of_secondLevelExchange` and `Singularity.T5Termination.henselianRationalSecondLevel_of_secondLevelExchange`: the main assembly with no hypothesis HR4. The second one has the false hypothesis SLE, so it is vacuous.
* `Singularity.T5Termination.exists_termination_of_isGeneratingGoodPair`: Proposition H8.4, part 2.
* `Singularity.T5Termination.algebraicTypeTermination_iff_cellFour`: Proposition H8.4, part 3.

## What is not proved

* The statement SLE, the statement HR4 on cell 4 (`AlgebraicTypeTerminationCellFour`) and Part T5-HR are not proved. The first two are false at `τ = 1`: the field `F_ex` of the handbook, Theorem 9.71.8, is a counterexample.
* Proposition H8.4, part 4, Corollary H8.7 and Proposition H8.18 of the note are not here. They use the property M of fields that the Lean data do not name (`F⁺`, the class (O2)) and Question 3.59.15 of the handbook.

## References

* Volume 9, Sections 3.57 to 3.59 and Section 9.1 of the handbook.
* The research note H8 on the hypotheses HR4 and HR5.
-/

universe u

open IntermediateField

namespace Singularity

namespace T5Termination

open T1DescentAssembly T5Bridge T5Assembly

/-! ### The approximation type under a ring isomorphism -/

section Transport

variable {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L'] [Algebra K L]
  [Algebra K' L'] {W : ValuationSubring L} {W' : ValuationSubring L'}
  {E : IntermediateField K L} {E' : IntermediateField K' L'} {t : L} {t' : L'}

/-- **No best approximation under a surjective map.** Let `f : E → E'` be a surjective ring map that keeps the order of the values `v(t - c)`. If `v(t - E)` has no smallest element in multiplicative notation, then `v(t' - E')` has no smallest element. -/
theorem forall_exists_lt_of_ringHom (f : E →+* E') (hf : Function.Surjective f)
    (hle : ∀ c c₀ : E, W'.valuation (t' - (f c : L')) ≤ W'.valuation (t' - (f c₀ : L')) ↔
      W.valuation (t - (c : L)) ≤ W.valuation (t - (c₀ : L)))
    (h : ∀ c₀ : E, ∃ c : E, W.valuation (t - (c : L)) < W.valuation (t - (c₀ : L))) :
    ∀ c₀ : E', ∃ c : E', W'.valuation (t' - (c : L')) < W'.valuation (t' - (c₀ : L')) := by
  intro c₀'
  obtain ⟨c₀, rfl⟩ := hf c₀'
  obtain ⟨c, hc⟩ := h c₀
  refine ⟨f c, ?_⟩
  rw [← not_le, hle, not_le]
  exact hc

/-- **The algebraic type under a surjective map.** Let `f : E → E'` be a surjective ring map that keeps the order of the values `v(t - c)` and the equality of the values of the elements. If the approximation type of `t` over `E` is algebraic, then the approximation type of `t'` over `E'` is algebraic. -/
theorem isAlgebraicApproximationType_of_ringHom (f : E →+* E') (hf : Function.Surjective f)
    (hle : ∀ c c₀ : E, W'.valuation (t' - (f c : L')) ≤ W'.valuation (t' - (f c₀ : L')) ↔
      W.valuation (t - (c : L)) ≤ W.valuation (t - (c₀ : L)))
    (heq : ∀ a b : E, W'.valuation (f a : L') = W'.valuation (f b : L') ↔
      W.valuation (a : L) = W.valuation (b : L))
    (h : IsAlgebraicApproximationType W E t) : IsAlgebraicApproximationType W' E' t' := by
  obtain ⟨h1, P, hP⟩ := h
  refine ⟨forall_exists_lt_of_ringHom f hf hle h1, P.map f, fun c₀' => ?_⟩
  obtain ⟨c₀, rfl⟩ := hf c₀'
  obtain ⟨c, c', hc, hc', hne⟩ := hP c₀
  refine ⟨f c, f c', (hle c c₀).2 hc, (hle c' c₀).2 hc', ?_⟩
  simp only [Polynomial.eval_map, Polynomial.eval₂_hom]
  exact fun h => hne ((heq _ _).1 h)

/-- **The algebraic type under a ring isomorphism.** Let `φ : E ≃ E'` keep the order of the values `v(t - c)` and the equality of the values of the elements. Then the approximation type of `t` over `E` is algebraic if and only if the approximation type of `t'` over `E'` is algebraic. -/
theorem isAlgebraicApproximationType_iff_of_ringEquiv (φ : E ≃+* E')
    (hle : ∀ c c₀ : E, W'.valuation (t' - (φ c : L')) ≤ W'.valuation (t' - (φ c₀ : L')) ↔
      W.valuation (t - (c : L)) ≤ W.valuation (t - (c₀ : L)))
    (heq : ∀ a b : E, W'.valuation (φ a : L') = W'.valuation (φ b : L') ↔
      W.valuation (a : L) = W.valuation (b : L)) :
    IsAlgebraicApproximationType W E t ↔ IsAlgebraicApproximationType W' E' t' := by
  refine ⟨isAlgebraicApproximationType_of_ringHom φ.toRingHom φ.surjective hle heq,
    isAlgebraicApproximationType_of_ringHom φ.symm.toRingHom φ.symm.surjective
      (fun c c₀ => ?_) (fun a b => ?_)⟩
  · have h := hle (φ.symm c) (φ.symm c₀)
    simp only [RingEquiv.apply_symm_apply] at h
    exact h.symm
  · have h := heq (φ.symm a) (φ.symm b)
    simp only [RingEquiv.apply_symm_apply] at h
    exact h.symm

/-- **The transcendental type under a ring isomorphism.** Let `φ : E ≃ E'` keep the order of the values `v(t - c)` and the equality of the values of the elements. Then the approximation type of `t` over `E` is transcendental if and only if the approximation type of `t'` over `E'` is transcendental. -/
theorem hasTranscendentalApproximationType_iff_of_ringEquiv (φ : E ≃+* E')
    (hle : ∀ c c₀ : E, W'.valuation (t' - (φ c : L')) ≤ W'.valuation (t' - (φ c₀ : L')) ↔
      W.valuation (t - (c : L)) ≤ W.valuation (t - (c₀ : L)))
    (heq : ∀ a b : E, W'.valuation (φ a : L') = W'.valuation (φ b : L') ↔
      W.valuation (a : L) = W.valuation (b : L)) :
    HasTranscendentalApproximationType W E t ↔ HasTranscendentalApproximationType W' E' t' := by
  unfold HasTranscendentalApproximationType
  refine and_congr ⟨forall_exists_lt_of_ringHom φ.toRingHom φ.surjective hle, fun h c₀ => ?_⟩
    (not_congr (isAlgebraicApproximationType_iff_of_ringEquiv φ hle heq))
  obtain ⟨c', hc'⟩ := h (φ c₀)
  obtain ⟨c, rfl⟩ := φ.surjective c'
  refine ⟨c, ?_⟩
  rw [← not_le, ← hle, not_le]
  exact hc'

end Transport

/-! ### The same subfield over two base fields -/

section Congr

variable {K K' Ω : Type*} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω]
  {W : ValuationSubring Ω}

/-- **The transcendental type depends only on the subfield.** If `E` and `E'` have the same elements, then the approximation type of `t` over `E` is transcendental if and only if it is transcendental over `E'`. The base fields of `E` and `E'` can be different. -/
theorem hasTranscendentalApproximationType_congr {E : IntermediateField K Ω}
    {E' : IntermediateField K' Ω} (h : ∀ z, z ∈ E ↔ z ∈ E') (t : Ω) :
    HasTranscendentalApproximationType W E t ↔ HasTranscendentalApproximationType W E' t :=
  hasTranscendentalApproximationType_iff_of_ringEquiv
    { toFun := fun z => ⟨z, (h z).1 z.2⟩
      invFun := fun z => ⟨z, (h z).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

end Congr

/-! ### The approximation type under a map of valued fields -/

section Map

variable {k A B : Type*} [Field k] [Field A] [Algebra k A] [Field B] [Algebra k B]
  {VA : ValuationSubring A} {VB : ValuationSubring B} {f : A →ₐ[k] B}

/-- The isomorphism `E → f(E)` keeps the order of the values `v(a - c)`. -/
theorem valuation_sub_equivMap_le_iff (hf : VB.comap (f : A →+* B) = VA)
    {E : IntermediateField k A} (a : A) (c c₀ : E) :
    VB.valuation (f a - ((IntermediateField.equivMap E f c : E.map f) : B)) ≤
        VB.valuation (f a - ((IntermediateField.equivMap E f c₀ : E.map f) : B)) ↔
      VA.valuation (a - (c : A)) ≤ VA.valuation (a - (c₀ : A)) := by
  show VB.valuation (f a - f c) ≤ VB.valuation (f a - f c₀) ↔ _
  rw [← map_sub f a c, ← map_sub f a c₀]
  exact (valuation_le_iff_of_comap_eq hf _ _).symm

/-- **The transcendental type under a map of valued fields.** Let `VB ∩ A = VA`. The approximation type of `a` over `E` is transcendental if and only if the approximation type of `f(a)` over `f(E)` is transcendental. The map `E → f(E)` is an isomorphism that keeps the values. -/
theorem hasTranscendentalApproximationType_map_iff (hf : VB.comap (f : A →+* B) = VA)
    {E : IntermediateField k A} {a : A} :
    HasTranscendentalApproximationType VA E a ↔
      HasTranscendentalApproximationType VB (E.map f) (f a) :=
  hasTranscendentalApproximationType_iff_of_ringEquiv (IntermediateField.equivMap E f).toRingEquiv
    (valuation_sub_equivMap_le_iff hf a)
    (fun c c₀ => (valuation_eq_iff_of_comap_eq hf (c : A) c₀).symm)

/-- **No best approximation under a map of valued fields.** Let `VB ∩ A = VA`. If `v(a - E)` has no smallest element in multiplicative notation, then `v(f(a) - f(E))` has no smallest element. -/
theorem forall_exists_lt_map (hf : VB.comap (f : A →+* B) = VA) {E : IntermediateField k A}
    {a : A} (h : ∀ c₀ : E, ∃ c : E, VA.valuation (a - (c : A)) < VA.valuation (a - (c₀ : A))) :
    ∀ c₀ : E.map f, ∃ c : E.map f, VB.valuation (f a - (c : B)) < VB.valuation (f a - (c₀ : B)) :=
  forall_exists_lt_of_ringHom (IntermediateField.equivMap E f).toRingEquiv.toRingHom
    (IntermediateField.equivMap E f).surjective (valuation_sub_equivMap_le_iff hf a) h

end Map

section MapAlgebraic

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] [Algebra.IsAlgebraic F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω}

/-- **A dense element stays dense in an algebraic extension.** Let `Ω/F` be algebraic with `W ∩ F = V`. If the distance of `a` from `E` is infinite, then the distance of `a` from the image of `E` in `Ω` is infinite. The values of `F` are coinitial in the values of `Ω`. -/
theorem not_hasFiniteDistance_map (hW : W.comap (algebraMap F Ω) = V) {E : IntermediateField k F}
    {a : F} (h : ¬ HasFiniteDistance V E a) :
    ¬ HasFiniteDistance W (E.map (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω a) := by
  rintro ⟨y, hy0, hy⟩
  obtain ⟨c, hc0, hcy⟩ := T1CompleteCase.exists_valuation_algebraMap_le (K := F) W.valuation hy0
  refine h ⟨c, hc0, fun e he => ?_⟩
  have h1 := hy (algebraMap F Ω e) ((IntermediateField.mem_map _).2 ⟨e, he, rfl⟩)
  rw [← map_sub] at h1
  exact (valuation_le_iff_of_comap_eq hW c (a - e)).2 (hcy.trans h1)

/-- **A good element stays good in an algebraic extension.** Let `Ω/F` be algebraic with `W ∩ F = V`. If `a` is dense or of transcendental type over `E`, then the image of `a` is dense or of transcendental type over the image of `E`. -/
theorem isGoodOver_map (hW : W.comap (algebraMap F Ω) = V) {E : IntermediateField k F} {a : F}
    (h : IsGoodOver V E a) :
    IsGoodOver W (E.map (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω a) :=
  h.imp (not_hasFiniteDistance_map hW) (hasTranscendentalApproximationType_map_iff hW).1

end MapAlgebraic

/-! ### Lemma H8.2: goodness over `B` and over `h(B)` -/

section Henselization

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra F Ω]
  [Algebra.IsAlgebraic F Ω] {W : ValuationSubring Ω}

omit [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] in
/-- The henselization `h(B)` of `B` for `W.valuation` is the henselization of `B` for `W`. -/
theorem mem_henselization_iff {B : IntermediateField k Ω} {z : Ω} :
    z ∈ henselization W.valuation B ↔ z ∈ henselizationOver (F := B) W := by
  rw [henselization, IntermediateField.mem_restrictScalars,
    ValuationSubring.valuationSubring_valuation]

omit [Algebra F Ω] [Algebra.IsAlgebraic F Ω] in
/-- **The henselization is monotone.** If `A ⊆ B`, then `h(A) ⊆ h(B)`. -/
theorem henselization_mono {A B : IntermediateField k Ω} (h : A ≤ B) :
    henselization W.valuation A ≤ henselization W.valuation B :=
  (isHenselizationIn_henselization W.valuation A).le_of_isHenselianIn _
    (isHenselizationIn_henselization W.valuation B).isHenselianIn
    (h.trans (isHenselizationIn_henselization W.valuation B).le)

omit [Algebra F Ω] [Algebra.IsAlgebraic F Ω] in
/-- **A change of the generating field.** Let `N` be the henselization of `B`, let `A ⊆ N`, and let `B ⊆ h(A)`. Then `N` is the henselization of `A`. -/
theorem isHenselizationIn_of_le {A B N : IntermediateField k Ω}
    (hN : IsHenselizationIn W.valuation B N) (hA : A ≤ N) (hB : B ≤ henselization W.valuation A) :
    IsHenselizationIn W.valuation A N := by
  have hh := isHenselizationIn_henselization W.valuation A
  have heq : henselization W.valuation A = N :=
    le_antisymm (hh.le_of_isHenselianIn N hN.isHenselianIn hA)
      (hN.le_of_isHenselianIn _ hh.isHenselianIn hB)
  exact heq ▸ hh

/-- **The transcendental type over `B` and over `h(B)`** (Volume 9, Lemma 3.58.5, part 2, of the handbook). Let `Ω` be algebraically closed and algebraic over a subfield `F` on which `W` has rank one. Then the approximation type of `t` over a subfield `B` is transcendental if and only if it is transcendental over the henselization `h(B)`. -/
theorem hasTranscendentalApproximationType_henselization_iff
    (hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1) (B : IntermediateField k Ω) (t : Ω) :
    HasTranscendentalApproximationType W B t ↔
      HasTranscendentalApproximationType W (henselization W.valuation B) t :=
  (T9ApproximationType.hasTranscendentalApproximationType_henselization_iff (K := F) W hdim B
    t).trans (hasTranscendentalApproximationType_congr (fun _ => mem_henselization_iff.symm) t)

/-- **The distance from `B` and from `h(B)`.** Let `Ω` be algebraically closed and algebraic over a subfield `F` on which `W` has rank one. If the distance of `t` from `h(B)` is infinite, then the distance of `t` from `B` is infinite. The field `B` is dense in `h(B)` (Volume 9, Lemma 4.5.1, of the handbook). -/
theorem not_hasFiniteDistance_of_henselization
    (hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1) {B : IntermediateField k Ω} {t : Ω}
    (h : ¬ HasFiniteDistance W (henselization W.valuation B) t) : ¬ HasFiniteDistance W B t := by
  rintro ⟨y, hy0, hy⟩
  obtain ⟨-, hd⟩ := T9ApproximationType.mulArchimedean_and_dense (K := F) W hdim B
  refine h ⟨y, hy0, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ := hd b (mem_henselization_iff.1 hb) y hy0
  have h1 : W.valuation y ≤ W.valuation (t - (c : Ω)) := hy c c.2
  have h2 : W.valuation ((c : Ω) - b) < W.valuation (t - (c : Ω)) := by
    rw [Valuation.map_sub_swap]
    exact lt_of_lt_of_le hc h1
  have h3 : t - b = (t - (c : Ω)) + ((c : Ω) - b) := by ring
  rw [h3, Valuation.map_add_eq_of_lt_left _ h2]
  exact h1

omit [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] in
/-- If the distance of `t` from `B` is infinite, then the distance of `t` from each larger field is infinite. -/
theorem not_hasFiniteDistance_of_le {B C : IntermediateField k Ω} (hBC : B ≤ C) {t : Ω}
    (h : ¬ HasFiniteDistance W B t) : ¬ HasFiniteDistance W C t :=
  fun ⟨y, hy0, hy⟩ => h ⟨y, hy0, fun c hc => hy c (hBC hc)⟩

/-- **Lemma H8.2, the direction used here.** Let `Ω` be algebraically closed and algebraic over a subfield `F` on which `W` has rank one. If `t` is dense or of transcendental type over `B`, then `t` is dense or of transcendental type over `h(B)`. -/
theorem isGoodOver_henselization (hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1)
    {B : IntermediateField k Ω} {t : Ω} (h : IsGoodOver W B t) :
    IsGoodOver W (henselization W.valuation B) t :=
  h.imp (not_hasFiniteDistance_of_le (T5SettingS.le_henselization W B))
    (hasTranscendentalApproximationType_henselization_iff hdim B t).1

/-- **Lemma H8.2** (goodness over `B` and over `h(B)`). Let `Ω` be algebraically closed and algebraic over a subfield `F` on which `W` has rank one. Then `t` is dense or of transcendental type over `B` if and only if it is dense or of transcendental type over `h(B)`. -/
theorem isGoodOver_henselization_iff (hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1)
    (B : IntermediateField k Ω) (t : Ω) :
    IsGoodOver W B t ↔ IsGoodOver W (henselization W.valuation B) t :=
  ⟨isGoodOver_henselization hdim, fun h => h.imp (not_hasFiniteDistance_of_henselization hdim)
    (hasTranscendentalApproximationType_henselization_iff hdim B t).2⟩

end Henselization

/-! ### Proposition H8.4, part 1 -/

section Data

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The element `ι t₂` is transcendental over `k(x, t₁)`** in `Ω`. In the data of Part T5-R, the family `(x, t₁, t₂)` is algebraically independent over `k`, and so is its image in `Ω`. -/
theorem transcendental_baseIn (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) :
    Transcendental (baseIn k Ω x t₁) (algebraMap F Ω t₂) := by
  have h := (T5Bridge.algebraicIndependent hk hd).map' (f := IsScalarTower.toAlgHom k F Ω)
    (fun a b hab => (algebraMap F Ω).injective hab)
  have heq : ((IsScalarTower.toAlgHom k F Ω) ∘
      fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x) =
      fun o : Option (Option (Fin m)) =>
        o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
    funext o
    rcases o with _ | (_ | i) <;> rfl
  rw [heq] at h
  rw [T5SettingS.baseIn_eq, IntermediateField.transcendental_adjoin_iff,
    ← Option.range_elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x)]
  exact (AlgebraicIndependent.option_iff.1 h).2

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]

/-- **Proposition H8.4, part 1** (the type over `N₁` and over `E`). In the data of Part T5-R with `ringKrullDim V = 1`, the approximation type of `t₂` over the henselization `N₁` of `k(x, t₁)` in `Ω` is algebraic if and only if the approximation type of `t₂` over `E = k(x, t₁)` is algebraic. So the hypothesis of HR4 is the hypothesis of SLE.

The set of the values `v(t₂ - E)` has no smallest element (Volume 9, Lemma 9.2.2, part 1, of the handbook), and the transcendental type over `E` is the transcendental type over `N₁` (Lemma 3.58.5, part 2). -/
theorem isAlgebraicApproximationType_henselization_iff (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) :
    IsAlgebraicApproximationType W (henselization W.valuation (baseIn k Ω x t₁))
        (algebraMap F Ω t₂) ↔
      IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
  have hmap : HasTranscendentalApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ ↔
      HasTranscendentalApproximationType W (baseIn k Ω x t₁) (algebraMap F Ω t₂) :=
    hasTranscendentalApproximationType_map_iff (f := IsScalarTower.toAlgHom k F Ω) hW
  have hiff := hmap.trans (hasTranscendentalApproximationType_henselization_iff hdim
    (baseIn k Ω x t₁) (algebraMap F Ω t₂))
  refine ⟨fun hA => ?_, fun hA => ?_⟩
  · by_contra hnot
    exact (hiff.1 (hasTranscendentalApproximationType_secondLevel hd hnot)).2 hA
  · have hnT : ¬ HasTranscendentalApproximationType W
        (henselization W.valuation (baseIn k Ω x t₁)) (algebraMap F Ω t₂) :=
      fun hT => (hiff.2 hT).2 hA
    -- No best approximation over `k(x, t₁)` in `Ω`.
    have hbest : ∀ c₀ : baseIn k Ω x t₁, ∃ c : baseIn k Ω x t₁,
        W.valuation (algebraMap F Ω t₂ - (c : Ω)) < W.valuation (algebraMap F Ω t₂ - (c₀ : Ω)) :=
      forall_exists_lt_map (f := IsScalarTower.toAlgHom k F Ω) hW hA.1
    -- No best approximation over `N₁`.
    have htN : algebraMap F Ω t₂ ∉ henselizationOver (F := baseIn k Ω x t₁) W := fun h =>
      transcendental_baseIn hk hd
        (T5ExchangeBase.isAlgebraic_of_mem_henselization W (mem_henselization_iff.2 h))
    have hrange := T9ApproximationType.range_valuation_sub_henselization (K := F) W hdim
      (baseIn k Ω x t₁) htN
    have hbestN : ∀ b₀ : henselization W.valuation (baseIn k Ω x t₁),
        ∃ b : henselization W.valuation (baseIn k Ω x t₁),
          W.valuation (algebraMap F Ω t₂ - (b : Ω)) <
            W.valuation (algebraMap F Ω t₂ - (b₀ : Ω)) := by
      intro b₀
      obtain ⟨c₀, hc₀⟩ : W.valuation (algebraMap F Ω t₂ - (b₀ : Ω)) ∈
          Set.range (fun c : baseIn k Ω x t₁ => W.valuation (algebraMap F Ω t₂ - (c : Ω))) := by
        rw [hrange]
        exact ⟨⟨b₀, mem_henselization_iff.1 b₀.2⟩, rfl⟩
      obtain ⟨c, hc⟩ := hbest c₀
      refine ⟨⟨c, T5SettingS.le_henselization W _ c.2⟩, ?_⟩
      rw [← hc₀]
      exact hc
    by_contra hnA
    exact hnT ⟨hbestN, hnA⟩

end Data

/-! ### Proposition H8.5: SLE implies HR4 -/

section Exchange

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}

omit [Algebra.IsAlgebraic F Ω] in
/-- The image of an element of `F` is in the henselization `N₂` of the image of `F`. -/
theorem algebraMap_mem_henselization (z : F) :
    algebraMap F Ω z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
  T5SettingS.le_henselization W _ (AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)

/-- **An exchange pair gives the conclusion of HR4** (Proposition H8.5 of the note). In the data of Part T5-R with `ringKrullDim V = 1`, let `(u, v)` be an exchange pair. Then `N₂` is the henselization of `k(x, u, v)`. In case (a), `v` is good over `k(x, u)`, and `(t₁', t₂') = (u, v)`. In case (b), `u - v` is good over `k(x, v)`, and `(t₁', t₂') = (v, u - v)`. Lemma H8.2 moves the goodness to the henselization. -/
theorem exists_termination_of_isExchangePair (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {u : F} {v : Ω} (hpair : IsExchangePair k W x u v) :
    ∃ t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        IsHenselizationIn W.valuation
          (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
          (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
        IsGoodOver W
          (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
          t₂' := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
  obtain ⟨hvN, -, hle, hgood, -⟩ := hpair
  have hN := isHenselizationIn_henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange
  have hι : ∀ z : F, algebraMap F Ω z ∈
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    fun z => algebraMap_mem_henselization z
  have hX : ∀ y ∈ Set.range (algebraMap F Ω ∘ x),
      y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    rintro _ ⟨i, rfl⟩
    exact hι (x i)
  rcases hgood with hg | hg
  · rw [T5SettingS.baseIn_eq] at hg
    refine ⟨algebraMap F Ω u, hι u, v, hvN, isHenselizationIn_of_le hN ?_ (hle.trans
      (henselization_mono ?_)), isGoodOver_henselization hdim hg⟩
    · rw [adjoin_le_iff]
      rintro z (rfl | rfl | hz)
      exacts [hvN, hι u, hX z hz]
    · rw [T5SettingS.baseIn_eq]
      refine sup_le (adjoin.mono k _ _ (Set.subset_insert _ _)) ?_
      rw [adjoin_le_iff, Set.singleton_subset_iff]
      exact subset_adjoin k _ (Set.mem_insert _ _)
  · refine ⟨v, hvN, algebraMap F Ω u - v, sub_mem (hι u) hvN, isHenselizationIn_of_le hN ?_
      (hle.trans (henselization_mono ?_)), isGoodOver_henselization hdim hg⟩
    · rw [adjoin_le_iff]
      rintro z (rfl | rfl | hz)
      exacts [sub_mem (hι u) hvN, hvN, hX z hz]
    · rw [T5SettingS.baseIn_eq]
      have hv : v ∈ adjoin k (insert (algebraMap F Ω u - v)
          (insert v (Set.range (algebraMap F Ω ∘ x)))) :=
        subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      refine sup_le ?_ ?_
      · rw [adjoin_le_iff]
        rintro z (rfl | hz)
        · have h1 : algebraMap F Ω u - v ∈ adjoin k (insert (algebraMap F Ω u - v)
              (insert v (Set.range (algebraMap F Ω ∘ x)))) :=
            subset_adjoin k _ (Set.mem_insert _ _)
          simpa using add_mem h1 hv
        · exact subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
      · rw [adjoin_le_iff, Set.singleton_subset_iff]
        exact hv

end Exchange

section Main

variable {p : ℕ}

/-- **Proposition H8.5** (SLE implies HR4). The statement SLE (`Singularity.T5Assembly.SecondLevelExchange`) gives the statement HR4 (`Singularity.T5Assembly.AlgebraicTypeTermination`). The hypothesis of HR4 over `N₁` is the hypothesis of SLE over `k(x, t₁)` (Proposition H8.4, part 1), and an exchange pair gives the conclusion of HR4 (`exists_termination_of_isExchangePair`). This is not a proof of HR4: the statement SLE is not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). -/
theorem algebraicTypeTermination_of_secondLevelExchange (hE : SecondLevelExchange.{u} p) :
    AlgebraicTypeTermination.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam ha
  obtain ⟨u, v, hpair⟩ := hE hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam
    ((isAlgebraicApproximationType_henselization_iff hW hk hV hd).1 ha)
  exact exists_termination_of_isExchangePair hW hV hpair

/-- **The hypotheses of Target T5 with no hypothesis HR4.** The hypotheses of the descent are proved (`Singularity.T5Descent.t5DescentHypotheses_holds`). So the approximate Frobenius grading and the purely inseparable step give `Singularity.T5Assembly.T5Hypotheses p`.

The theorem had the hypotheses SLE and the skeleton, for the fields `exchange`, `termination` and `skeleton` of `T5Hypotheses p`. These fields are removed, because SLE and HR4 are false (handbook Theorem 9.71.8). The name stays, because the handbook cites it. -/
theorem t5Hypotheses_of_secondLevelExchange (hG : ApproximateFrobeniusGrading.{u} p)
    (hI : PurelyInseparableSecondLevel.{u} p) : T5Hypotheses.{u} p :=
  { T5Descent.t5DescentHypotheses_holds p with
    grading := hG
    inseparable := hI }

/-- **The open hypotheses of Target T5 with no hypothesis HR4.** The form of `t5Hypotheses_of_secondLevelExchange` for `Singularity.T5AssemblyDischarged.T5OpenHypotheses p`. -/
theorem t5OpenHypotheses_of_secondLevelExchange (hG : ApproximateFrobeniusGrading.{u} p)
    (hI : PurelyInseparableSecondLevel.{u} p) : T5AssemblyDischarged.T5OpenHypotheses.{u} p :=
  { T5Descent.t5DescentOpenHypotheses_holds p with
    grading := hG
    inseparable := hI }

/-- **The statement T5-HR with no hypothesis HR4** (box A4 of the plan in a conditional form). The main assembly `Singularity.T5Assembly.henselianRationalSecondLevel_of_hypotheses` with HR4 from Proposition H8.5. SLE, the approximate Frobenius grading, the purely inseparable step and the skeleton give `HenselianRationalSecondLevel p`. This is not a proof of T5-HR: the hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `Singularity.T5FrobeniusGrading.henselianRationalSecondLevel_of_hypotheses`. -/
theorem henselianRationalSecondLevel_of_secondLevelExchange (hE : SecondLevelExchange.{u} p)
    (hG : ApproximateFrobeniusGrading.{u} p) (hI : PurelyInseparableSecondLevel.{u} p)
    (hS : HenselianSkeleton.{u} p) : HenselianRationalSecondLevel.{u} p :=
  henselianRationalSecondLevel_of_hypotheses (t5Hypotheses_of_secondLevelExchange hG hI)
    (algebraicTypeTermination_of_secondLevelExchange hE) hS

end Main

/-! ### Proposition H8.4, parts 2 and 3: HR4 has content only on cell 4 -/

section Cells

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}

variable (k) in
/-- **A good pair that generates `F`** (Volume 9, Section 9.1, the paragraphs after the table, of the handbook). The pair `(u, v)` of elements of `F` is good if `v` is transcendental over `k(x, u)` and dense or of transcendental type over `k(x, u)`. It generates `F` if `F = k(x, u, v)`. The data of Part T5-R with `λ₁ < ∞` and `t₂` of algebraic type are in cell 3 if a good pair generates `F`, and in cell 4 if not. -/
def IsGeneratingGoodPair (V : ValuationSubring F) (x : Fin m → F) (u v : F) : Prop :=
  Transcendental (adjoin k (insert u (Set.range x))) v ∧
    IsGoodOver V (adjoin k (insert u (Set.range x))) v ∧
    adjoin k (insert v (insert u (Set.range x))) = ⊤

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] {x : Fin m → F}

/-- **Proposition H8.4, part 2** (cell 3 gives HR4). Let `ringKrullDim V = 1` and let `(u, v)` be a good pair that generates `F`. Then `N₂` is the henselization of `k(x, u, v)`, and `v` is good over the henselization of `k(x, u)` (Lemma H8.2). So the conclusion of HR4 holds with `(t₁', t₂') = (u, v)`. -/
theorem exists_termination_of_isGeneratingGoodPair (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {u v : F} (h : IsGeneratingGoodPair k V x u v) :
    ∃ t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        IsHenselizationIn W.valuation
          (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
          (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
        IsGoodOver W
          (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
          t₂' := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
  obtain ⟨-, hg, htop⟩ := h
  refine ⟨algebraMap F Ω u, algebraMap_mem_henselization u, algebraMap F Ω v,
    algebraMap_mem_henselization v, ?_, ?_⟩
  · have heq : adjoin k (insert (algebraMap F Ω v) (insert (algebraMap F Ω u)
        (Set.range (algebraMap F Ω ∘ x)))) = (IsScalarTower.toAlgHom k F Ω).fieldRange := by
      rw [AlgHom.fieldRange_eq_map, ← htop, adjoin_map, Set.image_insert_eq, Set.image_insert_eq,
        ← Set.range_comp]
      rfl
    rw [heq]
    exact isHenselizationIn_henselization _ _
  · have hg' : IsGoodOver W (baseIn k Ω x u) (algebraMap F Ω v) := isGoodOver_map hW hg
    rw [T5SettingS.baseIn_eq] at hg'
    exact isGoodOver_henselization hdim hg'

end Cells

section CellFour

variable {p : ℕ}

/-- **The statement HR4 on cell 4** (the statement (G) of Proposition H8.4, part 3). In the data of Part T5-R with `λ₁ < ∞`, with `t₂` of algebraic type over `k(x, t₁)`, and with no good pair that generates `F` (cell 4), there are `t₁', t₂' ∈ N₂` such that `N₂` is the henselization of `k(x, t₁', t₂')` and `t₂'` is dense or of transcendental type over the henselization of `k(x, t₁')`.

This is a definition of a proposition, not an axiom. It is false. It fails at `τ = 1`: the field `F_ex` of the handbook, Theorem 9.71.8 (Section 9.79 of the handbook, in preparation), is a counterexample. So each result that takes `AlgebraicTypeTerminationCellFour p` as a hypothesis is vacuous. The live forms are `Singularity.T5HenselDescent.AlgebraicTypeTerminationTauTwo` (the case `τ = 2`) and `Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne` (the fields of the class (O) with `τ = 1`). -/
def AlgebraicTypeTerminationCellFour (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
        (∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) →
          ∃ t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
            ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
              IsHenselizationIn W.valuation
                (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
                (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
              IsGoodOver W
                (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
                t₂'

/-- **Proposition H8.4, part 3** (HR4 is a statement about cell 4). The statement HR4 holds if and only if it holds on cell 4. The hypothesis of HR4 is the algebraic type over `k(x, t₁)` (part 1), that is, cell 3 or cell 4, and cell 3 gives the conclusion of HR4 (part 2). -/
theorem algebraicTypeTermination_iff_cellFour :
    AlgebraicTypeTermination.{u} p ↔ AlgebraicTypeTerminationCellFour.{u} p := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam ha _
    exact h hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam
      ((isAlgebraicApproximationType_henselization_iff hW hk hV hd).2 ha)
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam ha
    by_cases hg : ∃ u v : F, IsGeneratingGoodPair k V x u v
    · obtain ⟨u, v, huv⟩ := hg
      exact exists_termination_of_isGeneratingGoodPair hW hV huv
    · exact h hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam
        ((isAlgebraicApproximationType_henselization_iff hW hk hV hd).1 ha)
        (fun u v huv => hg ⟨u, v, huv⟩)

end CellFour

end T5Termination

end Singularity
