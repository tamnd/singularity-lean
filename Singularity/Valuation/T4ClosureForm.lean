/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T4HenselianRational
import Singularity.Valuation.T4RationalField
import Singularity.Valuation.T4CompletionPrinciple
import Singularity.Valuation.T4Perturbation

/-!
# Target T4 in the closure form

This file is a step to Target T4 of the milestone S12 (issue #676), the complete case over the first level. It is the box A4 of issue #676, and the closure form of Level 0. It states Target T4 in the completion form of Volume 9, Theorem 8.1.2 of the handbook, where `t₁` lies in a valued field `Ω` over `F` and not in `F`. It proves that this form and the form of Volume 9, Corollary 8.1.3 (`t₁ ∈ F`) are equivalent, as in Remark 8.1.4. It proves the henselian rationality in the closure form, and it proves the closure form with the conclusions M and local uniformization from the named statement `Singularity.T4Assembly.RationalFieldM`.

Let `Ω` be a field over `F` with a valuation ring `W` such that `W ∩ F = V`, and let `t₁ ∈ Ω`. The handbook takes `Ω = F̂`, the completion of `F`. The data of the closure form are these (`Singularity.T4ClosureForm.IsCompleteOverFirstLevelIn`):

* the values of `x` are linearly independent over `ℚ`,
* `k(x, t₁) ⊆ Ω` is immediate over `k(x)`,
* `F` lies in the closure of `k(x, t₁)` in `Ω`,
* `t₁` lies in the closure of `F` in `Ω`.

In the completion `F̂` the last condition holds for each `t₁`.

## The proof

1. **From the closure form to the form with `t₁ ∈ F`.** Take `Ω = F`, `W = V` (`isCompleteOverFirstLevelIn_self`).
2. **The closure of `F`.** Let `M` be the closure of `F` in `Ω`, with the valuation ring `W ∩ M` (`closureField`, `closureValuation`). Each nonzero element of `M` has the value of an element of `F` (`exists_closureValuation_eq`). So the value group of `M` is archimedean, and `M` has rank one (`ringKrullDim_closureValuation`). The field `M` contains `t₁`, and `(M, x, t₁)` has the data of Target T4 with `t₁ ∈ M` (`isCompleteOverFirstLevel_closure`).
3. **The perturbation in `Ω`.** The perturbation of Lemmas 3.57.3 and 3.57.4 (Volume 9, Theorem 8.7.3) for `t₁ ∈ M` (`Singularity.T4Perturbation.exists_valuation_sub_lt_of_near`) gives the perturbation for `t₁ ∈ Ω` (`perturbationInClosureExt_holds`).
4. **From the form with `t₁ ∈ F` to the closure form.** Let the distance of `t₁` from `k(x)` be finite with a witness `y₀ ∈ F`. Take `a ∈ F` with `v(t₁ - a) < v y₀`. By the perturbation, `t₁` is a limit of elements of `k(x, a)`. So `k(x, a)` is dense in `F`, and `F` is immediate over `k(x)`. Thus `(F, x, a)` has the data of Target T4 with `a ∈ F`. If there is no witness in `F`, then `t₁` is a limit of elements of `k(x)`, and `(F, x, 0)` has the data (`exists_isCompleteOverFirstLevel`). This is Remark 8.1.4, with `a` in place of `z`. The condition `z ∉ F^p(x)` is not necessary here.

## Main definitions

* `Singularity.T4ClosureForm.IsCompleteOverFirstLevelIn`: the data of the closure form.
* `Singularity.T4ClosureForm.PropertyMCompleteFirstLevelClosure`, `Singularity.T4ClosureForm.LocalUniformizationCompleteFirstLevelClosure` and `Singularity.T4ClosureForm.HenselianRationalCompleteFirstLevelClosure`: Target T4 in the closure form, with the conclusions M, local uniformization and the henselian rationality.
* `Singularity.T4ClosureForm.PerturbationInClosureExt`: the perturbation for `t₁ ∈ Ω`.

## Main results

* `Singularity.T4ClosureForm.propertyMCompleteFirstLevel_of_closure`, `Singularity.T4ClosureForm.localUniformizationCompleteFirstLevel_of_closure` and `Singularity.T4ClosureForm.henselianRationalCompleteFirstLevel_of_closure`: the closure form gives the form with `t₁ ∈ F`.
* `Singularity.T4ClosureForm.exists_isCompleteOverFirstLevel`: the data of the closure form give the data of Target T4 for some `a ∈ F`, if `PerturbationInClosureExt` holds.
* `Singularity.T4ClosureForm.propertyMCompleteFirstLevelClosure_of_perturbation`, `Singularity.T4ClosureForm.localUniformizationCompleteFirstLevelClosure_of_perturbation` and `Singularity.T4ClosureForm.henselianRationalCompleteFirstLevelClosure_of_perturbation`: the form with `t₁ ∈ F` gives the closure form, if `PerturbationInClosureExt` holds.
* `Singularity.T4ClosureForm.perturbationInClosureExt_holds`: the perturbation for `t₁ ∈ Ω` holds.
* `Singularity.T4ClosureForm.propertyMCompleteFirstLevelClosure_iff`, `Singularity.T4ClosureForm.localUniformizationCompleteFirstLevelClosure_iff` and `Singularity.T4ClosureForm.henselianRationalCompleteFirstLevelClosure_iff`: the two forms are equivalent.
* `Singularity.T4ClosureForm.henselianRationalCompleteFirstLevelClosure_holds`: the henselian rationality in the closure form holds.
* `Singularity.T4ClosureForm.propertyMCompleteFirstLevelClosure_of_rationalFieldM` and `Singularity.T4ClosureForm.localUniformizationCompleteFirstLevelClosure_of_rationalFieldM`: Target T4 in the closure form from `Singularity.T4Assembly.RationalFieldM`.

## What is not proved

* The file does not prove `Singularity.T4Assembly.RationalFieldM`. `Singularity/Valuation/T4Final.lean` proves it, and it proves `PropertyMCompleteFirstLevelClosure` and `LocalUniformizationCompleteFirstLevelClosure` with no hypothesis.

## References

* Volume 9, Section 8.1 of the handbook (Definition 8.1.1, Theorem 8.1.2, Corollary 8.1.3 and Remark 8.1.4).
* Volume 9, Section 8.7 of the handbook (Theorem 8.7.3 and Corollary 8.7.5).
* Volume 9, Section 3.57 of the handbook (Lemmas 3.57.3 and 3.57.4, Theorem 3.57.5 and Corollary 3.57.6).
* Volume 3, Section 1.2 of the handbook (Corollary 1.2.4 and Lemma 1.2.6).
-/

open IntermediateField Singularity.T1DescentAssembly

universe u

namespace Singularity

namespace T4ClosureForm

/-! ### The data of the closure form -/

section Data

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **The data of Target T4 in the closure form** (Volume 9, Definition 8.1.1 of the handbook). Let `Ω` be a field over `F` with a valuation ring `W`, and let `t₁ ∈ Ω`. The values of `x` are linearly independent over `ℚ`, and `k(x, t₁) ⊆ Ω` is immediate over `k(x)`. Each element of `F` is a limit of elements of `k(x, t₁)` in `Ω`, and `t₁` is a limit of elements of `F` in `Ω`. The statements below also ask for `W ∩ F = V`. -/
def IsCompleteOverFirstLevelIn (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ}
    (x : Fin m → F) (t₁ : Ω) : Prop :=
  IsValueIndependent V x ∧
    IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x)))
      (adjoin k (insert t₁ (Set.range (algebraMap F Ω ∘ x)))) ∧
    (∀ a : F, ∀ y : Ω, y ≠ 0 → ∃ c ∈ adjoin k (insert t₁ (Set.range (algebraMap F Ω ∘ x))),
      W.valuation (algebraMap F Ω a - c) < W.valuation y) ∧
    ∀ y : Ω, y ≠ 0 → ∃ a : F, W.valuation (t₁ - algebraMap F Ω a) < W.valuation y

end Data

/-! ### The statements -/

/-- **Target T4 in the closure form, with the conclusion M** (Volume 9, Theorem 8.1.2, part 4, of the handbook). The hypotheses are those of `Singularity.PropertyMCompleteFirstLevel`, but `t₁` lies in a field `Ω` over `F` with a valuation ring `W` such that `W ∩ F = V`, and `IsCompleteOverFirstLevelIn` replaces `IsCompleteOverFirstLevel`. The conclusion is that `V` has the property M.

This is a definition of a proposition, not an axiom. It is equivalent to `Singularity.PropertyMCompleteFirstLevel p` (`propertyMCompleteFirstLevelClosure_iff`), and it follows from `Singularity.T4Assembly.RationalFieldM p` (`propertyMCompleteFirstLevelClosure_of_rationalFieldM`). -/
def PropertyMCompleteFirstLevelClosure (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω],
    IsFunctionField k F → ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) →
      ringKrullDim V = 1 → ∀ W : ValuationSubring Ω, W.comap (algebraMap F Ω) = V →
        ∀ (m s : ℕ) (x : Fin m → F) (t₁ : Ω), 0 < m → 1 ≤ s →
          Algebra.trdeg k F = (m + s : ℕ) → IsCompleteOverFirstLevelIn k V W x t₁ →
            HasPropertyM k V

/-- **Target T4 in the closure form, with the conclusion local uniformization** (Volume 9, Theorem 8.1.2, part 4, of the handbook). The hypotheses are those of `PropertyMCompleteFirstLevelClosure`. The conclusion is that `V` has local uniformization.

This is a definition of a proposition, not an axiom. It is equivalent to `Singularity.LocalUniformizationCompleteFirstLevel p` (`localUniformizationCompleteFirstLevelClosure_iff`), and it follows from `Singularity.T4Assembly.RationalFieldM p` (`localUniformizationCompleteFirstLevelClosure_of_rationalFieldM`). -/
def LocalUniformizationCompleteFirstLevelClosure (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω],
    IsFunctionField k F → ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) →
      ringKrullDim V = 1 → ∀ W : ValuationSubring Ω, W.comap (algebraMap F Ω) = V →
        ∀ (m s : ℕ) (x : Fin m → F) (t₁ : Ω), 0 < m → 1 ≤ s →
          Algebra.trdeg k F = (m + s : ℕ) → IsCompleteOverFirstLevelIn k V W x t₁ →
            HasLocalUniformization k V

/-- **Target T4 in the closure form, with the conclusion of the henselian rationality** (Volume 9, Theorem 8.1.2, part 3, of the handbook). The hypotheses are those of `PropertyMCompleteFirstLevelClosure`, with `t₁` in a field `Ω` over `F`. Let `Ω'` be an algebraically closed field over `F` with a valuation ring `W'` such that `W' ∩ F = V`. Then there is a `p`-basis `B` of `F` such that `F` lies in the henselization of `k(B)` in `Ω'`.

The field `Ω` of the data and the field `Ω'` of the henselization are two fields. The data of the closure form ask for limits in `Ω`, and these limits need not exist in a large field `Ω'`. This is a definition of a proposition, not an axiom. It is equivalent to `Singularity.T4Assembly.HenselianRationalCompleteFirstLevel p` (`henselianRationalCompleteFirstLevelClosure_iff`), and it holds (`henselianRationalCompleteFirstLevelClosure_holds`). -/
def HenselianRationalCompleteFirstLevelClosure (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω Ω' : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    [Field Ω'] [IsAlgClosed Ω'] [Algebra F Ω'] [Algebra k Ω'] [IsScalarTower k F Ω'],
    IsFunctionField k F → ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) →
      ringKrullDim V = 1 → ∀ W : ValuationSubring Ω, W.comap (algebraMap F Ω) = V →
        ∀ W' : ValuationSubring Ω', W'.comap (algebraMap F Ω') = V →
          ∀ (m s : ℕ) (x : Fin m → F) (t₁ : Ω), 0 < m → 1 ≤ s →
            Algebra.trdeg k F = (m + s : ℕ) → IsCompleteOverFirstLevelIn k V W x t₁ →
              ∃ B : Finset F, Singularity.Algebra.IsPBasis k p B ∧ ∀ a : F,
                algebraMap F Ω' a ∈ henselization W'.valuation
                  (IntermediateField.adjoin k (algebraMap F Ω' '' (B : Set F)))

/-- **The perturbation for `t₁` in a field over `F`** (Volume 9, Theorem 8.7.3 of the handbook, and Lemmas 3.57.3 and 3.57.4). Let `(Ω, W, x, t₁)` be the data of the closure form. Let the distance of `t₁` from `K₀ = k(x)` be finite with a witness `y₀ ∈ F`: `v y₀ ≤ v(t₁ - c)` for each `c ∈ K₀`. Let `z ∈ F` with `v(z - t₁) < v y₀`. Then `t₁` is a limit of elements of `k(x, z)` at the values of `F`: for each `y ∈ F` with `y ≠ 0` there is `c ∈ k(x, z)` with `v(t₁ - c) < v y`.

The witness and the bounds are elements of `F`, because `Ω` can have more values than `F`. This is a definition of a proposition, not an axiom. It holds (`perturbationInClosureExt_holds`). -/
def PerturbationInClosureExt (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ W : ValuationSubring Ω, W.comap (algebraMap F Ω) = V →
        ∀ (m : ℕ) (x : Fin m → F) (t₁ : Ω), IsCompleteOverFirstLevelIn k V W x t₁ →
          ∀ y₀ : F, y₀ ≠ 0 →
            (∀ c ∈ adjoin k (Set.range (algebraMap F Ω ∘ x)),
              W.valuation (algebraMap F Ω y₀) ≤ W.valuation (t₁ - c)) →
            ∀ z : F, W.valuation (algebraMap F Ω z - t₁) < W.valuation (algebraMap F Ω y₀) →
              ∀ y : F, y ≠ 0 → ∃ c ∈ adjoin k (insert (algebraMap F Ω z)
                (Set.range (algebraMap F Ω ∘ x))),
                W.valuation (t₁ - c) < W.valuation (algebraMap F Ω y)

/-! ### The closure form gives the form with `t₁ ∈ F` -/

section Self

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}
  {x : Fin m → F} {t₁ : F}

/-- The restriction of `V` to `F` along the identity is `V`. -/
theorem comap_algebraMap_self (V : ValuationSubring F) : V.comap (algebraMap F F) = V :=
  ValuationSubring.ext _ _ fun _ => Iff.rfl

/-- **The data with `t₁ ∈ F` are data of the closure form** (Volume 9, proof of Corollary 8.1.3 of the handbook), with `Ω = F` and `W = V`. -/
theorem isCompleteOverFirstLevelIn_self (hT : IsCompleteOverFirstLevel k V x t₁) :
    IsCompleteOverFirstLevelIn k V V x t₁ :=
  ⟨hT.1, hT.2.1, hT.2.2, fun y hy => ⟨t₁, by
    show V.valuation (t₁ - t₁) < V.valuation y
    rw [sub_self, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)⟩⟩

end Self

variable {p : ℕ}

/-- **The closure form with the conclusion M gives the form with `t₁ ∈ F`** (Volume 9, Corollary 8.1.3 of the handbook). Take `Ω = F` and `W = V`. -/
theorem propertyMCompleteFirstLevel_of_closure (h : PropertyMCompleteFirstLevelClosure.{u} p) :
    PropertyMCompleteFirstLevel.{u} p := by
  intro hp k F _ _ _ _ _ hF V hk hV m s x t₁ hm hs htr hT
  exact h hp k F F hF V hk hV V (comap_algebraMap_self V) m s x t₁ hm hs htr
    (isCompleteOverFirstLevelIn_self hT)

/-- **The closure form with the conclusion local uniformization gives the form with `t₁ ∈ F`** (Volume 9, Corollary 8.1.3 of the handbook). Take `Ω = F` and `W = V`. -/
theorem localUniformizationCompleteFirstLevel_of_closure
    (h : LocalUniformizationCompleteFirstLevelClosure.{u} p) :
    LocalUniformizationCompleteFirstLevel.{u} p := by
  intro hp k F _ _ _ _ _ hF V hk hV m s x t₁ hm hs htr hT
  exact h hp k F F hF V hk hV V (comap_algebraMap_self V) m s x t₁ hm hs htr
    (isCompleteOverFirstLevelIn_self hT)

/-- **The closure form of the henselian rationality gives the form with `t₁ ∈ F`** (Volume 9, Corollary 8.1.3 of the handbook). Take `Ω = F` and `W = V` for the data. -/
theorem henselianRationalCompleteFirstLevel_of_closure
    (h : HenselianRationalCompleteFirstLevelClosure.{u} p) :
    T4Assembly.HenselianRationalCompleteFirstLevel.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ hF V hk hV W hW m s x t₁ hm hs htr hT
  exact h hp k F F Ω hF V hk hV V (comap_algebraMap_self V) W hW m s x t₁ hm hs htr
    (isCompleteOverFirstLevelIn_self hT)

/-! ### Maps of valued fields -/

section Map

variable {k A B : Type*} [Field k] [Field A] [Algebra k A] [Field B] [Algebra k B]
  {VA : ValuationSubring A} {VB : ValuationSubring B} {f : A →ₐ[k] B}

/-- The image of `k(x)` under a map of fields over `k` is `k(f(x))`. -/
theorem map_adjoin_range (f : A →ₐ[k] B) {m : ℕ} (x : Fin m → A) :
    (adjoin k (Set.range x)).map f = adjoin k (Set.range (f ∘ x)) := by
  rw [adjoin_map, Set.range_comp]

/-- The image of `k(x, t)` under a map of fields over `k` is `k(f(x), f(t))`. -/
theorem map_adjoin_insert (f : A →ₐ[k] B) (t : A) {m : ℕ} (x : Fin m → A) :
    (adjoin k (insert t (Set.range x))).map f = adjoin k (insert (f t) (Set.range (f ∘ x))) := by
  rw [adjoin_map, Set.image_insert_eq, Set.range_comp]

/-- **The values of `x` stay independent under a map of valued fields.** Let `VB ∩ A = VA`. If the values of `x` are linearly independent over `ℚ` for `VA`, then the values of `f(x)` are linearly independent over `ℚ` for `VB`. -/
theorem isValueIndependent_comp (hf : VB.comap (f : A →+* B) = VA) {m : ℕ} {x : Fin m → A}
    (hx : IsValueIndependent VA x) : IsValueIndependent VB (f ∘ x) := by
  refine ⟨fun i => (map_ne_zero f).2 (hx.1 i), fun n hn => hx.2 n ?_⟩
  have h : ∏ i, (f ∘ x) i ^ n i = f (∏ i, x i ^ n i) := by
    simp only [Function.comp_apply, map_prod, map_zpow₀]
  rw [h] at hn
  exact (valuation_eq_one_iff_of_comap_eq hf _).2 hn

/-- **An immediate extension under a map of valued fields.** Let `VB ∩ A = VA`. Then `f(L)/f(K)` is immediate for `VB` if and only if `L/K` is immediate for `VA`. -/
theorem isImmediateOver_map_iff (hf : VB.comap (f : A →+* B) = VA) (K L : IntermediateField k A) :
    IsImmediateOver VB (K.map f) (L.map f) ↔ IsImmediateOver VA K L := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
    · obtain ⟨_, ⟨c, hc, rfl⟩, hzc⟩ := h1 (f z) ⟨z, hz, rfl⟩
      exact ⟨c, hc, (valuation_eq_iff_of_comap_eq hf z c).2 hzc⟩
    · obtain ⟨_, ⟨c, hc, rfl⟩, hzc⟩ :=
        h2 (f z) ⟨z, hz, rfl⟩ ((valuation_eq_one_iff_of_comap_eq hf z).1 hz1)
      refine ⟨c, hc, ?_⟩
      have h := (valuation_lt_iff_of_comap_eq hf (z - c) 1).2 (by rwa [map_sub, map_one, map_one])
      rwa [map_one] at h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨c, hc, hzc⟩ := h1 z hz
      exact ⟨f c, ⟨c, hc, rfl⟩, (valuation_eq_iff_of_comap_eq hf z c).1 hzc⟩
    · rintro _ ⟨z, hz, rfl⟩ hz1
      obtain ⟨c, hc, hzc⟩ := h2 z hz ((valuation_eq_one_iff_of_comap_eq hf z).2 hz1)
      refine ⟨f c, ⟨c, hc, rfl⟩, ?_⟩
      have h := (valuation_lt_iff_of_comap_eq hf (z - c) 1).1 (by rwa [map_one])
      rwa [map_sub, map_one, map_one] at h

/-- **A dense field under a map of valued fields.** Let `VB ∩ A = VA`. If for each `z` and `y ≠ 0` in `A` some `c ∈ f(E)` has `v(f z - c) < v(f y)`, then `E` is dense in `A`. -/
theorem denseSubfield_of_map (hf : VB.comap (f : A →+* B) = VA) {E : IntermediateField k A}
    (h : ∀ z y : A, y ≠ 0 → ∃ c ∈ E.map f, VB.valuation (f z - c) < VB.valuation (f y)) :
    DenseSubfield VA.valuation E.toSubfield := by
  intro z y hy
  obtain ⟨_, ⟨c, hc, rfl⟩, hzc⟩ := h z y hy
  refine ⟨c, hc, ?_⟩
  rw [valuation_lt_iff_of_comap_eq hf, map_sub]
  exact hzc

end Map

/-! ### Rank one -/

section RankOne

variable {L : Type*} [Field L]

/-- **A valuation ring of rank one.** Let some power `w(e) ^ n` be smaller than `w(y)` for each `w(e) < 1` and `y ≠ 0`, and let some `q ≠ 0` have `w(q) < 1`. Then `B` has dimension one. -/
theorem ringKrullDim_eq_one_of_forall_pow_lt (B : ValuationSubring L)
    (harch : ∀ e y : L, B.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, B.valuation e ^ n < B.valuation y)
    {q : L} (hq0 : q ≠ 0) (hq1 : B.valuation q < 1) : ringKrullDim B = 1 := by
  have := T4TaylorBound.mulArchimedean_of_forall_pow_lt B harch
  have : Nontrivial B.ValueGroupˣ := by
    refine nontrivial_of_ne (Units.mk0 (B.valuation q) ((Valuation.ne_zero_iff _).2 hq0)) 1
      fun h => ?_
    have h' := congrArg Units.val h
    rw [Units.val_mk0, Units.val_one] at h'
    exact hq1.ne h'
  exact T4RationalField.ringKrullDim_eq_one_of_mulArchimedean B

end RankOne

/-! ### The closure of `F` in `Ω` -/

section Closure

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] (W : ValuationSubring Ω)

variable (k F) in
/-- **The closure of `F` in `Ω`** (Volume 9, Definition 8.1.1 of the handbook). It is the field of the limits in `Ω` of elements of `F`. -/
noncomputable def closureField : IntermediateField k Ω :=
  T1CompleteCase.limits W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange

/-- An element of `Ω` lies in the closure of `F` if and only if it is a limit of elements of `F`. -/
theorem mem_closureField_iff {u : Ω} :
    u ∈ closureField k F W ↔
      ∀ y : Ω, y ≠ 0 → ∃ a : F, W.valuation (u - algebraMap F Ω a) < W.valuation y := by
  constructor
  · intro h y hy
    obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.1 h (W.valuation y)
      ((Valuation.ne_zero_iff _).2 hy)
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    exact ⟨a, hlt⟩
  · intro h
    refine T4PBasis.mem_limits_of_forall (V := W) fun y hy => ?_
    obtain ⟨a, ha⟩ := h y hy
    exact ⟨_, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩, ha⟩

/-- The elements of `F` lie in the closure of `F`. -/
theorem algebraMap_mem_closureField (a : F) : algebraMap F Ω a ∈ closureField k F W :=
  T1CompleteCase.le_limits _ _ (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)

/-- **Each nonzero element of the closure of `F` has the value of an element of `F`.** -/
theorem exists_valuation_eq {u : Ω} (hu : u ∈ closureField k F W) (hu0 : u ≠ 0) :
    ∃ a : F, W.valuation u = W.valuation (algebraMap F Ω a) := by
  obtain ⟨a, ha⟩ := (mem_closureField_iff W).1 hu u hu0
  refine ⟨a, (Valuation.map_eq_of_sub_lt _ ?_).symm⟩
  rwa [Valuation.map_sub_swap]

variable (k F) in
/-- The embedding of `F` in its closure in `Ω`. -/
noncomputable def toClosure : F →ₐ[k] closureField k F W where
  toRingHom := (algebraMap F Ω).codRestrict (closureField k F W) (algebraMap_mem_closureField W)
  commutes' r := Subtype.ext (IsScalarTower.algebraMap_apply k F Ω r).symm

/-- The embedding of `F` in its closure is the map `F → Ω`. -/
@[simp]
theorem coe_toClosure (a : F) : (toClosure k F W a : Ω) = algebraMap F Ω a :=
  rfl

variable (k F) in
/-- **The valuation ring of the closure of `F`**: the restriction `W ∩ M` of `W` to the closure `M` of `F`. -/
noncomputable def closureValuation : ValuationSubring (closureField k F W) :=
  W.comap ((closureField k F W).val : closureField k F W →+* Ω)

/-- The comparison of values in the closure of `F` and in `Ω`. -/
theorem closureValuation_lt_iff (a b : closureField k F W) :
    (closureValuation k F W).valuation a < (closureValuation k F W).valuation b ↔
      W.valuation (a : Ω) < W.valuation (b : Ω) :=
  valuation_lt_iff_of_comap_eq rfl a b

/-- The comparison of values in the closure of `F` and in `Ω`. -/
theorem closureValuation_le_iff (a b : closureField k F W) :
    (closureValuation k F W).valuation a ≤ (closureValuation k F W).valuation b ↔
      W.valuation (a : Ω) ≤ W.valuation (b : Ω) :=
  valuation_le_iff_of_comap_eq rfl a b

/-- The comparison of values in the closure of `F` and in `Ω`. -/
theorem closureValuation_eq_iff (a b : closureField k F W) :
    (closureValuation k F W).valuation a = (closureValuation k F W).valuation b ↔
      W.valuation (a : Ω) = W.valuation (b : Ω) :=
  valuation_eq_iff_of_comap_eq rfl a b

variable {V : ValuationSubring F}

/-- **The restriction of `W ∩ M` to `F` is `V`.** -/
theorem comap_closureValuation (hW : W.comap (algebraMap F Ω) = V) :
    (closureValuation k F W).comap (toClosure k F W : F →+* closureField k F W) = V := by
  subst hW
  exact ValuationSubring.ext _ _ fun _ => Iff.rfl

/-- **Each nonzero element of the closure `M` of `F` has the value of a nonzero element of `F`.** So `M` has the value group of `F`. -/
theorem exists_closureValuation_eq {u : closureField k F W} (hu : u ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ (closureValuation k F W).valuation u = (closureValuation k F W).valuation (toClosure k F W a) := by
  have hu0 : (u : Ω) ≠ 0 := fun h => hu (Subtype.ext h)
  obtain ⟨a, ha⟩ := exists_valuation_eq W u.2 hu0
  refine ⟨a, ?_, (closureValuation_eq_iff W _ _).2 ha⟩
  rintro rfl
  rw [map_zero, map_zero, Valuation.zero_iff] at ha
  exact hu0 ha

/-- The closure of `F` has the residue field `k` for `W ∩ M` if `k ⊆ V`: the field `k` lies in `W ∩ M`. -/
theorem algebraMap_mem_closureValuation (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (a : k) :
    algebraMap k (closureField k F W) a ∈ closureValuation k F W := by
  have h := hk a
  rw [← hW, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
  exact h

/-- **The closure of `F` has rank one** (Volume 3, Lemma 1.2.6 and Corollary 1.2.4 of the handbook). Each nonzero element of the closure `M` has the value of an element of `F`, and `V` has rank one. So the value group of `W ∩ M` is archimedean. An element `q ≠ 0` with `w(q) < 1` shows that it is not trivial. -/
theorem ringKrullDim_closureValuation (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {q : closureField k F W} (hq0 : q ≠ 0)
    (hq1 : (closureValuation k F W).valuation q < 1) : ringKrullDim (closureValuation k F W) = 1 := by
  have hM := comap_closureValuation (k := k) W hW
  refine ringKrullDim_eq_one_of_forall_pow_lt _ (fun e y he hy => ?_) hq0 hq1
  by_cases he0 : e = 0
  · refine ⟨1, ?_⟩
    rw [he0, pow_one, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  obtain ⟨a, -, ha⟩ := exists_closureValuation_eq W he0
  obtain ⟨b, hb0, hb⟩ := exists_closureValuation_eq W hy
  rw [ha] at he
  rw [ha, hb]
  have ha1 : V.valuation a < 1 := by
    have h := (valuation_lt_iff_of_comap_eq hM a 1).2 (by rwa [map_one, map_one])
    rwa [map_one] at h
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV ha1 hb0
  refine ⟨n, ?_⟩
  rw [← map_pow] at hn ⊢
  have h := (valuation_lt_iff_of_comap_eq hM _ _).1 hn
  rwa [map_pow] at h

variable {m : ℕ} {x : Fin m → F} {t₁ : Ω}

/-- The element `t₁` lies in the closure of `F`. -/
theorem mem_closureField (hT : IsCompleteOverFirstLevelIn k V W x t₁) :
    t₁ ∈ closureField k F W :=
  (mem_closureField_iff W).2 hT.2.2.2

/-- The image of `k(x) ⊆ M` in `Ω` is `k(x) ⊆ Ω`. -/
theorem map_val_adjoin_range (x : Fin m → F) :
    (adjoin k (Set.range (toClosure k F W ∘ x))).map (closureField k F W).val =
      adjoin k (Set.range (algebraMap F Ω ∘ x)) := by
  rw [map_adjoin_range]
  rfl

/-- The image of `k(x, t) ⊆ M` in `Ω` is `k(x, t) ⊆ Ω`. -/
theorem map_val_adjoin_insert (t : closureField k F W) (x : Fin m → F) :
    (adjoin k (insert t (Set.range (toClosure k F W ∘ x)))).map (closureField k F W).val =
      adjoin k (insert (t : Ω) (Set.range (algebraMap F Ω ∘ x))) := by
  rw [map_adjoin_insert]
  rfl

/-- **The data of Target T4 in the closure `M` of `F`.** Let `(Ω, W, x, t₁)` be the data of the closure form. Then `t₁ ∈ M`, and `(M, x, t₁)` has the data of Target T4 for `W ∩ M`. -/
theorem isCompleteOverFirstLevel_closure (hW : W.comap (algebraMap F Ω) = V)
    (hT : IsCompleteOverFirstLevelIn k V W x t₁) :
    IsCompleteOverFirstLevel k (closureValuation k F W) (toClosure k F W ∘ x)
      ⟨t₁, mem_closureField W hT⟩ := by
  refine ⟨isValueIndependent_comp (comap_closureValuation W hW) hT.1, ?_, ?_⟩
  · refine (isImmediateOver_map_iff (VA := closureValuation k F W) (VB := W)
      (f := (closureField k F W).val) rfl _ _).1 ?_
    rw [map_val_adjoin_range, map_val_adjoin_insert]
    exact hT.2.1
  · intro u y hy
    have hy0 : (y : Ω) ≠ 0 := fun h => hy (Subtype.ext h)
    obtain ⟨a, ha⟩ := (mem_closureField_iff W).1 u.2 y hy0
    obtain ⟨d, hd, hda⟩ := hT.2.2.1 a y hy0
    rw [← map_val_adjoin_insert W ⟨t₁, mem_closureField W hT⟩] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    refine ⟨d, hd, ?_⟩
    rw [closureValuation_lt_iff]
    have h : ((u - d : closureField k F W) : Ω) =
        ((u : Ω) - algebraMap F Ω a) + (algebraMap F Ω a - (d : Ω)) := by
      rw [AddSubgroupClass.coe_sub]
      ring
    rw [h]
    exact Valuation.map_add_lt _ ha hda

end Closure

/-! ### The closure form from the form with `t₁ ∈ F` -/

section Field

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} (W : ValuationSubring Ω) {m : ℕ} {x : Fin m → F}
  {t₁ : Ω}

/-- **The data of Target T4 for an element of `F` near `t₁`** (Volume 9, Remark 8.1.4 of the handbook). Let `(Ω, W, x, t₁)` be the data of the closure form, and let `a ∈ F` be such that `t₁` is a limit of elements of `k(x, a)` at the values of `F`. Then `(F, x, a)` has the data of Target T4. The field `k(x, a)` is dense in the closure `M` of `F`, because its closure contains `x` and `t₁` (`Singularity.T4PBasis.denseSubfield_of_forall`), and `M` is immediate over `k(x)` (`Singularity.T4PBasis.isImmediateOver`). -/
theorem isCompleteOverFirstLevel_of_forall (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hT : IsCompleteOverFirstLevelIn k V W x t₁) {a : F}
    (ha : ∀ y : F, y ≠ 0 → ∃ c ∈ adjoin k (insert (algebraMap F Ω a)
      (Set.range (algebraMap F Ω ∘ x))), W.valuation (t₁ - c) < W.valuation (algebraMap F Ω y)) :
    IsCompleteOverFirstLevel k V x a := by
  have hM := comap_closureValuation (k := k) W hW
  have hTM := isCompleteOverFirstLevel_closure W hW hT
  have hD : DenseSubfield (closureValuation k F W).valuation
      (adjoin k (insert (toClosure k F W a) (Set.range (toClosure k F W ∘ x)))).toSubfield := by
    refine T4PBasis.denseSubfield_of_forall hTM ?_ fun y hy => ?_
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    · obtain ⟨b, hb0, hb⟩ := exists_closureValuation_eq W hy
      obtain ⟨c, hc, hlt⟩ := ha b hb0
      have hc' : c ∈ (adjoin k (insert (toClosure k F W a) (Set.range (toClosure k F W ∘ x)))).map
          (closureField k F W).val := by
        rw [map_val_adjoin_insert]
        exact hc
      obtain ⟨c', hc'', rfl⟩ := hc'
      refine ⟨c', hc'', ?_⟩
      rw [hb, closureValuation_lt_iff]
      exact hlt
  have hkM : ∀ b : k, algebraMap k (closureField k F W) b ∈ closureValuation k F W := fun b => by
    have h : algebraMap F Ω (algebraMap k F b) ∈ W := by
      have := hk b
      rw [← hW] at this
      exact this
    rw [closureValuation, ValuationSubring.mem_comap]
    convert h using 1
    exact IsScalarTower.algebraMap_apply k F Ω b
  let _ : Algebra k (closureValuation k F W) :=
    ((algebraMap k (closureField k F W)).codRestrict (closureValuation k F W).toSubring
      hkM).toAlgebra
  have _ : IsScalarTower k (closureValuation k F W) (closureField k F W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨hT.1, ?_, ?_⟩
  · rw [← isImmediateOver_map_iff hM, map_adjoin_range, map_adjoin_insert]
    exact T4PBasis.isImmediateOver hTM _
  · refine denseSubfield_of_map hM fun z y hy => ?_
    rw [map_adjoin_insert]
    exact hD (toClosure k F W z) (toClosure k F W y) ((map_ne_zero _).2 hy)

end Field

/-- **The data of Target T4 for an element of `F`** (Volume 9, Remark 8.1.4 of the handbook). Let `(Ω, W, x, t₁)` be the data of the closure form. If `PerturbationInClosureExt p` holds, then `(F, x, a)` has the data of Target T4 for some `a ∈ F`. Let the distance of `t₁` from `k(x)` be finite with a witness `y₀ ∈ F`. Take `a ∈ F` with `v(t₁ - a) < v y₀`. Then `t₁` is a limit of elements of `k(x, a)` by the perturbation. If there is no witness in `F`, then `t₁` is a limit of elements of `k(x)`, and `a = 0` works. -/
theorem exists_isCompleteOverFirstLevel (hpert : PerturbationInClosureExt.{u} p) (hp : p.Prime)
    {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω]
    [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap F Ω) = V) {m : ℕ} {x : Fin m → F} {t₁ : Ω}
    (hT : IsCompleteOverFirstLevelIn k V W x t₁) : ∃ a : F, IsCompleteOverFirstLevel k V x a := by
  by_cases hfin : ∃ y₀ : F, y₀ ≠ 0 ∧ ∀ c ∈ adjoin k (Set.range (algebraMap F Ω ∘ x)),
      W.valuation (algebraMap F Ω y₀) ≤ W.valuation (t₁ - c)
  · obtain ⟨y₀, hy₀, he⟩ := hfin
    obtain ⟨a, ha⟩ := hT.2.2.2 (algebraMap F Ω y₀) ((map_ne_zero _).2 hy₀)
    refine ⟨a, isCompleteOverFirstLevel_of_forall W hW hk hT ?_⟩
    exact hpert hp k F Ω V hk hV W hW m x t₁ hT y₀ hy₀ he a (by rwa [Valuation.map_sub_swap])
  · push_neg at hfin
    refine ⟨0, isCompleteOverFirstLevel_of_forall W hW hk hT fun y hy => ?_⟩
    obtain ⟨c, hc, hlt⟩ := hfin y hy
    exact ⟨c, adjoin.mono k _ _ (Set.subset_insert _ _) hc, hlt⟩

/-- **The form with `t₁ ∈ F` gives the closure form, with the conclusion M** (Volume 9, Remark 8.1.4 of the handbook), if `PerturbationInClosureExt p` holds. -/
theorem propertyMCompleteFirstLevelClosure_of_perturbation
    (hpert : PerturbationInClosureExt.{u} p) (h : PropertyMCompleteFirstLevel.{u} p) :
    PropertyMCompleteFirstLevelClosure.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ hF V hk hV W hW m s x t₁ hm hs htr hT
  obtain ⟨a, ha⟩ := exists_isCompleteOverFirstLevel hpert hp hk hV hW hT
  exact h hp k F hF V hk hV m s x a hm hs htr ha

/-- **The form with `t₁ ∈ F` gives the closure form, with the conclusion local uniformization** (Volume 9, Remark 8.1.4 of the handbook), if `PerturbationInClosureExt p` holds. -/
theorem localUniformizationCompleteFirstLevelClosure_of_perturbation
    (hpert : PerturbationInClosureExt.{u} p) (h : LocalUniformizationCompleteFirstLevel.{u} p) :
    LocalUniformizationCompleteFirstLevelClosure.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ hF V hk hV W hW m s x t₁ hm hs htr hT
  obtain ⟨a, ha⟩ := exists_isCompleteOverFirstLevel hpert hp hk hV hW hT
  exact h hp k F hF V hk hV m s x a hm hs htr ha

/-- **The form with `t₁ ∈ F` gives the closure form of the henselian rationality** (Volume 9, Remark 8.1.4 of the handbook), if `PerturbationInClosureExt p` holds. -/
theorem henselianRationalCompleteFirstLevelClosure_of_perturbation
    (hpert : PerturbationInClosureExt.{u} p)
    (h : T4Assembly.HenselianRationalCompleteFirstLevel.{u} p) :
    HenselianRationalCompleteFirstLevelClosure.{u} p := by
  intro hp k F Ω Ω' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF V hk hV W hW W' hW' m s x t₁ hm hs htr hT
  obtain ⟨a, ha⟩ := exists_isCompleteOverFirstLevel hpert hp hk hV hW hT
  exact h hp k F Ω' hF V hk hV W' hW' m s x a hm hs htr ha

/-! ### The perturbation in `Ω` -/

/-- **The perturbation for `t₁` in a field over `F` holds** (Volume 9, Theorem 8.7.3 of the handbook). Let `M` be the closure of `F` in `Ω`. If `z = t₁`, then the claim is clear. Otherwise `q = (t₁ - z) / y₀` has `0 < w(q) < 1`, so `W ∩ M` has rank one (`ringKrullDim_closureValuation`). The data of Target T4 hold in `M` (`isCompleteOverFirstLevel_closure`), and the perturbation for `t₁ ∈ M` (`Singularity.T4Perturbation.exists_valuation_sub_lt_of_near`) gives the claim. -/
theorem perturbationInClosureExt_holds (p : ℕ) : PerturbationInClosureExt.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ V hk hV W hW m x t₁ hT y₀ hy₀ he z hz y hy
  have := Fact.mk hp
  by_cases hzt : algebraMap F Ω z = t₁
  · refine ⟨algebraMap F Ω z, subset_adjoin k _ (Set.mem_insert _ _), ?_⟩
    rw [hzt, sub_self, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy))
  set t : closureField k F W := ⟨t₁, mem_closureField W hT⟩ with ht
  have hTM := isCompleteOverFirstLevel_closure W hW hT
  have hy₀' : toClosure k F W y₀ ≠ 0 := (map_ne_zero _).2 hy₀
  have hq0 : (t - toClosure k F W z) / toClosure k F W y₀ ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 fun h => hzt (congrArg Subtype.val h).symm) hy₀'
  have hz' : (closureValuation k F W).valuation (toClosure k F W z - t) <
      (closureValuation k F W).valuation (toClosure k F W y₀) :=
    (closureValuation_lt_iff W _ _).2 hz
  have hq1 : (closureValuation k F W).valuation ((t - toClosure k F W z) / toClosure k F W y₀) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy₀')),
      Valuation.map_sub_swap]
    exact hz'
  have he' : ∀ c ∈ adjoin k (Set.range (toClosure k F W ∘ x)),
      (closureValuation k F W).valuation (toClosure k F W y₀) ≤ (closureValuation k F W).valuation (t - c) := by
    intro c hc
    rw [closureValuation_le_iff]
    refine he _ ?_
    rw [← map_val_adjoin_range (k := k) W x]
    exact ⟨c, hc, rfl⟩
  obtain ⟨c, hc, hlt⟩ := T4Perturbation.exists_valuation_sub_lt_of_near (closureValuation k F W) p
    (algebraMap_mem_closureValuation W hW hk) (ringKrullDim_closureValuation W hW hV hq0 hq1) hTM
    he' hz' (toClosure k F W y) ((map_ne_zero _).2 hy)
  refine ⟨c, ?_, (closureValuation_lt_iff W _ _).1 hlt⟩
  have hc' : (c : Ω) ∈ (adjoin k (insert (toClosure k F W z) (Set.range (toClosure k F W ∘ x)))).map
      (closureField k F W).val := ⟨c, hc, rfl⟩
  rw [map_val_adjoin_insert] at hc'
  exact hc'

/-! ### The two forms are equivalent -/

/-- **The two forms of Target T4 with the conclusion M are equivalent** (Volume 9, Remark 8.1.4 of the handbook). -/
theorem propertyMCompleteFirstLevelClosure_iff (p : ℕ) :
    PropertyMCompleteFirstLevelClosure.{u} p ↔ PropertyMCompleteFirstLevel.{u} p :=
  ⟨propertyMCompleteFirstLevel_of_closure,
    propertyMCompleteFirstLevelClosure_of_perturbation (perturbationInClosureExt_holds p)⟩

/-- **The two forms of Target T4 with the conclusion local uniformization are equivalent** (Volume 9, Remark 8.1.4 of the handbook). -/
theorem localUniformizationCompleteFirstLevelClosure_iff (p : ℕ) :
    LocalUniformizationCompleteFirstLevelClosure.{u} p ↔
      LocalUniformizationCompleteFirstLevel.{u} p :=
  ⟨localUniformizationCompleteFirstLevel_of_closure,
    localUniformizationCompleteFirstLevelClosure_of_perturbation (perturbationInClosureExt_holds p)⟩

/-- **The two forms of the henselian rationality are equivalent** (Volume 9, Remark 8.1.4 of the handbook). -/
theorem henselianRationalCompleteFirstLevelClosure_iff (p : ℕ) :
    HenselianRationalCompleteFirstLevelClosure.{u} p ↔
      T4Assembly.HenselianRationalCompleteFirstLevel.{u} p :=
  ⟨henselianRationalCompleteFirstLevel_of_closure,
    henselianRationalCompleteFirstLevelClosure_of_perturbation (perturbationInClosureExt_holds p)⟩

/-! ### Target T4 in the closure form -/

/-- **Target T4 in the closure form, with the conclusion M, from `Singularity.T4Assembly.RationalFieldM`** (Volume 9, Theorem 8.1.2, part 4, of the handbook). The completion principle is `Singularity.T4CompletionPrinciple.completionPrinciple_holds`, and the perturbation is `Singularity.T4Perturbation.perturbationInClosure_holds`. -/
theorem propertyMCompleteFirstLevelClosure_of_rationalFieldM
    (hR : T4Assembly.RationalFieldM.{u} p) : PropertyMCompleteFirstLevelClosure.{u} p :=
  (propertyMCompleteFirstLevelClosure_iff p).2
    (T4Assembly.propertyMCompleteFirstLevel_of_hypotheses
      ⟨T4CompletionPrinciple.completionPrinciple_holds p,
        T4Perturbation.perturbationInClosure_holds p, hR⟩)

/-- **Target T4 in the closure form, with the conclusion local uniformization, from `Singularity.T4Assembly.RationalFieldM`** (Volume 9, Theorem 8.1.2, part 4, of the handbook). -/
theorem localUniformizationCompleteFirstLevelClosure_of_rationalFieldM
    (hR : T4Assembly.RationalFieldM.{u} p) : LocalUniformizationCompleteFirstLevelClosure.{u} p :=
  (localUniformizationCompleteFirstLevelClosure_iff p).2
    (T4Assembly.localUniformizationCompleteFirstLevel_of_hypotheses
      ⟨T4CompletionPrinciple.completionPrinciple_holds p,
        T4Perturbation.perturbationInClosure_holds p, hR⟩)

/-- **The henselian rationality in the closure form holds** (Volume 9, Theorem 8.1.2, part 3, of the handbook). It follows from `Singularity.T4HenselianRational.henselianRationalCompleteFirstLevel_of_perturbation` and `Singularity.T4Perturbation.perturbationInClosure_holds`. -/
theorem henselianRationalCompleteFirstLevelClosure_holds (p : ℕ) :
    HenselianRationalCompleteFirstLevelClosure.{u} p :=
  (henselianRationalCompleteFirstLevelClosure_iff p).2
    (T4HenselianRational.henselianRationalCompleteFirstLevel_of_perturbation
      (T4Perturbation.perturbationInClosure_holds p))

end T4ClosureForm

end Singularity
