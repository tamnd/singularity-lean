/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SepNGTauTwo

/-!
# The change of value basis (BC) for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It reduces the named statement `Singularity.T5SepNGTauTwo.ChangeOfValueBasis` ((BC), Definition 9.118.3, part 9, and Corollary 9.118.10 of the handbook, Volume 9) to one smaller named statement, `ValuedBasisShift`, and proves all other steps of the handbook proof (Theorem 9.118.9).

Let `(x, t₁, t₂)` be the data of T5-R with `τ = 2` for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `N₂` be the henselization of `F` in `Ω`.

* `ValuedBasisShift` (Theorem 9.118.9, part 2, with the translation (c) and Lemmas 9.118.6, 9.118.7 and 9.118.8): let `(s₁, s₂)` be an `HGP_y` of `N₂` for a value basis `y ∈ N₂^m`, and let `ε ∈ N₂^m` with `v(ε_i) < 1` for each `i`. Then there is an automorphism `σ` of `Ω` over `k` that keeps the valuation, maps `N₂` onto `N₂`, and has `σ(y_i) = y_i (1 + ε_i)`.

## The reduction

The proof of Theorem 9.118.9 has five steps (a) to (e). The steps (b), (c) and (d) give the automorphism of `N₂`. This file proves the steps (a) and (e), and the transport of the henselian good pair.

1. `exists_adjoin_range_eq` (step (a), the monomial basis): let the values of `y` be free, and let each value of `y` and of `z` be the value of a Laurent monomial in the other family. Then there is `y'` with `k(y') = k(y)` and `v(y') = v(z)`. The proof uses an integer matrix `A` with `v(z_i) = v(y^(A_i))` and the freeness of the values of `y`.
2. `exists_residue_eq` (step (a), the residues): each element of `N₂` of value 1 has a residue `r ∈ k^×`, because `N₂` is immediate over `k(ι x)` and the residue field of `k(ι x)` is `k`.
3. `IsHenselianGoodPairFor.map` (step (e), the transport): a valued automorphism `σ` of `Ω` over `k` with `σ(N₂) = N₂` maps an `HGP_y` to an `HGP_{σ y}`. The henselization in `Ω` commutes with `σ` (`henselization_map`), and so do goodness (`isGoodOver_map_equiv`) and transcendence (`transcendental_map_equiv`).
4. `IsHenselianGoodPairFor.congr`: a henselian good pair depends only on the field `k(y)`. So the factors `r_i ∈ k^×` do not matter (`adjoin_range_eq_of_mul`).
5. `changeOfValueBasis_of_valuedBasisShift` (Theorem 9.118.9 and Corollary 9.118.10): `ValuedBasisShift` gives (BC). Write `ι x_i = r_i y'_i (1 + ε_i)` with `y'` from step 1 for `z = ι x`, `r_i ∈ k^×` from step 2 and `v(ε_i) < 1`. The value basis `y'` has the same henselian good pair as `y`. Apply `ValuedBasisShift` to `y'` and `ε`, and transport the pair by `σ`.

The top theorems `classXEmpty_of_valuedBasisShift`, `separableNoGoodPairTauTwo_of_valuedBasisShift` and `targetT5_of_valuedBasisShift` are the theorems of `Singularity.T5SepNGTauTwo` with `ValuedBasisShift` in place of (BC).

## The Lean statement of (BC)

The Lean statement `ChangeOfValueBasis` is not stronger than Corollary 9.118.10, and it is not false. Its hypotheses are those of the handbook: the data of T5-R with `τ = 2`, which have full `p`-degree by Lemma 9.118.1, and an `HGP_y` for a value basis `y ∈ N₂^m`. Its conclusion is a henselian good pair for the basis `x` in the Lean sense (`Singularity.T5ExchangeTauOne.IsHenselianGoodPair`), which drops the transcendence of the second element. The conclusion is not trivially true: `N₂` has transcendence degree `m + 2` over `k`, so `N₂` is not the henselization of a field `k(x, u)`. The proof in this file gives the full `HGP_x` of the handbook, with the transcendence (`IsHenselianGoodPairFor`).

## Status of the named statement

`ValuedBasisShift` is proved in the handbook (Theorem 9.118.9, part 2, with the translation (c), checked by a referee report) but not in Lean (formalization-open). Its proof needs these inputs, which are not in Lean or in Mathlib:

* Lemma 9.118.6: an `HGP_y` gives Setting B. This uses full `p`-degree at `τ = 2` (Lemma 9.118.1, Theorem 9.93.2 and Theorem 9.12.2), Theorem 9.85.3 for the `p`-degree of a completion, and Lemma 9.118.2, from Theorem 7.2.12.
* The embedding of Setting B into the field of Hahn series `k((u^{ℚΓ}))`, from Kaplansky's uniqueness theorem for maximal immediate extensions [Kap42, Thm 5].
* Lemma 9.118.7: the two-level substitution `u_i ↦ u_i (1 + ε_i)` with the estimate `ν(σ b - b) ≥ ν(b) + l - C`, by pseudo Cauchy sequences of transcendental type (Lemma 3.58.3, part 3).
* Lemma 9.118.8: the extension of the substitution to `N₂` and the equality `σ(N₂) = N₂`, from Theorem 9.113.15 (a henselian field with a `p`-basis of `m + 2` elements is relatively algebraically closed in a completion of `p`-degree `p^(m+2)`).
* The extension of the automorphism of `N₂` to `Ω`. It keeps the valuation, because `N₂` is henselian and `Ω` is algebraic over `N₂`.

## References

* Volume 9, Section 9.118 of the handbook (Definition 9.118.3, Lemmas 9.118.6 to 9.118.8, Theorem 9.118.9, Corollary 9.118.10).
* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321.
-/

open IntermediateField

open scoped Matrix

universe u

namespace Singularity

namespace T5ChangeOfValueBasis

open T1DescentAssembly T5Bridge T5Assembly T5Termination T5TermSepHR T5ClassO T5ExchangeTauOne
  T5CellThree T5SepNG T5SepOpen T5SepNGTauTwo

/-! ### Valued automorphisms of `Ω` -/

section Automorphism

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- A valued automorphism `σ` maps the valuation ring `W` onto itself. -/
theorem comap_eq_of_valuation (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ a, W.valuation (σ a) = W.valuation a) :
    W.comap ((σ : Ω →ₐ[k] Ω) : Ω →+* Ω) = W := by
  ext a
  change σ a ∈ W ↔ a ∈ W
  rw [← W.valuation_le_one_iff (σ a), ← W.valuation_le_one_iff a, hσ]

/-- The inverse of a valued automorphism keeps the valuation. -/
theorem valuation_symm_apply (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ a, W.valuation (σ a) = W.valuation a)
    (a : Ω) : W.valuation (σ.symm a) = W.valuation a := by
  rw [← hσ (σ.symm a), σ.apply_symm_apply]

/-- The image of `E` under `σ` and then under `σ⁻¹` is `E`. -/
theorem map_symm_map (σ : Ω ≃ₐ[k] Ω) (E : IntermediateField k Ω) :
    (E.map (σ : Ω →ₐ[k] Ω)).map (σ.symm : Ω →ₐ[k] Ω) = E := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := (mem_map _).1 ha
    obtain ⟨c, hc, rfl⟩ := (mem_map _).1 hb
    change σ.symm (σ c) ∈ E
    rwa [σ.symm_apply_apply]
  · intro ha
    refine (mem_map _).2 ⟨σ a, (mem_map _).2 ⟨a, ha, rfl⟩, ?_⟩
    change σ.symm (σ a) = a
    exact σ.symm_apply_apply a

/-- **A valued automorphism keeps henselizations.** If `H` is a henselization of `E` in `Ω`, then `σ(H)` is a henselization of `σ(E)`. -/
theorem isHenselizationIn_map (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ a, W.valuation (σ a) = W.valuation a)
    {E H : IntermediateField k Ω} (h : IsHenselizationIn W.valuation E H) :
    IsHenselizationIn W.valuation (E.map (σ : Ω →ₐ[k] Ω)) (H.map (σ : Ω →ₐ[k] Ω)) where
  le := IntermediateField.map_mono _ h.le
  isHenselianIn := T1TameComponent.isHenselianIn_map σ hσ h.isHenselianIn
  le_of_isHenselianIn E' hE' hle := by
    have h1 : H ≤ E'.map (σ.symm : Ω →ₐ[k] Ω) := by
      refine h.le_of_isHenselianIn _
        (T1TameComponent.isHenselianIn_map σ.symm (valuation_symm_apply σ hσ) hE') ?_
      intro a ha
      refine (mem_map _).2 ⟨σ a, hle ((mem_map _).2 ⟨a, ha, rfl⟩), ?_⟩
      change σ.symm (σ a) = a
      exact σ.symm_apply_apply a
    intro a ha
    obtain ⟨b, hb, rfl⟩ := (mem_map _).1 ha
    obtain ⟨c, hc, hcb⟩ := (mem_map _).1 (h1 hb)
    change σ.symm c = b at hcb
    change σ b ∈ E'
    rwa [← hcb, σ.apply_symm_apply]

/-- **The henselization commutes with a valued automorphism**: `h(σ(E)) = σ(h(E))`. -/
theorem henselization_map [IsAlgClosed Ω] (σ : Ω ≃ₐ[k] Ω)
    (hσ : ∀ a, W.valuation (σ a) = W.valuation a) (E : IntermediateField k Ω) :
    henselization W.valuation (E.map (σ : Ω →ₐ[k] Ω)) =
      (henselization W.valuation E).map (σ : Ω →ₐ[k] Ω) :=
  (henselization_eq_iff _ _ _).2 (isHenselizationIn_map σ hσ (isHenselizationIn_henselization _ _))

/-- **A valued automorphism keeps goodness.** If `t` is good over `E`, then `σ(t)` is good over `σ(E)`. -/
theorem isGoodOver_map_equiv (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ a, W.valuation (σ a) = W.valuation a)
    {E : IntermediateField k Ω} {t : Ω} (h : IsGoodOver W E t) :
    IsGoodOver W (E.map (σ : Ω →ₐ[k] Ω)) (σ t) := by
  refine T5ExchangeBase.isGoodOver_of_map (f := (σ.symm : Ω →ₐ[k] Ω))
    (comap_eq_of_valuation σ.symm (valuation_symm_apply σ hσ)) ?_
  rw [map_symm_map]
  have e : (σ.symm : Ω →ₐ[k] Ω) (σ t) = t := σ.symm_apply_apply t
  rw [e]
  exact h

/-- **An automorphism keeps transcendence.** If `t` is transcendental over `E`, then `σ(t)` is transcendental over `σ(E)`. -/
theorem transcendental_map_equiv (σ : Ω ≃ₐ[k] Ω) {E : IntermediateField k Ω} {t : Ω}
    (h : Transcendental E t) : Transcendental (E.map (σ : Ω →ₐ[k] Ω)) (σ t) :=
  h.ringHom_of_comp_eq (E.equivMap (σ : Ω →ₐ[k] Ω)) ((σ : Ω →ₐ[k] Ω) : Ω →+* Ω)
    (E.equivMap _).surjective (RingHom.injective _) (RingHom.ext fun _ => rfl)

/-- The image of `k(y, s₁, s₂)` under `σ` is `k(σ y, σ s₁, σ s₂)`. -/
theorem map_adjoin_insert_insert (f : Ω →ₐ[k] Ω) (s₁ s₂ : Ω) {m : ℕ} (y : Fin m → Ω) :
    (adjoin k (insert s₂ (insert s₁ (Set.range y)))).map f =
      adjoin k (insert (f s₂) (insert (f s₁) (Set.range (f ∘ y)))) := by
  rw [adjoin_map, Set.image_insert_eq, Set.image_insert_eq, Set.range_comp]

end Automorphism

/-! ### Fields generated by a family -/

section Adjoin

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- If `k(S) = k(T)`, then `k(S, s) = k(T, s)`. -/
theorem adjoin_insert_eq {S T : Set Ω} (h : adjoin k S = adjoin k T) (s : Ω) :
    adjoin k (insert s S) = adjoin k (insert s T) := by
  have key : ∀ {S T : Set Ω}, adjoin k S = adjoin k T →
      adjoin k (insert s S) ≤ adjoin k (insert s T) := by
    intro S T h
    have hT : adjoin k T ≤ adjoin k (insert s T) :=
      adjoin_le_iff.2 fun b hb => subset_adjoin k _ (Set.mem_insert_of_mem _ hb)
    rw [adjoin_le_iff]
    rintro a (rfl | ha)
    · exact subset_adjoin k _ (Set.mem_insert _ _)
    · refine hT ?_
      rw [← h]
      exact subset_adjoin k _ ha
  exact le_antisymm (key h) (key h.symm)

/-- **Factors in `k^×` do not change the field.** If `z_i = r_i y_i` with `r_i ∈ k^×`, then `k(z) = k(y)`. -/
theorem adjoin_range_eq_of_mul {m : ℕ} {y z : Fin m → Ω} (r : Fin m → k) (hr : ∀ i, r i ≠ 0)
    (h : ∀ i, z i = algebraMap k Ω (r i) * y i) :
    adjoin k (Set.range z) = adjoin k (Set.range y) := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
  · rintro _ ⟨i, rfl⟩
    rw [h i]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin k _ (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    have e : y i = algebraMap k Ω (r i)⁻¹ * z i := by
      rw [h i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hr i), map_one, one_mul]
    rw [e]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin k _ (Set.mem_range_self i))

variable {W : ValuationSubring Ω}

/-- **Step (a) of Theorem 9.118.9: the monomial basis.** Let the values of `y` be free. Let each `v(z_i)` be the value of a Laurent monomial in `y`, and let each `v(y_j)` be the value of a Laurent monomial in `z`. Then there is `y'` with `k(y') = k(y)` and `v(y'_i) = v(z_i)`. Here `y'_i = y^(A_i)` for an integer matrix `A`, and `y_j = y'^(b_j)`, because the values of `y` are free. -/
theorem exists_adjoin_range_eq {m : ℕ} {y z : Fin m → Ω} (hy0 : ∀ i, y i ≠ 0)
    (hfree : HasFreeValues W y)
    (hzy : ∀ i, ∃ a : Fin m → ℤ, W.valuation (z i) = W.valuation (laurentMonomial y a))
    (hyz : ∀ j, ∃ b : Fin m → ℤ, W.valuation (y j) = W.valuation (laurentMonomial z b)) :
    ∃ y' : Fin m → Ω, adjoin k (Set.range y') = adjoin k (Set.range y) ∧ (∀ i, y' i ≠ 0) ∧
      ∀ i, W.valuation (y' i) = W.valuation (z i) := by
  classical
  choose A hA using hzy
  refine ⟨fun i => laurentMonomial y (A i), le_antisymm ?_ ?_,
    fun i => laurentMonomial_ne_zero hy0 _, fun i => (hA i).symm⟩
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact T5KindOne.laurentMonomial_mem_adjoin y (A i)
  · rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨b, hb⟩ := hyz j
    have hvec : laurentMonomial y (b ᵥ* Matrix.of A) =
        laurentMonomial (fun l => laurentMonomial y (A l)) b :=
      laurentMonomial_vecMul hy0 b (Matrix.of A)
    have hvz : W.valuation (laurentMonomial z b) =
        W.valuation (laurentMonomial (fun l => laurentMonomial y (A l)) b) := by
      simp only [laurentMonomial, map_prod, map_zpow₀] at hA ⊢
      simp only [hA]
    have key : Pi.single j 1 = b ᵥ* Matrix.of A := by
      refine T1DominanceAtValue.laurentMonomial_eq_of_valuation_eq hfree hy0 ?_
      rw [laurentMonomial_single, hvec, hb, hvz]
    have hyj : y j = laurentMonomial (fun l => laurentMonomial y (A l)) b := by
      rw [← hvec, ← key, laurentMonomial_single]
    rw [hyj]
    exact T5KindOne.laurentMonomial_mem_adjoin _ b

/-- An algebraic identity for step (a): `a = ρ y (1 + (a / y - ρ) / ρ)`. -/
theorem eq_mul_mul_one_add {a y ρ : Ω} (hy : y ≠ 0) (hρ : ρ ≠ 0) :
    a = ρ * (y * (1 + (a / y - ρ) / ρ)) := by
  field_simp
  try ring

end Adjoin

/-! ### Henselian good pairs -/

section Pair

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

/-- **A henselian good pair depends only on `k(y)`.** If `k(y) = k(z)`, then an `HGP_y` is an `HGP_z`. -/
theorem IsHenselianGoodPairFor.congr {m : ℕ} {y z : Fin m → Ω}
    (h : adjoin k (Set.range y) = adjoin k (Set.range z)) {s₁ s₂ : Ω}
    (hs : IsHenselianGoodPairFor k F W y s₁ s₂) : IsHenselianGoodPairFor k F W z s₁ s₂ := by
  have h1 := adjoin_insert_eq h s₁
  have h2 := adjoin_insert_eq h1 s₂
  obtain ⟨a, b, c, d, e⟩ := hs
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [← h1]
    exact c
  · rw [← h2]
    exact d
  · rw [← h1]
    exact e

/-- **Step (e) of Theorem 9.118.9: the transport.** Let `σ` be an automorphism of `Ω` over `k` that keeps the valuation and maps `N₂` onto `N₂`. Then `σ` maps an `HGP_y` `(s₁, s₂)` to an `HGP_{σ y}` `(σ s₁, σ s₂)`. -/
theorem IsHenselianGoodPairFor.map [IsAlgClosed Ω] (σ : Ω ≃ₐ[k] Ω)
    (hσ : ∀ a, W.valuation (σ a) = W.valuation a)
    (hN : (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange).map
        (σ : Ω →ₐ[k] Ω) = henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    {m : ℕ} {y : Fin m → Ω} {s₁ s₂ : Ω} (h : IsHenselianGoodPairFor k F W y s₁ s₂) :
    IsHenselianGoodPairFor k F W (fun i => σ (y i)) (σ s₁) (σ s₂) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hN]
    exact (mem_map _).2 ⟨s₁, h1, rfl⟩
  · rw [← hN]
    exact (mem_map _).2 ⟨s₂, h2, rfl⟩
  · have := transcendental_map_equiv σ h3
    rw [T4ClosureForm.map_adjoin_insert] at this
    exact this
  · have := isHenselizationIn_map σ hσ h4
    rw [map_adjoin_insert_insert, hN] at this
    exact this
  · have := isGoodOver_map_equiv σ hσ h5
    rw [← henselization_map σ hσ, T4ClosureForm.map_adjoin_insert] at this
    exact this

end Pair

/-! ### The data of T5-R in `Ω` -/

section Data

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

omit [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] in
/-- The image of a Laurent monomial is the Laurent monomial of the images. -/
theorem map_laurentMonomial (f : F →+* Ω) (x : Fin m → F) (b : Fin m → ℤ) :
    f (laurentMonomial x b) = laurentMonomial (f ∘ x) b := by
  simp only [laurentMonomial, map_prod, map_zpow₀, Function.comp_apply]

/-- If `k` lies in `V`, then `k` lies in `W`. -/
theorem algebraMap_mem_of_comap_eq (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (a : k) : algebraMap k Ω a ∈ W := by
  rw [IsScalarTower.algebraMap_apply k F Ω]
  have h := hk a
  rw [← hW] at h
  exact ValuationSubring.mem_comap.1 h

omit [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω] in
/-- The values of `ι x` are free if the values of `x` are free. -/
theorem isValueIndependent_algebraMap (hW : W.comap (algebraMap F Ω) = V)
    (hx : IsValueIndependent V x) : IsValueIndependent W (algebraMap F Ω ∘ x) := by
  refine ⟨fun i => (map_ne_zero _).2 (hx.1 i), fun n hn => hx.2 n ?_⟩
  have e : W.valuation (algebraMap F Ω (∏ i, x i ^ n i)) = W.valuation (algebraMap F Ω 1) := by
    simpa only [map_one, map_prod, map_zpow₀, Function.comp_apply] using hn
  have := (valuation_eq_iff_of_comap_eq hW _ _).2 e
  rwa [map_one] at this

omit [Algebra k F] [IsScalarTower k F Ω] in
/-- The values of a value basis are free. -/
theorem hasFreeValues_of_isValueBasisIn {N : IntermediateField k Ω} {y : Fin m → Ω}
    (hy : IsValueBasisIn F W N y) : HasFreeValues W y := fun a ha =>
  hy.2.2.2.2 a (by simpa only [laurentMonomial, map_prod, map_zpow₀] using ha)

omit [Algebra k F] [IsScalarTower k F Ω] in
/-- Each value of `ι F` is the value of a Laurent monomial in a value basis `y`. -/
theorem exists_valuation_eq_of_isValueBasisIn {N : IntermediateField k Ω} {y : Fin m → Ω}
    (hy : IsValueBasisIn F W N y) {f : F} (hf : f ≠ 0) :
    ∃ a : Fin m → ℤ, W.valuation (algebraMap F Ω f) = W.valuation (laurentMonomial y a) := by
  obtain ⟨a, ha⟩ := hy.2.2.2.1 f hf
  refine ⟨a, ?_⟩
  rw [ha]
  simp only [laurentMonomial, map_prod, map_zpow₀]

omit [IsScalarTower k F Ω] in
/-- Each value of a value basis `y` is the value of a Laurent monomial in `ι x`. -/
theorem exists_valuation_eq_laurentMonomial_algebraMap (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hR : IsRationalSecondLevel k V x t₁ t₂)
    {N : IntermediateField k Ω} {y : Fin m → Ω} (hy : IsValueBasisIn F W N y) (j : Fin m) :
    ∃ b : Fin m → ℤ,
      W.valuation (y j) = W.valuation (laurentMonomial (algebraMap F Ω ∘ x) b) := by
  obtain ⟨f, hf⟩ := hy.2.2.1 j
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hf
    exact hy.2.1 j ((Valuation.zero_iff _).1 hf.symm)
  obtain ⟨b, hb⟩ := T5ConditionC.exists_valuation_eq_laurentMonomial hk hR hf0
  refine ⟨b, ?_⟩
  rw [← hf, (valuation_eq_iff_of_comap_eq hW _ _).1 hb, map_laurentMonomial]

omit [IsScalarTower k F Ω] in
/-- **A family with the values of `ι x` is a value basis.** Let `y'_i ∈ N` with `v(y'_i) = v(ι x_i)`. Then `y'` is a value basis in `N`. -/
theorem isValueBasisIn_of_valuation_eq (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hR : IsRationalSecondLevel k V x t₁ t₂)
    {N : IntermediateField k Ω} {y' : Fin m → Ω} (hy'N : ∀ i, y' i ∈ N) (hy'0 : ∀ i, y' i ≠ 0)
    (hy'v : ∀ i, W.valuation (y' i) = W.valuation (algebraMap F Ω (x i))) :
    IsValueBasisIn F W N y' := by
  refine ⟨hy'N, hy'0, fun i => ⟨x i, (hy'v i).symm⟩, fun f hf => ?_, fun n hn => ?_⟩
  · obtain ⟨n, hn⟩ := T5ConditionC.exists_valuation_eq_laurentMonomial hk hR hf
    refine ⟨n, ?_⟩
    rw [(valuation_eq_iff_of_comap_eq hW _ _).1 hn]
    simp only [laurentMonomial, map_prod, map_zpow₀, hy'v]
  · refine hR.1.2 n ?_
    have e : W.valuation (algebraMap F Ω (∏ i, x i ^ n i)) = W.valuation (algebraMap F Ω 1) := by
      simp only [map_one, map_prod, map_zpow₀, ← hy'v]
      exact hn
    have := (valuation_eq_iff_of_comap_eq hW _ _).2 e
    rwa [map_one] at this

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]

/-- **Step (a) of Theorem 9.118.9: the residues.** Each element `a ∈ N₂` of value 1 has a residue `r ∈ k^×`: `v(a - r) < 1`. The field `N₂` is immediate over `k(ι x)`, and the residue field of `k(ι x)` is `k`. -/
theorem exists_residue_eq (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hR : IsRationalSecondLevel k V x t₁ t₂) {a : Ω}
    (ha : a ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (ha1 : W.valuation a = 1) : ∃ r : k, r ≠ 0 ∧ W.valuation (a - algebraMap k Ω r) < 1 := by
  have hkW := algebraMap_mem_of_comap_eq hW hk
  have hI := T5Exchange.isImmediateOver_henselization hW hV
    (T5ConditionC.isImmediateOver_of_rationalSecondLevel hR ⊤)
  obtain ⟨c, hc, hac⟩ := hI.2 a ha ha1
  have hc1 : W.valuation c = 1 := by
    rw [← ha1]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ha1])
  obtain ⟨r, hr⟩ := IsValueIndependent.exists_valuation_sub_lt hkW
    (isValueIndependent_algebraMap hW hR.1) hc hc1
  refine ⟨r, ?_, ?_⟩
  · rintro rfl
    rw [map_zero, sub_zero, hc1] at hr
    exact lt_irrefl _ hr
  · have e : a - algebraMap k Ω r = (a - c) + (c - algebraMap k Ω r) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hac hr

end Data

/-! ### The named statement and (BC) -/

variable {p : ℕ}

/-- **The valued shift of a value basis** (Volume 9, Theorem 9.118.9, part 2, with the translation (c), and Lemmas 9.118.6, 9.118.7 and 9.118.8 of the handbook). Let `(x, t₁, t₂)` be the data of T5-R with `τ = 2`, and let `N₂` be the henselization of `F` in `Ω`. Let `(s₁, s₂)` be an `HGP_y` of `N₂` for a value basis `y ∈ N₂^m`, and let `ε ∈ N₂^m` with `v(ε_i) < 1` for each `i`. Then there is an automorphism `σ` of `Ω` over `k` that keeps the valuation, maps `N₂` onto `N₂`, and has `σ(y_i) = y_i (1 + ε_i)`.

In the handbook, the translation (c) gives `s'_j = s_j - c_j` with `C' < l = min ν(ε_i)`, and Lemmas 9.118.7 and 9.118.8 give a valued automorphism of `N₂` with `σ(y_i) = y_i (1 + ε_i)` that fixes `s'_1` and `s'_2`. It extends to `Ω`, because `Ω` is an algebraic closure of `N₂`, and the extension keeps the valuation, because `N₂` is henselian. If each `ε_i` is `0`, then `σ` is the identity.

The statement is proved in the handbook but not in Lean (formalization-open). The proof uses full `p`-degree at `τ = 2`, the Kaplansky embedding [Kap42] into a field of Hahn series, pseudo Cauchy sequences of transcendental type, and Theorem 9.113.15. -/
def ValuedBasisShift (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ¬ HasTauOne k W x t₁ t₂ → ∀ y : Fin m → Ω,
          IsValueBasisIn F W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) y →
          ∀ s₁ s₂ : Ω, IsHenselianGoodPairFor k F W y s₁ s₂ → ∀ ε : Fin m → Ω,
            (∀ i, ε i ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) →
            (∀ i, W.valuation (ε i) < 1) →
            ∃ σ : Ω ≃ₐ[k] Ω, (∀ a, W.valuation (σ a) = W.valuation a) ∧
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange).map
                  (σ : Ω →ₐ[k] Ω) =
                henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
              ∀ i, σ (y i) = y i * (1 + ε i)

/-- **Corollary 9.118.10 from the valued shift** (Volume 9, Theorem 9.118.9 and Corollary 9.118.10, of the handbook). `ValuedBasisShift` gives (BC). Write `ι x_i = r_i y'_i (1 + ε_i)`, where `y'` is a monomial basis with `k(y') = k(y)` and `v(y') = v(ι x)`, `r_i ∈ k^×` and `v(ε_i) < 1`. Then `(s₁, s₂)` is an `HGP_{y'}`, the shift `σ` maps it to an `HGP` for `y'(1 + ε)`, and this is an `HGP_{ι x}`, because `k(y'(1 + ε)) = k(ι x)`. -/
theorem changeOfValueBasis_of_valuedBasisShift (h : ValuedBasisShift.{u} p) :
    ChangeOfValueBasis.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hR hτ y hy s₁ s₂ hs
  obtain ⟨y', hadj, hy'0, hy'v⟩ := exists_adjoin_range_eq (k := k) (W := W)
    (z := algebraMap F Ω ∘ x) hy.2.1 (hasFreeValues_of_isValueBasisIn hy)
    (fun i => exists_valuation_eq_of_isValueBasisIn hy (hR.1.1 i))
    (exists_valuation_eq_laurentMonomial_algebraMap hW hk hR hy)
  simp only [Function.comp_apply] at hy'v
  have hs' : IsHenselianGoodPairFor k F W y' s₁ s₂ := IsHenselianGoodPairFor.congr hadj.symm hs
  have hyN : adjoin k (Set.range y) ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hy.1 j
  have hy'N : ∀ i, y' i ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    fun i => hyN (by rw [← hadj]; exact subset_adjoin k _ (Set.mem_range_self i))
  have hy' := isValueBasisIn_of_valuation_eq hW hk hR hy'N hy'0 hy'v
  have hq : ∀ i, algebraMap F Ω (x i) / y' i ∈
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := fun i =>
    div_mem (T5Termination.algebraMap_mem_henselization (W := W) (x i)) (hy'N i)
  have hq1 : ∀ i, W.valuation (algebraMap F Ω (x i) / y' i) = 1 := fun i => by
    rw [map_div₀, ← hy'v i, div_self ((Valuation.ne_zero_iff _).2 (hy'0 i))]
  choose r hr0 hr using fun i => exists_residue_eq hW hk hV hR (hq i) (hq1 i)
  have hkW := algebraMap_mem_of_comap_eq hW hk
  have hr1 : ∀ i, W.valuation (algebraMap k Ω (r i)) = 1 := fun i =>
    valuation_algebraMap_eq_one hkW (hr0 i)
  have hρ0 : ∀ i, algebraMap k Ω (r i) ≠ 0 := fun i => by
    intro h0
    have := hr1 i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨σ, hσv, hσN, hσy⟩ := h hp k F Ω V W hW hk hV m x t₁ t₂ hR hτ y' hy' s₁ s₂ hs'
    (fun i => (algebraMap F Ω (x i) / y' i - algebraMap k Ω (r i)) / algebraMap k Ω (r i))
    (fun i => div_mem (sub_mem (hq i) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))
    (fun i => by rw [map_div₀, hr1 i, div_one]; exact hr i)
  have hs'' := IsHenselianGoodPairFor.map σ hσv hσN hs'
  have hrel : ∀ i, (algebraMap F Ω ∘ x) i = algebraMap k Ω (r i) * σ (y' i) := fun i => by
    rw [hσy i]
    exact eq_mul_mul_one_add (hy'0 i) (hρ0 i)
  have hadj' := adjoin_range_eq_of_mul r hr0 hrel
  exact ⟨σ s₁, σ s₂, IsHenselianGoodPairFor.isHenselianGoodPair (IsHenselianGoodPairFor.congr hadj'.symm hs'')⟩

/-- **`X = ∅` from narrow (MG)₂^free and the valued shift** (Volume 9, Corollary 9.118.12, part 3, of the handbook). This is `Singularity.T5SepNGTauTwo.classXEmpty_of_narrowMGTwoFree` with (BC) from `changeOfValueBasis_of_valuedBasisShift`. -/
theorem classXEmpty_of_valuedBasisShift (hS : ValuedBasisShift.{u} p)
    (hN : NarrowMGTwoFree.{u} p) : ClassXEmpty.{u} p :=
  classXEmpty_of_narrowMGTwoFree (changeOfValueBasis_of_valuedBasisShift hS) hN

/-- **Corollary 9.118.12, part 3, under the valued shift.** Under `ValuedBasisShift`, `X = ∅` if and only if narrow (MG)₂^free holds. -/
theorem classXEmpty_iff_narrowMGTwoFree_of_valuedBasisShift (hS : ValuedBasisShift.{u} p) :
    ClassXEmpty.{u} p ↔ NarrowMGTwoFree.{u} p :=
  classXEmpty_iff_narrowMGTwoFree (changeOfValueBasis_of_valuedBasisShift hS)

/-- **(SEP-NG) at `τ = 2` from (O2) = ∅, narrow (MG)₂^free and the valued shift** (Volume 9, Corollary 9.118.12, part 3, and Remark 9.118.18, of the handbook). -/
theorem separableNoGoodPairTauTwo_of_valuedBasisShift (hO2 : ClassOTwoEmpty.{u} p)
    (hS : ValuedBasisShift.{u} p) (hN : NarrowMGTwoFree.{u} p) :
    SeparableNoGoodPairTauTwo.{u} p :=
  separableNoGoodPairTauTwo_of_narrowMGTwoFree hO2 (changeOfValueBasis_of_valuedBasisShift hS) hN

open T5QThree T5RSplit in
/-- **Target T5 with the leaf HR-NG2 replaced by narrow (MG)₂^free and the valued shift.** This is `Singularity.T5SepNGTauTwo.targetT5_of_narrowMGTwoFree` with (BC) from `changeOfValueBasis_of_valuedBasisShift`.

This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_valuedBasisShift (hO2 : ClassOTwoEmpty.{u} p) (hQ3 : ClassQThreeEmpty.{u} p)
    (hR : ClassORBiM.{u} p) (hQF : T5QFChain.QFChainChoices.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : SeparableCellTwo.{u} p) (hBS : ValuedBasisShift.{u} p)
    (hN : NarrowMGTwoFree.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  targetT5_of_narrowMGTwoFree hO2 hQ3 hR hQF h5 hCC hS
    (changeOfValueBasis_of_valuedBasisShift hBS) hN

end T5ChangeOfValueBasis

end Singularity
