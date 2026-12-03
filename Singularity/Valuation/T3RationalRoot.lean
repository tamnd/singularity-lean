/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalExchange
import Singularity.Valuation.T3StepCriterion

/-!
# The extension to `K(g^{1/p})` in Lemma 7.4.10

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B6 of the proof tree, on rational complete fields. It proves the claims of Lemma 7.4.10 of Volume 9 of the handbook (Lemma 6.11.9) about the field `K(g^{1/p})`. An automorphism `φ` of `K` with `φ g = g'` extends to an isomorphism of valued fields `K(g^{1/p}) → K(g'^{1/p})` that maps `g^{1/p}` to `g'^{1/p}`.

## Main definitions

* `Singularity.T3RationalRoot.pthPowerAdjoinEquiv φ s`: the restriction of an isomorphism `φ : F → F'` to an isomorphism `F^p(s) → F'^p(φ s)`.
* `Singularity.T3RationalRoot.rootEquiv`: for `L = F(y)` with `y ^ p = s` and `L' = F'(y')` with `y' ^ p = φ s`, the isomorphism `L → L'` that extends `φ` and maps `y` to `y'`.

## Main results

* `Singularity.T3RationalRoot.rootEquiv_root`, `Singularity.T3RationalRoot.rootEquiv_algebraMap` and `Singularity.T3RationalRoot.valuation_rootEquiv`: the map `rootEquiv` maps `y` to `y'`, it extends `φ`, and it respects the valuations if `φ` does. Any valuations of `L` and `L'` that extend the valuations of `F` and `F'` are used.
* `Singularity.T3RationalRoot.exists_algEquiv_root`: the same for an isomorphism over a field `k`. This is the last claim of Lemma 7.4.10, part 3 (Lemma 6.11.9, part 3), for a given automorphism.
* `Singularity.T3RationalRoot.exists_algEquiv_apply_eq_root`: Lemma 7.4.10, part 3, in full. For `g ∉ M_j` there is a constant such that each `g'` close enough to `g` is `φ g` for an automorphism `φ` of `K` over `k` that keeps the values, `g' ∉ K^p`, and `φ` extends to an isomorphism of valued fields `K(g^{1/p}) → K(g'^{1/p})` over `k` that maps `g^{1/p}` to `g'^{1/p}`.
* `Singularity.T3RationalRoot.exists_mem_algEquiv_root`: Lemma 7.4.10, part 4, the last claim. For a dense subfield `R` there is `g₀ ∈ R` with `v g₀ = v g` and `g₀ ∉ K^p` such that `K(g^{1/p})` and `K(g₀^{1/p})` are isomorphic valued fields over `k`.
* `Singularity.T3RationalRoot.adjoinRootEquiv`: the same isomorphism for the models `K[X]/(X ^ p - g)` and `K[X]/(X ^ p - g')`.

## The proof

Each element `u` of `L = F(y)` has `u ^ p ∈ F`, and `u ↦ u ^ p` is an isomorphism of `L` onto `F^p(s)` (`T3StepCriterion.frobeniusAdjoinEquiv`). The map `φ` takes `F^p(s)` onto `F'^p(φ s)` (`T3StepCriterion.pthPowerAdjoin_map`). So `rootEquiv` is the composite `L → F^p(s) → F'^p(φ s) → L'`. It is characterized by `σ(u) ^ p = φ(u ^ p)`. Since `u ↦ u ^ p` is injective, this gives `σ y = y'` and `σ a = φ a` for `a ∈ F`. For the valuations, `w'(σ u) ^ p = v'(φ(u ^ p)) = v(u ^ p) = w(u) ^ p`, and `p`-th powers are injective in the group of values. The handbook uses the presentation `F[Y]/(Y ^ p - g)` and the uniqueness of the extension of the valuation in (R1). The proof here gives the same map with no presentation.

## The scope

* The handbook asks in part 4 also that `R(g₀^{1/p})` is in the Setting, that its completion is `K(g₀^{1/p})`, and that `d(R(g₀^{1/p})) = m + 1`, by Lemma 7.4.1 (Lemma 6.11.1). These claims are not proved here.
* The constant of part 3 is the constant of `T3RationalComplete.exists_algEquiv_apply_eq`, with the same change of the condition as there.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.10, parts 3 and 4 (Lemma 6.11.9, parts 3 and 4), with fact (R1).
* The handbook, Volume 9, Section 6.11: Lemma 6.11.9 and fact (P2).
-/

open scoped NNReal

open Polynomial

namespace Singularity

namespace T3RationalRoot

open T3StepCriterion T3RationalComplete

section Root

variable {F F' L L' : Type*} [Field F] [Field F'] [Field L] [Field L'] [Algebra F L]
  [Algebra F' L'] {p : ℕ} [hp : Fact p.Prime] [CharP F p] [CharP F' p]

variable (p) in
/-- **The restriction of an isomorphism to `F^p(s)`.** An isomorphism of fields `φ : F → F'` maps `F^p(s)` onto `F'^p(φ s)`. This is the restricted isomorphism. -/
noncomputable def pthPowerAdjoinEquiv (φ : F ≃+* F') (s : F) :
    pthPowerAdjoin p s ≃+* pthPowerAdjoin p (φ s) where
  toFun x := ⟨φ x, by
    rw [← pthPowerAdjoin_map]
    exact Subfield.mem_map.mpr ⟨x, x.2, rfl⟩⟩
  invFun x := ⟨φ.symm x, by
    have hx : (x : F') ∈ (pthPowerAdjoin p s).map (φ : F →+* F') := by
      rw [pthPowerAdjoin_map]
      exact x.2
    obtain ⟨a, ha, h⟩ := Subfield.mem_map.mp hx
    rw [← h]
    simpa using ha⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x)
  right_inv x := Subtype.ext (φ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul φ (x : F) y)
  map_add' x y := Subtype.ext (map_add φ (x : F) y)

omit hp [CharP F p] [CharP F' p] in
theorem coe_pthPowerAdjoinEquiv (φ : F ≃+* F') (s : F) (x : pthPowerAdjoin p s) :
    (pthPowerAdjoinEquiv p φ s x : F') = φ x :=
  rfl

/-- **The isomorphism of the `p`-th root extensions.** Let `φ : F → F'` be an isomorphism of fields of characteristic `p`. Let `L = F(y)` with `y ^ p = s`, and let `L' = F'(y')` with `y' ^ p = φ s`. Then `L → F^p(s) → F'^p(φ s) → L'`, made of `u ↦ u ^ p`, of `φ` and of the inverse of `u ↦ u ^ p`, is an isomorphism of fields. -/
noncomputable def rootEquiv (φ : F ≃+* F') {s : F} {y : L} (hy : y ^ p = algebraMap F L s)
    (hgen : IntermediateField.adjoin F {y} = ⊤) {y' : L'}
    (hy' : y' ^ p = algebraMap F' L' (φ s)) (hgen' : IntermediateField.adjoin F' {y'} = ⊤) :
    L ≃+* L' :=
  (frobeniusAdjoinEquiv hy hgen).trans
    ((pthPowerAdjoinEquiv p φ s).trans (frobeniusAdjoinEquiv hy' hgen').symm)

variable (φ : F ≃+* F') {s : F} {y : L} (hy : y ^ p = algebraMap F L s)
  (hgen : IntermediateField.adjoin F {y} = ⊤) {y' : L'} (hy' : y' ^ p = algebraMap F' L' (φ s))
  (hgen' : IntermediateField.adjoin F' {y'} = ⊤)

/-- **The defining property of `rootEquiv`.** The `p`-th power of `σ u` is `φ (u ^ p)`, where `u ^ p` is seen in `F`. -/
theorem rootEquiv_pow (u : L) :
    rootEquiv φ hy hgen hy' hgen' u ^ p =
      algebraMap F' L' (φ (frobeniusAdjoinEquiv hy hgen u)) := by
  rw [← algebraMap_frobeniusAdjoinEquiv hy' hgen']
  congr 1
  rw [rootEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
    coe_pthPowerAdjoinEquiv]

/-- **`rootEquiv` extends `φ`.** For `a ∈ F`, the map `rootEquiv` maps `a` to `φ a`. -/
theorem rootEquiv_algebraMap (a : F) :
    rootEquiv φ hy hgen hy' hgen' (algebraMap F L a) = algebraMap F' L' (φ a) := by
  have : CharP L' p := charP_of_algebra (F := F')
  refine frobenius_inj L' p ?_
  rw [frobenius_def, frobenius_def, rootEquiv_pow]
  have h : (frobeniusAdjoinEquiv hy hgen (algebraMap F L a) : F) = a ^ p :=
    (algebraMap F L).injective (by rw [algebraMap_frobeniusAdjoinEquiv, map_pow])
  rw [h, map_pow, map_pow]

/-- **`rootEquiv` maps `y` to `y'`.** -/
theorem rootEquiv_root : rootEquiv φ hy hgen hy' hgen' y = y' := by
  have : CharP L' p := charP_of_algebra (F := F')
  refine frobenius_inj L' p ?_
  rw [frobenius_def, frobenius_def, rootEquiv_pow, hy']
  have h : (frobeniusAdjoinEquiv hy hgen y : F) = s :=
    (algebraMap F L).injective (by rw [algebraMap_frobeniusAdjoinEquiv, hy])
  rw [h]

/-- **`rootEquiv` respects the valuations.** Let `v` and `v'` be valuations of `F` and `F'` with `v' ∘ φ = v`, and let `w` and `w'` be valuations of `L` and `L'` that extend `v` and `v'`. Then `w' ∘ σ = w` for `σ = rootEquiv`. -/
theorem valuation_rootEquiv {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀}
    {v' : Valuation F' Γ₀} (hv : ∀ a, v' (φ a) = v a) {w : Valuation L Γ₀}
    {w' : Valuation L' Γ₀} (hw : ∀ a, w (algebraMap F L a) = v a)
    (hw' : ∀ a, w' (algebraMap F' L' a) = v' a) (u : L) :
    w' (rootEquiv φ hy hgen hy' hgen' u) = w u := by
  rw [← pow_eq_pow_iff hp.out.ne_zero, ← map_pow, rootEquiv_pow, hw', hv, ← hw,
    algebraMap_frobeniusAdjoinEquiv, map_pow]

end Root

section Algebra

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **The extension of an automorphism to `F(s^{1/p})`.** Volume 9, Lemma 7.4.10, part 3, of the handbook (Lemma 6.11.9, part 3), the last claim. Let `φ` be an automorphism of `F` over `k` with `v ∘ φ = v`. Let `L = F(y)` with `y ^ p = s`, and let `L' = F(y')` with `y' ^ p = φ s`. Let `w` and `w'` be valuations of `L` and `L'` that extend `v`. Then there is an isomorphism `σ : L → L'` over `k` with `σ y = y'`, `σ a = φ a` for `a ∈ F`, and `w' ∘ σ = w`. -/
theorem exists_algEquiv_root {L L' : Type*} [Field L] [Field L'] [Algebra F L] [Algebra F L']
    [Algebra k L] [Algebra k L'] [IsScalarTower k F L] [IsScalarTower k F L'] (φ : F ≃ₐ[k] F)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀}
    (hv : ∀ a, v (φ a) = v a) {s : F} {y : L} (hy : y ^ p = algebraMap F L s)
    (hgen : IntermediateField.adjoin F {y} = ⊤) {y' : L'} (hy' : y' ^ p = algebraMap F L' (φ s))
    (hgen' : IntermediateField.adjoin F {y'} = ⊤) {w : Valuation L Γ₀} {w' : Valuation L' Γ₀}
    (hw : ∀ a, w (algebraMap F L a) = v a) (hw' : ∀ a, w' (algebraMap F L' a) = v a) :
    ∃ σ : L ≃ₐ[k] L', σ y = y' ∧ (∀ a, σ (algebraMap F L a) = algebraMap F L' (φ a)) ∧
      ∀ u, w' (σ u) = w u := by
  let σ₀ := rootEquiv (φ : F ≃+* F) hy hgen hy' hgen'
  have hσ₀ : ∀ a, σ₀ (algebraMap F L a) = algebraMap F L' (φ a) :=
    rootEquiv_algebraMap (φ : F ≃+* F) hy hgen hy' hgen'
  refine ⟨{ σ₀ with commutes' := fun c => ?_ }, rootEquiv_root (φ : F ≃+* F) hy hgen hy' hgen',
    hσ₀, valuation_rootEquiv (φ : F ≃+* F) hy hgen hy' hgen' hv hw hw'⟩
  show σ₀ (algebraMap k L c) = algebraMap k L' c
  rw [IsScalarTower.algebraMap_apply k F L, hσ₀, AlgEquiv.commutes,
    ← IsScalarTower.algebraMap_apply]

/-- **The model `F[X]/(X ^ p - s)`.** The isomorphism of `rootEquiv` for the fields `F[X]/(X ^ p - s)` and `F[X]/(X ^ p - φ s)`. -/
noncomputable def adjoinRootEquiv (φ : F ≃+* F) (s : F) [Fact (Irreducible (X ^ p - C s))]
    [Fact (Irreducible (X ^ p - C (φ s)))] :
    AdjoinRoot (X ^ p - C s) ≃+* AdjoinRoot (X ^ p - C (φ s)) :=
  rootEquiv φ (adjoinRoot_root_pow p s) (adjoinRoot_adjoin_eq_top p s)
    (adjoinRoot_root_pow p (φ s)) (adjoinRoot_adjoin_eq_top p (φ s))

/-- **The model isomorphism maps the root to the root.** -/
theorem adjoinRootEquiv_root (φ : F ≃+* F) (s : F) [Fact (Irreducible (X ^ p - C s))]
    [Fact (Irreducible (X ^ p - C (φ s)))] :
    adjoinRootEquiv φ s (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  rootEquiv_root φ _ _ _ _

/-- **The model isomorphism extends `φ`.** -/
theorem adjoinRootEquiv_of (φ : F ≃+* F) (s : F) [Fact (Irreducible (X ^ p - C s))]
    [Fact (Irreducible (X ^ p - C (φ s)))] (a : F) :
    adjoinRootEquiv φ s (AdjoinRoot.of _ a) = AdjoinRoot.of _ (φ a) :=
  rootEquiv_algebraMap φ _ _ _ _ a

end Algebra

section Complete

universe u u'

variable {K : Type*} [Field K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]
  [CompleteSpace K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {ζ : ι → K}

/-- **Lemma 7.4.10, part 3.** Volume 9, Lemma 7.4.10, part 3, of the handbook (Lemma 6.11.9, part 3). Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ζ`, let `k` be a perfect field with an algebra map into `K`, and let `g ∉ M_j = K^p(ζ_i : i ≠ j)`. There is `Kc ≥ 1` with the following property. Let `η` satisfy `Kc ^ 2 * (Kc * η) ^ (p - 1) < 1`, and let `v (g' - g) ≤ η * v g`. Then some automorphism `φ` of `K` over `k` that keeps the values maps `g` to `g'`, and `g' ∉ K^p`. For each field `L = K(y)` with `y ^ p = g` and each field `L' = K(y')` with `y' ^ p = g'`, with valuations `w` and `w'` that extend the valuation of `K`, the map `φ` extends to an isomorphism `σ : L → L'` over `k` with `σ y = y'` and `w' ∘ σ = w`. -/
theorem exists_algEquiv_apply_eq_root (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] (hζ : IsPBasisFamily p ζ) {g : K} {j : ι}
    (hg : g ∉ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ)) :
    ∃ Kc : ℝ≥0, 1 ≤ Kc ∧ ∀ η : ℝ≥0, Kc ^ 2 * (Kc * η) ^ (p - 1) < 1 → ∀ g' : K,
      Valued.v (g' - g) ≤ η * Valued.v g →
      ∃ φ : K ≃ₐ[k] K, φ g = g' ∧ (∀ x, Valued.v (φ x) = Valued.v x) ∧
        g' ∉ pthPowers K p ∧
        ∀ (L : Type u) (L' : Type u') [Field L] [Field L'] [Algebra K L] [Algebra K L']
          [Algebra k L] [Algebra k L'] [IsScalarTower k K L] [IsScalarTower k K L'] (y : L)
          (y' : L'), y ^ p = algebraMap K L g → IntermediateField.adjoin K {y} = ⊤ →
          y' ^ p = algebraMap K L' g' → IntermediateField.adjoin K {y'} = ⊤ →
          ∀ (w : Valuation L ℝ≥0) (w' : Valuation L' ℝ≥0),
            (∀ a, w (algebraMap K L a) = Valued.v a) →
            (∀ a, w' (algebraMap K L' a) = Valued.v a) →
            ∃ σ : L ≃ₐ[k] L', σ y = y' ∧
              (∀ a, σ (algebraMap K L a) = algebraMap K L' (φ a)) ∧ ∀ u, w' (σ u) = w u := by
  obtain ⟨Kc, h1, hKc⟩ := exists_algEquiv_apply_eq k hζ hg
  refine ⟨Kc, h1, fun η hη g' hg' => ?_⟩
  obtain ⟨φ, hφg, hv, -, -, -, hgp⟩ := hKc η hη g' hg'
  refine ⟨φ, hφg, hv, hgp, fun L L' _ _ _ _ _ _ _ _ y y' hy hgen hy' hgen' w w' hw hw' => ?_⟩
  rw [← hφg] at hy'
  exact exists_algEquiv_root φ hv hy hgen hy' hgen' hw hw'

/-- **Lemma 7.4.10, part 4, the last claim.** Volume 9, Lemma 7.4.10, part 4, of the handbook (Lemma 6.11.9, part 4), the isomorphism. Let `K`, `ζ`, `k`, `g` and `j` be as in `exists_algEquiv_apply_eq_root`, and let `R` be a dense subfield of `K`. Then there is `g₀ ∈ R` with `v g₀ = v g` and `g₀ ∉ K^p` with the following property. For each field `L = K(y)` with `y ^ p = g` and each field `L' = K(y₀)` with `y₀ ^ p = g₀`, with valuations `w` and `w'` that extend the valuation of `K`, there is an isomorphism `σ : L → L'` over `k` with `σ y = y₀` and `w' ∘ σ = w`. So `K(g^{1/p})` is isomorphic, as a valued field over `k`, to `K(g₀^{1/p})`. -/
theorem exists_mem_algEquiv_root (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] (hζ : IsPBasisFamily p ζ) {g : K} {j : ι}
    (hg : g ∉ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ)) {R : Subfield K}
    (hR : DenseSubfield (Valued.v : Valuation K ℝ≥0) R) :
    ∃ g₀ ∈ R, Valued.v g₀ = Valued.v g ∧ g₀ ∉ pthPowers K p ∧
      ∀ (L : Type u) (L' : Type u') [Field L] [Field L'] [Algebra K L] [Algebra K L']
        [Algebra k L] [Algebra k L'] [IsScalarTower k K L] [IsScalarTower k K L'] (y : L)
        (y₀ : L'), y ^ p = algebraMap K L g → IntermediateField.adjoin K {y} = ⊤ →
        y₀ ^ p = algebraMap K L' g₀ → IntermediateField.adjoin K {y₀} = ⊤ →
        ∀ (w : Valuation L ℝ≥0) (w' : Valuation L' ℝ≥0),
          (∀ a, w (algebraMap K L a) = Valued.v a) →
          (∀ a, w' (algebraMap K L' a) = Valued.v a) →
          ∃ σ : L ≃ₐ[k] L', σ y = y₀ ∧ ∀ u, w' (σ u) = w u := by
  obtain ⟨g₀, hg₀, hval, hgp, φ, hφg, hv, -, -⟩ := exists_mem_algEquiv_apply_eq k hζ hg hR
  refine ⟨g₀, hg₀, hval, hgp, fun L L' _ _ _ _ _ _ _ _ y y₀ hy hgen hy₀ hgen₀ w w' hw hw' => ?_⟩
  rw [← hφg] at hy₀
  obtain ⟨σ, hσ, -, hσw⟩ := exists_algEquiv_root φ hv hy hgen hy₀ hgen₀ hw hw'
  exact ⟨σ, hσ, hσw⟩

end Complete

end T3RationalRoot

end Singularity
