/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7PairCriterion
import Singularity.Valuation.T7RationalFields
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Module

/-!
# The field of the line (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic core of Section 11.48 of Volume 9 of the handbook, "Pairs over a field that is not rational". As in `Singularity.T7PairCriterion`, the field `L = k(u)` has a finite `p`-basis `B` over `k`, `E / L` is a separable extension, and `k E^p` is `Singularity.Algebra.pSubring k p`. The partial derivative `∂_b a` is the coordinate of `da` at `db` in `Ω_{E/k}` (`partialD`), and `L_a` is the field generated over `L` by the ratios of the partial derivatives of `a` (`lineField`). A ring "carries a pair for `a`" when some `g ∈ L` lies in `k E^p(a) \ k E^p`.

## Main results

* `lineField_le_iff`, `lineField_eq_bot_iff`, `lineField_eq_of_adjoin_eq` and `lineField_eq_of_isPBasis` (Theorem 11.48.1, part 1): for a field `L'` between `L` and `E`, `E · da ∩ Ω_{L'} ≠ 0` if and only if `L_a ⊆ L'`. There is a pair for `a` if and only if `L_a = L`. The field `L_a` depends only on `k E^p(a)`, and not on the choice of the `p`-basis.
* `lineField_eq_bot_iff_finrank` and `lineField_eq_bot_iff_trace_finrank` (Theorem 11.48.1, part 2): for a basis `(b_l)` of `E` over `L` and `da = ∑_l b_l ω_l` with `ω_l ∈ Ω_L`, there is a pair if and only if the `ω_l` span a space of dimension `1`. The same holds for the forms `d Tr_{E/L}(ε a)` with `ε ∈ k E^p`.
* `forall_mem_lineField_iff`, `mem_fixingSubgroup_lineField_iff`, `finrank_lineField`, `lineField_eq_bot_iff_forall_galois` and `lineField_eq_bot_iff_generators` (Theorem 11.48.1, part 3, for `N = E` Galois over `L`): `σ` fixes `L_a` if and only if `σ(a) ∈ k E^p(a)`, `[L_a : L]` is the index of this stabilizer, and there is a pair if and only if `σ(a) ∈ k E^p(a)` for each `σ` in a set of generators.
* `exists_D_trace_ne_zero`, `trace_mem_adjoin`, `pair_iff_exists_trace` and `trace_image_adjoin` (Theorem 11.48.1, part 4): if there is a pair, then some `ε ∈ k E^p` gives `F = Tr_{E/L}(ε a)` with `dF ≠ 0`, each such `F` lies in `k E^p(a) \ k E^p`, and `Tr_{E/L}(k E^p(a)) = k L^p(g) = k E^p(a) ∩ L`.
* `lineField_pow_mul_add`, `exists_lineField_eq` and `exists_not_pair` (Proposition 11.48.2): for `a = θ ^ p u₁ + u₂`, `L_a = L(θ)`. So each field between `L` and `E` is some `L_a`, and if `E ≠ L`, then some `a` has no pair.
* `adjoin_pow_eq` (Exercise 4): `L(θ ^ p) = L(θ)` for `E / L` separable.
* `simpleForm`, `D_eq_sum_simpleForm`, `pair_iff_finrank_simpleForm`, `pair_iff_minors` and `D_eq_of_artinSchreier` (Theorem 11.48.3): for `E = L(θ)` with `dθ ∈ Ω_L` and `a = ∑ g_i θ^i`, `da = ∑ θ^i ω_i` with `ω_i = dg_i + (i + 1) g_(i+1) dθ`. There is a pair if and only if the `ω_i` span a space of dimension `1`. For `a = g_0 + g_1 θ` this is the vanishing of `dg_1 ∧ (dg_0 + g_1 dθ)`, stated with the `2 × 2` minors. If `θ ^ q - λ θ = b`, then `dθ = -λ⁻¹ db`.
* `hermitian_eq`, `hermitian_c_eq`, `chi_artinSchreier`, `V_artinSchreier`, `W_eq_mul_v` and `UW_eq_and_V_eq` (Proposition 11.48.4, parts 2 to 6, and Exercises 1 and 2): the equations `W ^ p + W = c`, `c = z + z ^ p y ^ (p ^ 2 - 1)`, `χ ^ p + χ = y ^ (p + 1) (W ^ p + W)` and `V ^ (p ^ 2) - V = (s ^ p + s) y ^ p`, and `W = z v`, `U W = z⁺ v` and `V = z⁺ y ^ (p + 1)`.
* `derivation_W`, `derivation_chi`, `derivation_V`, `derivation_s` and `smul_derivation_chi` (Proposition 11.48.4, parts 3 to 5, Exercises 2 and 3, and Example 11.48.6): `dW = V ^ p dU + U ^ p dV`, the form `dχ`, `dV = -y ^ p ds`, `ds = -U ^ p dV` and `U dχ = U ^ (-p) dW - U ^ (-p-1) (W ^ p + W) dU`, for each derivation.
* `adjoin_s_eq_adjoin_V` (Exercise 3): `k K^p(s) = k K^p(V)`, so `E_1(s^(1/p)) = E_1(τ^(1/p))`.
* `W_pow_eq`, `s_eq_chi`, `forms_over_LW`, `forms_over_L''`, `UW_add_eq` and `a₁_eq` (Example 11.48.6, items 4 to 7): the expressions of the test elements over `L`, `L_W` and `L''`, `U W + x₂ ^ p V = z⁺ (v + x₂ ^ p y ^ (p + 1))`, and `a₁ = (y x₃) ^ p z (1 + v μ) = x₂ ^ p z⁺ (v + μ⁻¹)`.
* `eta_bounds` (Proposition 11.48.4, part 1, and Exercise 6, the arithmetic): `0 < η < 1/p`, `-p η + β = 1/p`, `p β - η > 1/p` and `1/p - η > 0`.

In the identities, the elements `y = U⁻¹`, `z⁺ = z / y` and `μ = x₂ ^ p x₃ ^ (-p) y ^ (-p-1)` are given by the equations `U y = 1`, `z⁺ y = z` and `μ x₃ ^ p y ^ (p + 1) = x₂ ^ p`. These equations are the definitions, not the conclusions. No hypothesis is a claim of the handbook.

## What is not proved

* The valuations, the good rings, type T and the steps are not in this module. So Proposition 11.48.4, parts 1, 2, 5 and 6, is in Lean only for its identities: the values, the good rings `S`, `S''` and `S⁺`, the residue of `v` and the congruence `W ≡ z` modulo `𝔪_S^2` are not in Lean. Corollary 11.48.5, the conclusions on unobstructed steps in Example 11.48.6, Problem 11.48.7 and Exercise 5 are not in Lean.
* The degrees and Galois groups of Proposition 11.48.4, parts 3 to 5, and the algebraic independence of part 1, are not in Lean.
* Theorem 11.48.1, part 3, is in Lean for `N = E` Galois over `L`, not for a general Galois extension `N ⊇ E`. The degree is the index of the stabilizer; the count of the distinct fields `N^p(σ(a))` is not stated. The dual basis of part 2 is not in Lean; the trace form is stated with all `ε ∈ k E^p`.
* The exterior product `Ω^2_L` is not used. Theorem 11.48.3, part 2, is stated with the `2 × 2` minors of the coordinates. The forms and exterior products of the test elements in Example 11.48.6 are not computed in Lean, except the identities above.

## References

* The handbook, Volume 9, Section 11.48 (Theorem 11.48.1, Proposition 11.48.2, Theorem 11.48.3, Proposition 11.48.4, Example 11.48.6, Exercises 1 to 4 and 6), and Lemma 11.46.4.
-/

open Module

namespace Singularity

namespace T7LineField

open Singularity.Algebra Singularity.T7PairCriterion

/-! ### The field `L_a` -/

section Line

variable {k L E : Type*} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [Algebra L E]
  [IsScalarTower k L E] {p : ℕ} [hp : Fact p.Prime] [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] {B : Finset L}

/-- The tower `k ⊆ L' ⊆ E` for a field `L'` between `L` and `E`. -/
instance isScalarTower_intermediateField (S : IntermediateField L E) : IsScalarTower k S E :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The partial derivative `∂_b a` of `a ∈ E` for a finite `p`-basis `B` of `L`: the coordinate of `da` at `db` in `Ω_{E/k}`. -/
noncomputable def partialD (hB : IsPBasis k p B) (a : E) (b : B) : E :=
  (dBasisExt (E := E) hB).repr (KaehlerDifferential.D k E a) b

/-- **The field `L_a` of Theorem 11.48.1** (Volume 9 of the handbook). It is the field generated over `L` by the ratios `∂_i a / ∂_j a` of the partial derivatives of `a`. In Lean the ratio with `∂_j a = 0` is `0`, which lies in `L`, so it does not change the field. -/
noncomputable def lineField (hB : IsPBasis k p B) (a : E) : IntermediateField L E :=
  IntermediateField.adjoin L
    (Set.range fun ij : B × B => partialD hB a ij.1 / partialD hB a ij.2)

theorem partialD_algebraMap (hB : IsPBasis k p B) (x : L) (b : B) :
    partialD hB (algebraMap L E x) b =
      algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L x) b) :=
  dBasisExt_repr hB x b

omit [CharP L p] in
theorem partialD_of_D_eq_smul (hB : IsPBasis k p B) {a g μ : E}
    (h : KaehlerDifferential.D k E g = μ • KaehlerDifferential.D k E a) (b : B) :
    partialD hB g b = μ * partialD hB a b := by
  rw [partialD, h, map_smul, Finsupp.smul_apply, smul_eq_mul, partialD]

omit [CharP L p] in
theorem partialD_pSubring_mul (hB : IsPBasis k p B) {c : E} (hc : c ∈ pSubring (K := E) k p)
    (a : E) (b : B) : partialD hB (c * a) b = c * partialD hB a b :=
  partialD_of_D_eq_smul hB (derivation_map_pSubring_mul _ ⟨c, hc⟩ a) b

omit [CharP L p] in
/-- The form `da` is the sum of the `∂_b a db`. -/
theorem D_eq_sum_partialD (hB : IsPBasis k p B) (a : E) :
    KaehlerDifferential.D k E a =
      ∑ b, partialD hB a b • KaehlerDifferential.D k E (algebraMap L E b) := by
  conv_lhs => rw [← (dBasisExt (E := E) hB).sum_repr (KaehlerDifferential.D k E a)]
  simp only [partialD, dBasisExt_apply]

omit [CharP L p] in
theorem D_ne_zero (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    KaehlerDifferential.D k E a ≠ 0 := by
  classical
  rwa [Ne, D_eq_zero_iff (isPBasis_image (E := E) hB)]

omit [CharP L p] in
theorem exists_partialD_ne_zero (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) : ∃ b, partialD hB a b ≠ 0 := by
  by_contra! H
  exact D_ne_zero hB ha (by rw [D_eq_sum_partialD hB a]; simp [H])

omit [CharP L p] in
/-- **Theorem 11.48.1, part 1, the forms of `Ω_{L'}`** (Volume 9 of the handbook). Let `L'` be a field between `L` and `E`. A form lies in `Ω_{L'}`, the `L'`-span of the `dg` with `g ∈ L'`, if and only if its coordinates in the basis `(db)` lie in `L'`. -/
theorem mem_omegaImage_iff_forall (hB : IsPBasis k p B) (S : IntermediateField L E)
    (ω : Ω[E⁄k]) :
    ω ∈ omegaImage k S E ↔ ∀ b, (dBasisExt (E := E) hB).repr ω b ∈ S := by
  constructor
  · intro hω
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      have hx : KaehlerDifferential.D k S x ∈ Submodule.span S
          (Set.range fun b : B => KaehlerDifferential.D k S (algebraMap L S b)) :=
        span_D_algebraMap (E := S) hB (Submodule.mem_top)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hx
      have h2 : KaehlerDifferential.D k E (algebraMap S E x) =
          ∑ b, (c b : E) • dBasisExt (E := E) hB b := by
        rw [← KaehlerDifferential.map_D k k S E x, ← hc, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, KaehlerDifferential.map_D, dBasisExt_apply, ← algebraMap_smul E (c b)]
        rfl
      intro b
      simp only
      rw [h2, Module.Basis.repr_sum_self]
      exact (c b).2
    | zero => simp
    | add y z _ _ hy hz => intro b; simpa using add_mem (hy b) (hz b)
    | smul r y _ hy =>
      intro b
      change (dBasisExt (E := E) hB).repr ((r : E) • y) b ∈ S
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem r.2 (hy b)
  · intro h
    rw [← (dBasisExt (E := E) hB).sum_repr ω]
    refine Submodule.sum_mem _ fun b _ => ?_
    have : (dBasisExt (E := E) hB).repr ω b • dBasisExt (E := E) hB b =
        (⟨_, h b⟩ : S) • KaehlerDifferential.D k E (algebraMap S E (algebraMap L S b)) := by
      rw [dBasisExt_apply, ← algebraMap_smul E]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [CharP L p] in
/-- The coordinate form of Theorem 11.48.1, part 1. For `a ∉ k E^p` and a field `L'` between `L` and `E`, the line `E · da` has a nonzero form with all its coordinates in `L'` if and only if `L_a ⊆ L'`. -/
theorem exists_coord_mem_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (S : IntermediateField L E) :
    (∃ ω : Ω[E⁄k], ω ≠ 0 ∧ ω ∈ E ∙ KaehlerDifferential.D k E a ∧
      ∀ b, (dBasisExt (E := E) hB).repr ω b ∈ S) ↔ lineField hB a ≤ S := by
  constructor
  · rintro ⟨ω, hω0, hωa, hωS⟩
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.mp hωa
    have he : e ≠ 0 := by
      rintro rfl
      exact hω0 (zero_smul _ _)
    have hc : ∀ b, (dBasisExt (E := E) hB).repr (e • KaehlerDifferential.D k E a) b =
        e * partialD hB a b := fun b => by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, partialD]
    rw [lineField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have := div_mem (hωS i) (hωS j)
    rwa [hc, hc, mul_div_mul_left _ _ he] at this
  · intro h
    obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
    refine ⟨(partialD hB a j)⁻¹ • KaehlerDifferential.D k E a, ?_,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), fun b => ?_⟩
    · rw [Ne, smul_eq_zero, not_or]
      exact ⟨inv_ne_zero hj, D_ne_zero hB ha⟩
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← partialD, inv_mul_eq_div]
      exact h (IntermediateField.subset_adjoin _ _ ⟨(b, j), rfl⟩)

omit [CharP L p] in
/-- **Theorem 11.48.1, part 1, the smallest field** (Volume 9 of the handbook). Let `a ∈ E \ k E^p` and let `L'` be a field between `L` and `E`. Then `E · da ∩ Ω_{L'} ≠ 0` if and only if `L_a ⊆ L'`. -/
theorem lineField_le_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (S : IntermediateField L E) :
    (∃ ω : Ω[E⁄k], ω ≠ 0 ∧ ω ∈ E ∙ KaehlerDifferential.D k E a ∧ ω ∈ omegaImage k S E) ↔
      lineField hB a ≤ S := by
  simp_rw [mem_omegaImage_iff_forall hB S]
  exact exists_coord_mem_iff hB ha S

/-- **Theorem 11.48.1, part 1, the pair condition** (Volume 9 of the handbook). Let `a ∈ E \ k E^p`. Some `g ∈ L` lies in `k E^p(a) \ k E^p` if and only if `L_a = L`. -/
theorem lineField_eq_bot_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔
      ∃ g : L, algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
        algebraMap L E g ∉ pSubring (K := E) k p := by
  rw [pair_criterion hB ha, ← le_bot_iff, ← exists_coord_mem_iff hB ha]
  refine exists_congr fun ω => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [mem_omegaImage_iff hB]
  simp only [IntermediateField.mem_bot, Set.mem_range]
  constructor
  · intro h
    choose c hc using h
    exact ⟨c, fun b => (hc b).symm⟩
  · rintro ⟨c, hc⟩ b
    exact ⟨c b, (hc b).symm⟩

omit [CharP L p] in
/-- **Theorem 11.48.1, part 1, the invariance** (Volume 9 of the handbook). If `g ∈ k E^p(a) \ k E^p`, then `L_g = L_a`. So `L_a` depends only on the field `k E^p(a)`. -/
theorem lineField_eq_of_mem_adjoin (hB : IsPBasis k p B) {a g : E}
    (ha : a ∉ pSubring (K := E) k p)
    (hg : g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : g ∉ pSubring (K := E) k p) :
    lineField hB g = lineField hB a := by
  classical
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp
    ((mem_adjoin_iff (isPBasis_image (E := E) hB) ha g).mp hg)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact D_ne_zero hB hg' (by rw [← hμ, zero_smul])
  have h := partialD_of_D_eq_smul hB hμ.symm
  unfold lineField
  congr 2
  funext ij
  rw [h, h, mul_div_mul_left _ _ hμ0]

omit [CharP L p] in
/-- **Theorem 11.48.1, part 1, the invariance** (Volume 9 of the handbook). If `k E^p(a) = k E^p(a')` for `a, a' ∉ k E^p`, then `L_a = L_{a'}`. -/
theorem lineField_eq_of_adjoin_eq (hB : IsPBasis k p B) {a a' : E}
    (ha : a ∉ pSubring (K := E) k p) (ha' : a' ∉ pSubring (K := E) k p)
    (h : IntermediateField.adjoin (pSubring (K := E) k p) {a} =
      IntermediateField.adjoin (pSubring (K := E) k p) {a'}) :
    lineField hB a' = lineField hB a :=
  lineField_eq_of_mem_adjoin hB ha (h ▸ IntermediateField.mem_adjoin_simple_self _ a') ha'

omit [CharP L p] in
/-- **Theorem 11.48.1, part 1, no choice of `p`-basis** (Volume 9 of the handbook). The field `L_a` does not depend on the choice of the finite `p`-basis of `L`. -/
theorem lineField_eq_of_isPBasis (hB : IsPBasis k p B) {B' : Finset L} (hB' : IsPBasis k p B')
    {a : E} (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = lineField hB' a :=
  le_antisymm ((lineField_le_iff hB ha _).mp ((lineField_le_iff hB' ha _).mpr le_rfl))
    ((lineField_le_iff hB' ha _).mp ((lineField_le_iff hB ha _).mpr le_rfl))

omit [CharP L p] in
/-- The pair condition `L_a = L` in coordinates: the partial derivatives of `a` are `μ c_b` for one `μ ∈ E` and some `c_b ∈ L`. -/
theorem lineField_eq_bot_iff_exists (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔ ∃ μ : E, ∃ c : B → L, ∀ b, partialD hB a b = μ * algebraMap L E (c b) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
    have hmem : ∀ b, partialD hB a b / partialD hB a j ∈ Set.range (algebraMap L E) := by
      intro b
      have : partialD hB a b / partialD hB a j ∈ lineField hB a :=
        IntermediateField.subset_adjoin _ _ ⟨(b, j), rfl⟩
      rw [h] at this
      exact IntermediateField.mem_bot.mp this
    choose c hc using hmem
    exact ⟨partialD hB a j, c, fun b => by rw [hc b, mul_div_cancel₀ _ hj]⟩
  · rintro ⟨μ, c, hc⟩
    rw [← le_bot_iff, lineField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [hc]
    by_cases hμ : μ = 0
    · simp [hμ]
    · rw [mul_div_mul_left _ _ hμ, ← map_div₀]
      exact IntermediateField.algebraMap_mem _ _

/-- The coordinates of the image in `Ω_{E/k}` of a form of `Ω_{L/k}` are the images of its coordinates. -/
theorem repr_map (hB : IsPBasis k p B) (ω : Ω[L⁄k]) (b : B) :
    (dBasisExt (E := E) hB).repr (KaehlerDifferential.map k k L E ω) b =
      algebraMap L E ((dBasis hB).repr ω b) := by
  have h : KaehlerDifferential.map k k L E ω =
      ∑ c, algebraMap L E ((dBasis hB).repr ω c) • dBasisExt (E := E) hB c := by
    conv_lhs => rw [← (dBasis hB).sum_repr ω]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, dBasis_apply, KaehlerDifferential.map_D, dBasisExt_apply, algebraMap_smul]
  rw [h, Module.Basis.repr_sum_self]

/-- The partial derivatives of `a = ∑_l b_l ω_l` for a basis `(b_l)` of `E` over `L` and forms `ω_l ∈ Ω_L`. -/
theorem partialD_eq_sum_basis (hB : IsPBasis k p B) {ι : Type*} [Fintype ι]
    (v : Module.Basis ι L E) {a : E} {ω : ι → Ω[L⁄k]}
    (hω : KaehlerDifferential.D k E a = ∑ l, v l • KaehlerDifferential.map k k L E (ω l))
    (b : B) : partialD hB a b = ∑ l, v l * algebraMap L E ((dBasis hB).repr (ω l) b) := by
  rw [partialD, hω, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    repr_map]

/-- A family of vectors, not all zero, lies on one line if and only if its span has dimension `1`. -/
theorem exists_line_iff_finrank {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ω : ι → V) (h : ∃ l, ω l ≠ 0) :
    (∃ η : V, ∀ l, ω l ∈ K ∙ η) ↔ finrank K (Submodule.span K (Set.range ω)) = 1 := by
  constructor
  · rintro ⟨η, hη⟩
    have hle : Submodule.span K (Set.range ω) ≤ K ∙ η :=
      Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hη l)
    obtain ⟨l, hl⟩ := h
    have hη0 : η ≠ 0 := by
      rintro rfl
      exact hl (by simpa using hη l)
    have h1 : finrank K (Submodule.span K (Set.range ω)) ≤ 1 :=
      (Submodule.finrank_mono hle).trans (finrank_span_singleton hη0).le
    have h0 : finrank K (Submodule.span K (Set.range ω)) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero]
      intro hbot
      have hmem := Submodule.subset_span (R := K) (Set.mem_range_self (f := ω) l)
      rw [hbot] at hmem
      exact hl ((Submodule.mem_bot K).mp hmem)
    omega
  · intro h1
    obtain ⟨η, -, hη⟩ := finrank_eq_one_iff'.mp h1
    refine ⟨(η : V), fun l => ?_⟩
    obtain ⟨c, hc⟩ := hη ⟨ω l, Submodule.subset_span (Set.mem_range_self l)⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

/-- **Theorem 11.48.1, part 2, the rank form** (Volume 9 of the handbook). Let `(b_l)` be a basis of `E` over `L`, and let `da = ∑_l b_l ω_l` with `ω_l ∈ Ω_L`. Then `L_a = L` if and only if the forms `ω_l` lie on one line of `Ω_L`. -/
theorem lineField_eq_bot_iff_line (hB : IsPBasis k p B) {ι : Type*} [Fintype ι]
    (v : Module.Basis ι L E) {a : E} (ha : a ∉ pSubring (K := E) k p) {ω : ι → Ω[L⁄k]}
    (hω : KaehlerDifferential.D k E a = ∑ l, v l • KaehlerDifferential.map k k L E (ω l)) :
    lineField hB a = ⊥ ↔ ∃ η : Ω[L⁄k], ∀ l, ω l ∈ L ∙ η := by
  rw [lineField_eq_bot_iff_exists hB ha]
  have hpart := partialD_eq_sum_basis hB v hω
  constructor
  · rintro ⟨μ, c, hc⟩
    refine ⟨∑ b, c b • dBasis hB b, fun l => Submodule.mem_span_singleton.mpr
      ⟨v.repr μ l, (dBasis hB).ext_elem fun b => ?_⟩⟩
    have hcoord : v.repr (partialD hB a b) l = (dBasis hB).repr (ω l) b := by
      have : ∑ l', v l' * algebraMap L E ((dBasis hB).repr (ω l') b) =
          ∑ l', (dBasis hB).repr (ω l') b • v l' := by
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Algebra.smul_def, mul_comm]
      rw [hpart b, this, v.repr_sum_self]
    rw [← hcoord, hc b, mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
      map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_sum_self, mul_comm]
  · rintro ⟨η, hη⟩
    choose r hr using fun l => Submodule.mem_span_singleton.mp (hη l)
    refine ⟨∑ l, v l * algebraMap L E (r l), fun b => (dBasis hB).repr η b, fun b => ?_⟩
    rw [hpart b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hr l, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc]

/-- **Theorem 11.48.1, part 2, the rank form** (Volume 9 of the handbook). Let `(b_l)` be a basis of `E` over `L`, and let `da = ∑_l b_l ω_l` with `ω_l ∈ Ω_L`. Then `L_a = L` if and only if the `L`-vector space spanned by the `ω_l` has dimension `1`. -/
theorem lineField_eq_bot_iff_finrank (hB : IsPBasis k p B) {ι : Type*} [Fintype ι]
    (v : Module.Basis ι L E) {a : E} (ha : a ∉ pSubring (K := E) k p) {ω : ι → Ω[L⁄k]}
    (hω : KaehlerDifferential.D k E a = ∑ l, v l • KaehlerDifferential.map k k L E (ω l)) :
    lineField hB a = ⊥ ↔ finrank L (Submodule.span L (Set.range ω)) = 1 := by
  have : Module.Finite L Ω[L⁄k] := Module.Finite.of_basis (dBasis hB)
  rw [lineField_eq_bot_iff_line hB v ha hω]
  refine exists_line_iff_finrank ω ?_
  by_contra! H
  exact D_ne_zero hB ha (by rw [hω]; simp [H])

/-! ### Elements of `E` over the basis of `p`-monomials -/

omit [CharP L p] in
theorem sum_monBasisExt [DecidableEq L] (hB : IsPBasis k p B) (y : E) :
    y = ∑ α, ((monBasisExt (E := E) hB).repr y α : E) * algebraMap L E (pMonomial B α) := by
  conv_lhs => rw [← (monBasisExt (E := E) hB).sum_repr y]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [monBasisExt_apply, Subring.smul_def, smul_eq_mul]

omit [CharP L p] in
/-- The field `E` is the `L`-span of `k E^p`. -/
theorem mem_span_pSubring (hB : IsPBasis k p B) (y : E) :
    y ∈ Submodule.span L (pSubring (K := E) k p : Set E) := by
  classical
  rw [sum_monBasisExt hB y]
  refine Submodule.sum_mem _ fun α _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (SetLike.coe_mem _))

/-- The partial derivatives of `∑_α f_α u^α` with `f_α ∈ k E^p`. -/
theorem partialD_sum [DecidableEq L] (hB : IsPBasis k p B)
    (f : (B → Fin p) → pSubring (K := E) k p) (b : B) :
    partialD hB (∑ α, (f α : E) * algebraMap L E (pMonomial B α)) b =
      ∑ α, (f α : E) *
        algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L (pMonomial B α)) b) := by
  have hD : KaehlerDifferential.D k E (∑ α, (f α : E) * algebraMap L E (pMonomial B α)) =
      ∑ α, (f α : E) • KaehlerDifferential.D k E (algebraMap L E (pMonomial B α)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => derivation_map_pSubring_mul _ (f α) _
  rw [partialD, hD, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    dBasisExt_repr]

theorem partialD_eq_sum [DecidableEq L] (hB : IsPBasis k p B) (y : E) (b : B) :
    partialD hB y b = ∑ α, ((monBasisExt (E := E) hB).repr y α : E) *
      algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L (pMonomial B α)) b) := by
  conv_lhs => rw [sum_monBasisExt hB y]
  exact partialD_sum hB _ b

/-! ### The Galois form -/

omit hp [CharP L p] [CharP E p] [Algebra.IsSeparable L E] in
/-- An automorphism of `E` over `L` maps `k E^p` into itself. -/
theorem map_mem_pSubring (σ : E ≃ₐ[L] E) {x : E} (hx : x ∈ pSubring (K := E) k p) :
    σ x ∈ pSubring (K := E) k p := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨y, rfl⟩
    · rw [IsScalarTower.algebraMap_apply k L E, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply k L E]
      exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
    · rw [map_pow]
      exact pow_mem_pSubring _
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The derivations `∂_b` commute with the automorphisms of `E` over `L`. -/
theorem partialD_map (hB : IsPBasis k p B) (σ : E ≃ₐ[L] E) (y : E) (b : B) :
    partialD hB (σ y) b = σ (partialD hB y b) := by
  classical
  have hσy : σ y = ∑ α, ((⟨σ ((monBasisExt (E := E) hB).repr y α),
      map_mem_pSubring σ ((monBasisExt (E := E) hB).repr y α).2⟩ : pSubring (K := E) k p) : E) *
        algebraMap L E (pMonomial B α) := by
    conv_lhs => rw [sum_monBasisExt hB y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_mul, AlgEquiv.commutes]
  rw [hσy, partialD_sum, partialD_eq_sum hB y b, map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_mul, AlgEquiv.commutes]

/-- **Theorem 11.48.1, part 3, the fixed elements** (Volume 9 of the handbook), for `N = E`. An automorphism `σ` of `E` over `L` fixes `L_a` pointwise if and only if `σ(a) ∈ k E^p(a)`. -/
theorem forall_mem_lineField_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (σ : E ≃ₐ[L] E) :
    (∀ x ∈ lineField hB a, σ x = x) ↔
      σ a ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  classical
  have hσa : σ a ∉ pSubring (K := E) k p := fun h =>
    ha (by simpa using map_mem_pSubring σ.symm h)
  rw [mem_adjoin_iff (isPBasis_image (E := E) hB) ha]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
    have hj' : partialD hB (σ a) j ≠ 0 := by
      rw [partialD_map]
      exact fun h0 => hj (σ.injective (by rw [h0, map_zero]))
    refine Submodule.mem_span_singleton.mpr
      ⟨partialD hB (σ a) j / partialD hB a j, (dBasisExt (E := E) hB).ext_elem fun b => ?_⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← partialD, ← partialD]
    have hb := h _ (IntermediateField.subset_adjoin _ _ ⟨(b, j), rfl⟩)
    rw [map_div₀, ← partialD_map, ← partialD_map, div_eq_iff hj'] at hb
    rw [hb]
    field_simp
  · intro h
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp h
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact D_ne_zero hB hσa (by rw [← hμ, zero_smul])
    have hpart := partialD_of_D_eq_smul hB hμ.symm
    intro x hx
    rw [lineField] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hx
      rw [map_div₀, ← partialD_map, ← partialD_map, hpart, hpart, mul_div_mul_left _ _ hμ0]
    | algebraMap x => exact σ.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- **Theorem 11.48.1, part 3, the stabilizer** (Volume 9 of the handbook), for `N = E`. The group that fixes `L_a` is the stabilizer of `k E^p(a)`: the set of `σ` with `σ(a) ∈ k E^p(a)`. -/
theorem mem_fixingSubgroup_lineField_iff (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) (σ : E ≃ₐ[L] E) :
    σ ∈ (lineField hB a).fixingSubgroup ↔
      σ a ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  rw [IntermediateField.mem_fixingSubgroup_iff, forall_mem_lineField_iff hB ha]

omit [CharP L p] in
/-- **Theorem 11.48.1, part 3, the degree** (Volume 9 of the handbook), for `N = E` Galois over `L`. The degree `[L_a : L]` is the index of the stabilizer of `k E^p(a)` in the Galois group. -/
theorem finrank_lineField [IsGalois L E] (hB : IsPBasis k p B) (a : E) :
    finrank L (lineField hB a) = (lineField hB a).fixingSubgroup.index :=
  (lineField hB a).finrank_eq_fixingSubgroup_index

/-- **Theorem 11.48.1, part 3, the Galois form** (Volume 9 of the handbook), for `N = E` finite Galois over `L`. Then `L_a = L` if and only if `σ(a) ∈ k E^p(a)` for each `σ` in the Galois group. -/
theorem lineField_eq_bot_iff_forall_galois [FiniteDimensional L E] [IsGalois L E]
    (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔
      ∀ σ : E ≃ₐ[L] E, σ a ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  simp_rw [← forall_mem_lineField_iff hB ha]
  constructor
  · intro h σ x hx
    rw [h] at hx
    exact (IsGalois.mem_bot_iff_fixed x).mp hx σ
  · intro h
    rw [eq_bot_iff]
    intro x hx
    exact (IsGalois.mem_bot_iff_fixed x).mpr fun σ => h σ x hx

/-- **Theorem 11.48.1, part 3, the generators** (Volume 9 of the handbook), for `N = E` finite Galois over `L`. If a set `S` generates the Galois group, then `L_a = L` if and only if `σ(a) ∈ k E^p(a)` for each `σ ∈ S`. -/
theorem lineField_eq_bot_iff_generators [FiniteDimensional L E] [IsGalois L E]
    (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) {S : Set (E ≃ₐ[L] E)}
    (hS : Subgroup.closure S = ⊤) :
    lineField hB a = ⊥ ↔ ∀ σ ∈ S, σ a ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  rw [lineField_eq_bot_iff_forall_galois hB ha]
  refine ⟨fun h σ _ => h σ, fun h σ => ?_⟩
  have hle : Subgroup.closure S ≤ (lineField hB a).fixingSubgroup := by
    rw [Subgroup.closure_le]
    intro τ hτ
    exact (mem_fixingSubgroup_lineField_iff hB ha τ).mpr (h τ hτ)
  exact (mem_fixingSubgroup_lineField_iff hB ha σ).mp (hle (hS ▸ Subgroup.mem_top σ))

end Line

/-! ### The trace -/

section Trace

variable {k L E : Type*} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [Algebra L E]
  [IsScalarTower k L E] {p : ℕ} [hp : Fact p.Prime] [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] [FiniteDimensional L E] {B : Finset L}

omit [Algebra k L] [Algebra k E] [IsScalarTower k L E] [CharP E p] in
/-- The trace commutes with the Frobenius map: `Tr(x ^ p) = Tr(x) ^ p`. -/
theorem trace_pow (x : E) : Algebra.trace L E (x ^ p) = Algebra.trace L E x ^ p := by
  apply (algebraMap L (AlgebraicClosure L)).injective
  rw [(algebraMap L (AlgebraicClosure L)).map_pow,
    trace_eq_sum_embeddings (AlgebraicClosure L) (x := x ^ p),
    trace_eq_sum_embeddings (AlgebraicClosure L) (x := x), sum_pow_char]
  simp only [map_pow]

omit [Algebra k L] [Algebra L E] [IsScalarTower k L E] hp [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] [FiniteDimensional L E] in
/-- The ring `k E^p` lies in the `k`-span of the `p`-th powers. -/
theorem mem_span_pow_of_mem_pSubring {x : E} (hx : x ∈ pSubring (K := E) k p) :
    x ∈ Submodule.span k (Set.range fun y : E => y ^ p) := by
  set P := Submodule.span k (Set.range fun y : E => y ^ p)
  have hmul : ∀ x y : E, x ∈ P → y ∈ P → x * y ∈ P := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_pow u v p⟩
  have h1 : (1 : E) ∈ P := Submodule.subset_span ⟨1, one_pow p⟩
  have hsub : pSubring (K := E) k p ≤ (Submodule.toSubalgebra P h1 hmul).toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | ⟨y, rfl⟩)
    · exact (Submodule.toSubalgebra P h1 hmul).algebraMap_mem c
    · exact Submodule.subset_span ⟨y, rfl⟩
  exact hsub hx

omit [CharP E p] in
/-- The trace maps `k E^p` into `k L^p`. -/
theorem trace_mem_pSubring {x : E} (hx : x ∈ pSubring (K := E) k p) :
    Algebra.trace L E x ∈ pSubring (K := L) k p := by
  have h := mem_span_pow_of_mem_pSubring hx
  clear hx
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, rfl⟩ := hy
    rw [trace_pow]
    exact pow_mem_pSubring _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy =>
    rw [← algebraMap_smul L c y, map_smul, smul_eq_mul]
    exact mul_mem (Subring.subset_closure (Or.inl ⟨c, rfl⟩)) hy

omit [Algebra k L] [Algebra k E] [IsScalarTower k L E] hp [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] [FiniteDimensional L E] in
theorem trace_mul_algebraMap (x : E) (l : L) :
    Algebra.trace L E (x * algebraMap L E l) = l * Algebra.trace L E x := by
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

omit [CharP L p] in
/-- **The nondegenerate trace form on `k E^p`**. If `Tr(c y) = 0` for each `c ∈ k E^p`, then `y = 0`. -/
theorem eq_zero_of_forall_trace_mul (hB : IsPBasis k p B) {y : E}
    (h : ∀ c ∈ pSubring (K := E) k p, Algebra.trace L E (c * y) = 0) : y = 0 := by
  refine (traceForm_nondegenerate L E).1 y fun n => ?_
  rw [Algebra.traceForm_apply]
  have hn := mem_span_pSubring hB n
  induction hn using Submodule.span_induction with
  | mem c hc => rw [mul_comm]; exact h c hc
  | zero => rw [mul_zero, map_zero]
  | add x z _ _ hx hz => rw [mul_add, map_add, hx, hz, add_zero]
  | smul l x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]

omit [CharP L p] [FiniteDimensional L E] in
/-- The trace of `y` in coordinates. -/
theorem trace_eq_sum [DecidableEq L] (hB : IsPBasis k p B) (y : E) :
    Algebra.trace L E y = ∑ α, Algebra.trace L E ((monBasisExt (E := E) hB).repr y α : E) *
      pMonomial B α := by
  conv_lhs => rw [sum_monBasisExt hB y]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [trace_mul_algebraMap, mul_comm]

/-- **Theorem 11.48.1, part 2, the derivatives of the trace** (Volume 9 of the handbook). The derivations `∂_b` commute with the trace: `∂_b Tr(y) = Tr(∂_b y)`. -/
theorem trace_partialD (hB : IsPBasis k p B) (y : E) (b : B) :
    Algebra.trace L E (partialD hB y b) =
      (dBasis hB).repr (KaehlerDifferential.D k L (Algebra.trace L E y)) b := by
  classical
  rw [partialD_eq_sum hB y b, map_sum, trace_eq_sum hB y, map_sum, map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 := trace_mem_pSubring (L := L)
    (SetLike.coe_mem ((monBasisExt (E := E) hB).repr y α))
  rw [derivation_map_pSubring_mul (KaehlerDifferential.D k L) ⟨_, h1⟩, map_smul,
    Finsupp.smul_apply, smul_eq_mul, trace_mul_algebraMap, mul_comm]

theorem partialD_algebraMap_trace (hB : IsPBasis k p B) (y : E) (b : B) :
    partialD hB (algebraMap L E (Algebra.trace L E y)) b =
      algebraMap L E (Algebra.trace L E (partialD hB y b)) := by
  rw [partialD_algebraMap, trace_partialD]

/-- The coordinates of `d Tr(ε a)` when `∂_b a = μ c_b`. -/
theorem repr_D_trace_mul (hB : IsPBasis k p B) {a μ : E} {c : B → L}
    (hc : ∀ b, partialD hB a b = μ * algebraMap L E (c b)) {ε : E}
    (hε : ε ∈ pSubring (K := E) k p) (b : B) :
    (dBasis hB).repr (KaehlerDifferential.D k L (Algebra.trace L E (ε * a))) b =
      Algebra.trace L E (ε * μ) * c b := by
  rw [← trace_partialD, partialD_pSubring_mul hB hε, hc, ← mul_assoc, trace_mul_algebraMap,
    mul_comm]

/-- **Theorem 11.48.1, part 4, the descent** (Volume 9 of the handbook). Let `a ∈ E \ k E^p` with `L_a = L`, and let `ε ∈ k E^p` with `dF ≠ 0` for `F = Tr(ε a)`. Then `F ∈ k E^p(a) \ k E^p`. -/
theorem trace_mem_adjoin (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (h : lineField hB a = ⊥) {ε : E} (hε : ε ∈ pSubring (K := E) k p)
    (hF : KaehlerDifferential.D k L (Algebra.trace L E (ε * a)) ≠ 0) :
    algebraMap L E (Algebra.trace L E (ε * a)) ∈
        IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
      algebraMap L E (Algebra.trace L E (ε * a)) ∉ pSubring (K := E) k p := by
  classical
  obtain ⟨μ, c, hc⟩ := (lineField_eq_bot_iff_exists hB ha).mp h
  have hμ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
    exact hj (by rw [hc, zero_mul])
  refine ⟨?_, ?_⟩
  · rw [mem_adjoin_iff (isPBasis_image (E := E) hB) ha, Submodule.mem_span_singleton]
    refine ⟨algebraMap L E (Algebra.trace L E (ε * μ)) / μ,
      (dBasisExt (E := E) hB).ext_elem fun b => ?_⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← partialD, ← partialD, hc,
      partialD_algebraMap, repr_D_trace_mul hB hc hε, (algebraMap L E).map_mul]
    field_simp
  · rw [algebraMap_mem_pSubring_iff hB, ← D_eq_zero_iff hB]
    exact hF

/-- **Theorem 11.48.1, part 4, the existence of `ε`** (Volume 9 of the handbook). If `L_a = L`, then some `ε ∈ k E^p` gives `d Tr(ε a) ≠ 0`. -/
theorem exists_D_trace_ne_zero (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    (h : lineField hB a = ⊥) :
    ∃ ε ∈ pSubring (K := E) k p, KaehlerDifferential.D k L (Algebra.trace L E (ε * a)) ≠ 0 := by
  obtain ⟨μ, c, hc⟩ := (lineField_eq_bot_iff_exists hB ha).mp h
  obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
  have hμ : μ ≠ 0 := fun h0 => hj (by rw [hc, h0, zero_mul])
  have hcj : c j ≠ 0 := fun h0 => hj (by rw [hc, h0, map_zero, mul_zero])
  by_contra! H
  apply hμ
  refine eq_zero_of_forall_trace_mul hB fun ε hε => ?_
  have := congrArg (fun ω => (dBasis hB).repr ω j) (H ε hε)
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  rw [repr_D_trace_mul hB hc hε] at this
  exact (mul_eq_zero.mp this).resolve_right hcj

/-- **Theorem 11.48.1, part 4, the descent works exactly for a pair** (Volume 9 of the handbook). Some `g ∈ L` lies in `k E^p(a) \ k E^p` if and only if some trace `F = Tr(ε a)` with `ε ∈ k E^p` does. -/
theorem pair_iff_exists_trace (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    (∃ g : L, algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
      algebraMap L E g ∉ pSubring (K := E) k p) ↔
      ∃ ε ∈ pSubring (K := E) k p,
        algebraMap L E (Algebra.trace L E (ε * a)) ∈
          IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
        algebraMap L E (Algebra.trace L E (ε * a)) ∉ pSubring (K := E) k p := by
  constructor
  · intro h
    have h' := (lineField_eq_bot_iff hB ha).mpr h
    obtain ⟨ε, hε, hF⟩ := exists_D_trace_ne_zero hB ha h'
    exact ⟨ε, hε, trace_mem_adjoin hB ha h' hε hF⟩
  · rintro ⟨ε, -, h⟩
    exact ⟨_, h⟩

/-- The trace maps `k E^p(a)` into `K'' = k L^p(g)` for each `g ∈ L` in `k E^p(a) \ k E^p`. -/
theorem trace_mem_adjoin_of_mem {a : E}
    (ha : a ∉ pSubring (K := E) k p) {g : L}
    (hg : algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : algebraMap L E g ∉ pSubring (K := E) k p) {x : E}
    (hx : x ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a}) :
    Algebra.trace L E x ∈ IntermediateField.adjoin (pSubring (K := L) k p) {g} := by
  rw [← adjoin_algebraMap_eq ha hg hg'] at hx
  have hx' : x ∈ Algebra.adjoin (pSubring (K := E) k p) {algebraMap L E g} := by
    rw [← adjoin_toSubalgebra_pSubring]
    exact hx
  have hx'' : x ∈ Submodule.span (pSubring (K := E) k p)
      (Submonoid.closure {algebraMap L E g} : Set E) := by
    rw [← Algebra.adjoin_eq_span]
    exact hx'
  suffices H : ∀ c ∈ pSubring (K := E) k p, Algebra.trace L E (c * x) ∈
      IntermediateField.adjoin (pSubring (K := L) k p) {g} by
    simpa using H 1 (one_mem _)
  clear hx hx'
  induction hx'' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hy
    intro c hc
    rw [← map_pow, trace_mul_algebraMap]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ g) n)
      (IntermediateField.algebraMap_mem _
        (⟨_, trace_mem_pSubring hc⟩ : pSubring (K := L) k p))
  | zero =>
    intro c _
    rw [mul_zero, map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    intro c hc
    rw [mul_add, map_add]
    exact add_mem (hy c hc) (hz c hc)
  | smul d y _ hy =>
    intro c hc
    rw [Subring.smul_def, smul_eq_mul, ← mul_assoc]
    exact hy _ (mul_mem hc d.2)

/-- **Theorem 11.48.1, part 4, the image of the trace** (Volume 9 of the handbook). If `g ∈ L` lies in `k E^p(a) \ k E^p`, then `Tr_{E/L}(k E^p(a)) = k L^p(g) = k E^p(a) ∩ L`. -/
theorem trace_image_adjoin (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    {g : L} (hg : algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : algebraMap L E g ∉ pSubring (K := E) k p) :
    Algebra.trace L E '' (IntermediateField.adjoin (pSubring (K := E) k p) {a} : Set E) =
      (IntermediateField.adjoin (pSubring (K := L) k p) {g} : Set L) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact trace_mem_adjoin_of_mem ha hg hg' hy
  · intro hx
    obtain ⟨c, hc, hc0⟩ : ∃ c ∈ pSubring (K := E) k p, Algebra.trace L E c ≠ 0 := by
      by_contra! H
      exact one_ne_zero (eq_zero_of_forall_trace_mul hB (y := (1 : E)) fun c hc => by
        rw [mul_one]
        exact H c hc)
    have ht : Algebra.trace L E c ∈ IntermediateField.adjoin (pSubring (K := L) k p) {g} :=
      IntermediateField.algebraMap_mem _ (⟨_, trace_mem_pSubring hc⟩ : pSubring (K := L) k p)
    refine ⟨algebraMap L E (x / Algebra.trace L E c) * c, mul_mem
      ((algebraMap_mem_adjoin_iff hB ha hg hg' _).mpr (div_mem hx ht))
      (IntermediateField.algebraMap_mem _ (⟨c, hc⟩ : pSubring (K := E) k p)), ?_⟩
    rw [mul_comm, trace_mul_algebraMap, div_mul_cancel₀ _ hc0]

/-- **Theorem 11.48.1, part 2, the trace form** (Volume 9 of the handbook). For `a ∈ E \ k E^p`, `L_a = L` if and only if the forms `d Tr(ε a)` with `ε ∈ k E^p` lie on one line of `Ω_L`. -/
theorem lineField_eq_bot_iff_trace_line (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔ ∃ η : Ω[L⁄k], ∀ ε : pSubring (K := E) k p,
      KaehlerDifferential.D k L (Algebra.trace L E ((ε : E) * a)) ∈ L ∙ η := by
  constructor
  · intro h
    obtain ⟨μ, c, hc⟩ := (lineField_eq_bot_iff_exists hB ha).mp h
    refine ⟨∑ b, c b • dBasis hB b, fun ε => Submodule.mem_span_singleton.mpr
      ⟨Algebra.trace L E (ε * μ), (dBasis hB).ext_elem fun b => ?_⟩⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_sum_self,
      repr_D_trace_mul hB hc ε.2]
  · rintro ⟨η, hη⟩
    choose r hr using fun ε => Submodule.mem_span_singleton.mp (hη ε)
    have hcoord : ∀ (ε : pSubring (K := E) k p) b,
        Algebra.trace L E ((ε : E) * partialD hB a b) = r ε * (dBasis hB).repr η b := by
      intro ε b
      rw [← partialD_pSubring_mul hB ε.2, trace_partialD, ← hr ε, map_smul, Finsupp.smul_apply,
        smul_eq_mul]
    obtain ⟨j0, hj0⟩ : ∃ j0, (dBasis hB).repr η j0 ≠ 0 := by
      by_contra! H
      obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
      apply hj
      refine eq_zero_of_forall_trace_mul hB fun ε hε => ?_
      rw [hcoord ⟨ε, hε⟩ j, H j, mul_zero]
    rw [lineField_eq_bot_iff_exists hB ha]
    refine ⟨partialD hB a j0 / algebraMap L E ((dBasis hB).repr η j0),
      fun b => (dBasis hB).repr η b, fun b => ?_⟩
    have hne : algebraMap L E ((dBasis hB).repr η j0) ≠ 0 := (map_ne_zero _).mpr hj0
    have key : partialD hB a b * algebraMap L E ((dBasis hB).repr η j0) -
        partialD hB a j0 * algebraMap L E ((dBasis hB).repr η b) = 0 := by
      refine eq_zero_of_forall_trace_mul hB fun ε hε => ?_
      rw [mul_sub, ← mul_assoc, ← mul_assoc, map_sub, trace_mul_algebraMap, trace_mul_algebraMap,
        hcoord ⟨ε, hε⟩ b, hcoord ⟨ε, hε⟩ j0]
      ring
    rw [sub_eq_zero] at key
    rw [div_mul_eq_mul_div, eq_div_iff hne, key]

/-- **Theorem 11.48.1, part 2, the trace form** (Volume 9 of the handbook). For `a ∈ E \ k E^p`, `L_a = L` if and only if the forms `d Tr(ε a)` with `ε ∈ k E^p` span a space of dimension `1` over `L`. -/
theorem lineField_eq_bot_iff_trace_finrank (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) :
    lineField hB a = ⊥ ↔ finrank L (Submodule.span L (Set.range fun ε : pSubring (K := E) k p =>
      KaehlerDifferential.D k L (Algebra.trace L E ((ε : E) * a)))) = 1 := by
  have : Module.Finite L Ω[L⁄k] := Module.Finite.of_basis (dBasis hB)
  rw [lineField_eq_bot_iff_trace_line hB ha]
  refine exists_line_iff_finrank _ ?_
  by_contra! H
  obtain ⟨j, hj⟩ := exists_partialD_ne_zero hB ha
  apply hj
  refine eq_zero_of_forall_trace_mul hB fun ε hε => ?_
  rw [← partialD_pSubring_mul hB hε, trace_partialD, H ⟨ε, hε⟩, map_zero, Finsupp.coe_zero,
    Pi.zero_apply]

end Trace

/-! ### Each field between `L` and `E` is a field `L_a` -/

section Every

variable {k L E : Type*} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [Algebra L E]
  [IsScalarTower k L E] {p : ℕ} [hp : Fact p.Prime] [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] {B : Finset L}

omit [CharP E p] in
/-- **Exercise 4 of Section 11.48** (Volume 9 of the handbook). For `E/L` separable in characteristic `p` and `θ ∈ E`, `L(θ ^ p) = L(θ)`. -/
theorem adjoin_pow_eq (θ : E) :
    IntermediateField.adjoin L {θ ^ p} = IntermediateField.adjoin L {θ} :=
  (IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable' L E θ p).symm

omit [CharP L p] in
theorem partialD_add (hB : IsPBasis k p B) (x y : E) (b : B) :
    partialD hB (x + y) b = partialD hB x b + partialD hB y b := by
  simp only [partialD, map_add, Finsupp.add_apply]

omit [CharP L p] in
theorem partialD_algebraMap_self (hB : IsPBasis k p B) (c b : B) :
    partialD hB (algebraMap L E c) b = Finsupp.single c (1 : E) b := by
  rw [partialD, ← dBasisExt_apply hB, Module.Basis.repr_self]

omit [CharP L p] in
/-- The partial derivatives of `θ ^ p u₁ + u₂`: `∂_1 = θ ^ p`, `∂_2 = 1` and `∂_j = 0` for the other `j`. -/
theorem partialD_pow_mul_add (hB : IsPBasis k p B) (θ : E) (b₁ b₂ b : B) :
    partialD hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) b =
      θ ^ p * Finsupp.single b₁ (1 : E) b + Finsupp.single b₂ (1 : E) b := by
  rw [partialD_add, partialD_pSubring_mul hB (pow_mem_pSubring θ), partialD_algebraMap_self,
    partialD_algebraMap_self]

omit [CharP L p] in
/-- **Proposition 11.48.2, part 1, the element is not a `p`-th power** (Volume 9 of the handbook). For two distinct elements `u₁ ≠ u₂` of the `p`-basis and `θ ∈ E`, `θ ^ p u₁ + u₂ ∉ k E^p`. -/
theorem pow_mul_add_not_mem (hB : IsPBasis k p B) {b₁ b₂ : B} (h12 : b₁ ≠ b₂) (θ : E) :
    θ ^ p * algebraMap L E b₁ + algebraMap L E b₂ ∉ pSubring (K := E) k p := by
  classical
  intro h
  have h0 : partialD hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) b₂ = 0 := by
    rw [partialD, derivation_map_pSubring (KaehlerDifferential.D k E) h, map_zero,
      Finsupp.coe_zero, Pi.zero_apply]
  rw [partialD_pow_mul_add] at h0
  simp [h12] at h0

/-- **Proposition 11.48.2, part 1, the field of the element** (Volume 9 of the handbook). For two distinct elements `u₁ ≠ u₂` of the `p`-basis and `θ ∈ E`, the field `L_a` of `a = θ ^ p u₁ + u₂` is `L(θ)`. -/
theorem lineField_pow_mul_add (hB : IsPBasis k p B) {b₁ b₂ : B} (h12 : b₁ ≠ b₂) (θ : E) :
    lineField hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) =
      IntermediateField.adjoin L {θ} := by
  classical
  rw [← adjoin_pow_eq]
  have hmem : ∀ b, partialD hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) b ∈
      IntermediateField.adjoin L {θ ^ p} := by
    intro b
    rw [partialD_pow_mul_add, Finsupp.single_apply, Finsupp.single_apply]
    refine add_mem (mul_mem (IntermediateField.mem_adjoin_simple_self L _) ?_) ?_ <;>
      split_ifs <;> first | exact one_mem _ | exact zero_mem _
  apply le_antisymm
  · rw [lineField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact div_mem (hmem i) (hmem j)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h : θ ^ p = partialD hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) b₁ /
        partialD hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) b₂ := by
      rw [partialD_pow_mul_add, partialD_pow_mul_add]
      simp [h12, Ne.symm h12]
    have hmem' : partialD hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) b₁ /
        partialD hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) b₂ ∈
          lineField hB (θ ^ p * algebraMap L E b₁ + algebraMap L E b₂) :=
      IntermediateField.subset_adjoin _ _ ⟨(b₁, b₂), rfl⟩
    rw [← h] at hmem'
    exact hmem'

/-- **Proposition 11.48.2, part 1** (Volume 9 of the handbook). Let `E/L` be finite and let the `p`-basis of `L` have two distinct elements `u₁ ≠ u₂`. Then each field `M` between `L` and `E` is `L_a` for some `a ∈ E \ k E^p`. -/
theorem exists_lineField_eq [FiniteDimensional L E] (hB : IsPBasis k p B) {b₁ b₂ : B}
    (h12 : b₁ ≠ b₂) (M : IntermediateField L E) :
    ∃ a : E, a ∉ pSubring (K := E) k p ∧ lineField hB a = M := by
  have : Algebra.IsSeparable L M := Algebra.isSeparable_tower_bot_of_isSeparable L M E
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L M
  refine ⟨_, pow_mul_add_not_mem hB h12 (α : E), ?_⟩
  rw [lineField_pow_mul_add hB h12, ← IntermediateField.lift_adjoin_simple, hα,
    IntermediateField.lift_top]

/-- **Proposition 11.48.2, part 2** (Volume 9 of the handbook). Let `E/L` be finite with `E ≠ L`, and let the `p`-basis of `L` have two distinct elements. Then some `a ∈ E \ k E^p` has no pair: no `g ∈ L` lies in `k E^p(a) \ k E^p`. -/
theorem exists_not_pair [FiniteDimensional L E] (hB : IsPBasis k p B) {b₁ b₂ : B}
    (h12 : b₁ ≠ b₂) (hE : (⊥ : IntermediateField L E) ≠ ⊤) :
    ∃ a : E, a ∉ pSubring (K := E) k p ∧ ¬ ∃ g : L,
      algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
        algebraMap L E g ∉ pSubring (K := E) k p := by
  obtain ⟨a, ha, h⟩ := exists_lineField_eq hB h12 (⊤ : IntermediateField L E)
  refine ⟨a, ha, fun hg => hE ?_⟩
  rw [← h]
  exact ((lineField_eq_bot_iff hB ha).mpr hg).symm

end Every

/-! ### Pairs over a simple extension -/

section Simple

/-- An index shift in a sum: `∑_{i < n} i f_i t^(i-1) = ∑_{i < n} (i + 1) f_(i+1) t^i` when `f_n = 0`. -/
theorem sum_range_shift {A : Type*} [CommRing A] (f : ℕ → A) (t : A) {n : ℕ} (hn : f n = 0) :
    ∑ i ∈ Finset.range n, f i * ((i : A) * t ^ (i - 1)) =
      ∑ i ∈ Finset.range n, t ^ i * (((i + 1 : ℕ) : A) * f (i + 1)) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hn]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The derivative of a polynomial expression: `d(∑_{i < n} f_i t^i) = ∑_{i < n} t^i (df_i + (i + 1) f_(i+1) dt)` when `f_n = 0`. -/
theorem derivation_sum_mul_pow {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] (D : Derivation R A M)
    (f : ℕ → A) (t : A) {n : ℕ} (hn : f n = 0) :
    D (∑ i ∈ Finset.range n, f i * t ^ i) =
      ∑ i ∈ Finset.range n, t ^ i • (D (f i) + (((i + 1 : ℕ) : A) * f (i + 1)) • D t) := by
  have h1 : ∀ i, D (f i * t ^ i) = t ^ i • D (f i) + (f i * ((i : A) * t ^ (i - 1))) • D t := by
    intro i
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, smul_smul,
      smul_smul, add_comm, mul_assoc]
  rw [map_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_range_shift f t hn, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add, smul_smul]

variable {k L E : Type*} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [Algebra L E]
  [IsScalarTower k L E] {p : ℕ} [hp : Fact p.Prime] [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] {B : Finset L}

/-- **The forms `ω_i = dg_i + (i + 1) g_(i+1) dθ` of Theorem 11.48.3** (Volume 9 of the handbook). Here `δ ∈ Ω_L` is the form `dθ`. -/
noncomputable def simpleForm (δ : Ω[L⁄k]) (g : ℕ → L) (i : ℕ) : Ω[L⁄k] :=
  KaehlerDifferential.D k L (g i) + (((i + 1 : ℕ) : L) * g (i + 1)) • δ

omit [Algebra.IsSeparable L E] in
/-- **Theorem 11.48.3, part 1, the form `da`** (Volume 9 of the handbook). Let `E = L(θ)` with the power basis `1, θ, ..., θ^(D-1)`, let `dθ ∈ Ω_L`, and let `a = ∑_{i < D} g_i θ^i` with `g_D = 0`. Then `da = ∑_i θ^i ω_i`. -/
theorem D_eq_sum_simpleForm (pb : PowerBasis L E) {δ : Ω[L⁄k]}
    (hδ : KaehlerDifferential.D k E pb.gen = KaehlerDifferential.map k k L E δ) {g : ℕ → L}
    (hg : g pb.dim = 0) :
    KaehlerDifferential.D k E (∑ i : Fin pb.dim, algebraMap L E (g i) * pb.gen ^ (i : ℕ)) =
      ∑ i : Fin pb.dim, pb.basis i • KaehlerDifferential.map k k L E (simpleForm δ g i) := by
  simp_rw [PowerBasis.coe_basis]
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap L E (g i) * pb.gen ^ i),
    Fin.sum_univ_eq_sum_range
      (fun i => pb.gen ^ i • KaehlerDifferential.map k k L E (simpleForm δ g i)),
    derivation_sum_mul_pow _ (fun i => algebraMap L E (g i)) pb.gen (by simp [hg])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simpleForm, map_add, map_smul, KaehlerDifferential.map_D, ← hδ,
    ← algebraMap_smul E (((i + 1 : ℕ) : L) * g (i + 1)) (KaehlerDifferential.D k E pb.gen),
    map_mul, map_natCast]

/-- **Theorem 11.48.3, part 1** (Volume 9 of the handbook). Let `E = L(θ)` with the power basis `1, θ, ..., θ^(D-1)`, let `dθ ∈ Ω_L`, and let `a = ∑_{i < D} g_i θ^i ∈ E \ k E^p` with `g_D = 0`. Then some `g ∈ L` lies in `k E^p(a) \ k E^p` if and only if the forms `ω_0, ..., ω_(D-1)` span a space of dimension `1` over `L`. -/
theorem pair_iff_finrank_simpleForm (hB : IsPBasis k p B) (pb : PowerBasis L E)
    {δ : Ω[L⁄k]}
    (hδ : KaehlerDifferential.D k E pb.gen = KaehlerDifferential.map k k L E δ) {g : ℕ → L}
    (hg : g pb.dim = 0)
    (ha : ∑ i : Fin pb.dim, algebraMap L E (g i) * pb.gen ^ (i : ℕ) ∉ pSubring (K := E) k p) :
    (∃ g' : L, algebraMap L E g' ∈ IntermediateField.adjoin (pSubring (K := E) k p)
        {∑ i : Fin pb.dim, algebraMap L E (g i) * pb.gen ^ (i : ℕ)} ∧
        algebraMap L E g' ∉ pSubring (K := E) k p) ↔
      finrank L (Submodule.span L (Set.range fun i : Fin pb.dim => simpleForm δ g i)) = 1 := by
  rw [← lineField_eq_bot_iff hB ha]
  exact lineField_eq_bot_iff_finrank hB pb.basis ha (D_eq_sum_simpleForm pb hδ hg)

omit [Algebra k L] in
/-- Two vectors lie on one line if and only if all the `2 × 2` minors of their coordinates are `0`. This is the vanishing of their exterior product. -/
theorem exists_line_pair_iff {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : Module.Basis ι K V) (x y : V) :
    (∃ η : V, x ∈ K ∙ η ∧ y ∈ K ∙ η) ↔
      ∀ i j, v.repr x i * v.repr y j = v.repr x j * v.repr y i := by
  constructor
  · rintro ⟨η, hx, hy⟩ i j
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases hx : x = 0
    · exact ⟨y, by rw [hx]; exact zero_mem _, Submodule.mem_span_singleton_self y⟩
    · obtain ⟨j, hj⟩ : ∃ j, v.repr x j ≠ 0 := by
        by_contra! H
        exact hx (v.ext_elem fun i => by rw [H i, map_zero, Finsupp.zero_apply])
      refine ⟨x, Submodule.mem_span_singleton_self x, Submodule.mem_span_singleton.mpr
        ⟨v.repr y j / v.repr x j, v.ext_elem fun i => ?_⟩⟩
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj]
      linear_combination h i j

/-- **Theorem 11.48.3, part 2** (Volume 9 of the handbook). In the setting of part 1, let `g_i = 0` for `i ≥ 2`. Then some `g ∈ L` lies in `k E^p(a) \ k E^p` if and only if `dg_1 ∧ (dg_0 + g_1 dθ) = 0`. In Lean the exterior product is zero in the form that all `2 × 2` minors of the coordinates in the basis `(db)` vanish. -/
theorem pair_iff_minors (hB : IsPBasis k p B) (pb : PowerBasis L E) {δ : Ω[L⁄k]}
    (hδ : KaehlerDifferential.D k E pb.gen = KaehlerDifferential.map k k L E δ) {g : ℕ → L}
    (hg : g pb.dim = 0) (hg2 : ∀ i, 2 ≤ i → g i = 0)
    (ha : ∑ i : Fin pb.dim, algebraMap L E (g i) * pb.gen ^ (i : ℕ) ∉ pSubring (K := E) k p) :
    (∃ g' : L, algebraMap L E g' ∈ IntermediateField.adjoin (pSubring (K := E) k p)
        {∑ i : Fin pb.dim, algebraMap L E (g i) * pb.gen ^ (i : ℕ)} ∧
        algebraMap L E g' ∉ pSubring (K := E) k p) ↔
      ∀ i j : B, (dBasis hB).repr (KaehlerDifferential.D k L (g 1)) i *
          (dBasis hB).repr (KaehlerDifferential.D k L (g 0) + g 1 • δ) j =
        (dBasis hB).repr (KaehlerDifferential.D k L (g 1)) j *
          (dBasis hB).repr (KaehlerDifferential.D k L (g 0) + g 1 • δ) i := by
  rw [← lineField_eq_bot_iff hB ha, lineField_eq_bot_iff_line hB pb.basis ha
    (D_eq_sum_simpleForm pb hδ hg), ← exists_line_pair_iff (dBasis hB)]
  have h0 : simpleForm δ g 0 = KaehlerDifferential.D k L (g 0) + g 1 • δ := by
    simp [simpleForm]
  have h1 : simpleForm δ g 1 = KaehlerDifferential.D k L (g 1) := by
    rw [simpleForm, hg2 2 le_rfl, mul_zero, zero_smul, add_zero]
  have h2 : ∀ i, 2 ≤ i → simpleForm δ g i = 0 := by
    intro i hi
    rw [simpleForm, hg2 i hi, hg2 (i + 1) (by omega), map_zero, mul_zero, zero_smul, add_zero]
  have hpos := pb.dim_pos
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨η, ?_, ?_⟩
    · rw [← h1]
      by_cases h1D : 1 < pb.dim
      · exact hη ⟨1, h1D⟩
      · have hD : pb.dim = 1 := by omega
        rw [h1, ← hD, hg, map_zero]
        exact zero_mem _
    · rw [← h0]
      exact hη ⟨0, hpos⟩
  · rintro ⟨η, hη1, hη0⟩
    refine ⟨η, fun i => ?_⟩
    rcases i with ⟨_ | _ | i, hi⟩
    · rw [← h0] at hη0
      exact hη0
    · rw [← h1] at hη1
      exact hη1
    · show simpleForm δ g (i + 2) ∈ _
      rw [h2 (i + 2) (by omega)]
      exact zero_mem _

omit hp [CharP L p] [Algebra.IsSeparable L E] in
/-- **Theorem 11.48.3, part 3** (Volume 9 of the handbook). If `θ ^ q - λ θ = b` with `q = p ^ e`, `e ≥ 1`, `λ ∈ k` not zero and `b ∈ L`, then `dθ = -λ⁻¹ db`. So `dθ ∈ Ω_L`. -/
theorem D_eq_of_artinSchreier {θ : E} {b : L} {lam : k} (hl : lam ≠ 0) {e : ℕ} (he : 1 ≤ e)
    (h : θ ^ p ^ e - algebraMap k E lam * θ = algebraMap L E b) :
    KaehlerDifferential.D k E θ =
      KaehlerDifferential.map k k L E (-(algebraMap k L lam)⁻¹ • KaehlerDifferential.D k L b) := by
  have hpow : KaehlerDifferential.D k E (θ ^ p ^ e) = 0 := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
    rw [pow_succ, pow_mul]
    exact T7RationalFields.derivation_pow_eq_zero _ _
  have h1 := congrArg (KaehlerDifferential.D k E) h
  rw [map_sub, hpow, zero_sub, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    ← KaehlerDifferential.map_D k k L E] at h1
  have hl' : algebraMap k E lam ≠ 0 := (map_ne_zero _).mpr hl
  rw [map_smul, ← algebraMap_smul E, ← h1, smul_neg, smul_smul, map_neg, map_inv₀,
    ← IsScalarTower.algebraMap_apply, neg_mul, inv_mul_cancel₀ hl', neg_smul, one_smul, neg_neg]

end Simple

/-! ### The identities of Proposition 11.48.4 and Example 11.48.6 -/

section Hermitian

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **Lemma 11.46.4, the Hermitian equation, as used in Proposition 11.48.4** (Volume 9 of the handbook). Let `U ^ p = a`, `a (V ^ (p ^ 2) - V) = s ^ p + s` and `W = U V ^ p - s`. Then `W ^ p + W = c` with `c = U ^ p V + U V ^ p`. -/
theorem hermitian_eq {a U V W s : K} (hU : U ^ p = a) (ha : a * (V ^ (p ^ 2) - V) = s ^ p + s)
    (hW : W = U * V ^ p - s) : W ^ p + W = U ^ p * V + U * V ^ p := by
  subst hW
  exact T7RationalFields.hermitian_identity hU ha

omit [CharP K p] in
/-- **Proposition 11.48.4, part 2, and Exercise 1 of Section 11.48** (Volume 9 of the handbook). With `y = U⁻¹` (that is, `U y = 1`) and `z = U ^ p V`, `c = z + z ^ p y ^ (p ^ 2 - 1)`. -/
theorem hermitian_c_eq {U V y : K} (hy : U * y = 1) :
    U ^ p * V + U * V ^ p = U ^ p * V + (U ^ p * V) ^ p * y ^ (p ^ 2 - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, p ^ 2 = n + 1 :=
    ⟨p ^ 2 - 1, by have := pow_pos hp.out.pos 2; omega⟩
  have key : U ^ (p ^ 2) * y ^ (p ^ 2 - 1) = U := by
    rw [hn, Nat.add_sub_cancel, pow_succ, mul_comm (U ^ n), mul_assoc, ← mul_pow, hy, one_pow,
      mul_one]
  rw [mul_pow, ← pow_mul, ← sq]
  linear_combination (-V ^ p) * key

/-- **Proposition 11.48.4, part 4, and Exercise 2 of Section 11.48** (Volume 9 of the handbook). With `y = U⁻¹` and `χ = V / U = V y`, `χ ^ p + χ = y ^ (p + 1) (W ^ p + W)`. -/
theorem chi_artinSchreier {a U V W s y : K} (hy : U * y = 1) (hU : U ^ p = a)
    (ha : a * (V ^ (p ^ 2) - V) = s ^ p + s) (hW : W = U * V ^ p - s) :
    (V * y) ^ p + V * y = y ^ (p + 1) * (W ^ p + W) := by
  have hyp : (U * y) ^ p = 1 := by rw [hy, one_pow]
  rw [hermitian_eq hU ha hW]
  linear_combination (-V ^ p * y ^ p) * hy + (-V * y) * hyp

omit hp [CharP K p] in
/-- **Proposition 11.48.4, part 5** (Volume 9 of the handbook). With `y = U⁻¹`, `V ^ (p ^ 2) - V = (s ^ p + s) y ^ p`. -/
theorem V_artinSchreier {a U V s y : K} (hy : U * y = 1) (hU : U ^ p = a)
    (ha : a * (V ^ (p ^ 2) - V) = s ^ p + s) :
    V ^ (p ^ 2) - V = (s ^ p + s) * y ^ p := by
  have hyp : (U * y) ^ p = 1 := by rw [hy, one_pow]
  linear_combination (-(V ^ (p ^ 2) - V)) * hyp + y ^ p * (V ^ (p ^ 2) - V) * hU + y ^ p * ha

/-- **Proposition 11.48.4, part 6, the element `v`** (Volume 9 of the handbook). With `y = U⁻¹`, `z = U ^ p V` and `v = (1 + z ^ (p - 1) y ^ (p ^ 2 - 1)) / (1 + W ^ (p - 1))`, `W = z v`. -/
theorem W_eq_mul_v {a U V W s y : K} (hy : U * y = 1) (hU : U ^ p = a)
    (ha : a * (V ^ (p ^ 2) - V) = s ^ p + s) (hW : W = U * V ^ p - s)
    (h1 : 1 + W ^ (p - 1) ≠ 0) :
    W = U ^ p * V * ((1 + (U ^ p * V) ^ (p - 1) * y ^ (p ^ 2 - 1)) / (1 + W ^ (p - 1))) := by
  have hpow : ∀ x : K, x * x ^ (p - 1) = x ^ p := by
    intro x
    rw [← pow_succ']
    congr 1
    have := hp.out.pos
    omega
  have hc := hermitian_eq hU ha hW
  have hc' := hermitian_c_eq (p := p) (V := V) hy
  rw [mul_div_assoc', eq_div_iff h1]
  linear_combination hpow W - y ^ (p ^ 2 - 1) * hpow (U ^ p * V) + hc + hc'

omit hp [CharP K p] in
/-- **Proposition 11.48.4, part 6, the elements `UW` and `V`** (Volume 9 of the handbook). Let `y = U⁻¹`, `z = U ^ p V`, `z⁺ = z / y` (that is, `z⁺ y = z`) and `W = z v`. Then `U W = z⁺ v` and `V = z⁺ y ^ (p + 1)`. -/
theorem UW_eq_and_V_eq {U V W v y zp : K} (hy : U * y = 1) (hzp : zp * y = U ^ p * V)
    (hv : W = U ^ p * V * v) : U * W = zp * v ∧ V = zp * y ^ (p + 1) := by
  have hyp : (U * y) ^ p = 1 := by rw [hy, one_pow]
  subst hv
  constructor
  · linear_combination (v * zp) * hy - (v * U) * hzp
  · linear_combination (-y ^ p) * hzp - V * hyp

/-- **Example 11.48.6, item 5** (Volume 9 of the handbook). The equation `W ^ p = U ^ p V + s`, and `U W ^ p + V = (U ^ (p + 1) + 1) V + U s`. -/
theorem W_pow_eq {a U V W s : K} (hU : U ^ p = a) (ha : a * (V ^ (p ^ 2) - V) = s ^ p + s)
    (hW : W = U * V ^ p - s) :
    W ^ p = U ^ p * V + s ∧ U * W ^ p + V = (U ^ (p + 1) + 1) * V + U * s := by
  have h := T7RationalFields.eq_hermitianW_pow_sub hU ha
  rw [← hW] at h
  refine ⟨by linear_combination -h, ?_⟩
  linear_combination -U * h

/-- **Example 11.48.6, item 4** (Volume 9 of the handbook). With `y = U⁻¹` and `χ = V y`, `s = W ^ p - U ^ (p + 1) χ`. -/
theorem s_eq_chi {a U V W s y : K} (hy : U * y = 1) (hU : U ^ p = a)
    (ha : a * (V ^ (p ^ 2) - V) = s ^ p + s) (hW : W = U * V ^ p - s) :
    s = W ^ p - U ^ (p + 1) * (V * y) := by
  linear_combination -(W_pow_eq hU ha hW).1 + U ^ p * V * hy

omit hp [CharP K p] in
/-- **Example 11.48.6, items 5 to 7, the elements over `L_W`** (Volume 9 of the handbook). With `y = U⁻¹` and `χ = V y`: `V W = U W χ`, `U W ^ p + V = U χ + U W ^ p`, `U W + x₂ ^ p V = x₂ ^ p U χ + U W` and `x₂ ^ p U W + x₃ ^ p V = x₂ ^ p U W + x₃ ^ p U χ`. -/
theorem forms_over_LW {U V W y x₂ x₃ : K} (hy : U * y = 1) :
    V * W = U * W * (V * y) ∧ U * W ^ p + V = U * (V * y) + U * W ^ p ∧
      U * W + x₂ ^ p * V = x₂ ^ p * U * (V * y) + U * W ∧
      x₂ ^ p * U * W + x₃ ^ p * V = x₂ ^ p * U * W + x₃ ^ p * U * (V * y) :=
  ⟨by linear_combination (-V * W) * hy, by linear_combination (-V) * hy,
    by linear_combination (-x₂ ^ p * V) * hy, by linear_combination (-x₃ ^ p * V) * hy⟩

omit hp [CharP K p] in
/-- **Example 11.48.6, items 5 to 7, the elements over `L''`** (Volume 9 of the handbook). With `W = U V ^ p - s`: `V W = U V ^ (p + 1) - s V`, `U W + x₂ ^ p V = U ^ 2 V ^ p + x₂ ^ p V - U s` and `x₂ ^ p U W + x₃ ^ p V = x₂ ^ p U ^ 2 V ^ p - x₂ ^ p U s + x₃ ^ p V`. -/
theorem forms_over_L'' {U V W s x₂ x₃ : K} (hW : W = U * V ^ p - s) :
    V * W = U * V ^ (p + 1) - s * V ∧
      U * W + x₂ ^ p * V = U ^ 2 * V ^ p + x₂ ^ p * V - U * s ∧
      x₂ ^ p * U * W + x₃ ^ p * V = x₂ ^ p * U ^ 2 * V ^ p - x₂ ^ p * U * s + x₃ ^ p * V := by
  subst hW
  refine ⟨?_, ?_, ?_⟩ <;> ring

omit hp [CharP K p] in
/-- **Example 11.48.6, item 6** (Volume 9 of the handbook). Let `y = U⁻¹`, `z = U ^ p V`, `z⁺ = z / y` and `W = z v`. Then `U W + x₂ ^ p V = z⁺ (v + x₂ ^ p y ^ (p + 1))`. -/
theorem UW_add_eq {U V W v y zp x₂ : K} (hy : U * y = 1) (hzp : zp * y = U ^ p * V)
    (hv : W = U ^ p * V * v) : U * W + x₂ ^ p * V = zp * (v + x₂ ^ p * y ^ (p + 1)) := by
  obtain ⟨h1, h2⟩ := UW_eq_and_V_eq hy hzp hv
  linear_combination h1 + x₂ ^ p * h2

omit hp [CharP K p] in
/-- **Example 11.48.6, item 7, the two expansions of `a₁`** (Volume 9 of the handbook). Let `y = U⁻¹`, `z = U ^ p V`, `z⁺ = z / y`, `W = z v` and `μ = x₂ ^ p x₃ ^ (-p) y ^ (-p-1)` (that is, `μ x₃ ^ p y ^ (p + 1) = x₂ ^ p`). Then `a₁ = x₂ ^ p U W + x₃ ^ p V` satisfies `a₁ = (y x₃) ^ p z (1 + v μ)` and, for `x₂ ≠ 0`, `a₁ = x₂ ^ p z⁺ (v + μ⁻¹)`. -/
theorem a₁_eq {U V W v y zp μ x₂ x₃ : K} (hy : U * y = 1) (hzp : zp * y = U ^ p * V)
    (hv : W = U ^ p * V * v) (hμ : μ * (x₃ ^ p * y ^ (p + 1)) = x₂ ^ p) :
    x₂ ^ p * U * W + x₃ ^ p * V = (y * x₃) ^ p * (U ^ p * V) * (1 + v * μ) ∧
      (x₂ ≠ 0 → x₂ ^ p * U * W + x₃ ^ p * V = x₂ ^ p * zp * (v + μ⁻¹)) := by
  obtain ⟨h1, h2⟩ := UW_eq_and_V_eq hy hzp hv
  refine ⟨?_, fun hx₂ => ?_⟩
  · linear_combination x₂ ^ p * h1 + x₃ ^ p * h2 + y ^ p * x₃ ^ p * hzp - zp * v * hμ +
      y ^ p * x₃ ^ p * v * μ * hzp
  · have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact pow_ne_zero p hx₂ (by rw [← hμ, zero_mul])
    have hμν : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0
    linear_combination x₂ ^ p * h1 + x₃ ^ p * h2 - x₃ ^ p * zp * y ^ (p + 1) * hμν +
      zp * μ⁻¹ * hμ

variable {R M : Type*} [CommRing R] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]

omit hp in
/-- **Proposition 11.48.4, part 3** (Volume 9 of the handbook). If `W ^ p + W = U ^ p V + U V ^ p`, then `dW = dc = V ^ p dU + U ^ p dV`. -/
theorem derivation_W (D : Derivation R K M) {U V W : K}
    (hc : W ^ p + W = U ^ p * V + U * V ^ p) : D W = V ^ p • D U + U ^ p • D V := by
  have h := congrArg D hc
  simp only [map_add, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero,
    add_zero, zero_add] at h
  rw [h, add_comm]

omit hp in
/-- **Proposition 11.48.4, part 4, and Exercise 2 of Section 11.48** (Volume 9 of the handbook). If `χ ^ p + χ = y ^ (p + 1) (W ^ p + W)`, then `dχ = y ^ p (W ^ p + W) dy + y ^ (p + 1) dW`. -/
theorem derivation_chi (D : Derivation R K M) {χ y W : K}
    (hχ : χ ^ p + χ = y ^ (p + 1) * (W ^ p + W)) :
    D χ = (y ^ p * (W ^ p + W)) • D y + y ^ (p + 1) • D W := by
  have hy : D (y ^ (p + 1)) = y ^ p • D y := by
    rw [pow_succ, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero,
      add_zero]
  have h := congrArg D hχ
  simp only [map_add, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, hy,
    zero_add] at h
  rw [h, smul_smul, mul_comm (W ^ p + W), add_comm]

omit hp in
/-- **Proposition 11.48.4, part 5** (Volume 9 of the handbook). If `V ^ (p ^ 2) - V = (s ^ p + s) y ^ p`, then `dV = -y ^ p ds`. -/
theorem derivation_V (D : Derivation R K M) {V s y : K}
    (hV : V ^ (p ^ 2) - V = (s ^ p + s) * y ^ p) : D V = -(y ^ p • D s) := by
  have h0 : D (V ^ (p ^ 2)) = 0 := by
    rw [sq, pow_mul]
    exact T7RationalFields.derivation_pow_eq_zero _ _
  have h := congrArg D hV
  simp only [map_sub, h0, map_add, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero,
    smul_zero, zero_add, zero_sub] at h
  rw [← h, neg_neg]

omit hp in
/-- **Example 11.48.6, the form `U dχ`** (Volume 9 of the handbook). Let `y = U⁻¹`. If `χ ^ p + χ = y ^ (p + 1) (W ^ p + W)`, then `U dχ = y ^ p dW - y ^ (p + 1) (W ^ p + W) dU`, that is, `U dχ = U ^ (-p) dW - U ^ (-p-1) (W ^ p + W) dU`. -/
theorem smul_derivation_chi (D : Derivation R K M) {χ U W y : K} (hy : U * y = 1)
    (hχ : χ ^ p + χ = y ^ (p + 1) * (W ^ p + W)) :
    U • D χ = y ^ p • D W - (y ^ (p + 1) * (W ^ p + W)) • D U := by
  obtain rfl : y = U⁻¹ := eq_inv_of_mul_eq_one_right hy
  rw [derivation_chi D hχ, Derivation.leibniz_inv]
  match_scalars
  · linear_combination (-(W ^ p + W) * U⁻¹ ^ (p + 1)) * hy
  · linear_combination U⁻¹ ^ p * hy

omit hp in
/-- **Exercise 3 of Section 11.48, the form `ds`** (Volume 9 of the handbook). If `W ^ p + W = U ^ p V + U V ^ p` and `W = U V ^ p - s`, then `ds = -U ^ p dV`. -/
theorem derivation_s (D : Derivation R K M) {U V W s : K}
    (hc : W ^ p + W = U ^ p * V + U * V ^ p) (hW : W = U * V ^ p - s) :
    D s = -(U ^ p • D V) := by
  have hs : s = U * V ^ p - W := by rw [hW]; ring
  rw [hs, map_sub, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero,
    zero_add, derivation_W D hc]
  abel

omit [Algebra R K] [Module R M] in
/-- **Exercise 3 of Section 11.48, the equal fields** (Volume 9 of the handbook). Let `K` have a finite `p`-basis over `k`, let `U ≠ 0`, `W ^ p + W = U ^ p V + U V ^ p`, `W = U V ^ p - s` and `V ∉ k K^p`. Then `k K^p(s) = k K^p(V)`, so `K(s^(1/p)) = K(V^(1/p))`. -/
theorem adjoin_s_eq_adjoin_V {k : Type*} [Field k] [Algebra k K] {B : Finset K}
    (hB : IsPBasis k p B) {U V W s : K} (hU0 : U ≠ 0)
    (hc : W ^ p + W = U ^ p * V + U * V ^ p) (hW : W = U * V ^ p - s)
    (hV : V ∉ pSubring (K := K) k p) :
    IntermediateField.adjoin (pSubring (K := K) k p) {s} =
      IntermediateField.adjoin (pSubring (K := K) k p) {V} := by
  have hDs := derivation_s (KaehlerDifferential.D k K) hc hW
  have hUp : U ^ p ≠ 0 := pow_ne_zero _ hU0
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff, mem_adjoin_iff hB hV]
    exact Submodule.mem_span_singleton.mpr ⟨-U ^ p, by rw [hDs, neg_smul]⟩
  · have hs : s ∉ pSubring (K := K) k p := by
      intro h
      rw [← D_eq_zero_iff hB, hDs, neg_eq_zero, smul_eq_zero] at h
      exact hV ((D_eq_zero_iff hB V).mp (h.resolve_left hUp))
    rw [IntermediateField.adjoin_simple_le_iff, mem_adjoin_iff hB hs]
    refine Submodule.mem_span_singleton.mpr ⟨-(U ^ p)⁻¹, ?_⟩
    rw [hDs, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hUp, one_smul]

end Hermitian

/-! ### The values -/

/-- **Proposition 11.48.4, part 1, and Exercise 6 of Section 11.48, the arithmetic of the values** (Volume 9 of the handbook). Let `p ≥ 3`, `i₀ ≥ 2`, `β = 1 - 1 / p ^ (i₀ - 1)` and `η = (β - 1/p) / p`. Then `0 < η < 1/p`, `ν(z) = -p η + β = 1/p`, `ν(U V ^ p) = p β - η > 1/p` and `ν(z⁺) = 1/p - η > 0`. -/
theorem eta_bounds {p i₀ : ℕ} (hp3 : 3 ≤ p) (hi : 2 ≤ i₀) {β η : ℚ}
    (hβ : β = 1 - 1 / (p : ℚ) ^ (i₀ - 1)) (hη : η = (β - 1 / p) / p) :
    0 < η ∧ η < 1 / p ∧ -(p : ℚ) * η + β = 1 / p ∧ 1 / p < p * β - η ∧ 0 < 1 / p - η := by
  have hx : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have hx0 : (0 : ℚ) < p := by linarith
  have hq : (p : ℚ) ≤ (p : ℚ) ^ (i₀ - 1) := le_self_pow₀ (by linarith) (by omega)
  have hη' : η = (1 - 1 / (p : ℚ) ^ (i₀ - 1) - 1 / p) * (1 / p) := by
    rw [hη, hβ]
    ring
  have ha : (p : ℚ) * (1 / p) = 1 := by field_simp
  have hb0 : 0 < 1 / (p : ℚ) ^ (i₀ - 1) := by positivity
  have hba : 1 / (p : ℚ) ^ (i₀ - 1) ≤ 1 / p := one_div_le_one_div_of_le hx0 hq
  have ha3 : 1 / (p : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hx
  have ha0 : 0 < 1 / (p : ℚ) := by positivity
  rw [hη', hβ]
  generalize 1 / (p : ℚ) ^ (i₀ - 1) = b at *
  generalize 1 / (p : ℚ) = a at *
  generalize (p : ℚ) = x at *
  refine ⟨mul_pos (by linarith) ha0, by nlinarith, by linear_combination (-(1 - b - a)) * ha,
    by nlinarith, by nlinarith⟩

end T7LineField

end Singularity
