/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PrimitiveElement
import Singularity.Monomialization.Main.CoefficientBound
import Singularity.Monomialization.Main.LogDerivative
import Singularity.Monomialization.Main.PartialDerivatives
import Singularity.Monomialization.OneVariable.Conjugates

/-!
# Positive distances give bounded derivations

Theorem 17.1.6 of Volume 10 of the handbook, with Lemma 17.1.2, in one big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed: if a function field `L` in `Ω` has a separating transcendence basis whose coordinate distances are all positive, then `L` has bounded derivations. With Proposition 17.2.2 this gives Theorem 17.2.3, a function field in `Ω` without bounded derivations has a terminal pair (`Main/ZeroDistance.lean`).

## Main results

* `absVal_partialDerivative_le`: Theorem 17.1.6 for one coordinate, with the book's constant `B_i`.
* `exists_bound_partialDerivative`: Theorem 17.1.6 for one coordinate, for some constant.
* `hasBoundedDerivations_of_coordinateDistance_pos`: Theorem 17.1.6 with Lemma 17.1.2.

## The proof

The proof is the book's. Fix `x` in the separating transcendence basis `s` with `ϱ = dist(x, C) > 0`, where `C` is the algebraic closure of `M = k(s ∖ {x})` in `Ω`, let `F = k(s)`, which lies in `M(x)`, and write `L = F(g)` with `g ∈ L`. By Lemma 17.1.2 it is enough to bound `∂_x`.

1. On `M(x)` the derivation `∂_x` vanishes on `M` and maps `x` to `1`, so `|∂_x f| ≤ ϱ⁻¹ |f|` by Lemma 17.1.4, in particular for `f ∈ F`.
2. The henselization `F^h` lies in the closure of `F` by (H1), so `∂_x` extends to `F^h` with the same bound (Step 2, `exists_derivation_extension_of_approx`).
3. `g` is separable over `F`, so over `F^h`. By (D1) the derivation extends to `F^h(g)`, and Lemma 17.1.5, with the conjugate invariance (H3) over `F^h`, bounds it there by the book's `B_i = K max(ϱ⁻¹ max_{j < d} |g|^j, max_{1 ≤ j < d} |g|^{j-1} |∂_x g|)`.
4. A derivation of `L` is determined by its values on `F`, since `L` is separable over `F`, so the derivation of Step 3 restricts to `∂_x` on `L`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

section Field

variable {k A N : Type*} [Field k] [Field A] [Algebra k A] [AddCommGroup N] [Module A N]
  [Module k N]

/-- A derivation of a field that vanishes on a set `S` vanishes on the field `k(S)`. -/
theorem derivation_eq_zero_of_mem_adjoin (D : Derivation k A N) {S : Set A}
    (hS : ∀ y ∈ S, D y = 0) {z : A} (hz : z ∈ IntermediateField.adjoin k S) : D z = 0 := by
  have hA : ∀ a ∈ Algebra.adjoin k S, D a = 0 := fun a ha =>
    Derivation.eqOn_adjoin (D1 := D) (D2 := 0) (fun y hy => hS y hy) ha
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  by_cases hb0 : b = 0
  · simp [hb0]
  have hl := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb0, hA a ha, hA b hb, smul_zero, zero_add] at hl
  exact (smul_eq_zero.1 hl.symm).resolve_left hb0

/-- A derivation `D` that vanishes on the coefficients of a polynomial `p` satisfies `D(p(z)) = p'(z) D(z)`. -/
theorem derivation_eval_eq (D : Derivation k A N) (p : A[X]) (hp : ∀ i, D (p.coeff i) = 0)
    (z : A) : D (p.eval z) = (derivative p).eval z • D z := by
  rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)]
  simp only [eval_finsetSum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial, derivative_monomial, eval_monomial, Derivation.leibniz,
    Derivation.leibniz_pow, hp, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul A, smul_smul,
    smul_smul]

/-- A derivation `D` vanishes at a simple root `z` of a polynomial whose coefficients it kills. -/
theorem derivation_eq_zero_of_eval_eq_zero (D : Derivation k A N) (p : A[X])
    (hp : ∀ i, D (p.coeff i) = 0) {z : A} (hz : p.eval z = 0) (hz' : (derivative p).eval z ≠ 0) :
    D z = 0 := by
  have h := derivation_eval_eq D p hp z
  rw [hz, D.map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left hz'

end Field

/-- Separability passes along compatible ring maps: if `z` is separable over `A` and `ψ : A → B`, `φ : S → T` commute with the algebra maps, then `φ z` is separable over `B`. -/
theorem isSeparable_of_comp {A B S T : Type*} [Field A] [Field B] [Field S] [Field T]
    [Algebra A S] [Algebra B T] (φ : S →+* T) (ψ : A →+* B)
    (h : (algebraMap B T).comp ψ = φ.comp (algebraMap A S)) {z : S} (hz : IsSeparable A z) :
    IsSeparable B (φ z) := by
  refine Polynomial.Separable.of_dvd (Polynomial.Separable.map hz (f := ψ))
    (minpoly.dvd B (φ z) ?_)
  rw [aeval_def, eval₂_map, h, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The restriction of a derivation `D` of a subfield `L` of `Ω` to a subfield `F ⊆ L`. -/
noncomputable def restrictDerivation {F L : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ L)
    (D : Derivation k L (HahnSeries ℝ κ)) : Derivation k F (HahnSeries ℝ κ) where
  toFun f := D (IntermediateField.inclusion h f)
  map_add' a b := by rw [map_add, map_add]
  map_smul' c a := by
    show D (IntermediateField.inclusion h (c • a)) = c • D (IntermediateField.inclusion h a)
    rw [map_smul, D.map_smul]
  map_one_eq_zero' := by
    show D (IntermediateField.inclusion h 1) = 0
    rw [map_one, D.map_one_eq_zero]
  leibniz' a b := by
    show D (IntermediateField.inclusion h (a * b)) =
      a • D (IntermediateField.inclusion h b) + b • D (IntermediateField.inclusion h a)
    rw [map_mul, D.leibniz]
    rfl

/-- Step 4 of Theorem 17.1.6: two derivations of a field `L` in `Ω` that agree on a subfield `F`, over which every element of `L` is separable, are equal. -/
theorem derivation_eq_of_isSeparable {F L : IntermediateField k (HahnSeries ℝ κ)} (hFL : F ≤ L)
    (hsep : ∀ z ∈ L, IsSeparable F z) (D D' : Derivation k L (HahnSeries ℝ κ))
    (h : ∀ c : F, D (IntermediateField.inclusion hFL c) = D' (IntermediateField.inclusion hFL c))
    (z : L) : D z = D' z := by
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  let φ : F →+* L := (IntermediateField.inclusion hFL).toRingHom
  have hc : (algebraMap L (HahnSeries ℝ κ)).comp φ = algebraMap F (HahnSeries ℝ κ) :=
    RingHom.ext fun _ => rfl
  have hev : ∀ q : F[X], (((q.map φ).eval z : L) : HahnSeries ℝ κ) = aeval (z : HahnSeries ℝ κ) q :=
    fun q => by
      rw [eval_map, aeval_def]
      exact (hom_eval₂ q φ (algebraMap L (HahnSeries ℝ κ)) z).trans (by rw [hc]; rfl)
  refine derivation_eq_zero_of_eval_eq_zero (D - D') ((minpoly F (z : HahnSeries ℝ κ)).map φ)
    (fun i => ?_) ?_ ?_
  · rw [coeff_map, Derivation.sub_apply, sub_eq_zero]
    exact h _
  · apply Subtype.val_injective
    exact (hev _).trans (minpoly.aeval F _)
  · rw [derivative_map]
    intro h0
    apply Polynomial.Separable.aeval_derivative_ne_zero (hsep z z.2)
      (minpoly.aeval F (z : HahnSeries ℝ κ))
    rw [← hev, h0]
    rfl

/-- The primitive element of Theorem 17.1.6: a finitely generated field `L` in `Ω` containing a subfield `F`, with every element of `L` separable over `F`, is `F(g)` for some `g ∈ L`. -/
theorem exists_le_adjoin_simple {F L : IntermediateField k (HahnSeries ℝ κ)} (hFL : F ≤ L)
    (hL : L.FG) (hsep : ∀ z ∈ L, IsSeparable F z) :
    ∃ g : L, L ≤ (IntermediateField.adjoin F {(g : HahnSeries ℝ κ)}).restrictScalars k := by
  obtain ⟨t, ht⟩ := hL
  let L₁ := IntermediateField.adjoin F (t : Set (HahnSeries ℝ κ))
  have htL : ∀ z ∈ (t : Set (HahnSeries ℝ κ)), z ∈ L := fun z hz =>
    ht ▸ IntermediateField.subset_adjoin k _ hz
  have : FiniteDimensional F L₁ :=
    IntermediateField.finiteDimensional_adjoin fun z hz => (hsep z (htL z hz)).isIntegral
  have : Algebra.IsSeparable F L₁ :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable F (HahnSeries ℝ κ)).2 fun z hz =>
      hsep z (htL z hz)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L₁
  have hL₁ : L₁.restrictScalars k ≤ L := by
    rw [IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun c hc => hFL hc) htL)
  have key : IntermediateField.adjoin k (t : Set (HahnSeries ℝ κ)) ≤
      (IntermediateField.adjoin F {(α : HahnSeries ℝ κ)}).restrictScalars k := by
    refine IntermediateField.adjoin_le_iff.2 fun z hz => ?_
    have h1 : (⟨z, IntermediateField.subset_adjoin F _ hz⟩ : L₁) ∈
        IntermediateField.adjoin F {α} :=
      hα ▸ IntermediateField.mem_top
    have h2 : z ∈ IntermediateField.lift (IntermediateField.adjoin F {α}) :=
      (IntermediateField.mem_map _).2 ⟨_, h1, rfl⟩
    rw [IntermediateField.lift_adjoin_simple] at h2
    exact h2
  refine ⟨⟨α, hL₁ (show (α : HahnSeries ℝ κ) ∈ L₁.restrictScalars k from α.2)⟩,
    fun z hz => ?_⟩
  rw [← ht] at hz
  exact key hz

/-- In `E₁(g)`, for `g` separable over a field `E₁` in `Ω`, every element is `P(g)` for a polynomial `P` over `E₁` of degree less than that of the minimal polynomial of `g`. -/
theorem exists_aeval_eq_of_mem_adjoin_simple (E₁ : IntermediateField k (HahnSeries ℝ κ))
    {g : HahnSeries ℝ κ} (hg : IsIntegral E₁ g)
    (z : (IntermediateField.adjoin E₁ {g}).restrictScalars k) :
    ∃ P : E₁[X], P.natDegree < (minpoly E₁ g).natDegree ∧ (z : HahnSeries ℝ κ) = aeval g P := by
  obtain ⟨P, hP, hz⟩ := (IntermediateField.adjoin.powerBasis hg).exists_eq_aeval
    (⟨z, z.2⟩ : IntermediateField.adjoin E₁ {g})
  refine ⟨P, hP, ?_⟩
  have h := congrArg (IntermediateField.adjoin E₁ {g}).val hz
  rw [← aeval_algHom_apply] at h
  exact h

/-- The extension in Step 3 of Theorem 17.1.6, by (D1): a derivation of a field `E₁` in `Ω` extends to `E₁(g)` for `g` separable over `E₁`. -/
theorem exists_derivation_adjoin_simple (E₁ : IntermediateField k (HahnSeries ℝ κ))
    {g : HahnSeries ℝ κ} (hg : IsSeparable E₁ g) (D : Derivation k E₁ (HahnSeries ℝ κ)) :
    ∃ D' : Derivation k ((IntermediateField.adjoin E₁ {g}).restrictScalars k) (HahnSeries ℝ κ),
      ∀ c : E₁, D' ⟨c, IntermediateField.algebraMap_mem _ c⟩ = D c := by
  have : Algebra.IsSeparable E₁ (IntermediateField.adjoin E₁ {g}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E₁ (HahnSeries ℝ κ)).2 hg
  have : IsScalarTower k (IntermediateField.adjoin E₁ {g}) (HahnSeries ℝ κ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨D', hD', -⟩ := existsUnique_derivation_of_isSeparable (R := k) (F := E₁)
    (F' := IntermediateField.adjoin E₁ {g}) (M := HahnSeries ℝ κ) D
  exact ⟨{ toFun := fun z => D' ⟨z, z.2⟩
           map_add' := fun a b => D'.map_add ⟨a, a.2⟩ ⟨b, b.2⟩
           map_smul' := fun c a => D'.map_smul c ⟨a, a.2⟩
           map_one_eq_zero' := D'.map_one_eq_zero
           leibniz' := fun a b => D'.leibniz ⟨a, a.2⟩ ⟨b, b.2⟩ }, hD'⟩

/-- The algebraic closure in `Ω` of a field `M` in `Ω`, as a field over `k`, is algebraically closed. -/
theorem isAlgClosed_algebraicClosure [IsAlgClosed (HahnSeries ℝ κ)]
    (M : IntermediateField k (HahnSeries ℝ κ)) :
    IsAlgClosed ((algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k) := by
  have : IsAlgClosed (algebraicClosure M (HahnSeries ℝ κ)) := IsAlgClosure.isAlgClosed (R := M)
  exact IsAlgClosed.of_ringEquiv _ _
    { toFun := fun c => ⟨c.1, c.2⟩
      invFun := fun c => ⟨c.1, c.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl : algebraicClosure M (HahnSeries ℝ κ) ≃+*
        (algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k }

/-- Step 1 of Theorem 17.1.6, by Lemma 17.1.4: a derivation of a field `L ⊇ M(T)` in `Ω` that vanishes on `M` and maps `T` to `1` satisfies `|D f| ≤ ϱ⁻¹ |f|` on `M(T)`, where `ϱ > 0` is the distance from `T` to the algebraic closure of `M` in `Ω`. -/
theorem absVal_derivation_le_of_distance_pos [IsAlgClosed (HahnSeries ℝ κ)]
    {M L : IntermediateField k (HahnSeries ℝ κ)} {T : HahnSeries ℝ κ} (hFL : adjoinOne M T ≤ L)
    (hpos : 0 < distance ((algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k) T)
    (D : Derivation k L (HahnSeries ℝ κ))
    (hD : ∀ c : M, D (IntermediateField.inclusion ((le_adjoinOne M T).trans hFL) c) = 0)
    (hT : D ⟨T, hFL mem_adjoinOne_self⟩ = 1) (f : adjoinOne M T) :
    absVal (D (IntermediateField.inclusion hFL f)) ≤
      (distance ((algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k) T)⁻¹ *
        absVal (f : HahnSeries ℝ κ) := by
  have := isAlgClosed_algebraicClosure M
  exact (le_inv_mul_iff₀ hpos).2 (distance_mul_absVal_derivation_le
    (fun c hc => IntermediateField.algebraMap_mem (algebraicClosure M (HahnSeries ℝ κ)) (⟨c, hc⟩ : M))
    (restrictDerivation hFL D) hD hT f)

/-- A field `L` in `Ω` that is separable over the subfield `k(s)` generated by a set `s ⊆ L` is separable over every field `F` in `Ω` containing `s`. -/
theorem isSeparable_of_subset {L F : IntermediateField k (HahnSeries ℝ κ)} {s : Set L}
    [Algebra.IsSeparable (IntermediateField.adjoin k s) L] (hs : ∀ y ∈ s, (y : HahnSeries ℝ κ) ∈ F)
    (z : HahnSeries ℝ κ) (hz : z ∈ L) : IsSeparable F z := by
  have hF : ∀ c : IntermediateField.adjoin k s, ((c : L) : HahnSeries ℝ κ) ∈ F := fun c => by
    have h1 : (IntermediateField.adjoin k s).map L.val ≤ F := by
      rw [IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, hy, rfl⟩; exact hs y hy)
    exact h1 ((IntermediateField.mem_map _).2 ⟨c, c.2, rfl⟩)
  let ψ : IntermediateField.adjoin k s →+* F :=
    { toFun := fun c => ⟨((c : L) : HahnSeries ℝ κ), hF c⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have h1 := Algebra.IsSeparable.isSeparable (IntermediateField.adjoin k s) (⟨z, hz⟩ : L)
  have h2 : (algebraMap F (HahnSeries ℝ κ)).comp ψ =
      L.val.toRingHom.comp (algebraMap (IntermediateField.adjoin k s) L) :=
    RingHom.ext fun _ => rfl
  have h3 := isSeparable_of_comp L.val.toRingHom ψ h2 h1
  exact h3

/-- **Theorem 17.1.6** for one coordinate, with the book's constant `B_i`. Let `s` be a separating transcendence basis of a field `L` in `Ω`, let `x ∈ s` have coordinate distance `ϱ > 0`, let `F = k(s)` and write `L = F(g)` with `g ∈ L`. Let `d` be the degree of `g` over `F^h` and `K` a constant with `|P_j| ≤ K |P(g)|` for every `P ∈ F^h[X]` of degree less than `d` (Lemma 17.1.5, `exists_coeff_bound`). Then `|∂_x z| ≤ B |z|` for `z ∈ L`, with `B = K max(ϱ⁻¹ max_{0 ≤ j < d} |g|^j, max_{1 ≤ j < d} |g|^{j-1} |∂_x g|)`. -/
theorem absVal_partialDerivative_le [IsAlgClosed (HahnSeries ℝ κ)]
    {L : IntermediateField k (HahnSeries ℝ κ)} {s : Finset L} (hs : IsSeparatingBasisIn L s)
    (x : s) (hx : 0 < coordinateDistance s x) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : F = IntermediateField.adjoin k (((↑) : L → HahnSeries ℝ κ) '' (s : Set L))) {g : L}
    (hLg : L ≤ (IntermediateField.adjoin F {(g : HahnSeries ℝ κ)}).restrictScalars k) {d : ℕ}
    (hd : d = (minpoly (henselizationIn F) (g : HahnSeries ℝ κ)).natDegree) {K : ℝ≥0}
    (hK : ∀ P : (henselizationIn F)[X], P.natDegree < d → ∀ j : ℕ,
      absVal ((P.coeff j : henselizationIn F) : HahnSeries ℝ κ) ≤
        K * absVal (aeval (g : HahnSeries ℝ κ) P))
    (z : L) : absVal (partialDerivative hs x z : HahnSeries ℝ κ) ≤
      K * max ((coordinateDistance s x)⁻¹ *
          (Finset.range d).sup fun j => absVal (g : HahnSeries ℝ κ) ^ j)
        ((Finset.Ico 1 d).sup fun j => absVal (g : HahnSeries ℝ κ) ^ (j - 1) *
          absVal (partialDerivative hs x g : HahnSeries ℝ κ)) *
        absVal (z : HahnSeries ℝ κ) := by
  classical
  subst hd
  -- The fields `M = k(s ∖ {x})` and `M(x)`, which contains `F = k(s)`.
  let T : HahnSeries ℝ κ := ((x : L) : HahnSeries ℝ κ)
  let S : Set L := (s : Set L) \ {(x : L)}
  let M : IntermediateField k (HahnSeries ℝ κ) :=
    IntermediateField.adjoin k (((↑) : L → HahnSeries ℝ κ) '' S)
  have hML : M ≤ L := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have hTL : adjoinOne M T ≤ L := adjoinOne_le hML (x : L).2
  have hM' : M ≤ (IntermediateField.adjoin k S).map L.val :=
    (IntermediateField.adjoin_map k S L.val).symm.le
  have hsT : ∀ y ∈ (s : Set L), (y : HahnSeries ℝ κ) ∈ adjoinOne M T := fun y hy => by
    by_cases hyx : y = x
    · rw [hyx]
      exact mem_adjoinOne_self
    · exact le_adjoinOne M T (IntermediateField.subset_adjoin k _ ⟨y, ⟨hy, hyx⟩, rfl⟩)
  have hFT : F ≤ adjoinOne M T := by
    rw [hF]
    exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, hy, rfl⟩; exact hsT y hy)
  have hFL : F ≤ L := hFT.trans hTL
  have : Algebra.IsSeparable (IntermediateField.adjoin k (s : Set L)) L := hs.2
  have hsep : ∀ z ∈ L, IsSeparable F z := isSeparable_of_subset (s := (s : Set L)) fun y hy => by
    rw [hF]
    exact IntermediateField.subset_adjoin k _ ⟨y, hy, rfl⟩
  -- Step 1: `∂_x` vanishes on `M` and maps `x` to `1`, so it is bounded by `ϱ⁻¹` on `M(x)`.
  let D₀ : Derivation k L (HahnSeries ℝ κ) :=
    (Algebra.linearMap L (HahnSeries ℝ κ)).compDer (partialDerivative hs x)
  have hD₀M : ∀ c : M, D₀ (IntermediateField.inclusion ((le_adjoinOne M T).trans hTL) c) = 0 := by
    intro c
    obtain ⟨y, hy, hyc⟩ := (IntermediateField.mem_map _).1 (hM' c.2)
    have hy0 : partialDerivative hs x y = 0 := by
      refine derivation_eq_zero_of_mem_adjoin _ (fun z hz => ?_) hy
      have hne : (⟨z, hz.1⟩ : s) ≠ x := fun h' => hz.2 (congrArg Subtype.val h')
      simpa [hne] using partialDerivative_apply hs x ⟨z, hz.1⟩
    have hyc' : IntermediateField.inclusion ((le_adjoinOne M T).trans hTL) c = y :=
      Subtype.ext hyc.symm
    show algebraMap L (HahnSeries ℝ κ) (partialDerivative hs x _) = 0
    rw [hyc', hy0, map_zero]
  have hD₀T : D₀ ⟨T, hTL mem_adjoinOne_self⟩ = 1 := by
    show algebraMap L (HahnSeries ℝ κ) (partialDerivative hs x x) = 1
    rw [partialDerivative_apply]
    simp
  have hB₁ : ∀ f : F, absVal (restrictDerivation hFL D₀ f) ≤
      (coordinateDistance s x)⁻¹ * absVal (f : HahnSeries ℝ κ) := fun f =>
    absVal_derivation_le_of_distance_pos hTL hx D₀ hD₀M hD₀T (IntermediateField.inclusion hFT f)
  -- Step 2: the extension to `F^h`, with the same bound.
  obtain ⟨D₂, hD₂, hB₂⟩ := exists_derivation_extension_of_approx (le_henselizationIn F)
    (fun e he ε hε => by
      obtain ⟨c, hc, h⟩ := exists_absVal_sub_lt_of_mem_henselizationIn he hε
      exact ⟨⟨c, hc⟩, h⟩) hB₁
  -- Step 3: the extension to `F^h(g)`, bounded by Lemma 17.1.5.
  have hgsep : IsSeparable (henselizationIn F) (g : HahnSeries ℝ κ) := isSeparable_of_comp
    (RingHom.id _) (IntermediateField.inclusion (le_henselizationIn F)).toRingHom
    (RingHom.ext fun _ => rfl) (hsep g g.2)
  obtain ⟨D₃, hD₃⟩ := exists_derivation_adjoin_simple _ hgsep D₂
  have hFE : henselizationIn F ≤
      (IntermediateField.adjoin (henselizationIn F) {(g : HahnSeries ℝ κ)}).restrictScalars k :=
    fun c hc => IntermediateField.algebraMap_mem _ (⟨c, hc⟩ : henselizationIn F)
  have hB₃ : ∀ c : henselizationIn F, absVal (D₃ (IntermediateField.inclusion hFE c)) ≤
      (coordinateDistance s x)⁻¹ * absVal (c : HahnSeries ℝ κ) := fun c => by
    rw [show D₃ (IntermediateField.inclusion hFE c) = D₂ c from hD₃ c]
    exact hB₂ c
  have h3 := absVal_derivation_le_of_coeff_bound hFE
    (IntermediateField.mem_adjoin_simple_self _ (g : HahnSeries ℝ κ)) hK
    (exists_aeval_eq_of_mem_adjoin_simple _ hgsep.isIntegral) D₃ hB₃
  -- Step 4: on `L` the derivation of Step 3 is `∂_x`.
  have hLE : L ≤
      (IntermediateField.adjoin (henselizationIn F) {(g : HahnSeries ℝ κ)}).restrictScalars k := by
    refine hLg.trans ?_
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin.mono k _ _
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 (le_henselizationIn F)))
  have hD : ∀ z : L, restrictDerivation hLE D₃ z = D₀ z :=
    derivation_eq_of_isSeparable hFL hsep _ _ fun c =>
      (hD₃ (IntermediateField.inclusion (le_henselizationIn F) c)).trans (hD₂ c)
  have hz : D₃ (IntermediateField.inclusion hLE z) = (partialDerivative hs x z : HahnSeries ℝ κ) :=
    hD z
  have hg : D₃ ⟨g, IntermediateField.mem_adjoin_simple_self _ (g : HahnSeries ℝ κ)⟩ =
      (partialDerivative hs x g : HahnSeries ℝ κ) :=
    hD g
  rw [← hz, ← hg]
  exact h3 _

/-- Theorem 17.1.6 for one coordinate: if the coordinate distance `ϱ = dist(x, C)` of `x` in a separating transcendence basis `s` of a function field `L` in `Ω` is positive, then the derivation `∂_x` of `L` is bounded. The bound is `absVal_partialDerivative_le`, with `g` a primitive element and `K` from Lemma 17.1.5 and (H3). -/
theorem exists_bound_partialDerivative [IsAlgClosed (HahnSeries ℝ κ)]
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L) {s : Finset L}
    (hs : IsSeparatingBasisIn L s) (x : s) (hx : 0 < coordinateDistance s x) :
    ∃ B : ℝ≥0, ∀ g : L,
      absVal (partialDerivative hs x g : HahnSeries ℝ κ) ≤ B * absVal (g : HahnSeries ℝ κ) := by
  set F : IntermediateField k (HahnSeries ℝ κ) :=
    IntermediateField.adjoin k (((↑) : L → HahnSeries ℝ κ) '' (s : Set L))
  have hFL : F ≤ L := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have : Algebra.IsSeparable (IntermediateField.adjoin k (s : Set L)) L := hs.2
  have hsep : ∀ z ∈ L, IsSeparable F z := isSeparable_of_subset (s := (s : Set L)) fun y hy =>
    IntermediateField.subset_adjoin k _ ⟨y, hy, rfl⟩
  obtain ⟨g, hLg⟩ := exists_le_adjoin_simple hFL hL.1 hsep
  have hgsep : IsSeparable (henselizationIn F) (g : HahnSeries ℝ κ) := isSeparable_of_comp
    (RingHom.id _) (IntermediateField.inclusion (le_henselizationIn F)).toRingHom
    (RingHom.ext fun _ => rfl) (hsep g g.2)
  obtain ⟨K, -, hK⟩ := exists_coeff_bound hgsep
    (fun _ h P => absVal_aeval_eq_of_isConjRoot_henselizationIn F hgsep h P)
  exact ⟨_, absVal_partialDerivative_le hs x hx rfl hLg rfl hK⟩

/-- **Theorem 17.1.6** with Lemma 17.1.2, positive distances give bounded derivations, in the big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed: if a function field `L` in `Ω` has a separating transcendence basis whose coordinate distances are all positive, then `L` has bounded derivations. -/
theorem hasBoundedDerivations_of_coordinateDistance_pos [IsAlgClosed (HahnSeries ℝ κ)]
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L) {s : Finset L}
    (hs : IsSeparatingBasisIn L s) (hpos : ∀ x ∈ s, 0 < coordinateDistance s x) :
    HasBoundedDerivations L :=
  (hasBoundedDerivations_iff hs).2 fun x => exists_bound_partialDerivative hL hs x (hpos x x.2)

end Singularity.Monomialization
