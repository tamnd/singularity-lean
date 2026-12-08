/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Assembly
import Singularity.Valuation.T2TameRootChange
import Singularity.Valuation.T1ChainTower

/-!
# The tame base change and the chain at the second level

This file is a step to Target T5 of the milestone HR3 (milestone S13, issue #678), Level 9, part T5-HR. It does the boxes H1, H2 and H3 of the plan. It lifts the first level results of Target T1 on the tame base change, the chain of Artin-Schreier steps and the tame descent to the second level setting of `Singularity/Valuation/T5Assembly.lean`.

## The setting

Let `(x, t₁, t₂)` be the data of Part T5-R (`Singularity.IsRationalSecondLevel`) for a valuation `V` of `F/k` of rank one. Let `Ω` be an algebraically closed field that is algebraic over `F`, with a valuation ring `W` over `V`. Let `ι : F → Ω` be the embedding, and write `x_i` for `ι(x_i)`. Let `N₁ = h(k(x, t₁))` and `N₂ = h(ι F) = h(k(x, t₁, t₂))` (`henselOne` and `henselTwo`). Let `d > 0`, let `y_i ^ d = x_i`, and write `N(y) = N ⊔ k(y)`.

## Main results

* Box H1, the tame base change (Volume 9, Lemmas 4.3.4 and 4.3.4A of the handbook, at the second level; Proposition 9.6.7, parts 2 and 3).
  * `sup_adjoin_eq_henselization_two` and `sup_adjoin_eq_henselization_one`: `N₂(y) = h(k(y, t₁, t₂))` and `N₁(y) = h(k(y, t₁))`.
  * `exists_valuation_eq_root_of_isImmediateOver`: let `L/N₂` be immediate. Then each nonzero value of `L(y)` is the value of a Laurent monomial in `y`. With `exists_valuation_sub_algebraMap_lt_one`, the residue field of `L(y)` is `k`.
  * `tameBaseChange`: let `L/N₂` be immediate. Then `L(y)/N₂(y)` is immediate, and each defect step `L(θ)/L` gives the defect step `L(y)(θ)/L(y)` (Lemma 4.3.4).
  * `le_valuation_sub_first` and `isGLB_first`: the distance of `t₁` from `k(x)` is its distance from `k(y)`.
  * `le_valuation_sub_second`, `isGLB_second` and `hasFiniteDistance_second`: the distance of `t₂` from `N₁` is its distance from `N₁(y)`, and it is finite.
  * `transcendental_first` and `transcendental_second`: `t₁` is transcendental over `k(y)`, and `t₂` is transcendental over `N₁(y)`.
* Box H3, the chain (Volume 9, Proposition 4.5.14 of the handbook, at the second level; Proposition 9.6.7, part 1). `exists_defectStep_tower`: let `E/N₂` be finite, separable and immediate. Then there are `n₀ > 0` prime to `p`, roots `y_i ^ n₀ = x_i`, and a tower `N₂(y) = L₀ ⊆ L₁ ⊆ ... ⊆ L_n = E(y)` of defect steps `L_{i + 1} = L_i(θ_i)` with `θ_i ^ p - θ_i ∈ L_i`. The field `E = L_s`, the separable closure of `N₂` in `L` (Lemma 9.6.6), is the case of the handbook.
* Box H2, the tame descent (Volume 9, Proposition 4.6.2 of the handbook, at the second level). `TameDescentSecondLevel` is a named hypothesis: if `L(y)` is the henselization of `k(y, s₁, s₂)`, then `L` is the henselization of `k(x, t₁', t₂')` for some `t₁', t₂' ∈ L`. `henselianRationalSecondLevel_of_tameDescent` shows how it gives `Singularity.T5Assembly.HenselianRationalSecondLevel`, together with the statement `HenselianRationalAfterBaseChange` for the field `L(y)`.

## The proof

The proofs apply the results of `Singularity/Valuation/T2TameRootChange.lean` and `Singularity/Valuation/T1ChainTower.lean` to the Laurent monomials in `x` and in `y`. The new input is the following set of facts on the second level.

* `exists_valuation_eq_of_mem_henselTwo` (Lemma 4.5.4 for `B₁ = N₂`): each nonzero value of `N₂` is the value of a Laurent monomial in `x`. The field `ι F` is dense in `N₂`, because the valuation has rank one, and `F/k(x)` is immediate.
* `exists_valuation_sub_algebraMap_lt_one`: each `u ∈ Ω` with `v(u) ≤ 1` has `e ∈ k` with `v(u - e) < 1`. The residue field of `F` is `k`, and `Ω` is algebraic over `F`.
* `hasFreeValues`: the values of `x` in `Ω` are free.

Box H1 is `Singularity.T2TameRootChange.tameRootChange_core` with `B = N₂` and `B' = N₂(y)`, and the distance is `Singularity.T2TameRootChange.le_valuation_sub` with `B = k(x)` or `B = N₁` and `L = N₂`. Box H3 is the proof of `Singularity.T1ChainTower.chainTower_holds` with `N₂` in the place of `N` and `E` in the place of `F^h`. The field `E` is `N₂(α)` for a primitive element `α`, and `M` is the field of the roots of the minimal polynomial of `α` over `N₂`. Each field of the tower lies between `N₂(y)` and `E(y)`, and the values and the residues of `E(y)` are those of `N₂(y)`. So each step is a defect step.

## What is not proved

* The tame descent at the second level (box H2, `TameDescentSecondLevel`) is open in general. It is the tame descent statement of Remark 9.26.16 of the handbook. The handbook proves it over a typed base, that is when a henselian base `B` between `h(K₀)` and `L` is given and `L(y)` has a t-coordinate over `B(y)` (Theorem 9.26.11, Corollaries 9.26.13 and 9.26.14). The general form is open (Remark 9.26.16). The proof of Proposition 4.6.2 uses the henselian monomial base only through the transcendental approximation type of one coordinate (Remark 9.6.8, Lemma 9.26.10). This file states it as a named hypothesis of type `Prop`. It is not an axiom.
* The statement `HenselianRationalAfterBaseChange` (T5-HR for `L(y)` over `k(y)`, Proposition 9.26.30, part 1) is open. Its proof in Chapter 4 uses the dominant index theorem and the induction of Proposition 4.5.12, step (f). At the second level, the dominant index theorem fails in the form of Question 9.6.11 (Corollary 9.28.25), and the widened form is open (Definition 9.28.26). What remains along this route is Target statement 9.28.34.
* The last claim of Proposition 9.6.7, part 3 (the transcendental approximation type of `t₂` over `N₁` stays transcendental over `N₁(y)`) is proved in pseudo Cauchy form in `Singularity/Valuation/T5SecondLevelType.lean` (`Singularity.T5SecondLevelType.exists_isTranscendentalPseudoLimit_sup`, Question 9.6.11, Q.1). This file does not prove that `(y, t₁, t₂)` are data of Part T5-R in `Ω`.
* T5-HR (`Singularity.T5Assembly.HenselianRationalSecondLevel`) is not proved here, and Target T5 is not proved here.

## References

* The handbook, Volume 9, Lemmas 4.3.4 and 4.3.4A, Lemma 4.5.4, Propositions 4.5.14 and 4.6.2.
* The handbook, Volume 9, Section 9.6, Lemma 9.6.6, Proposition 9.6.7, Remark 9.6.8 and Question 9.6.11.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5TameSecondLevel

universe u

open T1DescentAssembly T1ChainTameDescent T1ChainTower T2TameRootChange T5Bridge T5Assembly

/-! ### The tame base change with Laurent monomials -/

section Laurent

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {m d : ℕ}
  {X y : Fin m → Ω}

theorem ne_zero_of_pow_eq (hX0 : ∀ i, X i ≠ 0) (hd0 : 0 < d) (hy : ∀ i, y i ^ d = X i) (i : Fin m) :
    y i ≠ 0 := fun h => hX0 i (by rw [← hy i, h, zero_pow hd0.ne'])

theorem monomialHom_pow (hX0 : ∀ i, X i ≠ 0) (hy0 : ∀ i, y i ≠ 0) (hy : ∀ i, y i ^ d = X i)
    (u : Multiplicative (Fin m → ℤ)) :
    T1OddPart.monomialHom y hy0 u ^ d = T1OddPart.monomialHom X hX0 u := Units.ext (by
  rw [Units.val_pow_eq_pow_val, T1OddPart.coe_monomialHom, T1OddPart.coe_monomialHom]
  have e := laurentMonomial_pow_eq (RingHom.id Ω) hy (Multiplicative.toAdd u)
  rwa [RingHom.id_apply] at e)

theorem eq_one_of_valuation_monomialHom (hX : HasFreeValues W X) (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i, y i ^ d = X i) (u : Multiplicative (Fin m → ℤ))
    (hu : W.valuation (T1OddPart.monomialHom y hy0 u : Ω) = 1) : u = 1 := by
  rw [T1OddPart.coe_monomialHom] at hu
  exact Multiplicative.toAdd.injective
    ((T1DominanceAtValue.hasFreeValues_of_pow_eq_self hX hy _ hu).trans toAdd_one.symm)

theorem monomialHom_mem {E : IntermediateField k Ω} (hX0 : ∀ i, X i ≠ 0) (hXE : ∀ i, X i ∈ E)
    (u : Multiplicative (Fin m → ℤ)) : (T1OddPart.monomialHom X hX0 u : Ω) ∈ E := by
  rw [T1OddPart.coe_monomialHom]
  exact T1OddPart.laurentMonomial_mem hXE _

theorem exists_valuation_monomialHom {E : IntermediateField k Ω} (hX0 : ∀ i, X i ≠ 0)
    (hE : ∀ z ∈ E, z ≠ 0 → ∃ n, W.valuation z = W.valuation (laurentMonomial X n)) :
    ∀ z ∈ E, z ≠ 0 → ∃ u, W.valuation (T1OddPart.monomialHom X hX0 u : Ω) = W.valuation z := by
  intro z hz hz0
  obtain ⟨n, hn⟩ := hE z hz hz0
  refine ⟨Multiplicative.ofAdd n, ?_⟩
  rw [T1OddPart.coe_monomialHom, toAdd_ofAdd]
  exact hn.symm

/-- **The values of `E(y)`** (Volume 9, Lemma 4.5.4 of the handbook). Let `E` contain the `x_i`, and let each nonzero value of `E` be the value of a Laurent monomial in `x`. Let `y_i ^ d = x_i` with `d > 0`, and let the values of `x` be free. Then each nonzero value of `E(y)` is the value of a Laurent monomial in `y`. -/
theorem exists_valuation_eq_root (hX0 : ∀ i, X i ≠ 0) (hX : HasFreeValues W X) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = X i) {E : IntermediateField k Ω} (hXE : ∀ i, X i ∈ E)
    (hE : ∀ z ∈ E, z ≠ 0 → ∃ n, W.valuation z = W.valuation (laurentMonomial X n)) {z : Ω}
    (hz : z ∈ E ⊔ adjoin k (Set.range y)) (hz0 : z ≠ 0) :
    ∃ n, W.valuation z = W.valuation (laurentMonomial y n) := by
  have hy0 := ne_zero_of_pow_eq hX0 hd0 hy
  obtain ⟨c, hc⟩ := T2TameRootChange.exists_valuation_eq_root hd0 (monomialHom_pow hX0 hy0 hy)
    (eq_one_of_valuation_monomialHom hX hy0 hy) (monomialHom_mem hX0 hXE)
    (exists_valuation_monomialHom hX0 hE)
    (by rwa [T1OddPart.adjoin_range_monomialHom hy0]) hz0
  exact ⟨Multiplicative.toAdd c, by rw [← hc, T1OddPart.coe_monomialHom]⟩

/-- **A base change keeps the lower bounds** (Volume 9, Lemma 4.3.1 (1) of the handbook, for the roots `y_i ^ d = x_i`). Let `B ⊆ L` contain the `x_i`, let the nonzero values of `B` and `L` be values of Laurent monomials in `x`, let `θ₀ ∈ L`, and let `B' ⊆ B(y)`. A lower bound of the values `w(θ₀ - b)` with `b ∈ B` is a lower bound of the values `w(θ₀ - b')` with `b' ∈ B'`. -/
theorem le_valuation_sub_root (hX0 : ∀ i, X i ≠ 0) (hX : HasFreeValues W X) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = X i) {B L B' : IntermediateField k Ω} (hXB : ∀ i, X i ∈ B)
    (hBv : ∀ z ∈ B, z ≠ 0 → ∃ n, W.valuation z = W.valuation (laurentMonomial X n)) (hBL : B ≤ L)
    (hLv : ∀ z ∈ L, z ≠ 0 → ∃ n, W.valuation z = W.valuation (laurentMonomial X n))
    (hB' : B' ≤ B ⊔ adjoin k (Set.range y)) {θ₀ : Ω} (hθ₀ : θ₀ ∈ L) {w : W.ValueGroup}
    (hw : ∀ b ∈ B, w ≤ W.valuation (θ₀ - b)) {b' : Ω} (hb' : b' ∈ B') :
    w ≤ W.valuation (θ₀ - b') := by
  have hy0 := ne_zero_of_pow_eq hX0 hd0 hy
  exact le_valuation_sub hd0 (monomialHom_pow hX0 hy0 hy)
    (eq_one_of_valuation_monomialHom hX hy0 hy) (monomialHom_mem hX0 hXB)
    (exists_valuation_monomialHom hX0 hBv) hBL (exists_valuation_monomialHom hX0 hLv)
    (by rwa [T1OddPart.adjoin_range_monomialHom hy0]) hθ₀ hw hb'

/-- **A base change keeps the distance.** In the setting of `le_valuation_sub_root`, let `B ⊆ B'`. Then the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` is the greatest lower bound of the values `w(θ₀ - b')` with `b' ∈ B'`. -/
theorem isGLB_root (hX0 : ∀ i, X i ≠ 0) (hX : HasFreeValues W X) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = X i) {B L B' : IntermediateField k Ω} (hXB : ∀ i, X i ∈ B)
    (hBv : ∀ z ∈ B, z ≠ 0 → ∃ n, W.valuation z = W.valuation (laurentMonomial X n)) (hBL : B ≤ L)
    (hLv : ∀ z ∈ L, z ≠ 0 → ∃ n, W.valuation z = W.valuation (laurentMonomial X n))
    (hBB' : B ≤ B') (hB' : B' ≤ B ⊔ adjoin k (Set.range y)) {θ₀ : Ω} (hθ₀ : θ₀ ∈ L)
    {ℓ : W.ValueGroup}
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) ℓ) :
    IsGLB (Set.range fun b : B' => W.valuation (θ₀ - algebraMap B' Ω b)) ℓ := by
  have hy0 := ne_zero_of_pow_eq hX0 hd0 hy
  exact isGLB_of_le_sup hd0 (monomialHom_pow hX0 hy0 hy)
    (eq_one_of_valuation_monomialHom hX hy0 hy) (monomialHom_mem hX0 hXB)
    (exists_valuation_monomialHom hX0 hBv) hBL (exists_valuation_monomialHom hX0 hLv) hBB'
    (by rwa [T1OddPart.adjoin_range_monomialHom hy0]) hθ₀ hglb

/-- **The transcendence over the larger base.** Let `B` contain the `x_i`, let `y_i ^ d = x_i` with `d > 0`, and let `B' ⊆ B(y)`. If `θ₀` is transcendental over `B`, then it is transcendental over `B'`. -/
theorem transcendental_root (hX0 : ∀ i, X i ≠ 0) (hd0 : 0 < d) (hy : ∀ i, y i ^ d = X i)
    {B B' : IntermediateField k Ω} (hXB : ∀ i, X i ∈ B) (hB' : B' ≤ B ⊔ adjoin k (Set.range y))
    {θ₀ : Ω} (h : Transcendental B θ₀) : Transcendental B' θ₀ := by
  have hy0 := ne_zero_of_pow_eq hX0 hd0 hy
  exact transcendental_of_le_sup hd0 (monomialHom_pow hX0 hy0 hy) (monomialHom_mem hX0 hXB)
    (by rwa [T1OddPart.adjoin_range_monomialHom hy0]) h

/-- **The tame base change** (Volume 9, Lemma 4.3.4 of the handbook, for the roots `y_i ^ d = x_i`). Let `B` contain the `x_i`, let each nonzero value of `B` be the value of a Laurent monomial in `x`, and let the values of `x` be free. Let `B ⊆ B'` and `y_i ∈ B'`. Let `L/B` be immediate, and let `L(θ)/L` be a defect step. Let `L ⊆ L'`, `B' ⊆ L'` and `L' ⊆ L(y)`. Then `L'/B'` is immediate, and `L'(θ)/L'` is a defect step. -/
theorem tameRootChange_root {p : ℕ} (hX0 : ∀ i, X i ≠ 0) (hX : HasFreeValues W X) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = X i) {B B' L L' : IntermediateField k Ω} (hXB : ∀ i, X i ∈ B)
    (hBv : ∀ z ∈ B, z ≠ 0 → ∃ n, W.valuation z = W.valuation (laurentMonomial X n))
    (hBB' : B ≤ B') (hyB' : ∀ i, y i ∈ B') (hBL : B ≤ L)
    (hLv : ∀ z ∈ L, z ≠ 0 → ∃ b ∈ B, W.valuation z = W.valuation b)
    (hLres : ∀ z ∈ L, W.valuation z = 1 → ∃ b ∈ B, W.valuation (z - b) < 1) {θ : Ω}
    (hD : IsDefectStep p k W L θ) (hLL' : L ≤ L') (hB'L' : B' ≤ L')
    (hL'Y : L' ≤ L ⊔ adjoin k (Set.range y)) :
    (∀ z ∈ L', z ≠ 0 → ∃ b ∈ B', W.valuation z = W.valuation b) ∧
      (∀ z ∈ L', W.valuation z = 1 → ∃ b ∈ B', W.valuation (z - b) < 1) ∧
      IsDefectStep p k W L' θ := by
  have hy0 := ne_zero_of_pow_eq hX0 hd0 hy
  exact tameRootChange_core hd0 (monomialHom_pow hX0 hy0 hy)
    (eq_one_of_valuation_monomialHom hX hy0 hy) (monomialHom_mem hX0 hXB)
    (exists_valuation_monomialHom hX0 hBv) hBB' (monomialHom_mem hy0 hyB') hBL hLv hLres hD hLL'
    hB'L' (by rwa [T1OddPart.adjoin_range_monomialHom hy0])

end Laurent

/-! ### The fields of the second level -/

section Fields

variable (k F Ω : Type*) [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

/-- The field `N₂ = h(ι F)`, the henselization of the image of `F` in `Ω`. In the data of Part T5-R it is `h(k(x, t₁, t₂))`. -/
noncomputable abbrev henselTwo (W : ValuationSubring Ω) : IntermediateField k Ω :=
  henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange

/-- The field `N₁ = h(k(x, t₁))` in `Ω`. -/
noncomputable abbrev henselOne {F : Type*} [Field F] [Algebra k F] [Algebra F Ω]
    [IsScalarTower k F Ω] (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁ : F) :
    IntermediateField k Ω :=
  henselization W.valuation (baseIn k Ω x t₁)

end Fields

/-! ### The values and the residues at the second level -/

section Values

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}
  {t₁ t₂ : F}

theorem algebraMap_mem_henselTwo [IsAlgClosed Ω] (t : F) : algebraMap F Ω t ∈ henselTwo k F Ω W :=
  (isHenselizationIn_henselization W.valuation _).le (AlgHom.mem_fieldRange.2 ⟨t, rfl⟩)

theorem baseIn_eq : baseIn k Ω x t₁ =
    adjoin k (insert (algebraMap F Ω t₁) (Set.range fun i => algebraMap F Ω (x i))) := by
  rw [baseIn, map_adjoin_insert_range]
  rfl

theorem henselOne_le_henselTwo [IsAlgClosed Ω] : henselOne k Ω W x t₁ ≤ henselTwo k F Ω W := by
  refine (isHenselizationIn_henselization _ _).mono ?_ (isHenselizationIn_henselization _ _)
  intro z hz
  obtain ⟨a, -, rfl⟩ := (IntermediateField.mem_map _).1 hz
  exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩

theorem algebraMap_mem_henselOne [IsAlgClosed Ω] (i : Fin m) : algebraMap F Ω (x i) ∈ henselOne k Ω W x t₁ :=
  (isHenselizationIn_henselization W.valuation _).le
    (by rw [baseIn_eq]; exact subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

theorem algebraMap_mem_henselOne_left [IsAlgClosed Ω] : algebraMap F Ω t₁ ∈ henselOne k Ω W x t₁ :=
  (isHenselizationIn_henselization W.valuation _).le
    (by rw [baseIn_eq]; exact subset_adjoin k _ (Set.mem_insert _ _))

/-- In the data of Part T5-R, the image of `F` in `Ω` is `k(x, t₁, t₂)`. -/
theorem fieldRange_eq (hd : IsRationalSecondLevel k V x t₁ t₂) :
    (IsScalarTower.toAlgHom k F Ω).fieldRange = adjoin k (insert (algebraMap F Ω t₂)
      (insert (algebraMap F Ω t₁) (Set.range fun i => algebraMap F Ω (x i)))) := by
  rw [AlgHom.fieldRange_eq_map, ← hd.2.2.2.2.2.2, adjoin_map, Set.image_insert_eq,
    Set.image_insert_eq, ← Set.range_comp]
  rfl

/-- The constants of `k` have the value `1` in `Ω`. -/
theorem valuation_algebraMap_k (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) {e : k} (he : e ≠ 0) :
    W.valuation (algebraMap k Ω e) = 1 := by
  rw [IsScalarTower.algebraMap_apply k F Ω]
  exact (valuation_eq_one_iff_of_comap_eq hW _).1 (valuation_algebraMap_eq_one hk he)

omit [Algebra k Ω] [IsScalarTower k F Ω] in
/-- **The values of `F` in `Ω`** (box B5). In the data of Part T5-R, each nonzero element of `F` has in `Ω` the value of a Laurent monomial in `x`. -/
theorem exists_valuation_algebraMap_eq (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hd : IsRationalSecondLevel k V x t₁ t₂) {c : F}
    (hc : c ≠ 0) : ∃ n : Fin m → ℤ, W.valuation (algebraMap F Ω c) =
      W.valuation (laurentMonomial (fun i => algebraMap F Ω (x i)) n) := by
  obtain ⟨n, hn⟩ := exists_valuation_eq_monomial hk hd hc
  refine ⟨n, ?_⟩
  rw [(valuation_eq_iff_of_comap_eq hW c (∏ i, x i ^ n i)).1 hn,
    show (∏ i, x i ^ n i) = laurentMonomial x n from rfl, map_laurentMonomial]

omit [Algebra k Ω] [IsScalarTower k F Ω] in
/-- **The values of `x` are free in `Ω`.** -/
theorem hasFreeValues (hW : W.comap (algebraMap F Ω) = V) (hd : IsRationalSecondLevel k V x t₁ t₂) :
    HasFreeValues W fun i => algebraMap F Ω (x i) := fun a ha =>
  hd.1.2 a ((valuation_eq_one_iff_of_comap_eq hW _).2 (by
    rw [show (∏ i, x i ^ a i) = laurentMonomial x a from rfl, map_laurentMonomial]
    exact ha))

omit [Algebra k Ω] [IsScalarTower k F Ω] in
theorem algebraMap_ne_zero (hd : IsRationalSecondLevel k V x t₁ t₂) (i : Fin m) :
    algebraMap F Ω (x i) ≠ 0 :=
  (_root_.map_ne_zero _).2 (hd.1.1 i)

/-- **The values of `N₂`** (Volume 9, Lemma 4.5.4 of the handbook, for `B₁ = N₂`). In the data of Part T5-R, each nonzero element of `N₂ = h(ι F)` has the value of a Laurent monomial in `x`. The field `ι F` is dense in `N₂`, because the valuation has rank one. -/
theorem exists_valuation_eq_of_mem_henselTwo [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {z : Ω}
    (hz : z ∈ henselTwo k F Ω W) (hz0 : z ≠ 0) :
    ∃ n, W.valuation z = W.valuation (laurentMonomial (fun i => algebraMap F Ω (x i)) n) := by
  obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W
    (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) _ hz hz0
  have hcz : W.valuation c = W.valuation z :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  obtain ⟨c₀, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  have hc0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hcz
    exact hz0 ((Valuation.zero_iff _).1 hcz.symm)
  obtain ⟨n, hn⟩ := exists_valuation_algebraMap_eq hW hk hd hc0
  exact ⟨n, hcz.symm.trans hn⟩

/-- **The values of an immediate extension of `N₂`.** In the data of Part T5-R, let `L/N₂` be immediate. Then each nonzero element of `L` has the value of a Laurent monomial in `x`. -/
theorem exists_valuation_eq_of_isImmediateOver [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    {L : IntermediateField k Ω} (hL : IsImmediateOver W (henselTwo k F Ω W) L) {z : Ω}
    (hz : z ∈ L) (hz0 : z ≠ 0) :
    ∃ n, W.valuation z = W.valuation (laurentMonomial (fun i => algebraMap F Ω (x i)) n) := by
  obtain ⟨c, hc, hzc⟩ := hL.1 z hz
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at hzc
    exact hz0 hzc
  obtain ⟨n, hn⟩ := exists_valuation_eq_of_mem_henselTwo hW hk hV hd hc hc0
  exact ⟨n, hzc.trans hn⟩

/-- **The residue field of `F` is `k`.** In the data of Part T5-R, each `c ∈ F` with `v(c) ≤ 1` has a constant `e ∈ k` with `v(c - e) < 1`. The field `F` is immediate over `k(x, t₁)`, which is immediate over `k(x)`, and the residue field of `k(x)` is `k`. -/
theorem exists_valuation_sub_lt_one (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {c : F} (hc : V.valuation c ≤ 1) :
    ∃ e : k, V.valuation (c - algebraMap k F e) < 1 := by
  rcases lt_or_eq_of_le hc with hlt | heq
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  obtain ⟨c₁, hc₁, h₁⟩ := hd.2.2.2.1.2 c IntermediateField.mem_top heq
  have hv1 : V.valuation c₁ = 1 :=
    (Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, heq])).trans heq
  obtain ⟨c₂, hc₂, h₂⟩ := hd.2.1.2 c₁ hc₁ hv1
  have hv2 : V.valuation c₂ = 1 :=
    (Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, hv1])).trans hv1
  obtain ⟨e, he⟩ := IsValueIndependent.exists_valuation_sub_lt hk hd.1 hc₂ hv2
  refine ⟨e, ?_⟩
  have hrw : c - algebraMap k F e = (c - c₁) + ((c₁ - c₂) + (c₂ - algebraMap k F e)) := by ring
  rw [hrw]
  exact Valuation.map_add_lt _ h₁ (Valuation.map_add_lt _ h₂ he)

/-- **The residue field of `Ω` is `k`.** In the data of Part T5-R, each `u ∈ Ω` with `v(u) ≤ 1` has a constant `e ∈ k` with `v(u - e) < 1`. The residue field of `F` is `k`, and `Ω` is algebraic over `F`. -/
theorem exists_valuation_sub_algebraMap_lt_one [IsAlgClosed k] [Algebra.IsAlgebraic F Ω]
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {u : Ω} (hu : W.valuation u ≤ 1) :
    ∃ e : k, W.valuation (u - algebraMap k Ω e) < 1 := by
  have hι : ∀ e : k, e ≠ 0 →
      W.valuation.comap (algebraMap F Ω) (algebraMap k F e) = 1 := fun e he =>
    (valuation_eq_one_iff_of_comap_eq hW _).1 (valuation_algebraMap_eq_one hk he)
  have h : ∀ c : F, W.valuation.comap (algebraMap F Ω) c ≤ 1 →
      ∃ e : k, W.valuation.comap (algebraMap F Ω) (c - algebraMap k F e) < 1 := by
    intro c hc
    have hc' : V.valuation c ≤ 1 := by
      have h1 := (valuation_le_iff_of_comap_eq hW c 1).2
      simp only [map_one] at h1
      exact h1 hc
    obtain ⟨e, he⟩ := exists_valuation_sub_lt_one hk hd hc'
    refine ⟨e, ?_⟩
    have h1 := (valuation_lt_iff_of_comap_eq hW (c - algebraMap k F e) 1).1 he
    simp only [map_one] at h1
    exact h1
  obtain ⟨e, he⟩ := exists_sub_lt_one_of_isAlgebraic (fun _ => rfl) hι h
    (Algebra.IsAlgebraic.isAlgebraic u) hu
  refine ⟨e, ?_⟩
  rwa [← IsScalarTower.algebraMap_apply] at he

end Values

/-! ### The tame base change at the second level (box H1) -/

section BaseChange

variable {p : ℕ} {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω]
  [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} {d : ℕ}
  {y : Fin m → Ω}

/-- **The field `N₂(y)`** (Volume 9, Proposition 9.6.7, part 2 of the handbook). In the data of Part T5-R, let `y_i ^ d = x_i` with `d > 0`. Then `N₂(y) = h(k(y, t₁, t₂))`. -/
theorem sup_adjoin_eq_henselization_two (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) :
    henselTwo k F Ω W ⊔ adjoin k (Set.range y) = henselization W.valuation
      (adjoin k (insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁) (Set.range y)))) := by
  set H := henselization W.valuation
    (adjoin k (insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁) (Set.range y)))) with hH
  have hHH : IsHenselizationIn W.valuation _ H := isHenselizationIn_henselization _ _
  have hyH : ∀ i, y i ∈ H := fun i =>
    hHH.le (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  refine le_antisymm (sup_le ?_ ?_) ?_
  · refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hHH.isHenselianIn ?_
    rw [fieldRange_eq hd, adjoin_le_iff]
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact hHH.le (subset_adjoin k _ (Set.mem_insert _ _))
    · exact hHH.le (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · beta_reduce
      rw [← hy i]
      exact pow_mem (hyH i) d
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hyH i
  · refine hHH.le_of_isHenselianIn _ (isHenselianIn_sup
      (isHenselizationIn_henselization _ _).isHenselianIn hd0
      (fun i => by rw [hy i]; exact algebraMap_mem_henselTwo _)) ?_
    rw [adjoin_le_iff]
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact (le_sup_left : henselTwo k F Ω W ≤ _) (algebraMap_mem_henselTwo _)
    · exact (le_sup_left : henselTwo k F Ω W ≤ _) (algebraMap_mem_henselTwo _)
    · exact (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)

/-- **The field `N₁(y)`** (Volume 9, Proposition 9.6.7, part 2 of the handbook). Let `y_i ^ d = x_i` with `d > 0`. Then `N₁(y) = h(k(y, t₁))`. -/
theorem sup_adjoin_eq_henselization_one (hd0 : 0 < d) (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) :
    henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y) = henselization W.valuation
      (adjoin k (insert (algebraMap F Ω t₁) (Set.range y))) := by
  set H := henselization W.valuation (adjoin k (insert (algebraMap F Ω t₁) (Set.range y)))
    with hH
  have hHH : IsHenselizationIn W.valuation _ H := isHenselizationIn_henselization _ _
  have hyH : ∀ i, y i ∈ H := fun i => hHH.le (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  refine le_antisymm (sup_le ?_ ?_) ?_
  · refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hHH.isHenselianIn ?_
    rw [baseIn_eq, adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hHH.le (subset_adjoin k _ (Set.mem_insert _ _))
    · beta_reduce
      rw [← hy i]
      exact pow_mem (hyH i) d
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hyH i
  · refine hHH.le_of_isHenselianIn _ (isHenselianIn_sup
      (isHenselizationIn_henselization _ _).isHenselianIn hd0
      (fun i => by rw [hy i]; exact algebraMap_mem_henselOne i)) ?_
    rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (le_sup_left : henselOne k Ω W x t₁ ≤ _) algebraMap_mem_henselOne_left
    · exact (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)

/-- **The value group of `L(y)`** (Volume 9, Proposition 9.6.7, part 2 of the handbook). In the data of Part T5-R, let `L/N₂` be immediate, and let `y_i ^ d = x_i` with `d > 0`. Then each nonzero value of `L(y)` is the value of a Laurent monomial in `y`. For `L = N₂` this is the value group `Γ'` of `N₁(y)` and `N₂(y)`. The residue field is `k` by `exists_valuation_sub_algebraMap_lt_one`. -/
theorem exists_valuation_eq_root_of_isImmediateOver [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) {L : IntermediateField k Ω}
    (hle : henselTwo k F Ω W ≤ L) (hL : IsImmediateOver W (henselTwo k F Ω W) L) {z : Ω}
    (hz : z ∈ L ⊔ adjoin k (Set.range y)) (hz0 : z ≠ 0) :
    ∃ n, W.valuation z = W.valuation (laurentMonomial y n) :=
  exists_valuation_eq_root (algebraMap_ne_zero hd) (hasFreeValues hW hd) hd0 hy
    (fun _ => hle (algebraMap_mem_henselTwo _))
    (fun _ hz hz0 => exists_valuation_eq_of_isImmediateOver hW hk hV hd hL hz hz0) hz hz0

/-- **The tame base change at the second level** (box H1; Volume 9, Lemmas 4.3.4 and 4.3.4A of the handbook, with `N₂` in the place of `k(x)^h`). In the data of Part T5-R, let `N₂ ⊆ L` with `L/N₂` immediate, and let `y_i ^ d = x_i` with `d > 0`. Then `L(y)/N₂(y)` is immediate, and for each defect step `L(θ)/L` the extension `L(y)(θ)/L(y)` is a defect step. -/
theorem tameBaseChange [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) {L : IntermediateField k Ω}
    (hle : henselTwo k F Ω W ≤ L) (hL : IsImmediateOver W (henselTwo k F Ω W) L) :
    IsImmediateOver W (henselTwo k F Ω W ⊔ adjoin k (Set.range y))
        (L ⊔ adjoin k (Set.range y)) ∧
      ∀ θ : Ω, IsDefectStep p k W L θ → IsDefectStep p k W (L ⊔ adjoin k (Set.range y)) θ := by
  have hyY : ∀ i, y i ∈ henselTwo k F Ω W ⊔ adjoin k (Set.range y) := fun i =>
    (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  refine ⟨⟨fun z hz => ?_, fun z _ hz1 => ?_⟩, fun θ hD => ?_⟩
  · by_cases hz0 : z = 0
    · exact ⟨0, zero_mem _, by rw [hz0]⟩
    obtain ⟨n, hn⟩ := exists_valuation_eq_root_of_isImmediateOver hW hk hV hd hd0 hy hle hL hz hz0
    exact ⟨_, T1OddPart.laurentMonomial_mem hyY n, hn⟩
  · obtain ⟨e, he⟩ := exists_valuation_sub_algebraMap_lt_one hW hk hd hz1.le
    exact ⟨_, IntermediateField.algebraMap_mem _ e, he⟩
  · exact (tameRootChange_root (algebraMap_ne_zero hd) (hasFreeValues hW hd) hd0 hy
      (fun _ => algebraMap_mem_henselTwo _)
      (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd hz hz0) le_sup_left hyY
      hle (fun z hz _ => hL.1 z hz) hL.2 hD le_sup_left (sup_le_sup_right hle _) le_rfl).2.2

/-- **The distance of `t₁` at the first level** (Volume 9, Proposition 9.6.7, part 3 of the handbook). In the data of Part T5-R, let `y_i ^ d = x_i` with `d > 0`. A lower bound of the values `v(t₁ - b)` with `b ∈ k(x)` is a lower bound of the values `v(t₁ - b')` with `b' ∈ k(y)`. -/
theorem le_valuation_sub_first [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) {w : W.ValueGroup}
    (hw : ∀ b ∈ adjoin k (Set.range fun i => algebraMap F Ω (x i)),
      w ≤ W.valuation (algebraMap F Ω t₁ - b)) {b' : Ω} (hb' : b' ∈ adjoin k (Set.range y)) :
    w ≤ W.valuation (algebraMap F Ω t₁ - b') := by
  have hBN : adjoin k (Set.range fun i => algebraMap F Ω (x i)) ≤ henselTwo k F Ω W := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact algebraMap_mem_henselTwo _
  exact le_valuation_sub_root (algebraMap_ne_zero hd) (hasFreeValues hW hd) hd0 hy
    (fun i => subset_adjoin k (Set.range fun i => algebraMap F Ω (x i)) ⟨i, rfl⟩)
    (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd (hBN hz) hz0) hBN
    (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd hz hz0) le_sup_right
    (algebraMap_mem_henselTwo _) hw hb'

/-- **The first distance does not change** (Volume 9, Proposition 9.6.7, part 3 of the handbook: `dist(t₁, k(y)) = λ₁`). In the data of Part T5-R, let `y_i ^ d = x_i` with `d > 0`. The greatest lower bound of the values `v(t₁ - b)` with `b ∈ k(x)` is the greatest lower bound of the values `v(t₁ - b')` with `b' ∈ k(y)`. -/
theorem isGLB_first [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) {ℓ : W.ValueGroup}
    (hglb : IsGLB (Set.range fun b : adjoin k (Set.range fun i => algebraMap F Ω (x i)) =>
      W.valuation (algebraMap F Ω t₁ - algebraMap _ Ω b)) ℓ) :
    IsGLB (Set.range fun b : adjoin k (Set.range y) =>
      W.valuation (algebraMap F Ω t₁ - algebraMap _ Ω b)) ℓ := by
  have hBN : adjoin k (Set.range fun i => algebraMap F Ω (x i)) ≤ henselTwo k F Ω W := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact algebraMap_mem_henselTwo _
  have hBY : adjoin k (Set.range fun i => algebraMap F Ω (x i)) ≤ adjoin k (Set.range y) := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    beta_reduce
    rw [← hy i]
    exact pow_mem (subset_adjoin k (Set.range y) ⟨i, rfl⟩) d
  exact isGLB_root (algebraMap_ne_zero hd) (hasFreeValues hW hd) hd0 hy
    (fun i => subset_adjoin k (Set.range fun i => algebraMap F Ω (x i)) ⟨i, rfl⟩)
    (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd (hBN hz) hz0) hBN
    (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd hz hz0) hBY le_sup_right
    (algebraMap_mem_henselTwo _) hglb

/-- **The distance of `t₂` at the second level** (Volume 9, Proposition 9.6.7, part 3 of the handbook). In the data of Part T5-R, let `y_i ^ d = x_i` with `d > 0`. A lower bound of the values `v(t₂ - b)` with `b ∈ N₁` is a lower bound of the values `v(t₂ - b')` with `b' ∈ N₁(y)`. -/
theorem le_valuation_sub_second [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) {w : W.ValueGroup}
    (hw : ∀ b ∈ henselOne k Ω W x t₁, w ≤ W.valuation (algebraMap F Ω t₂ - b)) {b' : Ω}
    (hb' : b' ∈ henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y)) :
    w ≤ W.valuation (algebraMap F Ω t₂ - b') :=
  le_valuation_sub_root (algebraMap_ne_zero hd) (hasFreeValues hW hd) hd0 hy
    (fun i => algebraMap_mem_henselOne i)
    (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd
      (henselOne_le_henselTwo hz) hz0) henselOne_le_henselTwo
    (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd hz hz0) le_rfl
    (algebraMap_mem_henselTwo _) hw hb'

/-- **The second distance does not change** (Volume 9, Proposition 9.6.7, part 3 of the handbook: `dist(t₂, N₁(y)) = λ₂`). In the data of Part T5-R, let `y_i ^ d = x_i` with `d > 0`. The greatest lower bound of the values `v(t₂ - b)` with `b ∈ N₁` is the greatest lower bound of the values `v(t₂ - b')` with `b' ∈ N₁(y)`. -/
theorem isGLB_second [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) {ℓ : W.ValueGroup}
    (hglb : IsGLB (Set.range fun b : henselOne k Ω W x t₁ =>
      W.valuation (algebraMap F Ω t₂ - algebraMap _ Ω b)) ℓ) :
    IsGLB (Set.range fun b : (henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y) :
      IntermediateField k Ω) => W.valuation (algebraMap F Ω t₂ - algebraMap _ Ω b)) ℓ :=
  isGLB_root (algebraMap_ne_zero hd) (hasFreeValues hW hd) hd0 hy
    (fun i => algebraMap_mem_henselOne i)
    (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd
      (henselOne_le_henselTwo hz) hz0) henselOne_le_henselTwo
    (fun _ hz hz0 => exists_valuation_eq_of_mem_henselTwo hW hk hV hd hz hz0) le_sup_left le_rfl
    (algebraMap_mem_henselTwo _) hglb

/-- **The second distance is finite over `N₁(y)`** (Volume 9, Proposition 9.6.7, part 3 of the handbook). In the data of Part T5-R, let `y_i ^ d = x_i` with `d > 0`. Then there is `w ≠ 0` with `v(w) ≤ v(t₂ - b)` for each `b ∈ N₁(y)`. The field `k(x, t₁)` is dense in `N₁`, so the bound `λ₂ < ∞` over `k(x, t₁)` is a bound over `N₁`, and `le_valuation_sub_second` gives a bound over `N₁(y)`. -/
theorem hasFiniteDistance_second [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) :
    ∃ w : Ω, w ≠ 0 ∧ ∀ b ∈ henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y),
      W.valuation w ≤ W.valuation (algebraMap F Ω t₂ - b) := by
  obtain ⟨w₀, hw₀, hw⟩ := hd.2.2.2.2.2.1
  refine ⟨algebraMap F Ω w₀, (_root_.map_ne_zero _).2 hw₀, fun b' hb' => ?_⟩
  -- The bound over `k(x, t₁)`.
  have h1 : ∀ c ∈ baseIn k Ω x t₁,
      W.valuation (algebraMap F Ω w₀) ≤ W.valuation (algebraMap F Ω t₂ - c) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 hc
    have h := (valuation_le_iff_of_comap_eq hW w₀ (t₂ - a)).1 (hw a ha)
    rw [map_sub] at h
    exact h
  -- The bound over `N₁`.
  have h2 : ∀ b ∈ henselOne k Ω W x t₁,
      W.valuation (algebraMap F Ω w₀) ≤ W.valuation (algebraMap F Ω t₂ - b) := by
    intro b hb
    obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W
      (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) _ hb
      ((_root_.map_ne_zero (algebraMap F Ω)).2 hw₀)
    have hc1 := h1 c hc
    by_contra hcon
    rw [not_le] at hcon
    have hlt' : W.valuation ((algebraMap F Ω t₂ - b) + (b - c)) < W.valuation (algebraMap F Ω w₀) :=
      Valuation.map_add_lt _ hcon hlt
    have hrw : (algebraMap F Ω t₂ - b) + (b - c) = algebraMap F Ω t₂ - c := by ring
    rw [hrw] at hlt'
    exact absurd hc1 (not_le.2 hlt')
  exact le_valuation_sub_second hW hk hV hd hd0 hy h2 hb'

omit [IsAlgClosed Ω] in
/-- An element that is transcendental over `E` is transcendental over the henselization of `E`. The henselization is algebraic over `E`. -/
theorem transcendental_henselization {E : IntermediateField k Ω} {a : Ω} (h : Transcendental E a) :
    Transcendental (henselization W.valuation E) a := by
  intro halg
  apply h
  set B := henselization W.valuation E with hB
  set A := algebraicClosure E Ω with hA
  have hle : ∀ z ∈ B, z ∈ A := fun z hz => mem_algebraicClosure_iff.2
    (mem_separableClosure_iff.1
      (henselizationOver_le_separableClosure (F := E) W.valuation.valuationSubring
        hz)).isIntegral.isAlgebraic
  let ψ : B →+* A :=
    { toFun := fun z => ⟨z, hle z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra B A := ψ.toAlgebra
  have : IsScalarTower B A Ω := .of_algebraMap_eq fun _ => rfl
  have hψ : Function.Injective (algebraMap B A) := fun z z' h =>
    Subtype.ext (congrArg (fun c : A => (c : Ω)) h)
  have hmem : a ∈ algebraicClosure A Ω := mem_algebraicClosure_iff.2 (halg.extendScalars hψ)
  rw [algebraicClosure.algebraicClosure_eq_bot, mem_bot] at hmem
  obtain ⟨z, rfl⟩ := hmem
  exact mem_algebraicClosure_iff.1 z.2

omit [IsAlgClosed Ω] in
/-- The family `(t₂, t₁, x)` is algebraically independent in `Ω`. -/
theorem algebraicIndependent_algebraMap (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) :
    AlgebraicIndependent k fun o : Option (Option (Fin m)) =>
      o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁)
        fun i => algebraMap F Ω (x i) := by
  have h := (T5Bridge.algebraicIndependent hk hd).map'
    (f := IsScalarTower.toAlgHom k F Ω) (algebraMap F Ω).injective
  convert h using 1
  funext o
  rcases o with _ | (_ | i) <;> rfl

omit [IsAlgClosed Ω] in
/-- **The first coordinate stays transcendental** (Volume 9, Proposition 9.6.7, part 2 of the handbook). In the data of Part T5-R, let `y_i ^ d = x_i` with `d > 0`. Then `t₁` is transcendental over `k(y)`. -/
theorem transcendental_first (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) :
    Transcendental (adjoin k (Set.range y)) (algebraMap F Ω t₁) := by
  have h := (AlgebraicIndependent.option_iff.1 (algebraicIndependent_algebraMap (Ω := Ω) hk hd)).1
  have ht : Transcendental (adjoin k (Set.range fun i => algebraMap F Ω (x i)))
      (algebraMap F Ω t₁) :=
    IntermediateField.transcendental_adjoin_iff.2 (AlgebraicIndependent.option_iff.1 h).2
  exact transcendental_root (algebraMap_ne_zero hd) hd0 hy
    (fun i => subset_adjoin k (Set.range fun i => algebraMap F Ω (x i)) ⟨i, rfl⟩) le_sup_right ht

/-- **The second coordinate stays transcendental** (Volume 9, Proposition 9.6.7, part 2 of the handbook). In the data of Part T5-R, let `y_i ^ d = x_i` with `d > 0`. Then `t₂` is transcendental over `N₁(y)`. -/
theorem transcendental_second (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hd0 : 0 < d)
    (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) :
    Transcendental (henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y) : IntermediateField k Ω)
      (algebraMap F Ω t₂) := by
  have h := algebraicIndependent_algebraMap (Ω := Ω) hk hd
  have ht : Transcendental (baseIn k Ω x t₁) (algebraMap F Ω t₂) := by
    rw [baseIn_eq, IntermediateField.transcendental_adjoin_iff,
      ← Option.range_elim (algebraMap F Ω t₁) fun i => algebraMap F Ω (x i)]
    exact (AlgebraicIndependent.option_iff.1 h).2
  exact transcendental_root (algebraMap_ne_zero hd) hd0 hy (fun i => algebraMap_mem_henselOne i)
    le_rfl (transcendental_henselization ht)

end BaseChange

/-! ### The chain at the second level (box H3) -/

section Chain

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The tower of Artin-Schreier steps** (Volume 9, Proposition 4.5.14, steps (b), (c) and (e) of the handbook, with `N₂` in the place of `N`). In the data of Part T5-R, let `E/N₂` be finite and separable. Then there are `n₀ > 0` prime to `p`, roots `y_i ^ n₀ = x_i`, and a tower `N₂(y) = L₀ ⊆ ... ⊆ L_n = E(y)` with `L_{i + 1} = L_i(θ_i)`, `θ_i ∉ L_i` and `θ_i ^ p - θ_i ∈ L_i`.

The proof is the proof of `Singularity.T1ChainTower.chainTower_holds`. The field `E` is `N₂(α)` for a primitive element `α`, and `M` is the field of the roots of the minimal polynomial of `α` over `N₂`. -/
theorem exists_artinSchreier_tower (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {E : IntermediateField k Ω}
    (hNE : henselTwo k F Ω W ≤ E) [FiniteDimensional (henselTwo k F Ω W) (extendScalars hNE)]
    [Algebra.IsSeparable (henselTwo k F Ω W) (extendScalars hNE)] :
    ∃ (n₀ : ℕ) (y : Fin m → Ω) (n : ℕ) (θ : ℕ → Ω) (L : ℕ → IntermediateField k Ω),
      0 < n₀ ∧ n₀.Coprime p ∧ (∀ i, y i ^ n₀ = algebraMap F Ω (x i)) ∧
      L 0 = henselTwo k F Ω W ⊔ adjoin k (Set.range y) ∧
      (∀ i < n, θ i ^ p - θ i ∈ L i ∧ θ i ∉ L i ∧ L (i + 1) = L i ⊔ adjoin k {θ i}) ∧
      L n = E ⊔ adjoin k (Set.range y) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set N := henselTwo k F Ω W with hN
  have hNhens : IsHenselianIn W.valuation N := (isHenselizationIn_henselization _ _).isHenselianIn
  -- A primitive element `α` of `E` over `N₂`.
  set E' := extendScalars hNE with hE'
  obtain ⟨α, hα⟩ := Field.exists_primitive_element N E'
  set α' : Ω := (α : Ω) with hα'
  set g : N[X] := minpoly N α with hg
  have hgsep : g.Separable := Algebra.IsSeparable.isSeparable N α
  have hg0 : g ≠ 0 := hgsep.ne_zero
  have hgα : aeval α' g = 0 := by
    rw [hα', show (α : Ω) = algebraMap E' Ω α from rfl, aeval_algebraMap_apply, hg,
      minpoly.aeval, map_zero]
  have hEα : ∀ z ∈ E, z ∈ N⟮α'⟯ := by
    intro z hz
    have h1 : (⟨z, hz⟩ : E') ∈ N⟮α⟯ := by
      rw [hα]
      exact IntermediateField.mem_top
    have h2 := (mem_lift (E := N⟮α⟯) (⟨z, hz⟩ : E')).2 h1
    rw [lift_adjoin_simple] at h2
    exact h2
  -- The Galois closure `M` of `E` over `N₂`.
  set M : IntermediateField N Ω := adjoin N (g.rootSet Ω) with hM
  have : IsSplittingField N M g := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : IsGalois N M := IsGalois.of_separable_splitting_field hgsep
  have : FiniteDimensional N M := IsSplittingField.finiteDimensional M g
  have hαM : α' ∈ M := subset_adjoin _ _ ((mem_rootSet).2 ⟨hg0, hgα⟩)
  have hEM : E ≤ M.restrictScalars k := fun z hz =>
    (adjoin_simple_le_iff.2 hαM : N⟮α'⟯ ≤ M) (hEα z hz)
  -- The ramification character.
  have : CharP N p := charP_of_injective_algebraMap (algebraMap k N).injective p
  have : HenselianLocalRing (W.comap (algebraMap N Ω)) := by
    have h := hNhens
    unfold IsHenselianIn at h
    rwa [ValuationSubring.valuationSubring_valuation] at h
  have hinv : ∀ (σ : M ≃ₐ[N] M) (z : M),
      W.valuation.comap (algebraMap M Ω) (σ z) = W.valuation.comap (algebraMap M Ω) z := by
    intro σ z
    simp only [Valuation.comap_apply]
    refine valuation_eq_of_isConjRoot_of_henselian W
      (IsIntegral.algebraMap (IsIntegral.of_finite N z)) ?_
    show minpoly N ((z : M) : Ω) = minpoly N ((σ z : M) : Ω)
    rw [← IntermediateField.minpoly_eq, ← IntermediateField.minpoly_eq]
    exact (minpoly.algEquiv_eq σ z).symm
  have hres : ∀ u : M, W.valuation.comap (algebraMap M Ω) u = 1 →
      ∃ c : N, W.valuation.comap (algebraMap M Ω) (u - algebraMap N M c) < 1 := by
    intro u hu
    have hu' : W.valuation (algebraMap M Ω u) = 1 := hu
    obtain ⟨e, he⟩ := exists_valuation_sub_algebraMap_lt_one hW hk hd hu'.le
    refine ⟨algebraMap k N e, ?_⟩
    have h1 : algebraMap M Ω (u - algebraMap N M (algebraMap k N e)) =
        algebraMap M Ω u - algebraMap k Ω e := by
      rw [map_sub]
      rfl
    rw [Valuation.comap_apply, h1]
    exact he
  have hroots : ∀ n : ℕ, n.Coprime p → ∃ ζ : N, IsPrimitiveRoot ζ n := fun n hn =>
    exists_isPrimitiveRoot_of_isSepClosed p k hn
  set q := (ramificationCharacter (W.valuation.comap (algebraMap M Ω)) hinv hres).ker.index
    with hq
  have hqp : q.Coprime p := by
    have h := finrank_fixedField_ker_ramificationCharacter_coprime
      (W.valuation.comap (algebraMap M Ω)) hinv hres p
    rwa [finrank_fixedField_eq_index] at h
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.coprime_zero_left] at hqp
    exact hp.one_lt.ne' hqp
  -- The roots `y_i` and the field `N₂(y)`.
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (x i)) hq0
  set Y := adjoin k (Set.range y) with hY
  have hyN : ∀ i, y i ^ q ∈ N := fun i => by
    rw [hy i]
    exact algebraMap_mem_henselTwo _
  have hNYhens : IsHenselianIn W.valuation (N ⊔ Y) := isHenselianIn_sup hNhens hq0 hyN
  set N' : IntermediateField N Ω := extendScalars (le_sup_left : N ≤ N ⊔ Y) with hN'
  have : HenselianLocalRing (W.valuation.comap (algebraMap N' Ω)).valuationSubring := hNYhens
  have : IsSepClosed (IsLocalRing.ResidueField
      (W.valuation.comap (algebraMap N' Ω)).valuationSubring) := by
    let ιN : k →+* N' := (algebraMap k Ω).codRestrict N' fun e => (N ⊔ Y).algebraMap_mem e
    have : IsAlgClosed (IsLocalRing.ResidueField
        (W.valuation.comap (algebraMap N' Ω)).valuationSubring) := by
      refine Charts.isAlgClosed_residueField_of_representatives _ ιN (fun e => ?_) fun u hu => ?_
      · rcases eq_or_ne e 0 with rfl | he
        · rw [map_zero, map_zero]
          exact zero_le_one
        · exact le_of_eq (valuation_algebraMap_k hW hk he)
      · obtain ⟨e, he⟩ := exists_valuation_sub_algebraMap_lt_one hW hk hd (u := (u : Ω)) hu
        exact ⟨e, he⟩
    infer_instance
  have hyN' : ∀ i, y i ∈ N' := fun i =>
    (le_sup_right : Y ≤ N ⊔ Y) (subset_adjoin k _ ⟨i, rfl⟩)
  have hdiv : ∀ b : N, b ≠ 0 →
      ∃ y' ∈ N', W.valuation y' ^ q = W.valuation (algebraMap N Ω b) := by
    intro b hb
    have hbΩ : (b : Ω) ≠ 0 := fun h => hb (Subtype.ext h)
    obtain ⟨a, ha⟩ := exists_valuation_eq_of_mem_henselTwo hW hk hV hd b.2 hbΩ
    rw [valuation_laurentMonomial] at ha
    exact exists_valuation_pow_eq_of_monomial N' W.valuation (fun i => algebraMap F Ω (x i)) y
      hyN' hy a ha
  have htame : TamePartAbsorbed p M N' :=
    tamePartAbsorbed_of_henselian p M N' W.valuation hinv hres hroots dvd_rfl hqp hdiv
  -- The base change to `N₂(y)` and the tower.
  obtain ⟨hGal, hfin', hpg⟩ := isGalois_isPGroup_sup p M N' htame
  set C := M ⊔ N' with hC
  set N₁ := restrict (le_sup_right : N' ≤ C) with hN₁
  have hC1 : M.restrictScalars k ≤ C.restrictScalars k := fun z hz => (le_sup_left : M ≤ C) hz
  have hC2 : N ⊔ Y ≤ C.restrictScalars k := fun z hz => (le_sup_right : N' ≤ C) hz
  have hEYC : E ⊔ Y ≤ C.restrictScalars k := sup_le (hEM.trans hC1) (le_sup_right.trans hC2)
  set F₀ : IntermediateField N Ω := extendScalars (le_sup_of_le_left hNE : N ≤ E ⊔ Y) with hF₀
  have hF₀C : F₀ ≤ C := fun z hz => hEYC hz
  have hN₁F₁ : N₁ ≤ restrict hF₀C := by
    intro c hc
    rw [mem_restrict] at hc ⊢
    exact sup_le_sup_right hNE Y hc
  have : CharP N₁ p := charP_of_injective_algebraMap (algebraMap N N₁).injective p
  obtain ⟨n, Et, θ, hE0, hEn, hstep⟩ :=
    exists_artinSchreier_tower_le_of_isPGroup p hpg (extendScalars hN₁F₁)
  refine ⟨q, y, n, fun i => ((θ i : C) : Ω), fun i => T1ChainTower.toField (Et i), hq0, hqp, hy, ?_, ?_, ?_⟩
  · show T1ChainTower.toField (Et 0) = _
    rw [hE0, toField_bot, lift_restrict]
    rfl
  · intro i hi
    obtain ⟨h1, h2, h3, -⟩ := hstep i hi
    refine ⟨?_, fun h => h2 ((coe_mem_toField _).1 h), ?_⟩
    · have h := (coe_mem_toField (E := Et i) (θ i ^ p - θ i)).2 h3
      push_cast at h
      exact h
    · show T1ChainTower.toField (Et (i + 1)) = T1ChainTower.toField (Et i) ⊔ k⟮((θ i : C) : Ω)⟯
      rw [h1, toField_sup_adjoin]
  · show T1ChainTower.toField (Et n) = _
    rw [hEn]
    ext z
    rw [mem_toField]
    constructor
    · rintro ⟨hz, hzF⟩
      exact (mem_restrict hF₀C ⟨z, hz⟩).1 hzF
    · intro hz
      exact ⟨hEYC hz, (mem_restrict hF₀C ⟨z, hEYC hz⟩).2 hz⟩

/-- **The chain of defect steps at the second level** (box H3; Volume 9, Proposition 4.5.14 of the handbook, with `N₂` in the place of `N`; Proposition 9.6.7, part 1). In the data of Part T5-R, let `N₂ ⊆ E` with `E/N₂` finite, separable and immediate. Then there are `n₀ > 0` prime to `p`, roots `y_i ^ n₀ = x_i`, and a tower `N₂(y) = L₀ ⊆ L₁ ⊆ ... ⊆ L_n = E(y)` of defect steps `L_{i + 1} = L_i(θ_i)` with `θ_i ^ p - θ_i ∈ L_i`. For `E = L_s`, the separable closure of `N₂` in `L` (Lemma 9.6.6), this is Proposition 9.6.7, part 1.

Each `L_i` lies between `N₂(y)` and `E(y)`. Each nonzero value of `E(y)` is the value of a Laurent monomial in `y`, which lies in `N₂(y)`, and the residue field of `Ω` is `k`. So each step is immediate. -/
theorem exists_defectStep_tower (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {E : IntermediateField k Ω}
    (hNE : henselTwo k F Ω W ≤ E) [FiniteDimensional (henselTwo k F Ω W) (extendScalars hNE)]
    [Algebra.IsSeparable (henselTwo k F Ω W) (extendScalars hNE)]
    (hE : IsImmediateOver W (henselTwo k F Ω W) E) :
    ∃ (n₀ : ℕ) (y : Fin m → Ω) (n : ℕ) (θ : ℕ → Ω) (L : ℕ → IntermediateField k Ω),
      0 < n₀ ∧ n₀.Coprime p ∧ (∀ i, y i ^ n₀ = algebraMap F Ω (x i)) ∧
      L 0 = henselTwo k F Ω W ⊔ adjoin k (Set.range y) ∧
      (∀ i < n, IsDefectStep p k W (L i) (θ i) ∧ L (i + 1) = L i ⊔ adjoin k {θ i}) ∧
      L n = E ⊔ adjoin k (Set.range y) := by
  obtain ⟨n₀, y, n, θ, L, hn₀, hcop, hy, hL0, hstep, hLn⟩ :=
    exists_artinSchreier_tower hp hW hk hV hd hNE
  have hmono : ∀ i j, i + j ≤ n → L i ≤ L (i + j) := by
    intro i j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro h
      rw [← add_assoc, (hstep (i + j) (by omega)).2.2]
      exact (ih (by omega)).trans le_sup_left
  have hle0 : ∀ i ≤ n, L 0 ≤ L i := fun i hi => by
    have h := hmono 0 i (by omega)
    rwa [zero_add] at h
  have hlen : ∀ i ≤ n, L i ≤ L n := fun i hi => by
    have h := hmono i (n - i) (by omega)
    rwa [Nat.add_sub_cancel' hi] at h
  refine ⟨n₀, y, n, θ, L, hn₀, hcop, hy, hL0, fun i hi => ?_, hLn⟩
  obtain ⟨h1, h2, h3⟩ := hstep i hi
  have hYi : adjoin k (Set.range y) ≤ L i :=
    (le_sup_right.trans hL0.symm.le).trans (hle0 i hi.le)
  have hsup : L i ⊔ adjoin k {θ i} ≤ E ⊔ adjoin k (Set.range y) := by
    rw [← h3, ← hLn]
    exact hlen (i + 1) hi
  refine ⟨⟨h1, h2, fun z hz hz0 => ?_, fun z _ hz1 => ?_⟩, h3⟩
  · obtain ⟨a, ha⟩ := exists_valuation_eq_root (algebraMap_ne_zero hd) (hasFreeValues hW hd)
      hn₀ hy (fun _ => hNE (algebraMap_mem_henselTwo _))
      (fun _ hz hz0 => exists_valuation_eq_of_isImmediateOver hW hk hV hd hE hz hz0) (hsup hz) hz0
    exact ⟨_, T1OddPart.laurentMonomial_mem (fun j => hYi (subset_adjoin k _ ⟨j, rfl⟩)) a, ha⟩
  · obtain ⟨e, he⟩ := exists_valuation_sub_algebraMap_lt_one hW hk hd hz1.le
    exact ⟨_, IntermediateField.algebraMap_mem _ e, he⟩

end Chain

/-! ### The tame descent at the second level (box H2) -/

section Descent

/-- **The tame descent at the second level** (box H2; Volume 9, Proposition 4.6.2 of the handbook, with `N₂` in the place of `k(x)^h`). In the data of Part T5-R, let `N₂ ⊆ L` with `L/N₂` finite and immediate. Let `n₀ > 0` be prime to `p`, and let `y_i ^ n₀ = x_i`. If `L(y)` is the henselization of `k(y, s₁, s₂)`, then `L` is the henselization of `k(x, t₁', t₂')` for some `t₁', t₂' ∈ L`.

This is a definition of a proposition, not an axiom. It is open in general: it is the tame descent statement of Remark 9.26.16 of the handbook. The handbook proves it over a typed base, that is when a henselian base `B` between `h(K₀)` and `L` is given and `L(y)` has a t-coordinate over `B(y)` (Theorem 9.26.11, Corollaries 9.26.13 and 9.26.14). The general form is open (Remark 9.26.16). -/
def TameDescentSecondLevel (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (L : IntermediateField k Ω) (hle : henselTwo k F Ω W ≤ L),
          FiniteDimensional (henselTwo k F Ω W) (extendScalars hle) →
          IsImmediateOver W (henselTwo k F Ω W) L →
          ∀ (n₀ : ℕ) (y : Fin m → Ω), 0 < n₀ → n₀.Coprime p →
            (∀ i, y i ^ n₀ = algebraMap F Ω (x i)) → ∀ s₁ s₂ : Ω,
              IsHenselizationIn W.valuation (adjoin k (insert s₂ (insert s₁ (Set.range y))))
                (L ⊔ adjoin k (Set.range y)) →
              ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
                (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **T5-HR after the tame base change** (Volume 9, Proposition 4.5.14, step (f), and Proposition 4.5.12 of the handbook, at the second level). In the data of Part T5-R, let `N₂ ⊆ L` with `L/N₂` finite and immediate. Then there are `n₀ > 0` prime to `p` and roots `y_i ^ n₀ = x_i` such that `L(y)` is the henselization of `k(y, s₁, s₂)` for some `s₁` and `s₂`.

This is a definition of a proposition, not an axiom. It is open: its proof in Chapter 4 uses the dominant index theorem. At the second level this theorem fails in the form of Question 9.6.11 (Corollary 9.28.25), and the widened form is open (Definition 9.28.26). -/
def HenselianRationalAfterBaseChange (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (L : IntermediateField k Ω) (hle : henselTwo k F Ω W ≤ L),
          FiniteDimensional (henselTwo k F Ω W) (extendScalars hle) →
          IsImmediateOver W (henselTwo k F Ω W) L →
          ∃ (n₀ : ℕ) (y : Fin m → Ω), 0 < n₀ ∧ n₀.Coprime p ∧
            (∀ i, y i ^ n₀ = algebraMap F Ω (x i)) ∧ ∃ s₁ s₂ : Ω,
              IsHenselizationIn W.valuation (adjoin k (insert s₂ (insert s₁ (Set.range y))))
                (L ⊔ adjoin k (Set.range y))

variable {p : ℕ}

/-- **The descent gives T5-HR** (Volume 9, Theorem 4.1.2 of the handbook, the last step of the proof, at the second level). `HenselianRationalAfterBaseChange p` and the tame descent `TameDescentSecondLevel p` give `Singularity.T5Assembly.HenselianRationalSecondLevel p`. This is not a proof of T5-HR: the two hypotheses are open. -/
theorem henselianRationalSecondLevel_of_tameDescent (hD : TameDescentSecondLevel.{u} p)
    (hU : HenselianRationalAfterBaseChange.{u} p) : HenselianRationalSecondLevel.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin hL
  obtain ⟨n₀, y, hn₀, hcop, hy, s₁, s₂, hs⟩ :=
    hU hp k F Ω V W hW hk hV m x t₁ t₂ hd L hle hfin hL
  exact hD hp k F Ω V W hW hk hV m x t₁ t₂ hd L hle hfin hL n₀ y hn₀ hcop hy s₁ s₂ hs

end Descent

end T5TameSecondLevel

end Singularity
