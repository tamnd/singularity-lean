/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3StepDerivationAlgebra
import Singularity.Algebra.PBasisExistence
import Singularity.Algebra.PIndependence
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The minor derivation and the line `Der_(E_0)(K)`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D3 of the plan for (UP_m) when the value group is not finitely generated (box C3 of the blueprint L2). It proves link L2 of the research note A11, parts (b), (c) and (d). The results are pure algebra on a field `K` of characteristic `p` with a finite `p`-basis.

## The setting

The field `K` contains a field `k`. The family `ζ_0, ..., ζ_m` is a `p`-basis of `K` over `k`, and `d_0, ..., d_m` are derivations of `K` over `k` with `d_l (ζ_j) = 1` if `j = l` and `0` otherwise. The family `c_1, ..., c_m` is `p`-independent over `k`. The matrix `M = (d_l c_i)` has `m` rows and `m + 1` columns, and `M^(l)` is `M` with the column `l` removed.

## Main definitions

* `minorDerivation d c`: the minor derivation `D' = Σ_l (-1)^l det(M^(l)) d_l`.
* `derivationsKilling c`: the derivations of `K` over `k` that kill each `c_i`, as a subspace over `K`.
* `stepField c`: the field `E_0 = L(c_1, ..., c_m)` with `L = k K^p`. For `k` perfect this is `K^p(c)`.

## Main results

* `minorDerivation_apply`: `D'(f)` is the determinant of the square matrix with the first row `(d_l f)_l` and the other rows `M`.
* `minorDerivation_apply_eq_zero`: `D'(c_i) = 0`, because that matrix has two equal rows.
* `minorDerivation_apply_basis`, `minorDerivation_apply_mem_adjoin`: `D'(ζ_l) = (-1)^l det(M^(l))`. If each `c_i` is in `k[ζ]`, then each `D'(ζ_l)` is in `k[ζ]`.
* `exists_insert_isPBasis`: some `b ∉ c` makes `c_1, ..., c_m, b` a `p`-basis.
* `minorDerivation_ne_zero`, `minorDerivation_apply_ne_zero`: `D' ≠ 0`.
* `derivationsKilling_eq_span`, `finrank_derivationsKilling`: the derivations that kill `c` are the multiples of `D'`. They form a line over `K`.
* `isPStep_stepField`: `[K : E_0] = p` and `K^p ⊆ E_0`, so `E_0 ⊆ K` is in the setting of Lemma 6.7.1.
* `apply_eq_zero_iff_mem_stepField`: a nonzero derivation in the line has the kernel `E_0`.
* `exists_pow_eq_smul`: Lemma 6.7.1, part 4, for the line. If `D ≠ 0` kills `c`, then `D^p = κ D` with `κ ∈ E_0`.

## The proof

The formula for `D'(f)` is the expansion of the determinant along the first row (`Matrix.det_succ_row_zero`). For `D' ≠ 0`, extend `c` to a `p`-basis `c, b` (`IsPIndependent.exists_isPBasis_superset` and a count of elements). If the square matrix `N` with the rows `(d_l b)_l` and `M` had the determinant `0`, then `N v = 0` for some `v ≠ 0` (`Matrix.exists_mulVec_eq_zero_iff`). The derivation `Σ_l v_l d_l` kills the `p`-basis `c, b`, so it is `0`, and its value `v_l` at `ζ_l` is `0`. So `D'(b) = det N ≠ 0`. Each derivation `D` that kills `c` agrees with `(D(b)/D'(b)) D'` on the `p`-basis `c, b`, so they are equal (`derivation_ext_pBasis`). For the degree, `[E_0 : L] = p^m` and `[K : L] = p^(m+1)`. The derivation `D^p` kills `c`, so it is in the line, and Lemma 6.7.1 (box D2) gives `κ ∈ E_0`.

## The scope of the result

* Part (a) of link L2 (`K = k(ζ)` is dense, so the value groups agree) is `DenseSubfield.image_eq_range` on main. This file does not repeat it.
* The file works with the derivations `d_l` of a finite `p`-basis of `K` over `k`. The handbook takes `k` perfect, so that `k K^p = K^p`. The file does not use this.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.7: Lemma 6.7.1, part 4. Chapter 7 has no restatement of Section 6.7.
* The handbook, Volume 1, Section 6.2: Definition 6.2.1, Lemma 6.2.2 and Theorem 6.2.3 (`p`-bases and derivations).
* The research notes on Target T3: A11 (link L2), A7 (Corollary A7.6, part 3) and the blueprint L2, box C3.
-/

namespace Singularity

namespace T3MinorDerivation

open Matrix Finset Module Singularity.Algebra

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The value of a combination of derivations. -/
theorem sum_smul_apply {ι : Type*} [Fintype ι] (a : ι → K) (d : ι → Derivation k K K) (f : K) :
    (∑ l, a l • d l) f = ∑ l, a l * d l f := by
  classical
  suffices h : ∀ s : Finset ι, (∑ l ∈ s, a l • d l) f = ∑ l ∈ s, a l * d l f from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, Derivation.zero_apply]
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, ih]

/-- If `d_l (ζ_j) = 1` for `j = l` and `0` otherwise, then `(Σ_j a_j d_j)(ζ_l) = a_l`. -/
theorem sum_smul_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K)
    {d : ι → Derivation k K K} {ζ : ι → K} (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    (l : ι) : (∑ j, a j • d j) (ζ l) = a l := by
  rw [sum_smul_apply, sum_eq_single l]
  · rw [hd, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [hd, ite_eq_right (Ne.symm hj), mul_zero]
  · intro h
    exact absurd (mem_univ l) h

variable {m : ℕ}

/-- **The matrix `M = (d_l c_i)`.** It has `m` rows and `m + 1` columns. -/
def minorMatrix (d : Fin (m + 1) → Derivation k K K) (c : Fin m → K) :
    Matrix (Fin m) (Fin (m + 1)) K :=
  Matrix.of fun i l => d l (c i)

/-- The coefficient `(-1)^l det(M^(l))` of the minor derivation, where `M^(l)` is `M` with the column `l` removed. -/
def minorCoeff (d : Fin (m + 1) → Derivation k K K) (c : Fin m → K) (l : Fin (m + 1)) : K :=
  (-1) ^ (l : ℕ) * ((minorMatrix d c).submatrix id l.succAbove).det

/-- **The minor derivation** `D' = Σ_l (-1)^l det(M^(l)) d_l` of link L2 of the note A11 (Corollary A7.6, part 3). -/
noncomputable def minorDerivation (d : Fin (m + 1) → Derivation k K K) (c : Fin m → K) :
    Derivation k K K :=
  ∑ l, minorCoeff d c l • d l

/-- The square matrix with the first row `(d_l f)_l` and the other rows `M`. -/
def borderedMatrix (d : Fin (m + 1) → Derivation k K K) (c : Fin m → K) (f : K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of (Fin.cons (fun l => d l f) fun i l => d l (c i))

variable (d : Fin (m + 1) → Derivation k K K) (c : Fin m → K)

@[simp]
theorem borderedMatrix_zero (f : K) (l : Fin (m + 1)) : borderedMatrix d c f 0 l = d l f :=
  rfl

@[simp]
theorem borderedMatrix_succ (f : K) (i : Fin m) (l : Fin (m + 1)) :
    borderedMatrix d c f i.succ l = d l (c i) :=
  rfl

/-- **The minor derivation as a determinant.** `D'(f)` is the determinant of the matrix with the first row `(d_l f)_l` and the other rows `M`. -/
theorem minorDerivation_apply (f : K) : minorDerivation d c f = (borderedMatrix d c f).det := by
  rw [det_succ_row_zero, minorDerivation, sum_smul_apply]
  refine sum_congr rfl fun l _ => ?_
  have h1 : (borderedMatrix d c f).submatrix Fin.succ l.succAbove =
      (minorMatrix d c).submatrix id l.succAbove := by
    ext i j
    rfl
  rw [h1, minorCoeff, borderedMatrix_zero]
  ring

/-- **The minor derivation kills `c`.** `D'(c_i) = 0`, because the matrix of `minorDerivation_apply` has two equal rows. -/
theorem minorDerivation_apply_eq_zero (i : Fin m) : minorDerivation d c (c i) = 0 := by
  rw [minorDerivation_apply]
  refine det_zero_of_row_eq (Fin.succ_ne_zero i).symm ?_
  funext l
  rfl

variable {d} {ζ : Fin (m + 1) → K}

/-- **The coefficients of the minor derivation.** `D'(ζ_l) = (-1)^l det(M^(l))`. -/
theorem minorDerivation_apply_basis (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    (l : Fin (m + 1)) : minorDerivation d c (ζ l) = minorCoeff d c l :=
  sum_smul_apply_basis (minorCoeff d c) hd l

/-- A derivation that maps each `ζ_j` into `k[ζ]` maps `k[ζ]` into itself. -/
theorem apply_mem_adjoin {D : Derivation k K K}
    (hD : ∀ j, D (ζ j) ∈ Algebra.adjoin k (Set.range ζ)) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range ζ)) : D f ∈ Algebra.adjoin k (Set.range ζ) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hD j
  | algebraMap r =>
    rw [D.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

/-- The determinant of a matrix with all entries in a subalgebra is in the subalgebra. -/
theorem det_mem {n : Type*} [Fintype n] [DecidableEq n] (S : Subalgebra k K) (A : Matrix n n K)
    (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => hA _ _) _

/-- **The coefficients of the minor derivation are polynomials.** If each `c_i` is in `k[ζ]`, then each `D'(ζ_l)` is in `k[ζ]`. So `D'` maps `k[ζ]` into itself. -/
theorem minorDerivation_apply_mem_adjoin (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    (hc : ∀ i, c i ∈ Algebra.adjoin k (Set.range ζ)) (l : Fin (m + 1)) :
    minorDerivation d c (ζ l) ∈ Algebra.adjoin k (Set.range ζ) := by
  have hdζ : ∀ l' j, d l' (ζ j) ∈ Algebra.adjoin k (Set.range ζ) := fun l' j => by
    rw [hd]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  rw [minorDerivation_apply_basis c hd, minorCoeff]
  refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (det_mem _ _ fun i j => ?_)
  exact apply_mem_adjoin (hdζ _) (hc i)

theorem minorDerivation_map_adjoin (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    (hc : ∀ i, c i ∈ Algebra.adjoin k (Set.range ζ)) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range ζ)) :
    minorDerivation d c f ∈ Algebra.adjoin k (Set.range ζ) :=
  apply_mem_adjoin (minorDerivation_apply_mem_adjoin c hd hc) hf

variable {p : ℕ} [DecidableEq K]

/-- **The minor derivation is not zero.** If `c_1, ..., c_m, b` is a `p`-basis, then `D'(b) ≠ 0`. -/
theorem minorDerivation_apply_ne_zero [CharP K p] (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    {b : K} (hB : IsPBasis k p (insert b (univ.image c))) : minorDerivation d c b ≠ 0 := by
  classical
  rw [minorDerivation_apply]
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hDv : ∀ x, (∑ l, v l • d l) x = ∑ l, d l x * v l := fun x => by
    rw [sum_smul_apply]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have hrow : ∀ r, ∑ l, borderedMatrix d c b r l * v l = 0 := fun r => by
    have h1 := congrFun hv r
    simpa only [mulVec, dotProduct, Pi.zero_apply] using h1
  have hzero : (∑ l, v l • d l) = 0 := derivation_ext_pBasis hB fun x hx => by
    rw [Derivation.zero_apply, hDv]
    rcases mem_insert.mp hx with rfl | hx
    · exact hrow 0
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hrow i.succ
  apply hv0
  funext l
  rw [← sum_smul_apply_basis v hd l, hzero, Derivation.zero_apply, Pi.zero_apply]

theorem minorDerivation_ne_zero [CharP K p] (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    {b : K} (hB : IsPBasis k p (insert b (univ.image c))) : minorDerivation d c ≠ 0 := fun h =>
  minorDerivation_apply_ne_zero c hd hB (by rw [h, Derivation.zero_apply])

/-- **Extending `c` to a `p`-basis.** If `ζ_0, ..., ζ_m` is a `p`-basis and `c_1, ..., c_m` are distinct and `p`-independent, then `c_1, ..., c_m, b` is a `p`-basis for some `b ∉ c`. -/
theorem exists_insert_isPBasis [hp : Fact p.Prime] [CharP K p]
    (hζ : IsPBasis k p (univ.image ζ)) (hζi : Function.Injective ζ)
    (hc : IsPIndependent k p (univ.image c)) (hci : Function.Injective c) :
    ∃ b, b ∉ univ.image c ∧ IsPBasis k p (insert b (univ.image c)) := by
  classical
  have : FiniteDimensional (pSubring (K := K) k p) K :=
    Module.finite_of_finrank_pos (by
      rw [finrank_pSubring_eq hζ]
      exact pow_pos hp.out.pos _)
  obtain ⟨B, hcB, hB⟩ := hc.exists_isPBasis_superset
  have hcard : B.card = m + 1 := by
    rw [hB.card_eq hp.out.two_le hζ, card_image_of_injective _ hζi, card_univ, Fintype.card_fin]
  have hcardc : (univ.image c).card = m := by
    rw [card_image_of_injective _ hci, card_univ, Fintype.card_fin]
  have h1 : (B \ univ.image c).card = 1 := by
    rw [card_sdiff_of_subset hcB, hcard, hcardc]
    omega
  obtain ⟨b, hb⟩ := card_eq_one.mp h1
  have hbB : b ∈ B \ univ.image c := by
    rw [hb]
    exact mem_singleton_self b
  refine ⟨b, (mem_sdiff.mp hbB).2, ?_⟩
  have hBeq : insert b (univ.image c) = B := by
    rw [← sdiff_union_of_subset hcB, hb, insert_eq]
  rw [hBeq]
  exact hB

/-! ### The line -/

/-- **The derivations that kill `c`.** For `k` perfect, these are the derivations of `K` over `E_0 = K^p(c)`, the space `Der_(E_0)(K)` of link L2. -/
def derivationsKilling : Submodule K (Derivation k K K) where
  carrier := {D | ∀ i, D (c i) = 0}
  add_mem' {D₁ D₂} h₁ h₂ := by
    change ∀ i, D₁ (c i) = 0 at h₁
    change ∀ i, D₂ (c i) = 0 at h₂
    change ∀ i, (D₁ + D₂) (c i) = 0
    intro i
    rw [Derivation.add_apply, h₁, h₂, add_zero]
  zero_mem' := by
    change ∀ i, (0 : Derivation k K K) (c i) = 0
    intro i
    exact Derivation.zero_apply _
  smul_mem' a D h := by
    change ∀ i, D (c i) = 0 at h
    change ∀ i, (a • D) (c i) = 0
    intro i
    rw [Derivation.smul_apply, h, smul_zero]

omit [DecidableEq K] in
theorem mem_derivationsKilling {D : Derivation k K K} :
    D ∈ derivationsKilling c ↔ ∀ i, D (c i) = 0 :=
  Iff.rfl

/-- Two derivations that kill `c` are proportional: if `c, b` is a `p`-basis and `D₀(b) ≠ 0`, then `D = (D(b)/D₀(b)) D₀`. -/
theorem eq_smul_of_apply_eq_zero [CharP K p] {b : K} (hB : IsPBasis k p (insert b (univ.image c)))
    {D₀ D : Derivation k K K} (hD₀ : ∀ i, D₀ (c i) = 0) (hD : ∀ i, D (c i) = 0) (hb : D₀ b ≠ 0) :
    D = (D b / D₀ b) • D₀ := by
  classical
  refine derivation_ext_pBasis hB fun x hx => ?_
  rcases mem_insert.mp hx with rfl | hx
  · rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hb]
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [Derivation.smul_apply, hD₀, hD, smul_zero]

/-- A nonzero derivation that kills `c` does not kill `b`. -/
theorem apply_ne_zero_of_ne_zero [CharP K p] {b : K}
    (hB : IsPBasis k p (insert b (univ.image c))) {D : Derivation k K K} (hD : ∀ i, D (c i) = 0)
    (hD0 : D ≠ 0) : D b ≠ 0 := by
  classical
  intro hb
  refine hD0 (derivation_ext_pBasis hB fun x hx => ?_)
  rw [Derivation.zero_apply]
  rcases mem_insert.mp hx with rfl | hx
  · exact hb
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hD i

/-- **The line is spanned by the minor derivation.** Link L2 (b) and (c) of the note A11: the derivations that kill `c` are the multiples of `D'`. -/
theorem derivationsKilling_eq_span [CharP K p] (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    {b : K} (hB : IsPBasis k p (insert b (univ.image c))) :
    derivationsKilling c = K ∙ minorDerivation d c := by
  refine le_antisymm (fun D hD => ?_) ?_
  · rw [Submodule.mem_span_singleton]
    exact ⟨_, (eq_smul_of_apply_eq_zero c hB (minorDerivation_apply_eq_zero d c) hD
      (minorDerivation_apply_ne_zero c hd hB)).symm⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact minorDerivation_apply_eq_zero d c

/-- **The space `Der_(E_0)(K)` is a line.** Link L2 (b) of the note A11. -/
theorem finrank_derivationsKilling [CharP K p] (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    {b : K} (hB : IsPBasis k p (insert b (univ.image c))) :
    finrank K (derivationsKilling (k := k) c) = 1 := by
  rw [derivationsKilling_eq_span c hd hB]
  exact finrank_span_singleton (minorDerivation_ne_zero c hd hB)

/-! ### The field `E_0` and Lemma 6.7.1 -/

variable [hp : Fact p.Prime] [CharP K p]

variable (k p) in
/-- **The field `E_0 = L(c_1, ..., c_m)`** with `L = k K^p`. For `k` perfect, `L = K^p` and `E_0 = K^p(c)`. -/
noncomputable def stepField (c : Fin m → K) : IntermediateField (pSubring (K := K) k p) K :=
  IntermediateField.adjoin (pSubring (K := K) k p) ((univ.image c : Finset K) : Set K)

omit [CharP K p] in
theorem mem_stepField (i : Fin m) : c i ∈ stepField k p c :=
  IntermediateField.subset_adjoin _ _ (by simp)

omit [CharP K p] in
theorem pow_mem_stepField (x : K) : x ^ p ∈ stepField k p c :=
  IntermediateField.algebraMap_mem _ (⟨x ^ p, pow_mem_pSubring (k := k) x⟩ : pSubring (K := K) k p)

omit [CharP K p] in
/-- **`E_0 ⊆ K` is in the setting of Lemma 6.7.1.** If `ζ_0, ..., ζ_m` is a `p`-basis and `c_1, ..., c_m` are distinct and `p`-independent, then `K^p ⊆ E_0` and `[K : E_0] = p`. -/
theorem isPStep_stepField (hζ : IsPBasis k p (univ.image ζ)) (hζi : Function.Injective ζ)
    (hc : IsPIndependent k p (univ.image c)) (hci : Function.Injective c) :
    T3StepDerivationAlgebra.IsPStep (stepField k p c) K p where
  exists_pow x := ⟨⟨x ^ p, pow_mem_stepField c x⟩, rfl⟩
  finrank_eq := by
    have h1 := Module.finrank_mul_finrank (F := pSubring (K := K) k p) (K := stepField k p c)
      (A := K)
    have h2 : finrank (pSubring (K := K) k p) (stepField k p c) = p ^ m := by
      have h3 := (isPIndependent_iff_finrank (univ.image c)).mp hc
      rw [card_image_of_injective _ hci, card_univ, Fintype.card_fin] at h3
      exact h3
    rw [h2, finrank_pSubring_eq hζ, card_image_of_injective _ hζi, card_univ, Fintype.card_fin,
      pow_succ] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos m) h1

/-- A derivation that kills `c` kills `E_0`. -/
theorem apply_eq_zero_of_mem_stepField {D : Derivation k K K} (hD : ∀ i, D (c i) = 0) {f : K}
    (hf : f ∈ stepField k p c) : D f = 0 := by
  let D' := T3StepDerivationAlgebra.derivationOfApplyEqZero (K := pSubring (K := K) k p) D
    fun a => derivation_map_pSubring D a.2
  have hle : stepField k p c ≤ T3StepDerivationAlgebra.kerField D' := by
    rw [stepField, IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hD i
  exact hle hf

/-- A derivation that kills `c`, as a derivation of `K` over `E_0`. -/
noncomputable def derivationOverStepField (D : Derivation k K K) (hD : ∀ i, D (c i) = 0) :
    Derivation (stepField k p c) K K :=
  T3StepDerivationAlgebra.derivationOfApplyEqZero D fun a => apply_eq_zero_of_mem_stepField c hD a.2

theorem derivationOverStepField_apply (D : Derivation k K K) (hD : ∀ i, D (c i) = 0) (f : K) :
    derivationOverStepField c D hD f = D f :=
  rfl

theorem derivationOverStepField_ne_zero {D : Derivation k K K} (hD : ∀ i, D (c i) = 0)
    (hD0 : D ≠ 0) : derivationOverStepField c D hD ≠ 0 := fun h =>
  hD0 (Derivation.ext fun f => by
    rw [← derivationOverStepField_apply c D hD, h, Derivation.zero_apply, Derivation.zero_apply])

theorem pow_derivationOverStepField_apply {D : Derivation k K K} (hD : ∀ i, D (c i) = 0) (n : ℕ)
    (f : K) : ((derivationOverStepField c D hD).toLinearMap ^ n) f = (D.toLinearMap ^ n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
    exact ih _

/-- **The kernel of a nonzero derivation in the line is `E_0`.** -/
theorem apply_eq_zero_iff_mem_stepField (hζ : IsPBasis k p (univ.image ζ))
    (hζi : Function.Injective ζ) (hc : IsPIndependent k p (univ.image c))
    (hci : Function.Injective c) {b : K} (hB : IsPBasis k p (insert b (univ.image c)))
    {D : Derivation k K K} (hD : ∀ i, D (c i) = 0) (hD0 : D ≠ 0) {f : K} :
    D f = 0 ↔ f ∈ stepField k p c := by
  have hb : b ∉ Set.range (algebraMap (stepField k p c) K) := by
    rintro ⟨e, he⟩
    apply apply_ne_zero_of_ne_zero c hB hD hD0
    rw [← he]
    exact apply_eq_zero_of_mem_stepField c hD e.2
  have h := T3StepDerivationAlgebra.apply_eq_zero_iff (isPStep_stepField c hζ hζi hc hci) hb
    (derivationOverStepField_ne_zero c hD hD0) (f := f)
  rw [derivationOverStepField_apply] at h
  rw [h]
  refine ⟨fun ⟨e, he⟩ => ?_, fun hf => ⟨⟨f, hf⟩, rfl⟩⟩
  rw [← he]
  exact e.2

/-- **Lemma 6.7.1, part 4, for the line.** Link L2 (d) of the note A11. If `D ≠ 0` kills `c`, then `D^p = κ D` with `κ ∈ E_0`. -/
theorem exists_pow_eq_smul (hζ : IsPBasis k p (univ.image ζ)) (hζi : Function.Injective ζ)
    (hc : IsPIndependent k p (univ.image c)) (hci : Function.Injective c) {b : K}
    (hB : IsPBasis k p (insert b (univ.image c))) {D : Derivation k K K} (hD : ∀ i, D (c i) = 0)
    (hD0 : D ≠ 0) : ∃ κ ∈ stepField k p c, ∀ f, (D.toLinearMap ^ p) f = κ * D f := by
  have hb : b ∉ Set.range (algebraMap (stepField k p c) K) := by
    rintro ⟨e, he⟩
    apply apply_ne_zero_of_ne_zero c hB hD hD0
    rw [← he]
    exact apply_eq_zero_of_mem_stepField c hD e.2
  obtain ⟨κ, hκ⟩ := T3StepDerivationAlgebra.exists_pow_eq_smul (isPStep_stepField c hζ hζi hc hci)
    hb (derivationOverStepField_ne_zero c hD hD0)
  refine ⟨κ, κ.2, fun f => ?_⟩
  rw [← pow_derivationOverStepField_apply c hD]
  exact hκ f

end T3MinorDerivation

end Singularity
