/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryCocycle
import Singularity.Charts.Proof.ColumnMatrix
import Singularity.Monomialization.Chart.Refinement

/-!
# The column of a letter

Item P3 of Lemma AB (Statement C, issue #1435), on the non-tight block II. The column of a
letter `g` is the column matrix over `κ{τ}` of the reduction of `ψ g`, its normalized
linearization: a tuple of polynomials over `Ω` in the `e = #II` non-tight axes, the tight axes
held at their base values. Only the II entries enter; the strictness of the TI block is an input
to the chain rule `hchain`, not a statement of this file.

The file reduces polynomials over `Ω` coefficientwise, shows that reduction commutes with
substitution of integral polynomials and kills strict errors, and proves the residue chain rule
`col (g h) = χ_g col h χ_g⁻¹ col g` from the hypotheses that `IsColumnFamily` bundles. The columns
are then units, and they form a cocycle in the pull-back order for the conjugation action of the
diagonal units `χ_g`.

## Main results

* `ColumnLetter.resPoly_bind₁_add`: reduction commutes with substitution and kills strict errors.
* `ColumnLetter.matCoords_coord_col`: the coordinates of a column are residues of its entries.
* `ColumnLetter.col_mul`: the residue chain rule.
* `ColumnLetter.isRightCocycle_colUnit`: the columns form a cocycle in the pull-back order.
-/

open NNReal

namespace Singularity.Charts.ColumnLetter

open MvPolynomial Monomialization AbsorbingWord BoundaryCocycle

variable {κ : Type*} [Field κ] {p e : ℕ}


theorem residue_zero' : residue (0 : HahnSeries ℝ κ) = 0 := by simpa using residue_C (0 : κ)

theorem residue_one' : residue (1 : HahnSeries ℝ κ) = 1 := by simpa using residue_C (1 : κ)

/-- **CA2-1.** The integral elements of `Ω`. -/
noncomputable abbrev integral : Subring (HahnSeries ℝ κ) := (absVal (κ := κ)).integer

/-- The residue ring hom on the integral elements. -/
noncomputable def residueHom : integral (κ := κ) →+* κ where
  toFun x := residue (x : HahnSeries ℝ κ)
  map_one' := residue_one'
  map_mul' x y := residue_mul ((Valuation.mem_integer_iff _ _).1 x.2)
    ((Valuation.mem_integer_iff _ _).1 y.2)
  map_zero' := residue_zero'
  map_add' _ _ := residue_add _ _

/-- **CA2-2.** The coefficientwise reduction of a polynomial over `Ω`. -/
noncomputable def resPoly (ψ : MvPolynomial (Fin e) (HahnSeries ℝ κ)) : MvPolynomial (Fin e) κ :=
  ∑ m ∈ ψ.support, monomial m (residue (ψ.coeff m))

theorem coeff_resPoly (ψ : MvPolynomial (Fin e) (HahnSeries ℝ κ)) (m : Fin e →₀ ℕ) :
    (resPoly ψ).coeff m = residue (ψ.coeff m) := by
  classical
  by_cases h : ψ.coeff m = 0
  · simp [resPoly, coeff_monomial, h, residue_zero']
  · simp [resPoly, coeff_monomial, h]

theorem totalDegree_resPoly_le (ψ : MvPolynomial (Fin e) (HahnSeries ℝ κ)) :
    (resPoly ψ).totalDegree ≤ ψ.totalDegree :=
  Finset.sup_mono fun m hm => mem_support_iff.2 fun h =>
    mem_support_iff.1 hm (by rw [coeff_resPoly, h, residue_zero'])

/-- **CA2-3.** A polynomial over `Ω` is integral if its coefficients have norm at most `1`. -/
def IsIntegralPoly (ψ : MvPolynomial (Fin e) (HahnSeries ℝ κ)) : Prop := ∀ m, absVal (ψ.coeff m) ≤ 1

/-- A polynomial over `Ω` is strict if its coefficients have norm below `1`. -/
def IsStrictPoly (ψ : MvPolynomial (Fin e) (HahnSeries ℝ κ)) : Prop := ∀ m, absVal (ψ.coeff m) < 1

/-- An integral polynomial as a polynomial over the integral elements. -/
noncomputable def liftInt (ψ : MvPolynomial (Fin e) (HahnSeries ℝ κ)) (hψ : IsIntegralPoly ψ) :
    MvPolynomial (Fin e) (integral (κ := κ)) :=
  ∑ m ∈ ψ.support, monomial m ⟨ψ.coeff m, hψ m⟩

theorem map_liftInt (ψ : MvPolynomial (Fin e) (HahnSeries ℝ κ)) (hψ : IsIntegralPoly ψ) :
    map (integral (κ := κ)).subtype (liftInt ψ hψ) = ψ := by
  classical
  ext m
  simp [liftInt]

theorem resPoly_map (ψ : MvPolynomial (Fin e) (integral (κ := κ))) :
    resPoly (map (integral (κ := κ)).subtype ψ) = map residueHom ψ := by
  ext m
  rw [coeff_resPoly, coeff_map, coeff_map]
  rfl

/-- **CA2-4.** Reduction commutes with substitution of integral polynomials and kills strict
errors. -/
theorem resPoly_bind₁_add {Φ : Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)}
    {ψ ε : MvPolynomial (Fin e) (HahnSeries ℝ κ)}
    (hΦ : ∀ l, IsIntegralPoly (Φ l)) (hψ : IsIntegralPoly ψ) (hε : IsStrictPoly ε) :
    resPoly (bind₁ Φ ψ + ε) = bind₁ (fun l => resPoly (Φ l)) (resPoly ψ) := by
  have hb : bind₁ Φ ψ = map (integral (κ := κ)).subtype
      (bind₁ (fun l => liftInt (Φ l) (hΦ l)) (liftInt ψ hψ)) := by
    simp only [map_bind₁, map_liftInt]
  ext m
  rw [coeff_resPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, residue_add,
    residue_eq_zero_of_absVal_lt_one (hε m), add_zero, hb, ← coeff_resPoly, resPoly_map,
    map_bind₁]
  simp only [← resPoly_map, map_liftInt]

/-- **CA2-5.** The entry `(i, k, j)` of a letter with normalized linearization `ψ`: the
coefficient of `u_k ^ (p ^ j)` in `ψ i`. -/
noncomputable def entry (p : ℕ) (ψ : Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)) (i k : Fin e)
    (j : ℕ) : HahnSeries ℝ κ :=
  (ψ i).coeff (Finsupp.single k (p ^ j))

/-- The column of a letter: the column matrix of the reduction of its normalized linearization. -/
noncomputable def col (p N : ℕ) (ψ : Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)) :
    Matrix (Fin e) (Fin e) (SkewPolynomial κ) :=
  colMatrix p N fun i => resPoly (ψ i)

/-- **CA2-6.** The coordinates of the column are the residues of the entries. -/
theorem matCoords_coord_col {K₀ : Type*} [Field K₀] [Algebra K₀ κ]
    [MulSemiringAction (Multiplicative ℕ) κ] (hp1 : 1 < p)
    (hp : ∀ a : κ, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) {N : ℕ}
    {ψ : Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)} (hN : ∀ i, (ψ i).totalDegree < p ^ N)
    (j : ℕ) (i k : Fin e) :
    (matCoords K₀ κ p hp e).coord (col p N ψ) (j, (i, k)) = residue (entry p ψ i k j) := by
  rw [matCoords_coord, col, coeff_colMatrix, coeff_resPoly, entry]
  split_ifs with hj
  · rfl
  · have hc : (ψ i).coeff (Finsupp.single k (p ^ j)) = 0 := by
      by_contra hc
      have h := le_totalDegree (mem_support_iff.2 hc)
      rw [Finsupp.sum_single_index rfl] at h
      exact (h.trans_lt (hN i)).not_ge (Nat.pow_le_pow_right (by omega) (not_lt.1 hj))
    rw [hc, residue_zero']

/-- **CA2-7.** A column has `τ`-degree below `N`. -/
theorem degLE_col {K₀ : Type*} [Field K₀] [Algebra K₀ κ] [MulSemiringAction (Multiplicative ℕ) κ]
    (hp : ∀ a : κ, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) (N : ℕ)
    (ψ : Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)) :
    (matCoords K₀ κ p hp e).DegLE (col p N ψ) (N - 1) := by
  rintro ⟨j, i, k⟩ hj
  dsimp only at hj
  rw [matCoords_coord, col, coeff_colMatrix, ite_eq_right (show ¬ j < N by omega)]

/-- **CA2-8.** The conjugation action of a hom `D : G →* Tˣ` on `T`. -/
abbrev conjAction {G T : Type*} [Group G] [Monoid T] (D : G →* Tˣ) : MulDistribMulAction G T where
  smul g x := D g * x * ↑(D g)⁻¹
  one_smul x := show D 1 * x * ↑(D 1)⁻¹ = x by simp
  mul_smul g h x := show D (g * h) * x * ↑(D (g * h))⁻¹ = D g * (D h * x * ↑(D h)⁻¹) * ↑(D g)⁻¹ by
    simp [mul_assoc]
  smul_mul g x y := show D g * (x * y) * ↑(D g)⁻¹ = D g * x * ↑(D g)⁻¹ * (D g * y * ↑(D g)⁻¹) by
    simp [mul_assoc]
  smul_one g := show (D g : T) * 1 * ↑(D g)⁻¹ = 1 by simp

theorem conjAction_smul {G T : Type*} [Group G] [Monoid T] (D : G →* Tˣ) (g : G) (x : T) :
    (letI := conjAction D; g • x) = D g * x * ↑(D g)⁻¹ :=
  rfl

/-- **CA2-9.** The hypotheses AB owes per letter family, on the non-tight block II: `ψ g` is the
normalized linearization of `g` restricted to II, `ψ' g h` that of `h` moved by `σ_g`, and `χ g`
the residues of `σ_g c_i / c_i`.
* `hint`, `hint'`: integrality; `hadd`: the reduction is affine `p`-additive, which is (Add-T).
* `hone`: the identity letter has `ψ 1 i = X i`.
* `hchain`: the chain rule up to a strict error; the error collects the TI block, strict by BL-1,
  and the normalizer corrections.
* `hU1`: the reduction of `ψ' g h` is the twist by `χ g` of that of `ψ h`.
* `hN`: a uniform bound `p ^ N` on the total degrees. -/
structure IsColumnFamily {G : Type*} [Group G] (p N : ℕ)
    (ψ : G → Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ))
    (ψ' : G → G → Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)) (χ : G →* (Fin e → κˣ)) :
    Prop where
  hint : ∀ g i, IsIntegralPoly (ψ g i)
  hint' : ∀ g h i, IsIntegralPoly (ψ' g h i)
  hadd : ∀ g i, IsPAdditive p (resPoly (ψ g i))
  hone : ∀ i, ψ 1 i = X i
  hchain : ∀ g h i, ∃ ε, IsStrictPoly ε ∧ ψ (g * h) i = bind₁ (ψ g) (ψ' g h i) + ε
  hU1 : ∀ g h, (fun i => resPoly (ψ' g h i)) = twist (χ g) (fun i => resPoly (ψ h i))
  hN : ∀ g i, (ψ g i).totalDegree < p ^ N

section Units

variable [MulSemiringAction (Multiplicative ℕ) κ]
  (hp : ∀ a : κ, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) {G : Type*} [Group G]
  {N : ℕ} {ψ : G → Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)}
  {ψ' : G → G → Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)}
  {χ : G →* (Fin e → κˣ)}

include hp in
/-- **CA2-10.** The residue chain rule: `col (g h) = χ_g · col h · χ_g⁻¹ · col g`. -/
theorem col_mul [Fact p.Prime] [CharP κ p] (hF : IsColumnFamily p N ψ ψ' χ) (g h : G) :
    col p N (ψ (g * h)) = (diagUnit (χ g) : Matrix (Fin e) (Fin e) (SkewPolynomial κ)) *
      col p N (ψ h) * (((diagUnit (χ g))⁻¹ : (Matrix (Fin e) (Fin e) (SkewPolynomial κ))ˣ) :
        Matrix (Fin e) (Fin e) (SkewPolynomial κ)) * col p N (ψ g) := by
  have hres : (fun i => resPoly (ψ (g * h) i)) =
      fun i => bind₁ (fun l => resPoly (ψ g l)) (resPoly (ψ' g h i)) := funext fun i => by
    obtain ⟨ε, hε, heq⟩ := hF.hchain g h i
    rw [heq, resPoly_bind₁_add (hF.hint g) (hF.hint' g h i) hε]
  have hU : ∀ i, resPoly (ψ' g h i) = twist (χ g) (fun i => resPoly (ψ h i)) i :=
    fun i => congrFun (hF.hU1 g h) i
  have hs : ∀ i, IsPAdditive p (resPoly (ψ' g h i)) := fun i => by
    rw [hU]
    exact IsPAdditive.twist _ (fun i => hF.hadd h i) i
  have hsN : ∀ i, (resPoly (ψ' g h i)).totalDegree < p ^ N := fun i => by
    rw [hU]
    exact (totalDegree_twist_le _ _ i).trans_lt ((totalDegree_resPoly_le _).trans_lt (hF.hN h i))
  have hbN : ∀ i, (bind₁ (fun l => resPoly (ψ g l)) (resPoly (ψ' g h i))).totalDegree < p ^ N :=
    fun i => by
      rw [← congrFun hres i]
      exact (totalDegree_resPoly_le _).trans_lt (hF.hN (g * h) i)
  simp only [col]
  rw [hres, colMatrix_bind₁ hp (hF.hadd g) hs
    (fun l => (totalDegree_resPoly_le _).trans_lt (hF.hN g l)) hsN hbN, hF.hU1 g h,
    colMatrix_twist hp]

/-- The column of the identity letter is `1`. -/
theorem col_one [Fact p.Prime] (hF : IsColumnFamily p N ψ ψ' χ) : col p N (ψ 1) = 1 := by
  have hp1 := (Fact.out : p.Prime).one_lt
  refine Matrix.ext fun i k => SkewPolynomial.ext fun n => ?_
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 => by simpa [h0, hF.hone] using hF.hN 1 i
  have key : Finsupp.single i 1 = Finsupp.single k (p ^ n) ↔ i = k ∧ 0 = n := by
    rw [← single_pow_eq_single_pow_iff hp1, pow_zero]
  rw [col, coeff_colMatrix, coeff_resPoly, hF.hone, coeff_X, Matrix.one_apply]
  simp only [key]
  by_cases hik : i = k
  · subst hik
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hN0, residue_one', SkewPolynomial.coeff_one]
    · simp [hn.ne, residue_zero', SkewPolynomial.coeff_one]
  · simp [hik, residue_zero']

theorem coe_diagUnit (c : Fin e → κˣ) :
    (diagUnit c : Matrix (Fin e) (Fin e) (SkewPolynomial κ)) =
      Matrix.diagonal fun i => SkewPolynomial.C (c i : κ) :=
  rfl

/-- **CA2-11.** The diagonal units of the characters, as a hom. -/
noncomputable def charHom (χ : G →* (Fin e → κˣ)) :
    G →* (Matrix (Fin e) (Fin e) (SkewPolynomial κ))ˣ where
  toFun g := diagUnit (χ g)
  map_one' := Units.ext (by simp [coe_diagUnit, SkewPolynomial.C_1])
  map_mul' g h := Units.ext (by
    simp [coe_diagUnit, Matrix.diagonal_mul_diagonal, SkewPolynomial.C_mul])

include hp in
/-- The columns as units: the inverse of `col g` is `χ_g · col g⁻¹ · χ_g⁻¹`. -/
noncomputable def colUnit [Fact p.Prime] [CharP κ p] (hF : IsColumnFamily p N ψ ψ' χ) (g : G) :
    (Matrix (Fin e) (Fin e) (SkewPolynomial κ))ˣ where
  val := col p N (ψ g)
  inv := (diagUnit (χ g) : Matrix (Fin e) (Fin e) (SkewPolynomial κ)) * col p N (ψ g⁻¹) *
    (((diagUnit (χ g))⁻¹ : (Matrix (Fin e) (Fin e) (SkewPolynomial κ))ˣ) :
      Matrix (Fin e) (Fin e) (SkewPolynomial κ))
  val_inv := by
    have h := col_mul hp hF g⁻¹ g
    rw [inv_mul_cancel, col_one hF,
      show diagUnit (χ g⁻¹) = (diagUnit (χ g))⁻¹ from map_inv (charHom χ) g, inv_inv] at h
    calc col p N (ψ g) * (↑(diagUnit (χ g)) * col p N (ψ g⁻¹) * ↑(diagUnit (χ g))⁻¹)
        = ↑(diagUnit (χ g)) * (↑(diagUnit (χ g))⁻¹ * col p N (ψ g) * ↑(diagUnit (χ g)) *
          col p N (ψ g⁻¹)) * ↑(diagUnit (χ g))⁻¹ := by
          simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = 1 := by rw [← h, mul_one, Units.mul_inv]
  inv_val := by rw [← col_mul hp hF, mul_inv_cancel, col_one hF]

theorem coe_colUnit [Fact p.Prime] [CharP κ p] (hF : IsColumnFamily p N ψ ψ' χ) (g : G) :
    (colUnit hp hF g : Matrix (Fin e) (Fin e) (SkewPolynomial κ)) = col p N (ψ g) :=
  rfl

/-- **CA2-12.** The columns form a cocycle in the pull-back order for the conjugation action of
the diagonal units of the characters. -/
theorem isRightCocycle_colUnit [Fact p.Prime] [CharP κ p] (hF : IsColumnFamily p N ψ ψ' χ) :
    letI := conjAction (charHom χ); IsRightCocycle (colUnit hp hF) :=
  fun g h => col_mul hp hF g h

end Units

end Singularity.Charts.ColumnLetter
