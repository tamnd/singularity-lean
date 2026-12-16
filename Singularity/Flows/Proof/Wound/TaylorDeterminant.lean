/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GaussResidue
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis
import Singularity.Monomialization.PBasis.Basic
import Singularity.Monomialization.PBasis.Taylor

/-!
# Orthonormal `p`-bases from the linear parts of a Taylor map

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), the gap-free
part of step SEP-Z of Route E. Let `L` be a subfield of a valued field `(P, w)` of characteristic
`p` with `[L : L^p] = p^j`, and let `tay : L → P[[Y_0, ..., Y_{j-1}]]` be a Taylor map: a ring map
with constant terms the identity and coefficients at most the absolute value.

* Derivations with an invertible matrix give `p`-independence. If `D_0, ..., D_{m-1}` are
  additive maps `F → P` with `D_b(xy) = ι(x) D_b(y) + ι(y) D_b(x)` over a ring map `ι`, and the
  matrix `(D_b(z_a))` is invertible, then the `z_a` are distinct and `p`-independent. Combining the
  `D_b` by the inverse matrix gives `E_c` with `E_c(z_a) = δ_{ac}`; `E_c` vanishes on `F^p`, and
  its kernel is closed under sums and products, so `z_c` is not in `F^p(z_a : a ≠ c)`.
* The linear coefficients of the residue `res(L) → κ[[Y]]` of `tay` are such derivations of the
  residue field over the residue inclusion. So if `|z_a| ≤ 1` and the residues of the linear
  coefficients `coeff_{Y_b} tay(z_a)` have a nonzero determinant, the residues `z̄_a` are
  `p`-independent, and by counting `z` is an orthonormal `p`-basis of `L`. The determinant
  condition holds when the determinant of the linear coefficients has absolute value `1`.
* A Taylor map is constant on a perfect subfield `P₀ ⊆ L`: `x = y^(p^e)` with `y ∈ P₀`, so
  `tay(x) - x = (tay(y) - y)^(p^e)` has order at least `p^e` for every `e`.

## Main results

* `Singularity.isPIndependent_of_det_ne_zero`: invertible derivation matrices give
  `p`-independence.
* `Singularity.LargeField.res_det`: the residue of a determinant of integral entries.
* `Singularity.LargeField.isOrthonormalPBasis_of_det_res_ne_zero`: the criterion with residues.
* `Singularity.LargeField.isOrthonormalPBasis_of_valuation_det_eq_one`: the criterion with the
  absolute value of the determinant.
* `Singularity.LargeField.taylor_eq_C_of_mem_perfect`: a Taylor map is constant on a perfect
  subfield.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Module IsLocalRing Singularity.Algebra

noncomputable section

namespace Singularity

section Derivation

variable {F P : Type*} [Field F] [Field P] {p : ℕ}

/-- **Derivations with an invertible matrix give `p`-independence.** Let `D_0, ..., D_{m-1}` be
additive maps `F → P` satisfying the Leibniz rule over a ring map `ι : F → P`. If the matrix
`(D_b(z_a))` has nonzero determinant, then the `z_a` are distinct and `p`-independent. -/
theorem isPIndependent_of_det_ne_zero [Fact p.Prime] [CharP F p] [DecidableEq F] {m : ℕ}
    (ι : F →+* P) (D : Fin m → F →+ P) (hD : ∀ b x y, D b (x * y) = ι x * D b y + ι y * D b x)
    {z : Fin m → F} (hz : (Matrix.of fun a b => D b (z a)).det ≠ 0) :
    Function.Injective z ∧ IsPIndependent (⊥ : Subfield F) p (Finset.univ.image z) := by
  classical
  have hp : p.Prime := Fact.out
  have hinj : Function.Injective z := fun a a' h => by
    by_contra hne
    exact hz (Matrix.det_zero_of_row_eq hne (funext fun b => by simp only [Matrix.of_apply, h]))
  have hpow : ∀ b (g : F) (n : ℕ), D b (g ^ (n + 1)) = (n + 1 : P) * ι g ^ n * D b g := by
    intro b g n
    induction n with
    | zero => rw [zero_add, pow_one, pow_zero, Nat.cast_zero, zero_add, one_mul, one_mul]
    | succ n ih =>
      rw [pow_succ, hD, ih, map_pow]
      push_cast
      ring
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have hP : ∀ b (g : F), D b (g ^ p) = 0 := by
    intro b g
    have h0 : ((n + 1 : ℕ) : P) = 0 := by
      rw [← hn, ← map_natCast ι p, CharP.cast_eq_zero F p, map_zero]
    push_cast at h0
    rw [hn, hpow, h0, zero_mul, zero_mul]
  -- the maps `E_c` dual to `z`
  let G := (Matrix.of fun a b => D b (z a))⁻¹
  let E : Fin m → F → P := fun c x => ∑ b, D b x * G b c
  have hE : ∀ a c, E c (z a) = if a = c then 1 else 0 := fun a c => by
    rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hz),
      Matrix.mul_apply]
    rfl
  have hEadd : ∀ c x y, E c (x + y) = E c x + E c y := fun c x y => by
    simp only [E, map_add, add_mul, Finset.sum_add_distrib]
  have hEmul : ∀ c x y, E c (x * y) = ι x * E c y + ι y * E c x := fun c x y => by
    simp only [E, hD, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have hEL : ∀ c, ∀ r ∈ pSubring (K := F) (⊥ : Subfield F) p, E c r = 0 := by
    intro c r hr
    rw [pSubring_bot p] at hr
    obtain ⟨g, rfl⟩ := hr
    simp only [E, frobenius_def, hP, zero_mul, Finset.sum_const_zero]
  refine ⟨hinj, ?_⟩
  rw [isPIndependent_iff]
  intro x hx hmem
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
  rw [← IntermediateField.mem_toSubalgebra, adjoin_toSubalgebra_pSubring] at hmem
  suffices H : ∀ y ∈ Algebra.adjoin (pSubring (K := F) (⊥ : Subfield F) p)
      (((Finset.univ.image z).erase (z c) : Finset F) : Set F), E c y = 0 by
    have h1 := H _ hmem
    rw [hE, if_pos rfl] at h1
    exact one_ne_zero h1
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨hxc, hx⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hE, if_neg fun h => hxc (congrArg z h)]
  | algebraMap r => exact hEL c r r.2
  | add x y _ _ hx hy => rw [hEadd, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [hEmul, hx, hy, mul_zero, mul_zero, add_zero]

end Derivation

namespace LargeField

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- **The residue of a determinant.** A square matrix with entries of absolute value at most `1`
has a determinant of absolute value at most `1`, whose residue is the determinant of the residues
of the entries. -/
theorem res_det {m : ℕ} (M : Matrix (Fin m) (Fin m) P) (hM : ∀ a b, w (M a b) ≤ 1) :
    w M.det ≤ 1 ∧ res w M.det = (M.map (res w)).det := by
  set N : Matrix (Fin m) (Fin m) w.valuationSubring := Matrix.of fun a b => ⟨M a b, hM a b⟩
  have hdet : M.det = ((N.det : w.valuationSubring) : P) := by
    rw [show ((N.det : w.valuationSubring) : P) = algebraMap w.valuationSubring P N.det from rfl,
      RingHom.map_det]
    rfl
  have hres : M.map (res w) = (residue w.valuationSubring).mapMatrix N := by
    ext a b
    exact res_coe (N a b)
  refine ⟨?_, ?_⟩
  · rw [hdet]
    exact (Valuation.mem_valuationSubring_iff _ _).1 N.det.2
  · rw [hdet, res_coe, hres, RingHom.map_det]

/-- The coefficient of `Y_b` in a product only sees the constant terms and the coefficients of
`Y_b` of the factors. -/
private theorem coeff_single_one_mul {ι R : Type*} [CommRing R] (b : ι)
    (f g : MvPowerSeries ι R) :
    coeff (Finsupp.single b 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single b 1) g +
        coeff (Finsupp.single b 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

variable {L : Subfield P} {p j : ℕ}

/-- **Orthonormal `p`-bases from the residues of the linear parts.** Let `tay` be a Taylor map of
`L` in `j` variables with coefficients at most the absolute value and constant terms the identity,
and let `[L : L^p] = p^j`. If `|z_a| ≤ 1` and the residues of the coefficients of `Y_b` in the
`tay(z_a)` have a nonzero determinant, then `z` is an orthonormal `p`-basis of `L`. -/
theorem isOrthonormalPBasis_of_det_res_ne_zero [Fact p.Prime] [CharP P p]
    (tay : L →+* MvPowerSeries (Fin j) P) (htay : ∀ x u, w (coeff u (tay x)) ≤ w x)
    (htay0 : ∀ x, constantCoeff (tay x) = x)
    (hfin : finrank (frobenius L p).fieldRange L = p ^ j) {z : Fin j → L} (hz : ∀ a, w (z a) ≤ 1)
    (hdet : (Matrix.of fun a b => res w (coeff (Finsupp.single b 1) (tay (z a)))).det ≠ 0) :
    IsOrthonormalPBasis p (w.comap L.subtype) z := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP L p := L.subtype.charP Subtype.val_injective p
  have : CharP (ResidueField (w.comap L.subtype)) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
    have hpO : ((p : ℕ) : (w.comap L.subtype).valuationSubring) = 0 :=
      Subtype.ext (by push_cast; exact CharP.cast_eq_zero L p)
    rw [← map_natCast (residue (w.comap L.subtype).valuationSubring) p, hpO, map_zero]
  -- the linear coefficients of the residue Taylor map are derivations of `res(L)`
  let D : Fin j → ResidueField (w.comap L.subtype) →+ ResidueField w := fun b =>
    AddMonoidHom.mk' (fun x => coeff (Finsupp.single b 1) (gaussTaylor tay htay x)) fun x y => by
      rw [map_add, map_add]
  have hD : ∀ b x y, D b (x * y) =
      resMap L.subtype (valuation_subtype_apply w L) x * D b y +
        resMap L.subtype (valuation_subtype_apply w L) y * D b x := by
    intro b x y
    simp only [D, AddMonoidHom.mk'_apply]
    rw [map_mul, coeff_single_one_mul, constantCoeff_gaussTaylor tay htay htay0,
      constantCoeff_gaussTaylor tay htay htay0]
    ring
  set zb : Fin j → ResidueField (w.comap L.subtype) := fun a => res (w.comap L.subtype) (z a)
  have hmat : (Matrix.of fun a b => D b (zb a)) =
      Matrix.of fun a b => res w (coeff (Finsupp.single b 1) (tay (z a))) := by
    ext a b
    simp only [Matrix.of_apply, D, AddMonoidHom.mk'_apply, zb, gaussTaylor_res tay htay (hz a),
      coeff_gaussReduce]
  obtain ⟨hinj, hind⟩ := isPIndependent_of_det_ne_zero _ D hD
    (by rw [hmat]; exact hdet)
  -- lift the residues, choosing `z_a` over `z̄_a`
  have hzO : ∀ a, z a ∈ (w.comap L.subtype).valuationSubring := fun a =>
    (Valuation.mem_valuationSubring_iff _ _).2 (hz a)
  let ℓ : ResidueField (w.comap L.subtype) → (w.comap L.subtype).valuationSubring := fun y =>
    if h : ∃ a, zb a = y then ⟨z h.choose, hzO _⟩ else (residue_surjective y).choose
  have hℓ : ∀ y, residue (w.comap L.subtype).valuationSubring (ℓ y) = y := by
    intro y
    by_cases h : ∃ a, zb a = y
    · simp only [ℓ, dif_pos h]
      exact (res_coe _).symm.trans h.choose_spec
    · simp only [ℓ, dif_neg h]
      exact (residue_surjective y).choose_spec
  have hℓz : ∀ a, (ℓ (zb a) : L) = z a := by
    intro a
    have h : ∃ a', zb a' = zb a := ⟨a, rfl⟩
    simp only [ℓ, dif_pos h]
    rw [hinj h.choose_spec]
  have hcard : (Finset.univ.image zb).card = j := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hB := isOrthonormalPBasis_of_finrank_eq hind hℓ (by rw [hcard]; exact hfin)
  let e : Fin j ≃ (Finset.univ.image zb : Finset (ResidueField (w.comap L.subtype))) :=
    Equiv.ofBijective (fun a => ⟨zb a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      ⟨fun a a' h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨a, rfl⟩⟩
  convert hB.comp_equiv e using 1
  funext a
  exact (hℓz a).symm

/-- **Orthonormal `p`-bases from the linear parts.** Let `tay` be a Taylor map of `L` in `j`
variables with coefficients at most the absolute value and constant terms the identity, and let
`[L : L^p] = p^j`. If `|z_a| ≤ 1` and the determinant of the coefficients of `Y_b` in the
`tay(z_a)` has absolute value `1`, then `z` is an orthonormal `p`-basis of `L`. -/
theorem isOrthonormalPBasis_of_valuation_det_eq_one [Fact p.Prime] [CharP P p]
    (tay : L →+* MvPowerSeries (Fin j) P) (htay : ∀ x u, w (coeff u (tay x)) ≤ w x)
    (htay0 : ∀ x, constantCoeff (tay x) = x)
    (hfin : finrank (frobenius L p).fieldRange L = p ^ j) {z : Fin j → L} (hz : ∀ a, w (z a) ≤ 1)
    (hdet : w (Matrix.of fun a b => coeff (Finsupp.single b 1) (tay (z a))).det = 1) :
    IsOrthonormalPBasis p (w.comap L.subtype) z := by
  obtain ⟨hle, hres⟩ := res_det _ fun a b => (htay (z a) (Finsupp.single b 1)).trans (hz a)
  refine isOrthonormalPBasis_of_det_res_ne_zero tay htay htay0 hfin hz ?_
  have h := (res_ne_zero_iff hle).2 hdet
  rw [hres] at h
  exact h

/-- **A Taylor map is constant on a perfect subfield.** Let `P₀ ⊆ L` be a subfield closed under
`p`-th roots and `tay` a ring map from `L` to series over `P` with constant terms the identity.
An element `x` of `P₀` is a `p^e`-th power `y^(p^e)` in `P₀` for every `e`, so
`tay(x) - x = (tay(y) - y)^(p^e)` has order at least `p^e` for every `e`, and vanishes. -/
theorem taylor_eq_C_of_mem_perfect [Fact p.Prime] [CharP P p] {σ : Type*} {P₀ : Subfield P}
    (hle : P₀ ≤ L) (hP₀ : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (tay : L →+* MvPowerSeries σ P)
    (htay0 : ∀ x, constantCoeff (tay x) = x) {x : L} (hx : (x : P) ∈ P₀) :
    tay x = C (x : P) := by
  have hp := (Fact.out : p.Prime)
  have : CharP (MvPowerSeries σ P) p :=
    charP_of_injective_ringHom (C_injective (σ := σ) (R := P)) p
  have hroot : ∀ e, ∀ a ∈ P₀, ∃ b ∈ P₀, b ^ p ^ e = a := by
    intro e
    induction e with
    | zero => exact fun a ha => ⟨a, ha, by rw [pow_zero, pow_one]⟩
    | succ e ih =>
      intro a ha
      obtain ⟨b, hb, rfl⟩ := ih a ha
      obtain ⟨c, hc, rfl⟩ := hP₀ b hb
      exact ⟨c, hc, by rw [← pow_mul, pow_succ']⟩
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_orderIdeal fun e => ?_)
  obtain ⟨y, hy, hye⟩ := hroot e x hx
  have hyx : (⟨y, hle hy⟩ : L) ^ p ^ e = x := Subtype.ext (by simpa using hye)
  have h1 : tay ⟨y, hle hy⟩ - C y ∈ orderIdeal σ P 1 := by
    rw [mem_orderIdeal_one, map_sub, htay0, constantCoeff_C, sub_self]
  have h2 := pow_mem_orderIdeal h1 (p ^ e)
  rw [sub_pow_char_pow, ← map_pow, ← map_pow, hyx, mul_one, hye] at h2
  exact orderIdeal_anti (Nat.lt_pow_self hp.one_lt).le h2

end LargeField

end Singularity
