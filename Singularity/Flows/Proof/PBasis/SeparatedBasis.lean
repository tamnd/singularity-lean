/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.AxSenTateLarge
import Singularity.Flows.Proof.PBasis.ResidueVandermonde
import Singularity.Flows.Proof.PBasis.SeparableAdjoin
import Singularity.Flows.Proof.Polydisc.IntegralInjective

/-!
# Orthogonal bases of separated separable extensions

This file is part of item F25 of the proof of Statement F (issue #1434). Let `P` be algebraically
closed and spherically complete of characteristic `p`, let `F` be a closed subfield, and let `H / F`
be a finite separable extension inside `P`. Let `z_1, ..., z_N ∈ H` have `|z_m| ≤ |π|`, and let the
embeddings of `H` over `F` be separated at the scale `|π|`: two embeddings `τ, τ'` with
`|τ z_m - τ' z_m| < |π|` for every `m` are equal. Then `H` has a basis over `F` of monomials in `z`
that is orthogonal together with its `p`-th powers. With `IsOrthonormalPBasis.map_of_basis`, every
orthonormal `p`-basis of `F` stays one of `F(z)`.

## Main results

* `Singularity.Polydisc.IsValuedClosed.valuation_algHom_apply`: embeddings over a closed subfield
  are isometric.
* `Singularity.exists_basis_of_separated`: the orthogonal monomial basis.
* `Singularity.IsOrthonormalPBasis.adjoin_of_separated`: orthonormal `p`-bases of `F` stay
  orthonormal `p`-bases of `F(z)`.

## Proof

A closed subfield is henselian (`T3ClosurePDegree.isHenselianIn_of_isClosed`), so conjugates
over `F` have the same value, and with `minpoly.algHom_eq` every embedding of `H` over `F` is an
isometry.
`T3PerturbRigid.valuation_algHom_apply` states the same for a field with a henselian valuation
ring; it is not used here because closedness does not give that hypothesis directly.

There are `n = [H : F]` embeddings `τ_1, ..., τ_n`. The points `q_j = τ_j(z) / π` lie in the closed
unit polydisc, and the separation makes their residues pairwise distinct. Lagrange interpolation
shows that the residue vectors `(q̄_j^α)_j` of the monomials span `k^n`, so `n` of them give a
matrix `M_{jl} = q_j^{α_l}` with unit determinant. With `b_l = z^{α_l}` we get
`τ_j(b_l) = π^{|α_l|} M_{jl}`, and the bound for the inverse matrix
(`Polydisc.valuation_mul_det_le_of_mulVec`) gives `|π|^{|α_l|} |e_l| ≤ |∑ e_l b_l|`. Frobenius
applied to `M` gives the same for the `p`-th powers.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- **Embeddings over a closed subfield are isometric.** Let `P` be spherically complete and let
`F` be a closed subfield on which `w` is not trivial. Then every embedding `τ : H → P` over `F` of
an algebraic extension `H` of `F` inside `P` keeps the values. -/
theorem Polydisc.IsValuedClosed.valuation_algHom_apply {F : Subfield P}
    (hF : Polydisc.IsValuedClosed w (F : Set P)) (hsc : IsSphericallyComplete w)
    (hFv : ∃ x ∈ F, w x ≠ 0 ∧ w x ≠ 1) {H : IntermediateField F P} [Algebra.IsAlgebraic F H]
    (τ : H →ₐ[F] P) (x : H) : w (τ x) = w (x : P) := by
  let : Valued P ℝ≥0 := Valued.mk' w
  obtain ⟨a, haF, ha0, ha1⟩ := hFv
  have : (Valued.v : Valuation P ℝ≥0).IsNontrivial := ⟨⟨a, ha0, ha1⟩⟩
  have : CompleteSpace P := Arc.completeSpace_of_isSphericallyComplete hsc
  have hc : IsClosed (F : Set P) := closure_subset_iff_isClosed.1 fun y hy => hF fun ε hε => by
    obtain ⟨c, hc, h⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.1 hy ε hε
    exact ⟨c, hc, h⟩
  refine T3ClosurePDegree.isHenselianIn_of_isClosed hc ⟨a, haF, ha0, ha1⟩ (x : P) (τ x)
    ((Algebra.IsAlgebraic.isAlgebraic x).isIntegral.map H.val) ?_
  change minpoly F (x : P) = minpoly F (τ x)
  rw [minpoly.algHom_eq τ τ.toRingHom.injective x]
  exact minpoly.algHom_eq H.val Subtype.val_injective x

/-- An element of the valuation ring of value at least `1` is a unit. -/
private theorem isUnit_of_one_le {x : w.valuationSubring} (hx : 1 ≤ w (x : P)) : IsUnit x := by
  have hx0 : (x : P) ≠ 0 := fun h => by simp [h] at hx
  refine IsUnit.of_mul_eq_one (a := x) ⟨(x : P)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  rw [Valuation.mem_valuationSubring_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ hx

/-- A unit of the valuation ring has value `1`. -/
private theorem valuation_eq_one_of_isUnit {x : w.valuationSubring} (hx : IsUnit x) :
    w (x : P) = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h : w ((u : w.valuationSubring) : P) * w ((↑u⁻¹ : w.valuationSubring) : P) = 1 := by
    rw [← map_mul, ← map_one w]
    exact congrArg (fun y : w.valuationSubring => w (y : P)) u.mul_inv
  exact le_antisymm (u : w.valuationSubring).2
    (h.symm.le.trans (mul_le_of_le_one_right' (↑u⁻¹ : w.valuationSubring).2))

/-- The matrix step, for the monomial basis and for its `p`-th powers: if
`τ_j(c_l) = π^{E_l} A_{jl}` with `A` integral of unit determinant, then `|c_l| = |π|^{E_l}` and
the `c_l` are orthogonal. -/
private theorem valuation_sum_eq_sup_of_matrix {F : Subfield P} {H : IntermediateField F P} {n : ℕ}
    {τ : Fin n → (H →ₐ[F] P)} (hτ : ∀ j x, w (τ j x) = w (x : P)) {π : P} {c : Fin n → H}
    {E : Fin n → ℕ} {A : Matrix (Fin n) (Fin n) P} (hA : ∀ j l, w (A j l) ≤ 1)
    (hdet : w A.det = 1) (hτc : ∀ j l, τ j (c l) = π ^ E l * A j l) :
    (∀ l, w (c l : P) = w π ^ E l) ∧ ∀ e : Fin n → F,
      w ((∑ l, algebraMap F H (e l) * c l : H) : P) =
        Finset.univ.sup fun l => w (e l : P) * w (c l : P) := by
  classical
  have hdet0 : A.det ≠ 0 := fun h => by simp [h] at hdet
  have hmul : ∀ (e : Fin n → F) j, A.mulVec (fun l => π ^ E l * e l) j =
      τ j (∑ l, algebraMap F H (e l) * c l) := by
    intro e j
    simp only [map_sum, map_mul, AlgHom.commutes, hτc, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ => by
      change _ = (e l : P) * _
      ring
  have key : ∀ (e : Fin n → F) l, w (π ^ E l) * w (e l : P) ≤
      w ((∑ l, algebraMap F H (e l) * c l : H) : P) := fun e l => by
    have h := Polydisc.valuation_mul_det_le_of_mulVec hA hdet0
      (fun j => ((congrArg w (hmul e j)).trans (hτ j _)).le) l
    simpa only [hdet, mul_one, map_mul] using h
  have hc : ∀ l, w (c l : P) = w π ^ E l := fun l => by
    refine le_antisymm ?_ ?_
    · rw [← hτ l, hτc, map_mul, map_pow]
      exact mul_le_of_le_one_right' (hA l l)
    · have h := key (Pi.single l 1) l
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun b _ hb => by
        rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]] at h
      simpa only [Pi.single_eq_same, map_one, one_mul, OneMemClass.coe_one, mul_one,
        map_pow] using h
  refine ⟨hc, fun e => le_antisymm ?_ (Finset.sup_le fun l _ => ?_)⟩
  · rw [IntermediateField.coe_sum]
    refine w.map_sum_le fun l _ => ?_
    rw [MulMemClass.coe_mul, map_mul]
    exact Finset.le_sup (f := fun l => w (e l : P) * w (c l : P)) (Finset.mem_univ l)
  · rw [hc, mul_comm, ← map_pow]
    exact key e l

/-- **Separated extensions have orthogonal monomial bases** (item (iii) of F25). Let `P` be
algebraically closed and spherically complete of characteristic `p`, let `F` be a closed subfield on
which `w` is not trivial, and let `H / F` be finite and separable. Let `z_1, ..., z_N ∈ H` have
`|z_m| ≤ |π|`, with `π ≠ 0`, and let two embeddings `τ, τ' : H → P` over `F` with
`|τ z_m - τ' z_m| < |π|` for every `m` be equal. Then `H` has a basis `b` over `F` such that both
`b` and `b^p` are orthogonal: `|∑ e_l b_l| = max |e_l| |b_l|` and
`|∑ e_l b_l^p| = max |e_l| |b_l|^p`. The conclusion is in the form of the hypotheses of
`IsOrthonormalPBasis.map_of_basis`.

The separation is asked of every pair of embeddings. Once embeddings extend to isometric
automorphisms, this is equivalent to asking that an embedding moving every `z_m` by less than `|π|`
fixes `z`. -/
theorem exists_basis_of_separated [IsAlgClosed P] {p : ℕ} [CharP P p] [Fact p.Prime]
    (hsc : IsSphericallyComplete w) {F : Subfield P} (hF : Polydisc.IsValuedClosed w (F : Set P))
    (hFv : ∃ x ∈ F, w x ≠ 0 ∧ w x ≠ 1) {H : IntermediateField F P} [FiniteDimensional F H]
    [Algebra.IsSeparable F H] {π : P} (hπ : π ≠ 0) {N : ℕ} {z : Fin N → H}
    (hz : ∀ m, w (z m : P) ≤ w π)
    (hrig : ∀ τ τ' : H →ₐ[F] P, (∀ m, w (τ (z m) - τ' (z m)) < w π) → τ = τ') :
    ∃ b : Module.Basis (Fin (Module.finrank F H)) F H,
      (∀ e : Fin (Module.finrank F H) → F,
        w.comap H.val.toRingHom (∑ l, algebraMap F H (e l) * b l) =
          Finset.univ.sup fun l => w.comap F.subtype (e l) * w.comap H.val.toRingHom (b l)) ∧
      ∀ e : Fin (Module.finrank F H) → F,
        w.comap H.val.toRingHom (∑ l, algebraMap F H (e l) * b l ^ p) =
          Finset.univ.sup fun l => w.comap F.subtype (e l) * w.comap H.val.toRingHom (b l) ^ p := by
  classical
  set n := Module.finrank F H
  have hπ0 : 0 < w π := w.pos_iff.2 hπ
  let τ : Fin n ≃ (H →ₐ[F] P) := (Fintype.equivFinOfCardEq (AlgHom.card F H P)).symm
  have hτ : ∀ j x, w (τ j x) = w (x : P) := fun j => hF.valuation_algHom_apply hsc hFv (τ j)
  -- The rescaled points and their residues.
  have hq : ∀ j m, τ j (z m) / π ∈ w.valuationSubring := fun j m => by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hτ, div_le_one₀ hπ0]
    exact hz m
  let q : Fin n → Fin N → w.valuationSubring := fun j m => ⟨τ j (z m) / π, hq j m⟩
  have hsep : ∀ j l, j ≠ l →
      ∃ m, IsLocalRing.residue _ (q j m) ≠ IsLocalRing.residue _ (q l m) := by
    intro j l hjl
    have h : ¬ ∀ m, w (τ j (z m) - τ l (z m)) < w π := fun h => hjl (τ.injective (hrig _ _ h))
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, sub_ne_zero.1 ?_⟩
    rw [← map_sub, IsLocalRing.residue_ne_zero_iff_isUnit]
    refine isUnit_of_one_le ?_
    have h2 : ((q j m - q l m : w.valuationSubring) : P) = (τ j (z m) - τ l (z m)) / π := by
      simp [q]
      ring
    rw [h2, map_div₀, one_le_div₀ hπ0]
    exact hm
  -- The monomials and the matrix of unit determinant.
  obtain ⟨α, hα⟩ := exists_det_monomial_ne_zero hsep
  let M : Matrix (Fin n) (Fin n) w.valuationSubring := Matrix.of fun j l =>
    (α l).prod fun m e => q j m ^ e
  have hunit : IsUnit M.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    convert hα using 2
    ext j l
    simp [M]
  let A : Matrix (Fin n) (Fin n) P := w.valuationSubring.subtype.mapMatrix M
  have hA : ∀ j l, w (A j l) ≤ 1 := fun j l => (M j l).2
  have hdet : w A.det = 1 := by
    rw [← RingHom.map_det]
    exact valuation_eq_one_of_isUnit hunit
  let b : Fin n → H := fun l => (α l).prod fun m e => z m ^ e
  let E : Fin n → ℕ := fun l => (α l).sum fun _ e => e
  have hτb : ∀ j l, τ j (b l) = π ^ E l * A j l := by
    intro j l
    have hzq : ∀ m, τ j (z m) = π * (q j m : P) := fun m => by
      change _ = π * (τ j (z m) / π)
      field_simp
    simp only [b, A, M, map_finsuppProd, map_pow, hzq, mul_pow, Finsupp.prod_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    congr 1
    simp only [E, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  obtain ⟨hb1, hb⟩ := valuation_sum_eq_sup_of_matrix hτ hA hdet hτb
  obtain ⟨-, hbp⟩ := valuation_sum_eq_sup_of_matrix (π := π) (c := fun l => b l ^ p)
    (E := fun l => E l * p) (A := (frobenius P p).mapMatrix A) hτ
    (fun j l => by simpa [frobenius_def] using pow_le_one₀ zero_le (hA j l))
    (by rw [← RingHom.map_det, frobenius_def, map_pow, hdet, one_pow])
    (fun j l => by simp [frobenius_def, hτb, mul_pow, pow_mul])
  -- The basis.
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := hb g
    simp only [← Algebra.smul_def, hg, ZeroMemClass.coe_zero, map_zero] at h
    have h1 := (Finset.le_sup (f := fun l => w (g l : P) * w (b l : P))
      (Finset.mem_univ i)).trans h.symm.le
    rw [hb1 i, nonpos_iff_eq_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact_mod_cast w.zero_iff.1 h1
    · exact absurd h1 (pow_ne_zero _ (w.ne_zero_iff.2 hπ))
  have : Nonempty (Fin n) := ⟨⟨0, Module.finrank_pos⟩⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin n), fun e => ?_,
    fun e => ?_⟩
  · simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hb e
  · simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    have h := hbp e
    simp only [IntermediateField.coe_pow, map_pow] at h
    exact h

/-- **An orthonormal `p`-basis survives separated separable adjunction** (item (iii) of F25). In
the setting of `exists_basis_of_separated` with `H = F(z)`, every orthonormal `p`-basis `u` of `F`
is an orthonormal `p`-basis of `F(z)`. -/
theorem IsOrthonormalPBasis.adjoin_of_separated [IsAlgClosed P] {p : ℕ} [CharP P p]
    [Fact p.Prime] (hsc : IsSphericallyComplete w) {F : Subfield P}
    (hF : Polydisc.IsValuedClosed w (F : Set P)) (hFv : ∃ x ∈ F, w x ≠ 0 ∧ w x ≠ 1) {π : P}
    (hπ : π ≠ 0) {N : ℕ} {z : Fin N → P} (hz : ∀ m, w (z m) ≤ w π)
    (hzs : ∀ m, IsSeparable F (z m))
    (hrig : ∀ τ τ' : IntermediateField.adjoin F (Set.range z) →ₐ[F] P,
      (∀ m, w (τ ⟨z m, IntermediateField.subset_adjoin F _ ⟨m, rfl⟩⟩ -
        τ' ⟨z m, IntermediateField.subset_adjoin F _ ⟨m, rfl⟩⟩) < w π) → τ = τ')
    {σ : Type*} [Fintype σ] [DecidableEq σ] {u : σ → F}
    (hu : IsOrthonormalPBasis p (w.comap F.subtype) u) :
    IsOrthonormalPBasis p (w.comap (IntermediateField.adjoin F (Set.range z)).val.toRingHom)
      (algebraMap F (IntermediateField.adjoin F (Set.range z)) ∘ u) := by
  have : FiniteDimensional F (IntermediateField.adjoin F (Set.range z)) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨m, rfl⟩
      exact (hzs m).isIntegral)
  have : Algebra.IsSeparable F (IntermediateField.adjoin F (Set.range z)) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable F P).2 (by
      rintro _ ⟨m, rfl⟩
      exact hzs m)
  obtain ⟨b, hb, hbp⟩ := exists_basis_of_separated hsc hF hFv hπ
    (z := fun m => (⟨z m, IntermediateField.subset_adjoin F _ ⟨m, rfl⟩⟩ :
      IntermediateField.adjoin F (Set.range z))) hz hrig
  exact IsOrthonormalPBasis.map_of_basis (p := p) (vF := w.comap F.subtype)
    (vH := w.comap (IntermediateField.adjoin F (Set.range z)).val.toRingHom) (fun _ => rfl) hu b
    hb hbp

/-- The trivial instance: one point `z ∈ F` with `|z| ≤ 1`, at the scale `π = 1`. Two embeddings of
`F(z)` over `F` agree on `z`, so the separation holds. -/
example [IsAlgClosed P] {p : ℕ} [CharP P p] [Fact p.Prime] (hsc : IsSphericallyComplete w)
    {F : Subfield P} (hF : Polydisc.IsValuedClosed w (F : Set P))
    (hFv : ∃ x ∈ F, w x ≠ 0 ∧ w x ≠ 1) {z : Fin 1 → P} (hzF : ∀ m, z m ∈ F)
    (hz : ∀ m, w (z m) ≤ 1) {σ : Type*} [Fintype σ] [DecidableEq σ] {u : σ → F}
    (hu : IsOrthonormalPBasis p (w.comap F.subtype) u) :
    IsOrthonormalPBasis p (w.comap (IntermediateField.adjoin F (Set.range z)).val.toRingHom)
      (algebraMap F (IntermediateField.adjoin F (Set.range z)) ∘ u) := by
  have hfix : ∀ (τ : IntermediateField.adjoin F (Set.range z) →ₐ[F] P) m,
      τ ⟨z m, IntermediateField.subset_adjoin F _ ⟨m, rfl⟩⟩ = z m := fun τ m => by
    have h : (⟨z m, IntermediateField.subset_adjoin F _ ⟨m, rfl⟩⟩ :
        IntermediateField.adjoin F (Set.range z)) = algebraMap F _ ⟨z m, hzF m⟩ := rfl
    rw [h, AlgHom.commutes]
    rfl
  refine hu.adjoin_of_separated hsc hF hFv one_ne_zero (z := z)
    (fun m => by rw [map_one]; exact hz m)
    (fun m => isSeparable_algebraMap (⟨z m, hzF m⟩ : F)) fun τ τ' _ => ?_
  refine IntermediateField.adjoin_algHom_ext F ?_
  rintro _ ⟨m, rfl⟩
  rw [hfix, hfix]

end Singularity
