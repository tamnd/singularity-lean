/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Singularity.Flows.Proof.Model.Defs

/-!
# Uniqueness of virtual coordinates

Item F20 of the plan for Statement F (issue #1434), part 2. This file proves the key lemma of the
construction of hulls: a system of virtual coordinates `Φ : F → P[[X_0, ..., X_{n-1}]]` over `η`
determines every other `k`-algebra map `Φ' : F → P[[Y_0, ..., Y_{m-1}]]` with constant terms `η`,
through a substitution. There are series `β_i` with constant term `0` and `Φ'(h) = Φ(h)(β)` for
every `h`. When the coefficients of `Φ'(h)` outside the constant term are at most `ρ |η(h)|`, the
coefficients of the `β_i` are at most `ρ`.

Write `q = p^N`. Two series agree in the box `q` (`Singularity.Model.BoxEq`) when they have the same
coefficient at every monomial whose exponents are less than `q`. The proof runs in the box `q` for
each `N`, and needs one more hypothesis: `F` has a family of at most `q^n` elements `b_i` such that
every `h ∈ F` is a sum `∑_i ℓ_i^q b_i`. This bound on the `p`-degree of `F` holds for the fields
of the proof of Statement F.

* In characteristic `p`, the power `f^q` agrees in the box `q` with the constant `f(0)^q`.
* Write `y ↦ Φ(y)` for the extension of `Φ` to the monoid algebra `P[F]`. Every variable `X_m`,
  hence every polynomial, agrees in the box with some `Φ(y)`, by the definition of virtual
  coordinates.
* The truncations of the `Φ(b_i)` to the box span the space of truncations, whose dimension is
  `q^n`. Since there are at most `q^n` of them, they form a basis. The linear map that sends the
  truncation of `Φ(b_i)` to the truncation of `Φ'(b_i)` sends the truncation of `Φ(h)` to the
  truncation of `Φ'(h)`, because `Φ(ℓ)^q` and `Φ'(ℓ)^q` both agree in the box with `η(ℓ)^q`. So
  when `Φ(y)` and `Φ(y')` agree in the box, so do `Φ'(y)` and `Φ'(y')`.
* The coefficient of `β_i` at `v` is the coefficient of `Φ'(y)` at `v` for any `y` with `Φ(y)`
  close to `X_i`, which does not depend on `y`. A substitution of series with constant term `0`
  respects agreement in the box, so `Φ(h)(β)` and `Φ'(h)` agree in every box.

## Main definitions

* `Singularity.Model.BoxEq q f g`: the series `f` and `g` agree in the box `q`.
* `Singularity.Model.linExt Φ`: the extension of `Φ` to the monoid algebra of `F` over `P`.

## Main results

* `Singularity.Model.boxEq_pow_frobenius`: `f^(p^N)` agrees with `f(0)^(p^N)` in the box `p^N`.
* `Singularity.Model.boxEq_linExt_of_boxEq`: agreement in the box passes from `Φ` to `Φ'`.
* `Singularity.Model.IsVirtualCoordinates.exists_subst_eq`: the key lemma.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Model

section Box

variable {σ R : Type*}

/-- The series `f` and `g` agree in the box `q`: they have the same coefficient at every monomial
whose exponents are less than `q`. -/
def BoxEq [Semiring R] (q : ℕ) (f g : MvPowerSeries σ R) : Prop :=
  ∀ u : σ →₀ ℕ, (∀ i, u i < q) → coeff u f = coeff u g

namespace BoxEq

section Semiring

variable [CommSemiring R] {q : ℕ} {f g h f' g' : MvPowerSeries σ R}

/-- Agreement in the box is reflexive. -/
theorem refl (q : ℕ) (f : MvPowerSeries σ R) : BoxEq q f f := fun _ _ => rfl

/-- Agreement in the box is symmetric. -/
theorem symm (H : BoxEq q f g) : BoxEq q g f := fun u hu => (H u hu).symm

/-- Agreement in the box is transitive. -/
theorem trans (H : BoxEq q f g) (H' : BoxEq q g h) : BoxEq q f h :=
  fun u hu => (H u hu).trans (H' u hu)

/-- Agreement in a box implies agreement in a smaller box. -/
theorem mono {q' : ℕ} (H : BoxEq q' f g) (hq : q ≤ q') : BoxEq q f g :=
  fun u hu => H u fun i => lt_of_lt_of_le (hu i) hq

/-- Agreement in the box is compatible with addition. -/
theorem add (H : BoxEq q f g) (H' : BoxEq q f' g') : BoxEq q (f + f') (g + g') := fun u hu => by
  rw [map_add, map_add, H u hu, H' u hu]

/-- Agreement in the box is compatible with scalar multiplication. -/
theorem smul (a : R) (H : BoxEq q f g) : BoxEq q (a • f) (a • g) := fun u hu => by
  rw [map_smul, map_smul, H u hu]

/-- Agreement in the box is compatible with finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {F G : ι → MvPowerSeries σ R}
    (H : ∀ i ∈ s, BoxEq q (F i) (G i)) : BoxEq q (∑ i ∈ s, F i) (∑ i ∈ s, G i) := fun u hu => by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => H i hi u hu

/-- Agreement in the box is compatible with multiplication: the coefficient of a product at `u`
only involves coefficients at monomials below `u`. -/
theorem mul (H : BoxEq q f g) (H' : BoxEq q f' g') : BoxEq q (f * f') (g * g') := fun u hu => by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.1 hx
  have h1 : ∀ i, x.1 i < q := fun i =>
    lt_of_le_of_lt (by rw [← hx', Finsupp.add_apply]; exact Nat.le_add_right _ _) (hu i)
  have h2 : ∀ i, x.2 i < q := fun i =>
    lt_of_le_of_lt (by rw [← hx', Finsupp.add_apply]; exact Nat.le_add_left _ _) (hu i)
  rw [H _ h1, H' _ h2]

/-- Agreement in the box is compatible with powers. -/
theorem pow (H : BoxEq q f g) (e : ℕ) : BoxEq q (f ^ e) (g ^ e) := by
  induction e with
  | zero => exact refl _ _
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul H

end Semiring

end BoxEq

variable [CommSemiring R]

/-- The polynomial made of the terms of `f` in the box `q`. -/
def boxPoly [Finite σ] [DecidableEq σ] (q : ℕ) (f : MvPowerSeries σ R) : MvPolynomial σ R :=
  MvPowerSeries.trunc' R (Finsupp.equivFunOnFinite.symm fun _ => q - 1) f

/-- A series agrees with its polynomial of terms in the box. -/
theorem boxEq_boxPoly [Finite σ] [DecidableEq σ] {q : ℕ} (f : MvPowerSeries σ R) :
    BoxEq q (boxPoly q f : MvPowerSeries σ R) f := fun u hu => by
  rw [MvPolynomial.coeff_coe, boxPoly, coeff_trunc', ite_eq_left]
  intro i
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  have := hu i
  omega

/-- The exponent `e`, as a finitely supported function. -/
def boxIdx [Finite σ] (q : ℕ) (e : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

theorem boxIdx_apply [Finite σ] {q : ℕ} (e : σ → Fin q) (i : σ) : boxIdx q e i = e i := by
  simp [boxIdx]

theorem boxIdx_injective [Finite σ] {q : ℕ} : Function.Injective (boxIdx (σ := σ) q) :=
  fun e e' h => funext fun i => Fin.ext (by rw [← boxIdx_apply, h, boxIdx_apply])

/-- The truncation of a series to the box `q`, as a vector indexed by the exponents in the box. -/
def boxTrunc [Finite σ] (q : ℕ) : MvPowerSeries σ R →ₗ[R] (σ → Fin q) → R :=
  LinearMap.pi fun e => coeff (boxIdx q e)

theorem boxTrunc_apply [Finite σ] {q : ℕ} (f : MvPowerSeries σ R) (e : σ → Fin q) :
    boxTrunc q f e = coeff (boxIdx q e) f :=
  rfl

/-- Two series have the same truncation exactly when they agree in the box. -/
theorem boxTrunc_eq_iff [Finite σ] {q : ℕ} {f g : MvPowerSeries σ R} :
    boxTrunc q f = boxTrunc q g ↔ BoxEq q f g := by
  constructor
  · intro H u hu
    have h := congrFun H fun i => ⟨u i, hu i⟩
    have hu' : boxIdx q (fun i => (⟨u i, hu i⟩ : Fin q)) = u :=
      Finsupp.ext fun i => boxIdx_apply _ i
    rwa [boxTrunc_apply, boxTrunc_apply, hu'] at h
  · intro H
    funext e
    exact H _ fun i => by rw [boxIdx_apply]; exact (e i).2

end Box

section Frobenius

variable {σ R : Type*} [CommRing R] [Finite σ] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- In characteristic `p`, the power `f^(p^N)` agrees in the box `p^N` with the constant
`f(0)^(p^N)`: every other monomial of `f^(p^N)` has an exponent at least `p^N`. -/
theorem boxEq_pow_frobenius (N : ℕ) (f : MvPowerSeries σ R) :
    BoxEq (p ^ N) (f ^ p ^ N) (C (constantCoeff f ^ p ^ N)) := by
  classical
  have hp : p.Prime := Fact.out
  have hq : p ^ N ≠ 0 := pow_ne_zero _ hp.ne_zero
  set φ := boxPoly (p ^ N) f with hφ
  have h0 : φ.coeff 0 = constantCoeff f := by
    rw [← MvPolynomial.coeff_coe, boxEq_boxPoly f 0 fun i => by
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega, coeff_zero_eq_constantCoeff_apply]
  refine (((boxEq_boxPoly (q := p ^ N) f).symm.pow (p ^ N))).trans ?_
  rw [← hφ, ← MvPolynomial.coe_pow, φ.as_sum, sum_pow_char_pow]
  intro u hu
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum, coeff_C]
  simp_rw [MvPolynomial.monomial_pow, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single 0]
  · rw [smul_zero, h0]
    by_cases hu0 : u = 0
    · rw [ite_eq_left hu0.symm, ite_eq_left hu0]
    · rw [ite_eq_right (Ne.symm hu0), ite_eq_right hu0]
  · intro d _ hd
    rw [ite_eq_right_iff]
    intro heq
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
    have := hu i
    rw [← heq, Finsupp.smul_apply, smul_eq_mul] at this
    exact absurd this (not_lt.2 (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)))
  · intro h
    rw [MvPolynomial.notMem_support_iff.1 h, zero_pow hq, ite_self]

end Frobenius

section Ext

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P]
  {σ τ : Type*}

/-- The extension of `Φ : F → P[[X]]` to the monoid algebra `P[F]`: the `P`-algebra map that sends
`∑ a_s [h_s]` to `∑ a_s Φ(h_s)`. -/
def linExt (Φ : F →ₐ[k] MvPowerSeries σ P) : MonoidAlgebra P F →ₐ[P] MvPowerSeries σ P :=
  MonoidAlgebra.lift P (MvPowerSeries σ P) F (Φ : F →* MvPowerSeries σ P)

@[simp]
theorem linExt_single (Φ : F →ₐ[k] MvPowerSeries σ P) (h : F) (b : P) :
    linExt Φ (MonoidAlgebra.single h b) = b • Φ h := by
  simp [linExt, MonoidAlgebra.lift_single]

theorem linExt_sum_single (Φ : F →ₐ[k] MvPowerSeries σ P) {r : ℕ} (h : Fin r → F)
    (a : Fin r → P) :
    linExt Φ (∑ s, MonoidAlgebra.single (h s) (a s)) = ∑ s, a s • Φ (h s) := by
  rw [map_sum]
  simp only [linExt_single]

variable {p : ℕ} [Fact p.Prime] [CharP P p]

/-- If `h = ∑_i ℓ_i^q b_i` with `q = p^N`, then `Ψ(h)` agrees in the box `q` with
`∑_i η(ℓ_i)^q Ψ(b_i)`. -/
theorem boxEq_expand [Finite σ] {η : F → P} (Ψ : F →ₐ[k] MvPowerSeries σ P)
    (hΨ : ∀ h, constantCoeff (Ψ h) = η h) (N : ℕ) {d : ℕ} (b ℓ : Fin d → F) :
    BoxEq (p ^ N) (Ψ (∑ i, ℓ i ^ p ^ N * b i)) (∑ i, η (ℓ i) ^ p ^ N • Ψ (b i)) := by
  rw [map_sum]
  refine BoxEq.sum _ fun i _ => ?_
  rw [map_mul, map_pow, smul_eq_C_mul]
  refine BoxEq.mul ?_ (BoxEq.refl _ _)
  have := boxEq_pow_frobenius p N (Ψ (ℓ i))
  rwa [hΨ] at this

/-- Agreement in the box passes from `Φ` to `Φ'`. Here `F` is spanned over its `q`-th powers by at
most `q^n` elements `b_i`, `q = p^N`, and every polynomial agrees in the box with some `Φ(y)`. Then
the truncations of the `Φ(b_i)` are a basis of the truncations, and the linear map that sends them
to the truncations of the `Φ'(b_i)` sends the truncation of every `Φ(y)` to that of `Φ'(y)`. -/
theorem boxEq_linExt_of_boxEq [Fintype σ] [Finite τ] {η : F → P}
    {Φ : F →ₐ[k] MvPowerSeries σ P} {Φ' : F →ₐ[k] MvPowerSeries τ P}
    (hΦ : ∀ h, constantCoeff (Φ h) = η h) (hΦ' : ∀ h, constantCoeff (Φ' h) = η h) {N d : ℕ}
    {b : Fin d → F} (hd : d ≤ (p ^ N) ^ Fintype.card σ)
    (hb : ∀ h, ∃ ℓ : Fin d → F, h = ∑ i, ℓ i ^ p ^ N * b i)
    (hA : ∀ φ : MvPolynomial σ P, ∃ y, BoxEq (p ^ N) (φ : MvPowerSeries σ P) (linExt Φ y))
    {y y' : MonoidAlgebra P F} (H : BoxEq (p ^ N) (linExt Φ y) (linExt Φ y')) :
    BoxEq (p ^ N) (linExt Φ' y) (linExt Φ' y') := by
  classical
  let v : Fin d → (σ → Fin (p ^ N)) → P := fun i => boxTrunc (p ^ N) (Φ (b i))
  have hexp : ∀ (Ψ : F →ₐ[k] MvPowerSeries τ P), (∀ h, constantCoeff (Ψ h) = η h) →
      ∀ ℓ : Fin d → F, boxTrunc (p ^ N) (Ψ (∑ i, ℓ i ^ p ^ N * b i)) =
        ∑ i, η (ℓ i) ^ p ^ N • boxTrunc (p ^ N) (Ψ (b i)) := fun Ψ hΨ ℓ => by
    rw [boxTrunc_eq_iff.2 (boxEq_expand Ψ hΨ N b ℓ), map_sum]
    simp only [map_smul]
  have hexpΦ : ∀ ℓ : Fin d → F, boxTrunc (p ^ N) (Φ (∑ i, ℓ i ^ p ^ N * b i)) =
      ∑ i, η (ℓ i) ^ p ^ N • v i := fun ℓ => by
    rw [boxTrunc_eq_iff.2 (boxEq_expand Φ hΦ N b ℓ), map_sum]
    simp only [map_smul, v]
  have hmem : ∀ h, boxTrunc (p ^ N) (Φ h) ∈ Submodule.span P (Set.range v) := by
    intro h
    obtain ⟨ℓ, rfl⟩ := hb h
    rw [hexpΦ]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hlin : ∀ y, boxTrunc (p ^ N) (linExt Φ y) ∈ Submodule.span P (Set.range v) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
    | single h a => rw [linExt_single, map_smul]; exact Submodule.smul_mem _ _ (hmem h)
  have hsp : ⊤ ≤ Submodule.span P (Set.range v) := by
    rw [← (Pi.basisFun P (σ → Fin (p ^ N))).span_eq]
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun e => ?_)
    obtain ⟨z, hz⟩ := hA (MvPolynomial.monomial (boxIdx (p ^ N) e) 1)
    have he : boxTrunc (p ^ N) (linExt Φ z) = Pi.basisFun P (σ → Fin (p ^ N)) e := by
      rw [← boxTrunc_eq_iff.2 hz, MvPolynomial.coe_monomial]
      funext e'
      rw [boxTrunc_apply, coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
      by_cases he' : e' = e
      · rw [ite_eq_left he', ite_eq_left (congrArg _ he')]
      · rw [ite_eq_right he', ite_eq_right (boxIdx_injective.ne he')]
    exact he ▸ hlin z
  have hcard : Fintype.card (Fin d) = Module.finrank P ((σ → Fin (p ^ N)) → P) := by
    refine le_antisymm ?_ ?_
    · rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
        Fintype.card_fin]
    · have h1 := finrank_range_le_card (R := P) v
      rwa [Set.finrank, eq_top_iff.2 hsp, finrank_top] at h1
  let B := Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hsp hcard) hsp
  let T := B.constr P fun i => boxTrunc (p ^ N) (Φ' (b i))
  have hT : ∀ h, T (boxTrunc (p ^ N) (Φ h)) = boxTrunc (p ^ N) (Φ' h) := by
    intro h
    obtain ⟨ℓ, rfl⟩ := hb h
    rw [hexpΦ, hexp Φ' hΦ', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    have hBi : B i = v i := Module.Basis.mk_apply _ _ _
    rw [← hBi, Module.Basis.constr_basis]
  have hTy : ∀ y, T (boxTrunc (p ^ N) (linExt Φ y)) = boxTrunc (p ^ N) (linExt Φ' y) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single h a => rw [linExt_single, linExt_single, map_smul, map_smul, hT, map_smul]
  rw [← boxTrunc_eq_iff, ← hTy, ← hTy, boxTrunc_eq_iff.2 H]

end Ext

section Virtual

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {σ τ : Type*}

namespace IsVirtualCoordinates

variable {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries σ P}

/-- The approximation of a variable by the virtual coordinates, through the monoid algebra. -/
theorem exists_boxEq_X (hΦ : IsVirtualCoordinates p w η Φ) (N : ℕ) (i : σ) {c : ℝ≥0}
    (hc : 1 < c) : ∃ (r : ℕ) (h : Fin r → F) (a : Fin r → P),
      (∀ s, w (a s) * w (η (h s)) ≤ c) ∧
        BoxEq (p ^ N) (linExt Φ (∑ s, MonoidAlgebra.single (h s) (a s))) (X i) := by
  obtain ⟨r, h, a, ha, hsum⟩ := hΦ.exists_sum N i c hc
  exact ⟨r, h, a, ha, fun u hu => by rw [linExt_sum_single]; exact hsum u hu⟩

/-- Every polynomial agrees in the box with some `Φ(y)`. -/
theorem exists_boxEq_linExt (hΦ : IsVirtualCoordinates p w η Φ) (N : ℕ)
    (φ : MvPolynomial σ P) : ∃ y, BoxEq (p ^ N) (φ : MvPowerSeries σ P) (linExt Φ y) := by
  induction φ using MvPolynomial.induction_on with
  | C a =>
    refine ⟨MonoidAlgebra.single 1 a, ?_⟩
    rw [linExt_single, map_one, MvPolynomial.coe_C, smul_eq_C_mul, mul_one]
    exact BoxEq.refl _ _
  | add φ ψ hφ hψ =>
    obtain ⟨y, hy⟩ := hφ
    obtain ⟨y', hy'⟩ := hψ
    exact ⟨y + y', by rw [MvPolynomial.coe_add, map_add]; exact hy.add hy'⟩
  | mul_X φ i hφ =>
    obtain ⟨y, hy⟩ := hφ
    obtain ⟨r, h, a, -, hsum⟩ := hΦ.exists_boxEq_X N i one_lt_two
    exact ⟨y * ∑ s, MonoidAlgebra.single (h s) (a s), by
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul]; exact hy.mul hsum.symm⟩

end IsVirtualCoordinates

/-- A substitution of series with constant term `0` respects agreement in the box `p^N`: a
monomial `X^d` with an exponent `d_i ≥ p^N` becomes a multiple of `a_i^(p^N)`, which vanishes in
the box. -/
theorem boxEq_subst [Fact p.Prime] [CharP P p] [Finite σ] [Finite τ]
    {a : σ → MvPowerSeries τ P} (ha : HasSubst a) (ha0 : ∀ i, constantCoeff (a i) = 0) {N : ℕ}
    {f g : MvPowerSeries σ P} (H : BoxEq (p ^ N) f g) :
    BoxEq (p ^ N) (subst a f) (subst a g) := by
  classical
  have hp : p.Prime := Fact.out
  intro e he
  rw [coeff_subst ha, coeff_subst ha]
  refine finsum_congr fun d => ?_
  by_cases hd : ∀ i, d i < p ^ N
  · rw [H d hd]
  simp only [not_forall, not_lt] at hd
  obtain ⟨i, hi⟩ := hd
  obtain ⟨t, ht⟩ : ∃ t, d i = p ^ N + t := ⟨d i - p ^ N, by omega⟩
  have hmem : i ∈ d.support :=
    Finsupp.mem_support_iff.2 (by have := pow_pos hp.pos N; omega)
  have hz : BoxEq (p ^ N) (a i ^ p ^ N) 0 := by
    have := boxEq_pow_frobenius p N (a i)
    rwa [ha0, zero_pow (pow_ne_zero _ hp.ne_zero), map_zero] at this
  have hprod : d.prod (fun s n => a s ^ n) =
      a i ^ p ^ N * (a i ^ t * ∏ x ∈ d.support.erase i, a x ^ d x) := by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem, ht, pow_add, mul_assoc]
  have h0 : coeff e (d.prod fun s n => a s ^ n) = 0 := by
    rw [hprod, (hz.mul (BoxEq.refl _ (a i ^ t * ∏ x ∈ d.support.erase i, a x ^ d x))) e he,
      zero_mul, map_zero]
  rw [h0, smul_zero, smul_zero]

namespace IsVirtualCoordinates

/-- **Uniqueness of virtual coordinates.** Let `Φ : F → P[[X_0, ..., X_{n-1}]]` be virtual
coordinates over `η`, where `P` has characteristic `p` and, for every `N`, `F` is spanned over its
`p^N`-th powers by at most `p^(nN)` elements. Every `k`-algebra map
`Φ' : F → P[[Y_0, ..., Y_{m-1}]]` with constant terms `η` is a substitution `Φ'(h) = Φ(h)(β)`
with `β_i(0) = 0`. If the coefficients of `Φ'(h)` outside the constant term are at most
`ρ |η(h)|`, then the coefficients of the `β_i` are at most `ρ`. -/
theorem exists_subst_eq [Fact p.Prime] [CharP P p] {n m : ℕ} {η : F →ₐ[k] P}
    {Φ : F →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : IsVirtualCoordinates p w η Φ)
    (hdeg : ∀ N, ∃ (d : ℕ) (b : Fin d → F), d ≤ p ^ (n * N) ∧
      ∀ h, ∃ ℓ : Fin d → F, h = ∑ i, ℓ i ^ p ^ N * b i)
    (Φ' : F →ₐ[k] MvPowerSeries (Fin m) P) (hΦ'0 : ∀ h, constantCoeff (Φ' h) = η h) {ρ : ℝ≥0}
    (hΦ'ρ : ∀ h u, u ≠ 0 → w (coeff u (Φ' h)) ≤ ρ * w (η h)) :
    ∃ β : Fin n → MvPowerSeries (Fin m) P, (∀ i, constantCoeff (β i) = 0) ∧
      (∀ i u, w (coeff u (β i)) ≤ ρ) ∧ ∀ h, subst β (Φ h) = Φ' h := by
  have hp : p.Prime := Fact.out
  have hrel : ∀ N y y', BoxEq (p ^ N) (linExt Φ y) (linExt Φ y') →
      BoxEq (p ^ N) (linExt Φ' y) (linExt Φ' y') := by
    intro N y y' H
    obtain ⟨d, b, hd, hb⟩ := hdeg N
    have hd' : d ≤ (p ^ N) ^ Fintype.card (Fin n) := by
      rwa [Fintype.card_fin, ← pow_mul, mul_comm]
    exact boxEq_linExt_of_boxEq hΦ.constantCoeff_eq hΦ'0 hd' hb (hΦ.exists_boxEq_linExt N) H
  have hbox : ∀ v : Fin m →₀ ℕ, ∀ j, v j < p ^ v.degree := fun v j =>
    lt_of_le_of_lt (Finsupp.le_degree j v) (Nat.lt_pow_self hp.one_lt)
  -- The coefficients of `β_i`.
  have hD : ∀ i : Fin n, ∃ g : MvPowerSeries (Fin m) P, ∀ (v : Fin m →₀ ℕ) N y,
      (∀ j, v j < p ^ N) → BoxEq (p ^ N) (linExt Φ y) (X i) →
        coeff v (linExt Φ' y) = coeff v g := by
    intro i
    have hc : ∀ v : Fin m →₀ ℕ, ∃ c : P, ∀ N y, (∀ j, v j < p ^ N) →
        BoxEq (p ^ N) (linExt Φ y) (X i) → coeff v (linExt Φ' y) = c := by
      intro v
      obtain ⟨r, h, a, -, hy0⟩ := hΦ.exists_boxEq_X v.degree i one_lt_two
      refine ⟨coeff v (linExt Φ' (∑ s, MonoidAlgebra.single (h s) (a s))), fun N y hv hy => ?_⟩
      rcases le_total N v.degree with hN | hN
      · exact hrel N _ _ (hy.trans (hy0.mono (Nat.pow_le_pow_right hp.pos hN)).symm) v hv
      · exact hrel _ _ _ ((hy.mono (Nat.pow_le_pow_right hp.pos hN)).trans hy0.symm) v (hbox v)
    choose c hc using hc
    exact ⟨c, fun v N y hv hy => hc v N y hv hy⟩
  choose β hβ using hD
  have hzero : ∀ i, coeff 0 (β i) = 0 := by
    intro i
    obtain ⟨r, h, a, -, hsum⟩ := hΦ.exists_boxEq_X 0 i one_lt_two
    have hX : BoxEq (p ^ 0) (X i : MvPowerSeries (Fin n) P) (linExt Φ 0) := by
      intro u hu
      have hu0 : u = 0 := Finsupp.ext fun j => by
        have := hu j
        rw [pow_zero] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [hu0, map_zero, map_zero, coeff_zero_X]
    have h1 := hrel 0 _ 0 (hsum.trans hX) 0 fun j => by simp
    rw [map_zero, map_zero] at h1
    rw [← hβ i 0 0 _ (fun j => by simp) hsum, h1]
  have hβ0 : ∀ i, constantCoeff (β i) = 0 := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hzero i
  have hβs : HasSubst β :=
    ⟨fun i => by rw [hβ0 i]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩
  -- Every polynomial and its substitution are matched by some `y`.
  have hR : ∀ N (φ : MvPolynomial (Fin n) P), ∃ y,
      BoxEq (p ^ N) (φ : MvPowerSeries (Fin n) P) (linExt Φ y) ∧
        BoxEq (p ^ N) (MvPolynomial.aeval β φ) (linExt Φ' y) := by
    intro N φ
    induction φ using MvPolynomial.induction_on with
    | C a =>
      refine ⟨MonoidAlgebra.single 1 a, ?_, ?_⟩
      · rw [linExt_single, map_one, MvPolynomial.coe_C, smul_eq_C_mul, mul_one]
        exact BoxEq.refl _ _
      · rw [linExt_single, map_one, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        exact BoxEq.refl _ _
    | add φ ψ hφ hψ =>
      obtain ⟨y, hy1, hy2⟩ := hφ
      obtain ⟨y', hy1', hy2'⟩ := hψ
      refine ⟨y + y', ?_, ?_⟩
      · rw [MvPolynomial.coe_add, map_add]
        exact hy1.add hy1'
      · rw [map_add, map_add]
        exact hy2.add hy2'
    | mul_X φ i hφ =>
      obtain ⟨y, hy1, hy2⟩ := hφ
      obtain ⟨r, h, a, -, hsum⟩ := hΦ.exists_boxEq_X N i one_lt_two
      refine ⟨y * ∑ s, MonoidAlgebra.single (h s) (a s), ?_, ?_⟩
      · rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul]
        exact hy1.mul hsum.symm
      · rw [map_mul, map_mul, MvPolynomial.aeval_X]
        exact hy2.mul fun u hu => (hβ i u N _ hu hsum).symm
  refine ⟨β, hβ0, fun i u => ?_, fun h => ?_⟩
  · -- The bound on the coefficients.
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [hzero, map_zero]
      exact zero_le
    refine NNReal.le_of_forall_lt_one_mul_le fun c hc => ?_
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [zero_mul]
      exact zero_le
    obtain ⟨r, hs, a, ha, hsum⟩ :=
      hΦ.exists_boxEq_X u.degree i ((one_lt_inv₀ (pos_iff_ne_zero.2 hc0)).2 hc)
    rw [← hβ i u u.degree _ (hbox u) hsum, linExt_sum_single, map_sum]
    have hle : w (∑ s, coeff u (a s • Φ' (hs s))) ≤ ρ * c⁻¹ := by
      refine Valuation.map_sum_le w fun s _ => ?_
      rw [map_smul, smul_eq_mul, map_mul]
      calc w (a s) * w (coeff u (Φ' (hs s))) ≤ w (a s) * (ρ * w (η (hs s))) :=
            mul_le_mul_of_nonneg_left (hΦ'ρ _ _ hu0) zero_le
        _ = ρ * (w (a s) * w (η (hs s))) := by ring
        _ ≤ ρ * c⁻¹ := mul_le_mul_of_nonneg_left (ha s) zero_le
    calc c * w (∑ s, coeff u (a s • Φ' (hs s))) ≤ c * (ρ * c⁻¹) :=
          mul_le_mul_of_nonneg_left hle zero_le
      _ = ρ := by rw [mul_comm ρ, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  · -- The substitution identity, coefficient by coefficient.
    refine MvPowerSeries.ext fun v => ?_
    obtain ⟨y, hy1, hy2⟩ := hR v.degree (boxPoly (p ^ v.degree) (Φ h))
    have hφ := boxEq_boxPoly (q := p ^ v.degree) (Φ h)
    have h1 : BoxEq (p ^ v.degree) (linExt Φ y) (linExt Φ (MonoidAlgebra.single h 1)) := by
      rw [linExt_single, one_smul]
      exact hy1.symm.trans hφ
    have h2 := hrel _ _ _ h1
    rw [linExt_single, one_smul] at h2
    have h3 := boxEq_subst hβs hβ0 hφ
    rw [subst_coe] at h3
    rw [← h3 v (hbox v), hy2 v (hbox v), h2 v (hbox v)]

end IsVirtualCoordinates

end Virtual

end Model

end Singularity
