/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.GaussComposition

/-!
# Bounded derivations extend across a Gauss tuple

Let `L` be a subfield of `Ω = HahnSeries ℝ κ`, `a` a Gauss tuple over `L` with positive radii,
and `D` a derivation of `L` into `Ω` with `|D g| c ≤ |g|`. For `s` with `|s_i| c ≤ 1`, the
derivation `D` extends to a derivation `D'` of `L(a)` with `D' a_i = a_i s_i` and the same bound.

## Main results

* `Charts.exists_derivation_adjoinTuple`: the extension.
* `Charts.derivation_adjoinTuple_mem`: a derivation of `L(a)` with values on `L` and `a` in a
  subfield `M ⊇ L(a)` has all its values in `M`.

## The proof

A derivation is a ring map into the dual numbers `Ω[ε]`, `g ↦ g + ε D g`. On polynomials, send
`T_i` to `a_i + ε a_i s_i`; a nonzero polynomial goes to a unit, since its value at `a` is not `0`,
so the map extends to `L(a)`, the field of rational functions. The term `p T^d` goes to
`p a^d + ε a^d (D p + p (d · s))`, so `|D' (p a^d)| c ≤ |p a^d|`, and the Gauss norm gives the
bound on `L[a]`. For a quotient `x = P(a) / Q(a)`, the rule of Leibniz gives
`Q(a) D' x = D' P(a) - x D' Q(a)`, which bounds `|D' x|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section GaussExtension

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- The ring map `g ↦ g + ε D g` of `L` into the dual numbers over `Ω`. -/
noncomputable def dualHom (D : Derivation k L (HahnSeries ℝ κ)) :
    L →+* TrivSqZeroExt (HahnSeries ℝ κ) (HahnSeries ℝ κ) where
  toFun g := TrivSqZeroExt.inl (g : HahnSeries ℝ κ) + TrivSqZeroExt.inr (D g)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' g h := TrivSqZeroExt.ext (by simp) (by
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      add_zero, smul_eq_mul, op_smul_eq_mul, Derivation.leibniz, Algebra.smul_def,
      IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
    ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' g h := TrivSqZeroExt.ext (by simp) (by simp)

@[simp]
theorem dualHom_fst (D : Derivation k L (HahnSeries ℝ κ)) (g : L) :
    (dualHom D g).fst = g := by simp [dualHom]

@[simp]
theorem dualHom_snd (D : Derivation k L (HahnSeries ℝ κ)) (g : L) :
    (dualHom D g).snd = D g := by simp [dualHom]

/-- The dual numbers `x + ε x t` with `|t| c ≤ 1`, a submonoid. -/
private def logBoundedDual (c : ℝ≥0) :
    Submonoid (TrivSqZeroExt (HahnSeries ℝ κ) (HahnSeries ℝ κ)) where
  carrier := {X | ∃ t, X.snd = X.fst * t ∧ absVal t * c ≤ 1}
  one_mem' := ⟨0, by simp, by simp⟩
  mul_mem' := by
    rintro X Y ⟨t, hX, ht⟩ ⟨t', hY, ht'⟩
    refine ⟨t' + t, ?_, (le_max_iff.1 (absVal.map_add t' t)).elim
      (fun h => (mul_le_mul' h le_rfl).trans ht') fun h => (mul_le_mul' h le_rfl).trans ht⟩
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, hX, hY, smul_eq_mul,
      op_smul_eq_mul]
    ring

private theorem mem_logBoundedDual {c : ℝ≥0}
    {X : TrivSqZeroExt (HahnSeries ℝ κ) (HahnSeries ℝ κ)} :
    X ∈ logBoundedDual c ↔ ∃ t, X.snd = X.fst * t ∧ absVal t * c ≤ 1 :=
  Iff.rfl

variable {ι : Type*} {a : ι → HahnSeries ℝ κ} {ρ : ι → ℝ≥0}

/-- **Extension across a Gauss tuple.** Let `a` be a Gauss tuple over `L` with positive radii and
`D` a derivation of `L` into `Ω` with `|D g| c ≤ |g|`. For `s` with `|s_i| c ≤ 1`, `D` extends
to a derivation `D'` of `L(a)` with `D' a_i = a_i s_i` and `|D' g| c ≤ |g|`. -/
theorem exists_derivation_adjoinTuple (ha : IsGaussTuple L a ρ) (hρ : ∀ i, 0 < ρ i)
    (D : Derivation k L (HahnSeries ℝ κ)) {c : ℝ≥0}
    (hD : ∀ g : L, absVal (D g) * c ≤ absVal (g : HahnSeries ℝ κ)) (s : ι → HahnSeries ℝ κ)
    (hs : ∀ i, absVal (s i) * c ≤ 1) :
    ∃ D' : Derivation k (adjoinTuple L a) (HahnSeries ℝ κ),
      (∀ g : L, D' (inclAdjoinTuple L a g) = D g) ∧
      (∀ i, D' (genAdjoinTuple L a i) = a i * s i) ∧
      ∀ g : adjoinTuple L a, absVal (D' g) * c ≤ absVal (g : HahnSeries ℝ κ) := by
  have hind := ha.algebraicIndependent hρ
  set Φ := adjoinTupleEquiv hind
  set A : ι → TrivSqZeroExt (HahnSeries ℝ κ) (HahnSeries ℝ κ) := fun i =>
    TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (a i * s i)
  set φ := MvPolynomial.eval₂Hom (dualHom D) A
  -- the first component of `φ P` is `P(a)`
  have hfst : ∀ P, (φ P).fst = MvPolynomial.aeval a P := fun P => by
    have : (TrivSqZeroExt.fstHom (HahnSeries ℝ κ) (HahnSeries ℝ κ)
        (HahnSeries ℝ κ)).toRingHom.comp φ =
        (MvPolynomial.aeval a : MvPolynomial ι L →ₐ[L] HahnSeries ℝ κ).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun f => ?_) (fun i => ?_)
      · simp [φ, dualHom]
      · simp [φ, A]
    exact congrArg (fun γ => γ P) this
  let χ : adjoinTuple L a →+* TrivSqZeroExt (HahnSeries ℝ κ) (HahnSeries ℝ κ) :=
    (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι L))
      (S := FractionRing (MvPolynomial ι L)) (g := φ) fun P => by
        rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst, isUnit_iff_ne_zero,
          ← coe_adjoinTupleEquiv_symm_algebraMap hind, ne_eq, ZeroMemClass.coe_eq_zero,
          RingEquiv.map_eq_zero_iff]
        exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors P.2).comp Φ.toRingHom
  have hχP : ∀ {x : adjoinTuple L a} {P : MvPolynomial ι L},
      (x : HahnSeries ℝ κ) = MvPolynomial.aeval a P → χ x = φ P := fun hx => by
    simp only [χ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Φ,
      adjoinTupleEquiv_eq_algebraMap hind hx, IsLocalization.lift_eq]
  have hχL : ∀ g : L, χ (inclAdjoinTuple L a g) = dualHom D g := fun g => by
    rw [hχP (P := MvPolynomial.C g) (by rw [MvPolynomial.aeval_C]; rfl)]
    simp [φ]
  have hχa : ∀ i, χ (genAdjoinTuple L a i) = A i := fun i => by
    rw [hχP (P := MvPolynomial.X i) (by rw [MvPolynomial.aeval_X])]
    simp [φ]
  -- the first component of `χ x` is `x`
  have hχfst : ∀ x, (χ x).fst = x := fun x => by
    have : (TrivSqZeroExt.fstHom (HahnSeries ℝ κ) (HahnSeries ℝ κ)
        (HahnSeries ℝ κ)).toRingHom.comp χ = (adjoinTuple L a).val.toRingHom :=
      ringHom_ext_adjoinTuple hind
        (fun g => (congrArg TrivSqZeroExt.fst (hχL g)).trans (dualHom_fst D g))
        (fun i => by simp [hχa, A])
    exact congrArg (fun γ => γ x) this
  have hk : ∀ r : k, (χ (algebraMap k _ r)).snd = 0 := fun r => by
    have : algebraMap k (adjoinTuple L a) r = inclAdjoinTuple L a (algebraMap k L r) := rfl
    rw [this, hχL]
    simp [dualHom]
  let D' : Derivation k (adjoinTuple L a) (HahnSeries ℝ κ) :=
    Derivation.mk'
      { toFun := fun x => (χ x).snd
        map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
        map_smul' := fun r x => by
          rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hk, smul_zero, add_zero,
            hχfst, RingHom.id_apply, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
            Algebra.smul_def r]
          rfl }
      fun x y => by
        change (χ (x * y)).snd = x • (χ y).snd + y • (χ x).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hχfst, hχfst, op_smul_eq_mul, smul_eq_mul,
          Algebra.smul_def, Algebra.smul_def]
        simp only [IntermediateField.algebraMap_apply]
        ring
  have hD' : ∀ x, D' x = (χ x).snd := fun _ => rfl
  -- the bound on `L[a]`
  have hmono : ∀ P : MvPolynomial ι L, ∀ d ∈ P.support,
      absVal (MvPolynomial.aeval a (MvPolynomial.monomial d (P.coeff d))) ≤
        absVal (MvPolynomial.aeval a P) := fun P d hd => by
    classical
    rw [ha, ha, MvPolynomial.support_monomial, ite_eq_right (MvPolynomial.mem_support_iff.1 hd),
      Finset.sup_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    exact Finset.le_sup (f := fun d => absVal (P.coeff d : HahnSeries ℝ κ) *
      d.prod fun i e => ρ i ^ e) hd
  have hpoly : ∀ P : MvPolynomial ι L,
      absVal ((φ P).snd) * c ≤ absVal (MvPolynomial.aeval a P) := fun P => by
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, TrivSqZeroExt.snd_sum]
    refine absVal_sum_mul_le _ _ fun d hd => ?_
    set M := ∏ i ∈ d.support, A i ^ d i
    have hM : M ∈ logBoundedDual c :=
      Submonoid.prod_mem _ fun i _ => Submonoid.pow_mem _ (mem_logBoundedDual.2
        ⟨s i, by simp [A], hs i⟩) _
    obtain ⟨t, hMt, ht⟩ := mem_logBoundedDual.1 hM
    have hf : (P.coeff d : HahnSeries ℝ κ) * M.fst =
        MvPolynomial.aeval a (MvPolynomial.monomial d (P.coeff d)) := by
      rw [← hfst]
      simp [φ, M, MvPolynomial.eval₂_monomial, Finsupp.prod, TrivSqZeroExt.fst_mul]
    rw [TrivSqZeroExt.snd_mul, hMt, dualHom_fst, dualHom_snd, smul_eq_mul,
      op_smul_eq_mul]
    refine (le_max_iff.1 (absVal.map_add _ _)).elim (fun h => (mul_le_mul' h le_rfl).trans ?_)
      fun h => (mul_le_mul' h le_rfl).trans ?_
    · calc absVal ((P.coeff d : HahnSeries ℝ κ) * (M.fst * t)) * c
          = absVal ((P.coeff d : HahnSeries ℝ κ) * M.fst) * (absVal t * c) := by
            rw [← mul_assoc, map_mul, mul_assoc]
        _ ≤ absVal ((P.coeff d : HahnSeries ℝ κ) * M.fst) :=
            (mul_le_mul' le_rfl ht).trans_eq (mul_one _)
        _ ≤ _ := by rw [hf]; exact hmono P d hd
    · calc absVal (D (P.coeff d) * M.fst) * c
          = absVal M.fst * (absVal (D (P.coeff d)) * c) := by rw [map_mul]; ring
        _ ≤ absVal M.fst * absVal (P.coeff d : HahnSeries ℝ κ) := mul_le_mul' le_rfl (hD _)
        _ = absVal ((P.coeff d : HahnSeries ℝ κ) * M.fst) := by rw [map_mul, mul_comm]
        _ ≤ _ := by rw [hf]; exact hmono P d hd
  -- the bound on `L(a)`, by the rule of Leibniz
  refine ⟨D', fun g => by rw [hD', hχL, dualHom_snd], fun i => by rw [hD', hχa]; simp [A],
    fun x => ?_⟩
  obtain ⟨P, Q, hQ, hx⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι L) (Φ x)
  set p := Φ.symm (algebraMap _ (FractionRing (MvPolynomial ι L)) P)
  set q := Φ.symm (algebraMap _ (FractionRing (MvPolynomial ι L)) Q)
  have hpP : (p : HahnSeries ℝ κ) = MvPolynomial.aeval a P :=
    coe_adjoinTupleEquiv_symm_algebraMap hind P
  have hqQ : (q : HahnSeries ℝ κ) = MvPolynomial.aeval a Q :=
    coe_adjoinTupleEquiv_symm_algebraMap hind Q
  have hQ0 : algebraMap _ (FractionRing (MvPolynomial ι L)) Q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  have hq0 : (q : HahnSeries ℝ κ) ≠ 0 := by
    rw [ne_eq, ZeroMemClass.coe_eq_zero, RingEquiv.map_eq_zero_iff]; exact hQ0
  have hxq : x * q = p := Φ.injective <| by
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← hx,
      div_mul_cancel₀ _ hQ0]
  have hL := D'.leibniz x q
  rw [hxq, Algebra.smul_def, Algebra.smul_def] at hL
  simp only [IntermediateField.algebraMap_apply] at hL
  have key : (q : HahnSeries ℝ κ) * D' x = D' p - x * D' q := by rw [hL]; ring
  have hb : absVal (q : HahnSeries ℝ κ) * (absVal (D' x) * c) ≤
      absVal (q : HahnSeries ℝ κ) * absVal (x : HahnSeries ℝ κ) := by
    rw [← mul_assoc, ← map_mul, key]
    refine (le_max_iff.1 (absVal.map_sub _ _)).elim (fun h => (mul_le_mul' h le_rfl).trans ?_)
      fun h => (mul_le_mul' h le_rfl).trans ?_
    · rw [hD', hχP hpP]
      refine (hpoly P).trans_eq ?_
      rw [← hpP, ← hxq, IntermediateField.coe_mul, map_mul, mul_comm]
    · rw [map_mul, mul_assoc, hD', hχP hqQ, mul_comm (absVal (q : HahnSeries ℝ κ))]
      exact mul_le_mul' le_rfl ((hpoly Q).trans_eq (by rw [hqQ]))
  exact le_of_mul_le_mul_left hb ((Valuation.pos_iff _).2 hq0)

/-- A derivation of `k(S)` into `Ω` maps `k(S)` into a subfield `M ⊇ S` once it maps `S` into
`M`. -/
theorem derivation_mem_of_adjoin {S : Set (HahnSeries ℝ κ)}
    {M : IntermediateField k (HahnSeries ℝ κ)}
    (D : Derivation k (IntermediateField.adjoin k S) (HahnSeries ℝ κ)) (hSM : S ⊆ M)
    (hS : ∀ x (hx : x ∈ S), D ⟨x, IntermediateField.subset_adjoin k S hx⟩ ∈ M)
    (x : IntermediateField.adjoin k S) : D x ∈ M := by
  have hle : IntermediateField.adjoin k S ≤ M := IntermediateField.adjoin_le_iff.2 hSM
  have hsm : ∀ (a : IntermediateField.adjoin k S) {m}, m ∈ M → a • m ∈ M := fun a m hm => by
    rw [Algebra.smul_def]; exact mul_mem (hle a.2) hm
  obtain ⟨x, hx⟩ := x
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    change D (algebraMap k _ r) ∈ M
    rw [D.map_algebraMap]; exact M.zero_mem
  | add x y hx hy ihx ihy =>
    change D ((⟨x, hx⟩ : IntermediateField.adjoin k S) + ⟨y, hy⟩) ∈ M
    rw [map_add]; exact add_mem ihx ihy
  | inv x hx ih =>
    change D (⟨x, hx⟩ : IntermediateField.adjoin k S)⁻¹ ∈ M
    rw [Derivation.leibniz_inv]
    exact hsm _ ih
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : IntermediateField.adjoin k S) =
        (⟨x, hx⟩ : IntermediateField.adjoin k S) * ⟨y, hy⟩ := rfl
    rw [e, Derivation.leibniz]; exact add_mem (hsm _ ihy) (hsm _ ihx)

/-- A derivation of `L(a)` into `Ω` maps `L(a)` into a subfield `M` containing `L` and `a` once
it maps `L` and `a` into `M`. -/
theorem derivation_adjoinTuple_mem {M : IntermediateField k (HahnSeries ℝ κ)}
    (D : Derivation k (adjoinTuple L a) (HahnSeries ℝ κ)) (hLM : L ≤ M) (haM : ∀ i, a i ∈ M)
    (hL : ∀ g : L, D (inclAdjoinTuple L a g) ∈ M) (ha : ∀ i, D (genAdjoinTuple L a i) ∈ M)
    (x : adjoinTuple L a) : D x ∈ M :=
  derivation_mem_of_adjoin D (Set.union_subset hLM (Set.range_subset_iff.2 haM)) (fun x hx => by
    rcases hx with hx | ⟨i, rfl⟩
    · exact hL ⟨x, hx⟩
    · exact ha i) x

end GaussExtension

end Singularity.Charts
