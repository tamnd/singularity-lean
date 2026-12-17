/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.Proof.RadiusProperties

/-!
# Extending and transporting formal flows

Statement C asks, for each translation `α` of `K`, for its extension `α'` to `K(u)` that fixes the new variables `u`, and the proof carries formal flows along isometric isomorphisms of subfields. This file builds both.

* **Extension.** Let `F` be a formal flow of `L` and `a` a tuple that is algebraically independent over `L`. There is exactly one ring map `α' : L(a) → L(a)⟦X⟧` that agrees with `α` on `L` and fixes each `a_i` (`Charts.FormalFlow.existsUnique_extension`), and it is a formal flow of `L(a)` with the same cap and the same law (`Charts.FormalFlow.extendTuple`). When `a` is a Gauss tuple of positive radii over `L`, it is algebraically independent, and the extension has the radius of `F` and is tight wherever `F` is (`Charts.FormalFlow.radius_extendTuple`, `Charts.FormalFlow.isTightAt_extendTuple`). This is the extension `α'` that a solution of Statement C asks for, and Lemma 21.1.8(a) read for formal flows. The construction only uses that `α` is a ring map with constant term the identity, so it is stated for such maps (`Charts.extendTupleHom`, `Charts.seriesCoeff_extendTupleHom`, `Charts.extendTupleHom_fix`), which also covers the translations of a datum of Statement C♭.
* **Transport.** Let `Q : L → L'` be an isometric isomorphism of subfields over `k`. Then `Q α Q⁻¹`, applied coefficientwise, is a formal flow of `L'` with the same cap, law constant `Q(c)` and radius (`Charts.FormalFlow.transport`, `Charts.FormalFlow.radius_transport`).

## The proofs

For the extension, `L(a)` is the fraction field of the polynomial ring `L[T]` with `T_i ↦ a_i`. The map `P ↦ P^α(a)`, which applies `α` to the coefficients and sends `T_i` to the constant series `a_i`, has constant term `P(a)`. So it sends a nonzero polynomial to a power series with an invertible constant term, which is a unit, and it extends to the fraction field. Two ring maps on `L(a)` that agree on `L` and on `a` are equal (`Charts.ringHom_ext_adjoinTuple`). This gives uniqueness, and also the constant term and the law: both sides of the law are ring maps of `L(a)`, which agree on `L` by the law of `α` and on `a` since both send `a_i` to the constant `a_i`.

The law moves along a ring map `φ` that intertwines two Hasse-Schmidt maps, since applying a map coefficientwise commutes with `φ` (`Singularity.extendCoeffwise_map`) and so does substitution. This gives the law of the extension on `L` and the law of a transported flow.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPowerSeries

universe u

namespace Singularity

section Naturality

variable {R S : Type*} [CommRing R] [CommRing S] {σ τ : Type*}

/-- Applying a map coefficientwise commutes with a ring map `φ` that intertwines `θ` and `θ'`. -/
theorem extendCoeffwise_map {θ : R →+* MvPowerSeries τ R} {θ' : S →+* MvPowerSeries τ S}
    {φ : R →+* S} (hφ : ∀ r, θ' (φ r) = MvPowerSeries.map φ (θ r)) (f : MvPowerSeries σ R) :
    extendCoeffwise θ' (MvPowerSeries.map φ f) = MvPowerSeries.map φ (extendCoeffwise θ f) := by
  ext n
  rw [coeff_extendCoeffwise, coeff_map, coeff_map, coeff_extendCoeffwise, hφ, coeff_map]

/-- Applying `θ` coefficientwise to a constant that `θ` fixes gives that constant. -/
theorem extendCoeffwise_C {θ : R →+* MvPowerSeries τ R} {x : R} (hx : θ x = C x) :
    extendCoeffwise (σ := σ) θ (C x) = C x := by
  rw [extendCoeffwise, RingHom.comp_apply, map_C, hx, sumFlatten_C_C]

namespace HasseSchmidtMap

/-- The substitution `s ↦ s + t + c s t` of a law is allowed. -/
theorem hasSubst_law {K : Type*} [CommRing K] (c : K) :
    HasSubst (fun _ : Unit => (X (Sum.inl ()) + X (Sum.inr ()) +
      C c * X (Sum.inl ()) * X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

/-- A law moves along a ring map `φ` that intertwines two Hasse-Schmidt maps: if `θ` has the law with constant `c` and `θ' ∘ φ = φ ∘ θ` coefficientwise, then the law of `θ'` with constant `φ(c)` holds at every `φ(g)`. -/
theorem HasLaw.map_apply {K K' : Type*} [CommRing K] [CommRing K'] {θ : HasseSchmidtMap K}
    {θ' : HasseSchmidtMap K'} {c : K} (h : θ.HasLaw c) {φ : K →+* K'}
    (hφ : ∀ r, θ'.toRingHom (φ r) = MvPowerSeries.map φ (θ.toRingHom r)) (g : K) :
    extendCoeffwise θ'.toRingHom (θ'.toRingHom (φ g)) =
      subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) + C (φ c) * X (Sum.inl ()) * X (Sum.inr ()) :
        MvPowerSeries (Unit ⊕ Unit) K')) (θ'.toRingHom (φ g)) := by
  rw [hφ, extendCoeffwise_map hφ, h g, map_subst (hasSubst_law c)]
  congr 1
  funext _
  simp only [map_add, map_mul, map_X, map_C]

end HasseSchmidtMap

end Naturality

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {a : ι → HahnSeries ℝ κ}

/-! ### `L(a)` as a field of rational functions -/

section RationalFunctions

/-- The inclusion `L → L(a)`. -/
noncomputable abbrev inclAdjoinTuple (L : IntermediateField k (HahnSeries ℝ κ)) (a : ι → HahnSeries ℝ κ) :
    L →+* adjoinTuple L a :=
  (IntermediateField.inclusion (le_adjoinTuple L a)).toRingHom

/-- The element `a_i` of `L(a)`. -/
noncomputable abbrev genAdjoinTuple (L : IntermediateField k (HahnSeries ℝ κ)) (a : ι → HahnSeries ℝ κ) (i : ι) :
    adjoinTuple L a :=
  ⟨a i, mem_adjoinTuple L a i⟩

/-- For a tuple `a` that is algebraically independent over `L`, the field `L(a)` is the field of rational functions over `L` in variables `T_i`, with `T_i ↦ a_i`. -/
noncomputable def adjoinTupleEquiv (hind : AlgebraicIndependent L a) :
    adjoinTuple L a ≃+* FractionRing (MvPolynomial ι L) :=
  have hmem : ∀ x, x ∈ adjoinTuple L a ↔ x ∈ IntermediateField.adjoin L (Set.range a) := by
    intro x
    rw [adjoinTuple, ← IntermediateField.restrictScalars_adjoin,
      IntermediateField.mem_restrictScalars]
  (show adjoinTuple L a ≃+* IntermediateField.adjoin L (Set.range a) from
    { toFun := fun x => ⟨x, (hmem x).1 x.2⟩
      invFun := fun x => ⟨x, (hmem x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }).trans hind.aevalEquivField.symm.toRingEquiv

/-- The rational function `P` read in `L(a)` is `P(a)`. -/
theorem coe_adjoinTupleEquiv_symm_algebraMap (hind : AlgebraicIndependent L a)
    (P : MvPolynomial ι L) :
    (((adjoinTupleEquiv hind).symm (algebraMap _ _ P) : adjoinTuple L a) : HahnSeries ℝ κ) =
      MvPolynomial.aeval a P :=
  hind.aevalEquivField_algebraMap_apply_coe P

/-- An element of `L(a)` that is `P(a)` is the rational function `P`. -/
theorem adjoinTupleEquiv_eq_algebraMap (hind : AlgebraicIndependent L a) {x : adjoinTuple L a}
    {P : MvPolynomial ι L} (hx : (x : HahnSeries ℝ κ) = MvPolynomial.aeval a P) :
    adjoinTupleEquiv hind x = algebraMap _ _ P := by
  have h : x = (adjoinTupleEquiv hind).symm (algebraMap _ _ P) :=
    Subtype.ext (hx.trans (coe_adjoinTupleEquiv_symm_algebraMap hind P).symm)
  rw [h, RingEquiv.apply_symm_apply]

/-- `f ∈ L` is the constant polynomial `f`. -/
theorem adjoinTupleEquiv_incl (hind : AlgebraicIndependent L a) (f : L) :
    adjoinTupleEquiv hind (inclAdjoinTuple L a f) =
      algebraMap _ _ (MvPolynomial.C f : MvPolynomial ι L) :=
  adjoinTupleEquiv_eq_algebraMap hind (by rw [MvPolynomial.aeval_C]; rfl)

/-- `a_i` is the variable `T_i`. -/
theorem adjoinTupleEquiv_gen (hind : AlgebraicIndependent L a) (i : ι) :
    adjoinTupleEquiv hind (genAdjoinTuple L a i) =
      algebraMap _ _ (MvPolynomial.X i : MvPolynomial ι L) :=
  adjoinTupleEquiv_eq_algebraMap hind (by rw [MvPolynomial.aeval_X])

/-- Two ring maps on `L(a)`, for a tuple `a` that is algebraically independent over `L`, are equal if they agree on `L` and on each `a_i`. -/
theorem ringHom_ext_adjoinTuple (hind : AlgebraicIndependent L a) {T : Type*} [Semiring T]
    {γ₁ γ₂ : adjoinTuple L a →+* T}
    (hL : ∀ f : L, γ₁ (inclAdjoinTuple L a f) = γ₂ (inclAdjoinTuple L a f))
    (ha : ∀ i, γ₁ (genAdjoinTuple L a i) = γ₂ (genAdjoinTuple L a i)) : γ₁ = γ₂ := by
  set Φ := adjoinTupleEquiv hind
  have h : γ₁.comp Φ.symm.toRingHom = γ₂.comp Φ.symm.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι L)) ?_
    refine MvPolynomial.ringHom_ext (fun f => ?_) (fun i => ?_)
    · have := hL f
      rwa [← Φ.symm_apply_apply (inclAdjoinTuple L a f), adjoinTupleEquiv_incl] at this
    · have := ha i
      rwa [← Φ.symm_apply_apply (genAdjoinTuple L a i), adjoinTupleEquiv_gen] at this
  ext x
  simpa using congrArg (fun γ => γ (Φ x)) h

end RationalFunctions

/-! ### Extension to `L(a)` fixing `a` of a map with constant term the identity -/

section MapExtension

variable (α : L →+* PowerSeries L) (hα : ∀ f, PowerSeries.constantCoeff (α f) = f)
  (hind : AlgebraicIndependent L a)

/-- The map `P ↦ P^α(a)` of `L[T]` into `L(a)⟦X⟧`: `α` on the coefficients, and `T_i ↦ a_i`. -/
noncomputable def tuplePolyExtension : MvPolynomial ι L →+* PowerSeries (adjoinTuple L a) :=
  MvPolynomial.eval₂Hom ((PowerSeries.map (inclAdjoinTuple L a)).comp α)
    fun i => PowerSeries.C (genAdjoinTuple L a i)

include hα in
/-- The constant term of `P^α(a)` is `P(a)`. -/
theorem constantCoeff_tuplePolyExtension (P : MvPolynomial ι L) :
    PowerSeries.constantCoeff (tuplePolyExtension α (a := a) P) =
      (adjoinTupleEquiv hind).symm (algebraMap _ _ P) := by
  have : (PowerSeries.constantCoeff).comp (tuplePolyExtension α (a := a)) =
      (adjoinTupleEquiv hind).symm.toRingHom.comp (algebraMap _ _) := by
    refine MvPolynomial.ringHom_ext (fun f => ?_) (fun i => ?_)
    · have h := (adjoinTupleEquiv hind).symm_apply_apply (inclAdjoinTuple L a f)
      rw [adjoinTupleEquiv_incl] at h
      simp only [RingHom.comp_apply, tuplePolyExtension, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact congrArg (inclAdjoinTuple L a) (hα f)
    · have h := (adjoinTupleEquiv hind).symm_apply_apply (genAdjoinTuple L a i)
      rw [adjoinTupleEquiv_gen] at h
      simp only [RingHom.comp_apply, tuplePolyExtension, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h,
        PowerSeries.constantCoeff_C]
  exact congrArg (fun γ => γ P) this

/-- The extension `α' : L(a) → L(a)⟦X⟧` of `α` that fixes `a`, for a ring map `α : L → L⟦X⟧` with constant term the identity: a nonzero polynomial `P` goes to a power series with constant term `P(a) ≠ 0`, a unit, so `P ↦ P^α(a)` extends to the field of fractions. -/
noncomputable def extendTupleHom : adjoinTuple L a →+* PowerSeries (adjoinTuple L a) :=
  (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι L))
    (S := FractionRing (MvPolynomial ι L)) (g := tuplePolyExtension α (a := a)) fun P => by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_tuplePolyExtension α hα hind,
        isUnit_iff_ne_zero, ne_eq, RingEquiv.map_eq_zero_iff]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors P.2).comp
      (adjoinTupleEquiv hind).toRingHom

theorem extendTupleHom_eq_tuplePolyExtension {x : adjoinTuple L a} {P : MvPolynomial ι L}
    (hx : (x : HahnSeries ℝ κ) = MvPolynomial.aeval a P) :
    extendTupleHom α hα hind x = tuplePolyExtension α P := by
  rw [extendTupleHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    adjoinTupleEquiv_eq_algebraMap hind hx, IsLocalization.lift_eq]

/-- On `L`, the extension is `α`. -/
theorem extendTupleHom_incl (f : L) :
    extendTupleHom α hα hind (inclAdjoinTuple L a f) =
      PowerSeries.map (inclAdjoinTuple L a) (α f) := by
  rw [extendTupleHom_eq_tuplePolyExtension α hα hind (P := MvPolynomial.C f)
    (by rw [MvPolynomial.aeval_C]; rfl)]
  simp [tuplePolyExtension]

/-- The extension fixes each `a_i`. -/
theorem extendTupleHom_gen (i : ι) :
    extendTupleHom α hα hind (genAdjoinTuple L a i) = PowerSeries.C (genAdjoinTuple L a i) := by
  rw [extendTupleHom_eq_tuplePolyExtension α hα hind (P := MvPolynomial.X i)
    (by rw [MvPolynomial.aeval_X])]
  simp [tuplePolyExtension]

/-- The constant term of the extension is the identity. -/
theorem constantCoeff_extendTupleHom (x : adjoinTuple L a) :
    PowerSeries.constantCoeff (extendTupleHom α hα hind x) = x := by
  have : (PowerSeries.constantCoeff).comp (extendTupleHom α hα hind) = RingHom.id _ := by
    refine ringHom_ext_adjoinTuple hind (fun f => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, extendTupleHom_incl, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα]
      rfl
    · rw [RingHom.comp_apply, extendTupleHom_gen, PowerSeries.constantCoeff_C]
      rfl
  exact congrArg (fun γ => γ x) this

/-- The extension of `α` agrees with `α` on `L`, coefficient by coefficient. -/
theorem seriesCoeff_extendTupleHom {f : HahnSeries ℝ κ} (hf : f ∈ L) (e : ℕ) :
    seriesCoeff (adjoinTuple L a) (extendTupleHom α hα hind) e f = seriesCoeff L α e f := by
  have h : ofAmbient (adjoinTuple L a) f = inclAdjoinTuple L a ⟨f, hf⟩ :=
    ofAmbient_of_mem (le_adjoinTuple L a hf)
  rw [seriesCoeff, seriesCoeff, h, ofAmbient_of_mem hf, extendTupleHom_incl, PowerSeries.coeff_map]
  rfl

/-- The extension fixes each `a_i`, read in `Ω`. -/
theorem extendTupleHom_fix (i : ι) :
    extendTupleHom α hα hind (ofAmbient _ (a i)) = PowerSeries.C (ofAmbient _ (a i)) := by
  rw [ofAmbient_of_mem (mem_adjoinTuple L a i)]
  exact extendTupleHom_gen α hα hind i

end MapExtension

namespace FormalFlow

/-! ### Extension of a formal flow to `L(a)` fixing `a` -/

section Extension

variable (F : FormalFlow L) (hind : AlgebraicIndependent L a)

/-- The extension of `α` to `L(a)` that fixes `a`, as a `k`-algebra map. -/
noncomputable def extensionAlgHom : adjoinTuple L a →ₐ[k] PowerSeries (adjoinTuple L a) where
  toRingHom := extendTupleHom F.toAlgHom.toRingHom F.constantCoeff_eq hind
  commutes' r := by
    have h : algebraMap k (adjoinTuple L a) r = inclAdjoinTuple L a (algebraMap k L r) :=
      ((IntermediateField.inclusion (le_adjoinTuple L a)).commutes r).symm
    change extendTupleHom F.toAlgHom.toRingHom F.constantCoeff_eq hind
      (algebraMap k (adjoinTuple L a) r) = _
    rw [h, extendTupleHom_incl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, PowerSeries.map_C, ← h]

/-- The law of the extension on `L`: the law of `α`, moved along the inclusion. -/
theorem hasLaw_extension :
    HasseSchmidtMap.HasLaw ⟨(F.extensionAlgHom hind).toRingHom, constantCoeff_extendTupleHom _ F.constantCoeff_eq hind⟩
      (inclAdjoinTuple L a F.lawConst) := by
  set θ' : HasseSchmidtMap (adjoinTuple L a) :=
    ⟨(F.extensionAlgHom hind).toRingHom, constantCoeff_extendTupleHom _ F.constantCoeff_eq hind⟩
  have hS := HasseSchmidtMap.hasSubst_law (inclAdjoinTuple L a F.lawConst)
  have h : (extendCoeffwise θ'.toRingHom).comp θ'.toRingHom =
      (substAlgHom hS).toRingHom.comp θ'.toRingHom := by
    refine ringHom_ext_adjoinTuple hind (fun f => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coe_substAlgHom]
      exact F.hasLaw.map_apply (θ' := θ') (φ := inclAdjoinTuple L a)
        (fun r => extendTupleHom_incl F.toAlgHom.toRingHom F.constantCoeff_eq hind r) f
    · have hC : θ'.toRingHom (genAdjoinTuple L a i) = C (genAdjoinTuple L a i) :=
        extendTupleHom_gen _ F.constantCoeff_eq hind i
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coe_substAlgHom, hC, extendCoeffwise_C hC, subst_C]
  intro g
  have := congrArg (fun γ => γ g) h
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    using this

/-- **The extension of a formal flow to `L(a)` fixing `a`.** For a tuple `a` that is algebraically independent over `L`, the formal flow of `L(a)` that agrees with `F` on `L` and fixes each `a_i`, with the cap and the law constant of `F`. -/
noncomputable def extendTuple : FormalFlow (adjoinTuple L a) where
  toAlgHom := F.extensionAlgHom hind
  constantCoeff_eq := constantCoeff_extendTupleHom _ F.constantCoeff_eq hind
  cap := F.cap
  cap_pos := F.cap_pos
  cap_lt_one := F.cap_lt_one
  lawConst := inclAdjoinTuple L a F.lawConst
  absVal_lawConst_le_one := F.absVal_lawConst_le_one
  map_lawConst := by
    change extendTupleHom F.toAlgHom.toRingHom F.constantCoeff_eq hind _ = _
    rw [extendTupleHom_incl]
    change PowerSeries.map _ (F.toAlgHom F.lawConst) = _
    rw [F.map_lawConst, PowerSeries.map_C]
  hasLaw := F.hasLaw_extension hind

/-- The extension keeps a law constant in `k`. -/
theorem lawConst_extendTuple_eq {x : k} (hx : F.lawConst = algebraMap k L x) :
    (F.extendTuple hind).lawConst = algebraMap k (adjoinTuple L a) x :=
  (congrArg (inclAdjoinTuple L a) hx).trans
    ((IntermediateField.inclusion (le_adjoinTuple L a)).commutes x)

/-- The extension of `α` agrees with `α` on `L`, coefficient by coefficient. -/
theorem seriesCoeff_extendTuple {f : HahnSeries ℝ κ} (hf : f ∈ L) (e : ℕ) :
    seriesCoeff (adjoinTuple L a) (F.extendTuple hind).toAlgHom e f =
      seriesCoeff L F.toAlgHom e f :=
  seriesCoeff_extendTupleHom F.toAlgHom.toRingHom F.constantCoeff_eq hind hf e

/-- The extension fixes each `a_i`. -/
theorem extendTuple_fix (i : ι) :
    (F.extendTuple hind).toAlgHom (ofAmbient _ (a i)) = PowerSeries.C (ofAmbient _ (a i)) :=
  extendTupleHom_fix F.toAlgHom.toRingHom F.constantCoeff_eq hind i

/-- The extension extends `F`. -/
theorem extendsTo_extendTuple : F.ExtendsTo (F.extendTuple hind) :=
  ⟨le_adjoinTuple L a, rfl, fun _ hf e => F.seriesCoeff_extendTuple hind hf e⟩

/-- **Uniqueness of the extension.** A ring map `L(a) → L(a)⟦X⟧` that agrees with `α` on `L`, coefficient by coefficient, and fixes each `a_i` is the extension. -/
theorem eq_extendTuple {β : adjoinTuple L a →+* PowerSeries (adjoinTuple L a)}
    (hext : ∀ f ∈ L, ∀ e, seriesCoeff (adjoinTuple L a) β e f = seriesCoeff L F.toAlgHom e f)
    (hfix : ∀ i, β (ofAmbient _ (a i)) = PowerSeries.C (ofAmbient _ (a i))) :
    β = (F.extendTuple hind).toAlgHom.toRingHom := by
  refine ringHom_ext_adjoinTuple hind (fun f => ?_) (fun i => ?_)
  · refine PowerSeries.ext fun e => Subtype.ext ?_
    have h := (hext f f.2 e).trans (F.seriesCoeff_extendTuple hind f.2 e).symm
    rwa [seriesCoeff, seriesCoeff, ofAmbient_of_mem (le_adjoinTuple L a f.2)] at h
  · have h := (hfix i).trans (F.extendTuple_fix hind i).symm
    rwa [ofAmbient_of_mem (mem_adjoinTuple L a i)] at h

include hind in
/-- **Existence and uniqueness of the extension.** For a tuple `a` that is algebraically independent over `L`, exactly one ring map `α' : L(a) → L(a)⟦X⟧` agrees with `α` on `L` and fixes each `a_i`, as Statement C uses it. -/
theorem existsUnique_extension :
    ∃! β : adjoinTuple L a →+* PowerSeries (adjoinTuple L a),
      (∀ f ∈ L, ∀ e, seriesCoeff (adjoinTuple L a) β e f = seriesCoeff L F.toAlgHom e f) ∧
      ∀ i, β (ofAmbient _ (a i)) = PowerSeries.C (ofAmbient _ (a i)) :=
  ⟨(F.extendTuple hind).toAlgHom.toRingHom,
    ⟨fun _ hf e => F.seriesCoeff_extendTuple hind hf e, F.extendTuple_fix hind⟩,
    fun _ h => F.eq_extendTuple hind h.1 h.2⟩

variable {c : ι → ℝ≥0}

/-- **The radius of the extension** (Lemma 21.1.8(a) for formal flows). Along a Gauss tuple of positive radii over `L`, the extension has the radius of `F`. -/
theorem radius_extendTuple (hu : IsGaussTuple L a c) (hc : ∀ i, 0 < c i) :
    (F.extendTuple (hu.algebraicIndependent hc)).radius = F.radius :=
  radius_eq_of_extendsTo_adjoinTuple hu (F.extendsTo_extendTuple _) (F.extendTuple_fix _)

/-- Along a Gauss tuple of positive radii over `L`, the extension is tight wherever `F` is. -/
theorem isTightAt_extendTuple (hu : IsGaussTuple L a c) (hc : ∀ i, 0 < c i) {ρ : ℝ≥0}
    (ht : IsTightAt L F.toAlgHom ρ) :
    IsTightAt (adjoinTuple L a) (F.extendTuple (hu.algebraicIndependent hc)).toAlgHom ρ :=
  isTightAt_of_extendsTo_adjoinTuple hu (F.extendsTo_extendTuple _) (F.extendTuple_fix _) ht

end Extension

/-! ### Transport along isometric isomorphisms -/

section Transport

variable {L' : IntermediateField k (HahnSeries ℝ κ)} (F : FormalFlow L) (Q : L ≃ₐ[k] L')
  (hQ : ∀ f : L, absVal ((Q f : L') : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ))

/-- The map `Q α Q⁻¹` of `L'`, with `Q` applied to the coefficients. -/
noncomputable def transportAlgHom : L' →ₐ[k] PowerSeries L' where
  toRingHom := (PowerSeries.map (Q : L →+* L')).comp (F.toAlgHom.toRingHom.comp
    (Q.symm : L' →+* L))
  commutes' r := by
    change PowerSeries.map (Q : L →+* L') (F.toAlgHom (Q.symm (algebraMap k L' r))) = _
    rw [AlgEquiv.commutes, AlgHom.commutes, PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply, PowerSeries.map_C]
    exact congrArg PowerSeries.C (Q.commutes r)

theorem transportAlgHom_apply (f : L) :
    F.transportAlgHom Q (Q f) = PowerSeries.map (Q : L →+* L') (F.toAlgHom f) := by
  simp [transportAlgHom]

theorem constantCoeff_transportAlgHom (f : L') :
    PowerSeries.constantCoeff (F.transportAlgHom Q f) = f := by
  obtain ⟨f, rfl⟩ := Q.surjective f
  rw [transportAlgHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, F.constantCoeff_eq]
  rfl

/-- **Transport of a formal flow** along an isometric isomorphism `Q : L → L'` over `k`: the flow `Q α Q⁻¹` of `L'`, with the cap of `F` and law constant `Q(c)`. -/
noncomputable def transport : FormalFlow L' where
  toAlgHom := F.transportAlgHom Q
  constantCoeff_eq := F.constantCoeff_transportAlgHom Q
  cap := F.cap
  cap_pos := F.cap_pos
  cap_lt_one := F.cap_lt_one
  lawConst := Q F.lawConst
  absVal_lawConst_le_one := (hQ F.lawConst).trans_le F.absVal_lawConst_le_one
  map_lawConst := by rw [transportAlgHom_apply, F.map_lawConst, PowerSeries.map_C]; rfl
  hasLaw g := by
    obtain ⟨f, rfl⟩ := Q.surjective g
    exact F.hasLaw.map_apply (θ' := ⟨(F.transportAlgHom Q).toRingHom,
      F.constantCoeff_transportAlgHom Q⟩) (φ := (Q : L →+* L')) (fun r => F.transportAlgHom_apply Q r) f

/-- The transported flow is a pushforward of `F` along `Q`. -/
theorem isPushforward_transport : F.IsPushforward (Q : L →ₐ[k] L') (F.transport Q hQ) where
  cap_eq := rfl
  coeff_map f e := by
    change PowerSeries.coeff e (F.transportAlgHom Q (Q f)) = _
    rw [transportAlgHom_apply, PowerSeries.coeff_map]
    rfl

/-- The transported flow has the radius of `F`. -/
theorem radius_transport : (F.transport Q hQ).radius = F.radius :=
  (F.isPushforward_transport Q hQ).radius_eq hQ Q.surjective

/-- The transported flow is tight exactly where `F` is. -/
theorem isTightAt_transport_iff {ρ : ℝ≥0} :
    IsTightAt L' (F.transport Q hQ).toAlgHom ρ ↔ IsTightAt L F.toAlgHom ρ :=
  (F.isPushforward_transport Q hQ).isTightAt_iff hQ Q.surjective

end Transport

end FormalFlow

end Charts

end Singularity
