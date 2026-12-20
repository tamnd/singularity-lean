/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationAlongSeparable
import Singularity.Algebra.SeparableUpdateRoot
import Singularity.Flows.Proof.Polydisc.LinearIndependence
import Singularity.Flows.Proof.Wound.FibreHomogeneity
import Singularity.Flows.Proof.Wound.HomogeneousPderiv
import Singularity.Flows.Proof.Wound.LinearPartUpdate
import Singularity.Flows.Proof.Wound.PowVarDecomposition
import Singularity.Flows.Proof.Wound.PowVarExpansion
import Singularity.Flows.Proof.Wound.PowVarLinearPart
import Singularity.Flows.Proof.Wound.PthPowerNormalForm

/-!
# Extending a universal fibre along a `p`-th root

This file is part of item R-W of the plan for Statement F (issue #1434). Let `(P, w)` be a large
valued field of characteristic `p`, let `Ψ` be a universal fibre of `M` over `B` for `η ∘ ι` with
separating basis `y`, and let `z ^ p = ι(f)` where `ι(M)` and `z` generate `M'` and some
`k`-derivation of `M` vanishes on `B` but not at `f`. Then
`Singularity.Model.IsUniversalFibre.exists_extend_of_pow_eq` gives a universal fibre `Ψ'` of `M'`
over the image of `B` for `η`, with a separating basis `y'` (the family `ι(y)` with one entry
replaced by `z`), and an integral substitution `c` without constant terms such that
`Ψ'(ι h) = c^*(Ψ h)` and every coefficient of a series is dominated by a coefficient of its image
under `c^*`.

Three steps are stated on their own:

* `Singularity.exists_gradientCoords_ne_zero`: a derivation which vanishes on `B` and not at `f`
  forces a nonzero gradient coordinate of `f`;
* `Singularity.algebraicIndependent_update_of_gradientCoords_ne_zero`: replacing `y_a` by `f`
  keeps algebraic independence when the gradient coordinate of `f` at `a` is nonzero;
* `Singularity.Model.IsContractiveFibre.comp_map`: a contractive fibre over the image of `B`
  restricts along `ι` to a contractive fibre over `B`.

## Proof

Write `F = Ψ(f)` and pick `i` with `|coeff_{X_i} F|` largest. This coefficient is nonzero, and by
homogeneity of `Ψ` it bounds the partial derivatives of `F`, so the normal form gives `c₁`, `d`
and `G` with `c₁^* F = r^p X_i + G^p`. With `c = c₁(X_i^p)` the series `G' = r X_i + G(X_i^p)`
satisfies `G'^p = c^* F`. As `z` is not in `ι(M)`, the map `Ψ ∘ c^*` extends to `Ψ'` with
`Ψ'(z) = G'`. The coefficient of `X_i` in `Ψ'(z)` is `r ≠ 0`, which makes the linear part of `Ψ'`
at `y'` invertible. A contractive fibre `Ψ''` over the image of `B` restricts to `M`, factors
there through `Ψ` by some `τ₀`, and the `p`-th root lemma lifts `τ₀` to `t` with `t^* G' = Ψ''(z)`;
two ring maps that agree on `ι(M)` and at `z` are equal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal IntermediateField
open scoped Matrix

universe u

namespace Singularity

section Gradient

variable {k M P : Type*} [Field k] [Field M] [Field P] [Algebra k M] {m : ℕ}

/-- Let the `δ l` be derivations along `φ` with invertible matrix `(δ_l(y_b))`, vanishing on `B`,
with `M` separable over `B(y)`. If a `k`-derivation `D` of `M` vanishes on `B` but not at `f`,
then some gradient coordinate of `f` is nonzero. -/
theorem exists_gradientCoords_ne_zero {φ : M →+* P} {B : IntermediateField k M}
    {y : Fin m → M} {δ : Fin m → M → P} (hsep : Algebra.IsSeparable (adjoin B (Set.range y)) M)
    (hδ : ∀ l, IsDerivationAlong φ ⊤ (δ l)) (hδB : ∀ l, ∀ b ∈ B, δ l b = 0)
    (hA : (derivMatrix y δ).det ≠ 0) {D : Derivation k M M} (hDB : ∀ b ∈ B, D b = 0) {f : M}
    (hDf : D f ≠ 0) : ∃ a, gradientCoords y δ f a ≠ 0 := by
  have he : IsDerivationAlong φ ⊤ fun h => φ (D h) :=
    { map_add := fun x _ x' _ => by simp
      leibniz := fun x _ x' _ => by simp [Derivation.leibniz] }
  have hsum : φ (D f) = ∑ b, gradientCoords y δ f b * φ (D (y b)) :=
    IsDerivationAlong.eq_sum_gradientCoords_mul hsep hδ hδB hA (N := ⊤)
      (fun _ _ => Subfield.mem_top _) (fun _ => Subfield.mem_top _) he
      (fun b hb => by simp [hDB b hb]) (Subfield.mem_top f)
  have hne : ∑ b, gradientCoords y δ f b * φ (D (y b)) ≠ 0 := by
    rw [← hsum]
    exact (map_ne_zero φ).2 hDf
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨a, left_ne_zero_of_mul ha⟩

/-- Let `Φ` be constant on `B` with invertible linear part at `y`. If the gradient coordinate of
`f` at `a` is nonzero, the family `y` with `y_a` replaced by `f` is algebraically independent
over `B`: its linear part is the old one with row `a` replaced by a combination of the rows in
which row `a` has the coefficient `grad_a(f) ≠ 0`. -/
theorem algebraicIndependent_update_of_gradientCoords_ne_zero {B : IntermediateField k M}
    (Φ : M →+* MvPowerSeries (Fin m) P) (hΦB : ∀ b ∈ B, Φ b = C (constantCoeff (Φ b)))
    {y : Fin m → M} (hA : (derivMatrix y fun l h => coeff (Finsupp.single l 1) (Φ h)).det ≠ 0)
    {f : M} {a : Fin m}
    (ha : gradientCoords y (fun l h => coeff (Finsupp.single l 1) (Φ h)) f a ≠ 0) :
    AlgebraicIndependent B (Function.update y a f) := by
  refine Polydisc.algebraicIndependent_of_det_ne_zero Φ hΦB ?_
  have hrow : (fun l => coeff (Finsupp.single l 1) (Φ f)) =
      ∑ b, gradientCoords y (fun l h => coeff (Finsupp.single l 1) (Φ h)) f b •
        derivMatrix y (fun l h => coeff (Finsupp.single l 1) (Φ h)) b :=
    funext fun l => by simpa [Finset.sum_apply, derivMatrix] using sum_gradientCoords_mul_eq hA f l
  have hmat : (Matrix.of fun b l => coeff (Finsupp.single l 1) (Φ (Function.update y a f b))) =
      (derivMatrix y fun l h => coeff (Finsupp.single l 1) (Φ h)).updateRow a
        fun l => coeff (Finsupp.single l 1) (Φ f) := by
    ext b l
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [hb, derivMatrix]
  rw [hmat, hrow, Matrix.det_updateRow_sum, smul_eq_mul]
  exact mul_ne_zero ha hA

end Gradient

/-- In characteristic `p`, if `z ^ p = ι(f)` and a `k`-derivation of `M` is nonzero at `f`, then
`z` is not in the field range of `ι`. -/
theorem notMem_fieldRange_of_derivation_ne_zero {k M M' : Type*} [Field k] [Field M] [Field M']
    [Algebra k M] [Algebra k M'] {p : ℕ} [CharP M p] (ι : M →ₐ[k] M') {z : M'} {f : M}
    (hz : z ^ p = ι f) {D : Derivation k M M} (hDf : D f ≠ 0) : z ∉ ι.fieldRange := by
  intro hmem
  obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hmem
  have hg : g ^ p = f := (ι : M →+* M').injective (by rw [map_pow]; exact hz)
  refine hDf ?_
  rw [← hg, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

namespace Model

open Polydisc

variable {k M M' P : Type u} [Field k] [Field M] [Field M'] [Field P] [Algebra k M]
  [Algebra k M'] [Algebra k P] {w : Valuation P ℝ≥0} {m : ℕ}

/-- A contractive fibre over the image of `B` under `ι` restricts along `ι` to a contractive
fibre over `B`. -/
theorem IsContractiveFibre.comp_map {Q : Type u} [Field Q] [Algebra k Q]
    {w' : Valuation Q ℝ≥0} {σ : Type*} {ι : M →ₐ[k] M'} {B : IntermediateField k M}
    {η : M' →ₐ[k] Q} {Ψ : M' →ₐ[k] MvPowerSeries σ Q} (hΨ : IsContractiveFibre w' (B.map ι) η Ψ) :
    IsContractiveFibre w' B (η.comp ι) (Ψ.comp ι) where
  constantCoeff_eq h := hΨ.constantCoeff_eq (ι h)
  valuation_coeff_le h := hΨ.valuation_coeff_le (ι h)
  eq_C h hh := hΨ.eq_C (ι h) ((IntermediateField.mem_map B).2 ⟨h, hh, rfl⟩)

variable {p : ℕ} [Fact p.Prime] [CharP P p]

/-- **Extending a universal fibre along a `p`-th root.** Let `(P, w)` be large, `Ψ` a universal
fibre of `M` over `B` for `η ∘ ι` with `M` separable over `B(y)`, and `z ^ p = ι(f)` where `ι(M)`
and `z` generate `M'` and a `k`-derivation `D` of `M` vanishes on `B` but not at `f`. Then there
are a separating basis `y'` of `M'` over the image of `B`, a universal fibre `Ψ'` over it for `η`,
and an integral substitution `c` without constant terms with `Ψ'(ι h) = c^*(Ψ h)`, such that
every coefficient of a series is dominated by some coefficient of its image under `c^*`. -/
theorem IsUniversalFibre.exists_extend_of_pow_eq (hP : IsLargeValuedField k w)
    {ι : M →ₐ[k] M'} {B : IntermediateField k M} {y : Fin m → M} {η : M' →ₐ[k] P}
    {Ψ : M →ₐ[k] MvPowerSeries (Fin m) P} (hsep : Algebra.IsSeparable (adjoin B (Set.range y)) M)
    (hΨ : IsUniversalFibre w B (η.comp ι) y Ψ) {z : M'} {f : M} (hz : z ^ p = ι f)
    (htop : ι.fieldRange ⊔ k⟮z⟯ = ⊤) {D : Derivation k M M} (hDB : ∀ b ∈ B, D b = 0)
    (hDf : D f ≠ 0) :
    ∃ (y' : Fin m → M') (Ψ' : M' →ₐ[k] MvPowerSeries (Fin m) P)
      (c : Fin m → MvPowerSeries (Fin m) P),
      AlgebraicIndependent (B.map ι) y' ∧
      Algebra.IsSeparable (adjoin (B.map ι) (Set.range y')) M' ∧
      IsUniversalFibre w (B.map ι) η y' Ψ' ∧
      (∀ l, constantCoeff (c l) = 0 ∧ HasIntegralCoeffs w (c l)) ∧
      (∀ h, Ψ' (ι h) = subst c (Ψ h)) ∧
      ∀ (g : MvPowerSeries (Fin m) P) (e : Fin m →₀ ℕ),
        ∃ e', w (coeff e g) ≤ w (coeff e' (subst c g)) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : IsAlgClosed P := hP.isAlgClosed
  have : CharP M p := (RingHom.charP_iff_charP ((η.comp ι : M →ₐ[k] P) : M →+* P) p).2 ‹_›
  have : CharP M' p := (RingHom.charP_iff_charP (η : M' →+* P) p).2 ‹_›
  have : CharP (MvPowerSeries (Fin m) P) p :=
    charP_of_injective_algebraMap (algebraMap P (MvPowerSeries (Fin m) P)).injective p
  have hcon := hΨ.isContractiveFibre
  have hδB : ∀ l, ∀ b ∈ B, coeff (Finsupp.single l 1) (Ψ b) = 0 := fun l b hb => by
    simp [hcon.eq_C b hb, coeff_C, Finsupp.single_eq_zero]
  obtain ⟨a, ha⟩ := exists_gradientCoords_ne_zero
    (φ := RingHom.comp constantCoeff (Ψ : M →+* MvPowerSeries (Fin m) P))
    (δ := fun l h => coeff (Finsupp.single l 1) (Ψ h)) hsep
    (fun l => isDerivationAlong_coeff_single _ l) hδB hΨ.det_ne_zero hDB hDf
  -- the largest linear coefficient of `F = Ψ f`
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun l => w (coeff (Finsupp.single l 1) (Ψ f))) ⟨a, Finset.mem_univ a⟩
  have hFi : coeff (Finsupp.single i 1) (Ψ f) ≠ 0 := by
    intro h0
    refine ha ?_
    have hv : (fun l => coeff (Finsupp.single l 1) (Ψ f)) = 0 :=
      funext fun l => by simpa [h0] using hi l (Finset.mem_univ l)
    simp only [gradientCoords, hv, Matrix.mulVec_zero, Pi.zero_apply]
  have hd := valuation_coeff_pderiv_le_of_comp_eq_map (p := p) hP (hcon.valuation_coeff_le f)
    (c := w (coeff (Finsupp.single i 1) (Ψ f))) (fun l => hi l (Finset.mem_univ l))
    fun b hb => by
      obtain ⟨g, τ, -, hg, -, hτ, hτb, hcomp, -, -⟩ := hΨ.exists_recentre (p := p) hP hb
      exact ⟨g, τ, hg, hτ, hτb, hcomp f⟩
  -- the normal form `c₁^* F = r^p X_i + G^p` and the substitution `c = c₁(X_i^p)`
  obtain ⟨c₁, d, hc₁0, hc₁, hd0, hdi, -, hdc, hdet, G, -, hnf⟩ :=
    LineFlows.exists_subst_eq_C_mul_X_add_pow (p := p) w hFi hd (hcon.valuation_coeff_le f)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (coeff (Finsupp.single i 1) (Ψ f))
    (Nat.pos_of_ne_zero hp0)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hFi (by rw [← hr, zero_pow hp0])
  have hnf' : subst c₁ (Ψ f) = r ^ p • X i + G ^ p := by rw [hnf, ← hr, smul_eq_C_mul]
  have hc0 : ∀ l, constantCoeff (subst (powVarSubst (R := P) p i) (c₁ l)) = 0 := fun l =>
    constantCoeff_subst_powVarSubst hp0 (hc₁0 l)
  have hcI : ∀ l, HasIntegralCoeffs w (subst (powVarSubst (R := P) p i) (c₁ l)) := fun l =>
    hasIntegralCoeffs_subst_powVarSubst hp0 (hc₁ l)
  have hcS : HasSubst fun l => subst (powVarSubst (R := P) p i) (c₁ l) :=
    hasSubst_of_constantCoeff_zero hc0
  have hpvs := hasSubst_powVarSubst (R := P) (i := i) hp0
  have hGp : (r • X i + subst (powVarSubst (R := P) p i) G) ^ p =
      subst (fun l => subst (powVarSubst (R := P) p i) (c₁ l)) (Ψ f) := by
    rw [subst_powVarSubst_comp hp0 hc₁0, hnf', ← coe_substAlgHom (R := P) hpvs, map_add,
      map_smul, map_pow, coe_substAlgHom, subst_X hpvs, powVarSubst_self, add_pow_char,
      smul_pow]
  -- the extension `Ψ'` with `Ψ'(z) = G'`
  obtain ⟨Ψ', hΨ'ι, hΨ'z⟩ := AlgHom.exists_extend_of_pow_eq p ι hz
    (notMem_fieldRange_of_derivation_ne_zero ι hz hDf) htop
    (((substAlgHom (R := P) hcS).restrictScalars k).comp Ψ) _
    (hGp.trans (substAlgHom_apply hcS (Ψ f)).symm)
  have hΨ'c : ∀ h, Ψ' (ι h) = subst (fun l => subst (powVarSubst (R := P) p i) (c₁ l)) (Ψ h) :=
    fun h => (hΨ'ι h).trans (substAlgHom_apply hcS (Ψ h))
  have hcon' := hcon.map_of_pow_eq hc0 hcI hz htop hΨ'c
  have hzi : coeff (Finsupp.single i 1) (Ψ' z) ≠ 0 := by
    rw [hΨ'z, map_add, coeff_subst_powVarSubst_of_forall_ne hp0 G
      fun J => stretchExp_ne_single_self (Fact.out : p.Prime).one_lt J, add_zero]
    simpa [coeff_X] using hr0
  have hker : ∀ u : Fin m → P, (Matrix.of fun a b => coeff (Finsupp.single b 1)
      (subst (powVarSubst (R := P) p i) (c₁ a))) *ᵥ u = 0 → ∀ l, l ≠ i → u l = 0 :=
    fun u hu l hl => eq_zero_of_mulVec_linearPart_subst_powVarSubst (Fact.out : p.Prime).two_le
      (show (linearCoeffMatrix c₁).det ≠ 0 by rw [hdet]; exact one_ne_zero) hu hl
  have het := det_linearPart_update_ne_zero ι hsep (Ψ : M →+* MvPowerSeries (Fin m) P)
    (fun b hb => ⟨_, hcon.eq_C b hb⟩) hΨ.det_ne_zero ha hz hc0 hker
    (Ψ' : M' →+* MvPowerSeries (Fin m) P) hΨ'c hzi
  -- universality of `Ψ'`
  have huniv : IsUniversalFibre w (B.map ι) η (Function.update (fun b => ι (y b)) a z) Ψ' := by
    refine ⟨hcon', het, ?_⟩
    intro Q _ _ w' iQ hiQ m' Ψ'' hΨ''
    have : CharP Q p := (RingHom.charP_iff_charP (iQ : P →+* Q) p).1 ‹_›
    obtain ⟨τ₀, hτ₀, hτ₀Ψ⟩ := hΨ.factor Q w' iQ hiQ m' (Ψ''.comp ι)
      (by rw [← AlgHom.comp_assoc]; exact hΨ''.comp_map)
    have hW : Ψ'' z ^ p = subst τ₀ (MvPowerSeries.map (iQ : P →+* Q) (Ψ f)) := by
      rw [← hτ₀Ψ f, AlgHom.comp_apply, ← hz, map_pow]
    obtain ⟨t, ht0, ht, htc, htz⟩ := exists_subst_eq_of_pow_eq_subst_map (iQ : P →+* Q) hiQ i
      hd0 hdi hc₁0 hdc hr0 hnf' (fun l => (hτ₀ l).1) (fun l => (hτ₀ l).2) hW
    have htS : HasSubst t := hasSubst_of_constantCoeff_zero ht0
    have hmS : HasSubst fun l =>
        MvPowerSeries.map (iQ : P →+* Q) (subst (powVarSubst (R := P) p i) (c₁ l)) :=
      hasSubst_of_constantCoeff_zero fun l => by rw [constantCoeff_map, hc0 l, map_zero]
    have hext : (Ψ'' : M' →+* MvPowerSeries (Fin m') Q) =
        (substAlgHom (R := Q) htS).toRingHom.comp ((MvPowerSeries.map (iQ : P →+* Q)).comp
          (Ψ' : M' →+* MvPowerSeries (Fin m) P)) := by
      refine AlgHom.ringHom_ext_of_pow_eq p ι hz htop (fun b => ?_) ?_
      · change Ψ'' (ι b) = substAlgHom (R := Q) htS (MvPowerSeries.map (iQ : P →+* Q) (Ψ' (ι b)))
        rw [substAlgHom_apply, hΨ'c, map_subst hcS, subst_comp_subst_apply hmS htS,
          show (fun s => subst t (MvPowerSeries.map (iQ : P →+* Q)
            (subst (powVarSubst (R := P) p i) (c₁ s)))) = τ₀ from funext htc]
        exact hτ₀Ψ b
      · change Ψ'' z = substAlgHom (R := Q) htS (MvPowerSeries.map (iQ : P →+* Q) (Ψ' z))
        rw [substAlgHom_apply, hΨ'z, htz]
    refine ⟨t, fun l => ⟨ht0 l, ht l⟩, fun h => ?_⟩
    exact (RingHom.congr_fun hext h).trans
      (substAlgHom_apply htS (MvPowerSeries.map (iQ : P →+* Q) (Ψ' h)))
  -- the separating basis `y'`
  have hΨC : ∀ b ∈ B, (Ψ : M →+* MvPowerSeries (Fin m) P) b =
      C (constantCoeff ((Ψ : M →+* MvPowerSeries (Fin m) P) b)) := fun b hb => by
    simp [hcon.eq_C b hb]
  have hΨ'C : ∀ b ∈ B.map ι, (Ψ' : M' →+* MvPowerSeries (Fin m) P) b =
      C (constantCoeff ((Ψ' : M' →+* MvPowerSeries (Fin m) P) b)) := fun b hb => by
    simp [hcon'.eq_C b hb]
  have halg : Algebra.IsAlgebraic (adjoin B (Set.range (Function.update y a f))) M := by
    have := hsep
    exact isAlgebraic_adjoin_of_algebraicIndependent
      (algebraicIndependent_of_det_ne_zero _ hΨC (t := y) hΨ.det_ne_zero) inferInstance
      (algebraicIndependent_update_of_gradientCoords_ne_zero _ hΨC hΨ.det_ne_zero ha)
  have hφ : (η : M' →+* P).comp (ι : M →+* M') =
      RingHom.comp constantCoeff (Ψ : M →+* MvPowerSeries (Fin m) P) :=
    RingHom.ext fun h => (hcon.constantCoeff_eq h).symm
  have hsep' := isSeparable_adjoin_update_of_pow_eq ι (η : M' →+* P) hsep
    (δ := fun l h => coeff (Finsupp.single l 1) (Ψ h))
    (fun l => by rw [hφ]; exact isDerivationAlong_coeff_single _ l) hδB hΨ.det_ne_zero ha halg
    hz htop
  exact ⟨Function.update (fun b => ι (y b)) a z, Ψ',
    fun l => subst (powVarSubst (R := P) p i) (c₁ l),
    algebraicIndependent_of_det_ne_zero _ hΨ'C het, hsep', huniv, fun l => ⟨hc0 l, hcI l⟩,
    hΨ'c, fun g e => exists_valuation_coeff_le_subst_powVarSubst hp0 i hc₁0 hd0 hdi hdc g e⟩

end Model

end Singularity
