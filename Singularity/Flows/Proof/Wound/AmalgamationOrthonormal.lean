/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.EtaleDefs
import Singularity.Flows.Proof.Spectrum.Amalgamation
import Singularity.Flows.Proof.GaussField.CompletionBasis
import Singularity.Flows.Proof.GaussField.AlmostBasis
import Singularity.Flows.Proof.Level.Isometric.TaylorMap
import Singularity.Flows.Proof.Level.Isometric.TaylorDisplace
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis
import Singularity.Flows.Proof.PBasis.TaylorAdjoin
import Singularity.Flows.Proof.Tate.DivisionBound
import Singularity.Flows.Proof.NormField.IsometricClosure

/-!
# Amalgamation keeps an orthonormal `p`-basis

This file proves `Singularity.Wound.AmalgamationKeepsOrthonormal` (input ET3 of step ET of item
F33). Let `f : K → M` and `g : K → N` be isometric maps keeping an orthonormal `p`-basis `z` of
`K`. Then `M` and `N` embed isometrically in a complete field `S`, compatibly on `K`, in which the
image of `z` is still an orthonormal `p`-basis.

Valued fields amalgamate (`Singularity.Spectrum.valuedAmalgamation`), so `M` and `N` embed
isometrically in a complete algebraically closed field `Ω`, compatibly on `K`. The Taylor maps of
`M` and `N` along the images of `z`, followed by these embeddings, take values in the bounded
series over `Ω` in the variables `X_s`, and they are isometric for the sup norm. Since the images
of `z` are `p`-bases of `M` and of `N`, uniqueness of Taylor maps makes the two Taylor maps agree on
`K`. The bounded series embed isometrically in a complete field `H` in which the images of the
`X_s` form an orthonormal `p`-basis. The image of `z_s` there is `X_s + β_s^p` with `‖β_s‖ ≤ 1`,
and such a perturbation of an orthonormal `p`-basis is again an orthonormal `p`-basis.

## Main definitions

* `Singularity.Wound.boundedTaylor`: the Taylor map of a field with an orthonormal `p`-basis,
  followed by an isometric map to an ultrametric field, as a map to the bounded series.

## Main results

* `Singularity.Wound.isOrthonormalPBasis_add_pthPow`: adding `p`-th powers of elements of norm at
  most `1` keeps an orthonormal `p`-basis.
* `Singularity.Wound.exists_complete_algClosed_amalgamation`: valued fields over a common field
  embed isometrically in a complete algebraically closed field, compatibly on that field.
* `Singularity.Wound.amalgamationKeepsOrthonormal`: amalgamation keeps an orthonormal `p`-basis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity.Wound

open Polydisc GaussField

variable {p : ℕ} [hp : Fact p.Prime]

section Perturb

variable {H : Type*} [NormedField H] [IsUltrametricDist H] [CharP H p] {n : ℕ}

/-- **Perturbing an orthonormal `p`-basis by `p`-th powers.** If `e` is an orthonormal `p`-basis
for the norm valuation and `‖β_s‖ ≤ 1`, then `(e_s + β_s^p)` is an orthonormal `p`-basis. -/
theorem isOrthonormalPBasis_add_pthPow {e β : Fin n → H}
    (he : IsOrthonormalPBasis p (NormedField.valuation (K := H)) e) (hβ : ∀ s, ‖β s‖ ≤ 1) :
    IsOrthonormalPBasis p (NormedField.valuation (K := H)) fun s => e s + β s ^ p := by
  classical
  have : ExpChar H p := ExpChar.prime hp.out
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨he1, hesp, hebd⟩ := (PBasis.isOrthonormalPBasis_iff hp.out.one_lt).1 he
  refine (PBasis.isOrthonormalPBasis_iff hp.out.one_lt).2 ⟨fun s => ?_, fun x => ?_, fun a J => ?_⟩
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (he1 s) ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hβ s)
  · obtain ⟨c, hc⟩ := hesp x
    have key := sum_pow_mul_prod_add_pow (p := p) (fun s => e s + β s ^ p) (fun s => -β s) c
    refine ⟨fun K => ∑ I, binomialShift (fun s => -β s) I K * c I, hc.trans (Eq.trans ?_ key)⟩
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [neg_pow, neg_one_pow_char H p]
    ring
  · rw [sum_pow_mul_prod_add_pow]
    obtain ⟨K, hK⟩ := exists_norm_le_norm_sum_binomialShift hβ a
    exact (pow_le_pow_left₀ (norm_nonneg _) (hK J) p).trans
      (hebd (fun K => ∑ I, binomialShift β I K * a I) K)

end Perturb

section Taylor

variable {M Ω : Type*} [Field M] [CharP M p] [NormedField Ω] [IsUltrametricDist Ω]
  {vM : Valuation M ℝ≥0} {n : ℕ} {y : Fin n → M}

/-- The coefficients of the Taylor map followed by an isometric map have norm at most the value. -/
theorem norm_coeff_taylorMap_le_of_isometry (hy : IsOrthonormalPBasis p vM y) (ι : M →+* Ω)
    (hι : ∀ x, ‖ι x‖₊ = vM x) (x : M) (t : Fin n →₀ ℕ) :
    ‖coeff t (hy.isRingPBasis.taylorMap ι x)‖ ≤ vM x := by
  have hc : (NormedField.valuation (K := Ω)).comap ι = vM :=
    Valuation.ext fun x => by rw [Valuation.comap_apply, NormedField.valuation_apply, hι]
  have h := hy.isRingPBasis.valuation_coeff_taylorMap_le ι (v := NormedField.valuation (K := Ω))
    (by rw [hc]; exact hy) x t
  rw [NormedField.valuation_apply, NormedField.valuation_apply, hι] at h
  have h' := NNReal.coe_le_coe.2 h
  rwa [coe_nnnorm] at h'

/-- **The bounded Taylor map.** The Taylor map of `M` along the orthonormal `p`-basis `y`,
followed by an isometric map `ι : M → Ω`, as a map to the bounded series over `Ω`. -/
noncomputable def boundedTaylor (hy : IsOrthonormalPBasis p vM y) (ι : M →+* Ω)
    (hι : ∀ x, ‖ι x‖₊ = vM x) : M →+* boundedSeries Ω (Fin n) :=
  (hy.isRingPBasis.taylorMap ι).codRestrict (boundedSeries Ω (Fin n)) fun x =>
    isBoundedSeries_iff.2 ⟨vM x, norm_coeff_taylorMap_le_of_isometry hy ι hι x⟩

theorem coe_boundedTaylor (hy : IsOrthonormalPBasis p vM y) (ι : M →+* Ω)
    (hι : ∀ x, ‖ι x‖₊ = vM x) (x : M) :
    (boundedTaylor hy ι hι x : MvPowerSeries (Fin n) Ω) = hy.isRingPBasis.taylorMap ι x :=
  rfl

/-- The bounded Taylor map is isometric for the sup norm. -/
theorem supNorm_boundedTaylor (hy : IsOrthonormalPBasis p vM y) (ι : M →+* Ω)
    (hι : ∀ x, ‖ι x‖₊ = vM x) (x : M) :
    supNorm (boundedTaylor hy ι hι x : MvPowerSeries (Fin n) Ω) = vM x := by
  rw [coe_boundedTaylor]
  refine le_antisymm (supNorm_le (vM x).2 (norm_coeff_taylorMap_le_of_isometry hy ι hι x)) ?_
  have h0 : ‖coeff 0 (hy.isRingPBasis.taylorMap ι x)‖ = vM x := by
    rw [coeff_zero_eq_constantCoeff_apply, IsRingPBasis.constantCoeff_taylorMap, ← coe_nnnorm, hι]
  rw [← h0]
  exact norm_coeff_le_supNorm (isBoundedSeries_val (boundedTaylor hy ι hι x)) 0

/-- The bounded Taylor map sends `y_s` to `ι(y_s) + X_s`. -/
theorem boundedTaylor_coord (hy : IsOrthonormalPBasis p vM y) (ι : M →+* Ω)
    (hι : ∀ x, ‖ι x‖₊ = vM x) (s : Fin n) :
    boundedTaylor hy ι hι (y s) = boundedC (ι (y s)) + boundedX s :=
  Subtype.ext ((coe_boundedTaylor hy ι hι (y s)).trans (hy.isRingPBasis.taylorMap_coord ι s))

/-- **Agreement of bounded Taylor maps.** Let the orthonormal `p`-basis `z` of `K` map to
orthonormal `p`-bases of `M` and `N`, and let `ι₁ ∘ f = ι₂ ∘ g`. Then the bounded Taylor maps of
`M` and `N` agree on `K`. -/
theorem boundedTaylor_comp_eq [CharP Ω p] {K N : Type*} [Field K] [Field N] [CharP K p]
    [CharP N p] {vK : Valuation K ℝ≥0} {vN : Valuation N ℝ≥0} {z : Fin n → K} {f : K →+* M}
    {g : K →+* N} (hz : IsOrthonormalPBasis p vK z)
    (hfz : IsOrthonormalPBasis p vM fun s => f (z s))
    (hgz : IsOrthonormalPBasis p vN fun s => g (z s)) {ι₁ : M →+* Ω} {ι₂ : N →+* Ω}
    (hι₁ : ∀ x, ‖ι₁ x‖₊ = vM x) (hι₂ : ∀ x, ‖ι₂ x‖₊ = vN x) (h : ι₁.comp f = ι₂.comp g) :
    (boundedTaylor hfz ι₁ hι₁).comp f = (boundedTaylor hgz ι₂ hι₂).comp g := by
  refine RingHom.ext fun k => Subtype.ext ?_
  change hfz.isRingPBasis.taylorMap ι₁ (f k) = hgz.isRingPBasis.taylorMap ι₂ (g k)
  exact (hz.isRingPBasis.taylorMap_comp f hfz.isRingPBasis ι₁ k).trans
    ((congrArg (fun φ => hz.isRingPBasis.taylorMap φ k) h).trans
      (hz.isRingPBasis.taylorMap_comp g hgz.isRingPBasis ι₂ k).symm)

end Taylor

/-- **Complete algebraically closed amalgamation.** Two fields with `ℝ≥0`-valuations that pull
back to the same valuation on `K` embed isometrically in a complete algebraically closed
ultrametric field, compatibly on `K`. -/
theorem exists_complete_algClosed_amalgamation {K M N : Type u} [Field K] [Field M] [Field N]
    (vM : Valuation M ℝ≥0) (vN : Valuation N ℝ≥0) (f : K →+* M) (g : K →+* N)
    (h : vM.comap f = vN.comap g) :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : CompleteSpace Ω)
      (_ : IsAlgClosed Ω) (ι₁ : M →+* Ω) (ι₂ : N →+* Ω),
      (∀ x, ‖ι₁ x‖₊ = vM x) ∧ (∀ x, ‖ι₂ x‖₊ = vN x) ∧ ι₁.comp f = ι₂.comp g := by
  obtain ⟨S₀, _, v₀, f₁, f₂, h₁, h₂, h₃⟩ := Spectrum.valuedAmalgamation K M N vM vN f g h
  obtain ⟨Ω, _, _, _, _, ι, hι⟩ :=
    NormField.exists_isometry_completeAlgClosed (WithAbs (Spectrum.nnAbsOfValuation v₀))
  let e := WithAbs.equiv (Spectrum.nnAbsOfValuation v₀)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance,
    ι.comp (e.symm.toRingHom.comp f₁), ι.comp (e.symm.toRingHom.comp f₂), fun x => ?_,
    fun x => ?_, RingHom.ext fun k => ?_⟩
  · apply NNReal.eq
    show ‖ι (WithAbs.toAbs _ (f₁ x))‖ = (vM x : ℝ)
    rw [hι, Spectrum.norm_toAbs_nnAbsOfValuation, ← h₁, Valuation.comap_apply]
  · apply NNReal.eq
    show ‖ι (WithAbs.toAbs _ (f₂ x))‖ = (vN x : ℝ)
    rw [hι, Spectrum.norm_toAbs_nnAbsOfValuation, ← h₂, Valuation.comap_apply]
  · show ι (WithAbs.toAbs _ (f₁ (f k))) = ι (WithAbs.toAbs _ (f₂ (g k)))
    rw [← RingHom.comp_apply f₁ f, h₃, RingHom.comp_apply]

/-- **ET3: amalgamation keeps an orthonormal `p`-basis.** -/
theorem amalgamationKeepsOrthonormal : AmalgamationKeepsOrthonormal.{u} p := by
  intro K M N _ _ _ _ _ _ vK vM vN f g n z hfg hz hfz hgz
  have hcomap : vM.comap f = vN.comap g := Valuation.ext fun x => by
    rw [Valuation.comap_apply, Valuation.comap_apply, (hfg x).1, (hfg x).2]
  obtain ⟨Ω, _, _, _, _, ι₁, ι₂, hι₁, hι₂, hι⟩ :=
    exists_complete_algClosed_amalgamation vM vN f g hcomap
  have : CharP Ω p := charP_of_injective_ringHom ι₁.injective p
  have hroot : ∀ c : Ω, ∃ y, y ^ p = c := fun c => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  obtain ⟨H, _, _, _, _, ζ, hζ, -, hH⟩ := exists_complete_boundedSeries (p := p) (σ := Fin n)
    (GaussField.isOrthonormalPBasis_empty (p := p) hroot)
  have : ExpChar H p := ExpChar.prime hp.out
  refine ⟨H, inferInstance, inferInstance, NormedField.valuation, ζ.comp (boundedTaylor hfz ι₁ hι₁),
    ζ.comp (boundedTaylor hgz ι₂ hι₂), Tate.isSequentiallyComplete_valuation, fun x => ?_,
    fun x => ?_, ?_, ?_⟩
  · apply NNReal.eq
    rw [NormedField.valuation_apply, coe_nnnorm, RingHom.comp_apply, hζ, supNorm_boundedTaylor]
  · apply NNReal.eq
    rw [NormedField.valuation_apply, coe_nnnorm, RingHom.comp_apply, hζ, supNorm_boundedTaylor]
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, boundedTaylor_comp_eq hz hfz hgz hι₁ hι₂ hι]
  · choose β hβ using fun s => hroot (ι₁ (f (z s)))
    have hX : IsOrthonormalPBasis p (NormedField.valuation (K := H)) fun s => ζ (boundedX s) := by
      have h := hH.comp_equiv (Equiv.emptySum (Fin 0) (Fin n)).symm
      convert h using 1
      funext s
      simp [pGen]
    have hβ1 : ∀ s, ‖ζ (boundedC (β s))‖ ≤ 1 := fun s => by
      rw [hζ, coe_boundedC, supNorm_C]
      have h2 : vM (f (z s)) = 1 := hfz.2 s
      have h1 : ‖β s‖ ^ p = 1 := by
        rw [← norm_pow, hβ s, ← coe_nnnorm, hι₁, h2, NNReal.coe_one]
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1.le
    have hfam : (fun s => (ζ.comp (boundedTaylor hfz ι₁ hι₁)) (f (z s))) =
        fun s => ζ (boundedX s) + ζ (boundedC (β s)) ^ p := funext fun s => by
      rw [RingHom.comp_apply,
        (boundedTaylor_coord hfz ι₁ hι₁ s : boundedTaylor hfz ι₁ hι₁ (f (z s)) = _), ← hβ s,
        ← boundedC_pow, map_add, map_pow, add_comm]
    rw [hfam]
    exact isOrthonormalPBasis_add_pthPow hX hβ1

end Singularity.Wound
