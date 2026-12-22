/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Spectrum.Dense
import Singularity.Flows.Proof.Spectrum.TypeTwo
import Singularity.Flows.Proof.Wound.UnitGaussPoint
import Singularity.Monomialization.Induction.GaussValuation

/-!
# The tensor spectrum of a simple transcendental extension is connected

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. It proves `TranscendentalConnected` under amalgamation of valued fields: for `a`
transcendental over an algebraically closed `C` and a valued field `N'` over `C`, the tensor
spectrum of `C(a)` and `N'` is connected.

Let `b = a` in `C(a)` and let `d = inf_c |b - c|` be its distance to `C`. A point `x` is
`v ∘ φ` for a valued field `F` and `φ : C(a) ⊗ N' → F`; put `α = φ (b ⊗ 1)`. Every tensor `t`
has a fixed base denominator, `(Q_t(b) ⊗ 1) t = f_t(b ⊗ 1)`, chosen once for all points. The
radius path of `x` sends `r` to the function `t ↦ ‖f_t(X + α)‖_r / |Q_t(b)|`, a Gauss norm over
`F`. It is continuous in `r` and is `x` at `r = 0`.

* For `0 < r ≤ d` it is a point: the map `C(a) ⊗ N' → F(X)` with `b ↦ α + X` followed by the
  Gauss valuation of radius `r`. Over the algebraically closed `C` a polynomial splits, so its
  Gauss norm at `α` is `|Q(b)|` while `r ≤ d`.
* At every radius `|b - c|` the Gauss norm can be centred at `c` instead of `α`, and then it is
  a Gauss norm over `N'`, the same for all points. Since `d` is in the closure of these radii,
  the paths of all points end at one function. The images of `[0, d]` then join every point
  to it.

## Main results

* `Singularity.Spectrum.gaussNorm_taylor_map_eq`: up to the distance to `C`, the Gauss norm of a
  polynomial over `C` at `α` is its value at `b`.
* `Singularity.Spectrum.exists_radiusPath`: the radius path of a point.
* `Singularity.Spectrum.transcendentalConnected_of_valuedAmalgamation`: `TranscendentalConnected`
  under amalgamation of valued fields.
* `Singularity.Spectrum.simpleExtensionConnected_of_valuedAmalgamation`:
  `SimpleExtensionConnected p` under amalgamation of valued fields.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct IntermediateField Polynomial Singularity.Monomialization

universe u

namespace Singularity.Spectrum

section Value

variable {C N : Type u} [Field C] [Field N] [Algebra C N] {w : Valuation N ℝ≥0} {b : N}

/-- **Base polynomials up to the distance.** If `|α - j c| = |b - c|` for all `c` in the
algebraically closed `C`, then for `0 < r ≤ inf_c |b - c|` the Gauss norm of `P(X + α)` is
`|P(b)|`. -/
theorem gaussNorm_taylor_map_eq [IsAlgClosed C] {F : Type*} [Field F] {vF : Valuation F ℝ≥0}
    {j : C →+* F} (hj : ∀ c, vF (j c) = w (algebraMap C N c)) {α : F}
    (hα : ∀ c, vF (α - j c) = w (b - algebraMap C N c)) {r : ℝ≥0} (hr0 : 0 < r)
    (hr : r ≤ baseDist C w b) (P : C[X]) :
    gaussNorm vF r (taylor α (P.map j)) = w (aeval b P) := by
  by_cases hP : P = 0
  · rw [hP, Polynomial.map_zero, map_zero, map_zero, map_zero]
    simpa using Monomialization.gaussNorm_C (v := vF) (r := r) (0 : F)
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have ht : taylor α (P.map j) = Polynomial.C (j P.leadingCoeff) *
      ((P.roots.map fun z => j z - α).map fun τ => X - Polynomial.C τ).prod := by
    rw [taylor_apply, Polynomial.comp, eval₂_map]
    conv_lhs => rw [← hsplit]
    rw [eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply, map_sub]
    ring
  conv_rhs => rw [← hsplit]
  rw [ht, gaussNorm_C_mul_prod hr0 ((map_ne_zero j).2 (leadingCoeff_ne_zero.2 hP)), hj,
    map_mul, aeval_C, map_mul]
  simp only [map_multiset_prod, Multiset.map_map]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
  rw [Valuation.map_sub_swap, hα]
  exact max_eq_right (hr.trans (baseDist_le z))

end Value

variable {C S N' : Type u} [Field C] [Field S] [Algebra C S] [Field N'] [Algebra C N'] {a : S}
  {w : Valuation C⟮a⟯ ℝ≥0} {w' : Valuation N' ℝ≥0}

/-- **The radius path of a point.** Fix base denominators `R t = (Q_t, f_t)` with
`(Q_t(b) ⊗ 1) t = f_t(b ⊗ 1)`. A point `x` has a path `γ`, continuous on all radii, with
`γ 0 = x`, a point for every radius up to the distance `d` from `b` to `C`, and at each radius
`|b - c|` a value that does not depend on `x`. -/
theorem exists_radiusPath [IsAlgClosed C] (ha : Transcendental C a)
    (R : C⟮a⟯ ⊗[C] N' → C[X] × N'[X])
    (hR : ∀ t, aeval (AdjoinSimple.gen C a) (R t).1 ≠ 0 ∧
      (aeval (AdjoinSimple.gen C a) (R t).1 ⊗ₜ[C] (1 : N')) * t =
        evalGenTensor C (AdjoinSimple.gen C a) (R t).2)
    {x : C⟮a⟯ ⊗[C] N' → ℝ≥0} (hx : x ∈ pairSpectrum C C⟮a⟯ N' w w') :
    ∃ γ : ℝ≥0 → C⟮a⟯ ⊗[C] N' → ℝ≥0, Continuous γ ∧ γ 0 = x ∧
      (∀ r ≤ baseDist C w (AdjoinSimple.gen C a), γ r ∈ pairSpectrum C C⟮a⟯ N' w w') ∧
      ∀ c : C, γ (w (AdjoinSimple.gen C a - algebraMap C _ c)) = fun t =>
        gaussNorm w' (w (AdjoinSimple.gen C a - algebraMap C _ c))
          (taylor (algebraMap C N' c) (R t).2) / w (aeval (AdjoinSimple.gen C a) (R t).1) := by
  set b := AdjoinSimple.gen C a
  obtain ⟨F, _, vF, φ, hφ⟩ := exists_field_of_mem hx
  set ι : N' →+* F := φ.comp Algebra.TensorProduct.includeRight.toRingHom
  set α : F := φ (b ⊗ₜ 1)
  have hι : ∀ n', vF (ι n') = w' n' := fun n' => by
    show vF (φ (1 ⊗ₜ n')) = w' n'
    rw [hφ, hx.2.2, map_one, one_mul]
  have hN : ∀ n, vF (φ (n ⊗ₜ 1)) = w n := fun n => by rw [hφ, hx.2.2, map_one, mul_one]
  have hswap : ∀ c : C, ι (algebraMap C N' c) = φ (algebraMap C C⟮a⟯ c ⊗ₜ 1) := fun c => by
    show φ ((1 : C⟮a⟯) ⊗ₜ algebraMap C N' c) = _
    rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  have hj : ∀ c, vF (ι (algebraMap C N' c)) = w (algebraMap C _ c) := fun c => by
    rw [hswap, hN]
  have hα : ∀ c, vF (α - ι (algebraMap C N' c)) = w (b - algebraMap C _ c) := fun c => by
    rw [hswap, ← map_sub, ← sub_tmul, hN]
  have hwQ : ∀ t, w (aeval b (R t).1) ≠ 0 := fun t => (Valuation.ne_zero_iff w).2 (hR t).1
  have hγ0 : (fun t => gaussNorm vF 0 (taylor α ((R t).2.map ι)) / w (aeval b (R t).1)) = x := by
    funext t
    have hE : φ (evalGenTensor C b (R t).2) = ((R t).2.map ι).eval α := by
      rw [evalGenTensor, coe_eval₂RingHom, hom_eval₂, eval_map]
    rw [Overconvergence.gaussNorm_zero_radius, taylor_coeff_zero, ← hE, ← (hR t).2, map_mul,
      map_mul, hN, hφ, mul_div_cancel_left₀ _ (hwQ t)]
  refine ⟨fun r t => gaussNorm vF r (taylor α ((R t).2.map ι)) / w (aeval b (R t).1),
    continuous_pi fun t => (Overconvergence.continuous_gaussNorm _).div_const _, hγ0,
    fun r hr => ?_, fun c => funext fun t => ?_⟩
  · rcases (zero_le : 0 ≤ r).eq_or_lt with rfl | hr0
    · show (fun t => gaussNorm vF 0 (taylor α ((R t).2.map ι)) / w (aeval b (R t).1)) ∈ _
      rw [hγ0]
      exact hx
    let φ0 : C[X] →+* RatFunc F := (algebraMap F[X] (RatFunc F)).comp
      (eval₂RingHom (Polynomial.C.comp (ι.comp (algebraMap C N'))) (X + Polynomial.C α))
    have hφ0 : ∀ P : C[X], φ0 P =
        algebraMap F[X] (RatFunc F) (taylor α (P.map (ι.comp (algebraMap C N')))) := fun P => by
      show algebraMap F[X] (RatFunc F) (eval₂ _ _ P) = _
      rw [taylor_apply, Polynomial.comp, eval₂_map]
    set vR := ratGaussValuation vF r hr0
    have hval : ∀ P : C[X], vR (φ0 P) = w (aeval b P) := fun P => by
      rw [hφ0, ratGaussValuation_algebraMap, gaussNorm_taylor_map_eq hj hα hr0 hr]
    have hinj : nonZeroDivisors C[X] ≤ (nonZeroDivisors (RatFunc F)).comap φ0 := fun P hP => by
      refine Submonoid.mem_comap.2 (mem_nonZeroDivisors_of_ne_zero fun h0 => ?_)
      have h1 : aeval b P = 0 := (Valuation.zero_iff w).1 (by rw [← hval, h0, map_zero])
      exact ha ⟨P, nonZeroDivisors.ne_zero hP, by
        rw [← AdjoinSimple.coe_aeval_gen_apply]
        exact congrArg Subtype.val h1⟩
    let σ : C⟮a⟯ →+* RatFunc F := (RatFunc.liftRingHom φ0 hinj).comp
      (RatFunc.algEquivOfTranscendental a ha).symm.toAlgHom.toRingHom
    have hσ : ∀ P : C[X], σ (aeval b P) = φ0 P := fun P => by
      show RatFunc.liftRingHom φ0 hinj ((RatFunc.algEquivOfTranscendental a ha).symm
        (aeval b P)) = φ0 P
      rw [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap]
    have hσv : ∀ n, vR (σ n) = w n := fun n => by
      obtain ⟨P, Q, hQ, hPQ⟩ := exists_mul_eq_aeval_gen (S := S) (a := a) n
      change aeval b Q ≠ 0 at hQ
      change aeval b Q * n = aeval b P at hPQ
      have h := congrArg (fun z => vR (σ z)) hPQ
      simp only [map_mul, hσ, hval] at h
      rw [← hPQ, map_mul] at h
      exact mul_left_cancel₀ ((Valuation.ne_zero_iff w).2 hQ) h
    let : Algebra C (RatFunc F) :=
      ((algebraMap F[X] (RatFunc F)).comp (Polynomial.C.comp (ι.comp (algebraMap C N')))).toAlgebra
    have hA : ∀ c, σ (algebraMap C C⟮a⟯ c) = algebraMap C (RatFunc F) c := fun c => by
      rw [← aeval_C b c, hσ]
      show algebraMap F[X] (RatFunc F) (eval₂ _ _ (Polynomial.C c)) = _
      rw [eval₂_C]
      rfl
    let A : C⟮a⟯ →ₐ[C] RatFunc F := { σ with commutes' := hA }
    let B : N' →ₐ[C] RatFunc F :=
      { (algebraMap F[X] (RatFunc F)).comp (Polynomial.C.comp ι) with commutes' := fun _ => rfl }
    let ψ := Algebra.TensorProduct.productMap A B
    have hψR : ψ.toRingHom.comp
        (Algebra.TensorProduct.includeRight : N' →ₐ[C] C⟮a⟯ ⊗[C] N').toRingHom =
        (algebraMap F[X] (RatFunc F)).comp (Polynomial.C.comp ι) := RingHom.ext fun n' => by
      show ψ (1 ⊗ₜ n') = _
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      rfl
    have hψb : ψ.toRingHom (b ⊗ₜ 1) = algebraMap F[X] (RatFunc F) (X + Polynomial.C α) := by
      show A b * B 1 = _
      rw [map_one, mul_one]
      show σ b = _
      rw [← aeval_X (R := C) b, hσ]
      show algebraMap F[X] (RatFunc F) (eval₂ _ _ X) = _
      rw [eval₂_X]
    have hT : ∀ p : N'[X], eval₂ (Polynomial.C.comp ι) (X + Polynomial.C α) p =
        taylor α (p.map ι) := fun p => by
      rw [taylor_apply, Polynomial.comp, eval₂_map]
    have h1 : ∀ t, vR (ψ (aeval b (R t).1 ⊗ₜ 1)) = w (aeval b (R t).1) := fun t => by
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      exact hσv _
    have hψ : ∀ t, vR (ψ t) = gaussNorm vF r (taylor α ((R t).2.map ι)) / w (aeval b (R t).1) :=
      fun t => by
        have h := congrArg (fun z => vR (ψ.toRingHom z)) (hR t).2
        simp only [map_mul] at h
        rw [evalGenTensor, coe_eval₂RingHom, hom_eval₂, hψR, hψb, ← hom_eval₂, hT,
          ratGaussValuation_algebraMap] at h
        rw [eq_div_iff (hwQ t), mul_comm, ← h1, ← h]
        rfl
    convert comp_mem_pairSpectrum vR ψ.toRingHom fun n n' => ?_ using 1
    · funext t
      exact (hψ t).symm
    · show vR (A n * B n') = w n * w' n'
      rw [map_mul, show vR (A n) = w n from hσv n]
      show _ * vR (algebraMap F[X] (RatFunc F) (Polynomial.C (ι n'))) = _
      rw [ratGaussValuation_algebraMap, Monomialization.gaussNorm_C, hι]
  · have hmap : taylor (ι (algebraMap C N' c)) ((R t).2.map ι) =
        (taylor (algebraMap C N' c) (R t).2).map ι := by
      rw [taylor_apply, taylor_apply, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C]
    show gaussNorm vF _ (taylor α ((R t).2.map ι)) / _ = _
    rw [← sub_add_cancel α (ι (algebraMap C N' c)), ← taylor_taylor,
      Overconvergence.gaussNorm_taylor (hα c).le, hmap, gaussNorm_map_isometric ι hι]

/-- **The transcendental case.** Under amalgamation of valued fields, `C(a)` has connected tensor
spectra for every `a` transcendental over an algebraically closed `C`. -/
theorem transcendentalConnected_of_valuedAmalgamation (ham : ValuedAmalgamation.{u}) :
    TranscendentalConnected.{u} := by
  intro C S _ _ _ _ v a ha N' _ _ w' hw'
  choose Q hQ f hf using fun t : C⟮a⟯ ⊗[C] N' => exists_mul_eq_evalGenTensor_adjoin (a := a) t
  have hR : ∀ t, aeval (AdjoinSimple.gen C a) (Q t, f t).1 ≠ 0 ∧
      (aeval (AdjoinSimple.gen C a) (Q t, f t).1 ⊗ₜ[C] (1 : N')) * t =
        evalGenTensor C (AdjoinSimple.gen C a) (Q t, f t).2 := fun t => ⟨hQ t, hf t⟩
  obtain ⟨x₀, hx₀⟩ := pairSpectrum_nonempty ham hw'
  set d := baseDist C (v.comap (algebraMap C⟮a⟯ S)) (AdjoinSimple.gen C a)
  obtain ⟨γ₀, hγ₀c, -, -, hγ₀e⟩ := exists_radiusPath ha _ hR hx₀
  refine ⟨⟨x₀, hx₀⟩, isPreconnected_of_forall (γ₀ d) fun y hy => ?_⟩
  obtain ⟨γ, hγc, hγ0, hγm, hγe⟩ := exists_radiusPath ha _ hR hy
  refine ⟨γ '' Set.Icc 0 d, ?_,
    ⟨_, ⟨zero_le, le_rfl⟩, apply_baseDist_eq hγc hγ₀c fun c => (hγe c).trans (hγ₀e c).symm⟩,
    ⟨0, ⟨le_rfl, zero_le⟩, hγ0⟩, isPreconnected_Icc.image _ hγc.continuousOn⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hγm r hr.2

/-- **Intermediate fields.** Under amalgamation of valued fields, `SimpleExtensionConnected p`
holds. -/
theorem simpleExtensionConnected_of_valuedAmalgamation {p : ℕ} [Fact p.Prime]
    (ham : ValuedAmalgamation.{u}) : SimpleExtensionConnected.{u} p :=
  simpleExtensionConnected_of_transcendentalConnected ham
    (transcendentalConnected_of_valuedAmalgamation ham)

end Singularity.Spectrum
