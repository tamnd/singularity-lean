/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TorusRefine
import Singularity.Charts.Proof.TinyRadiusPrep

/-!
# Condition (BL) from a floor chart

This file is part of item SC15 of the proof of Statement C (Chapter 21 of Volume 10). It derives condition (BL) of `Charts.HasTwistBL` for one push variable `x` from a chart `C'` on which a ring map `τ : F → F⟦X⟧` is integral after rescaling by `v`.

* The Taylor identity (`Charts.coeff_expandAt_eq_seriesCoeff`). Let `τ : F → F⟦X⟧` be a ring map that fixes a `k`-subalgebra `M ⊆ F` and sends `x ∈ F` to `x + X`. For a polynomial `c` over `M` in one variable, the coefficient of `Y^e` in `c(x (1 + Y))` is `x^e coeff_e τ(c(x))`.
* The floor lemma (`Charts.hasTwistBL_of_floor`). Assume `τ` has constant coefficient the identity, `v ≠ 0` lies in `F`, `v^e coeff_e τ(f) ∈ R'` for every `f` in the ring `R'` of `C'`, and `v^e coeff_e τ(z_i) / z_i ∈ R'` for every monomial coordinate `z_i` of `C'`. If `T ⊇ R'` contains `x / v`, then (BL) holds for `C'`, `M`, `x` and `T`, for every subring `A`.
* The solution form (`Charts.Datum.Solution.IsFlatSolution.hasTwistBL_of_floor`, `Charts.Datum.Solution.IsSolution.hasTwistBL_of_floor`). For a solution `S` of Statement C or `C♭`, a translation `l` and `v = u_{ℓ(l)}`, clause (3b) of `S` gives the integrality hypotheses of the floor lemma with `τ = α'_l`. So if `α'_l` fixes `M` and sends `x` to `x + X`, (BL) holds at the chart of `S` relative to every subring containing its ring and `x / v`. The new variables are nonzero because they form a Gauss tuple with positive radii (`Charts.Datum.Solution.IsFlatSolution.u_ne_zero`).

## The proofs

For the Taylor identity, lift `c` to a polynomial `c₀` over `M` and compare the two ring maps `M[Y] → Ω⟦X⟧` given by `c₀ ↦ c₀(x (1 + X))` and `c₀ ↦ τ(c₀(x))(x X)`. They agree on constants because `τ` fixes `M`, and on the variable because `τ(x)(x X) = x + x X`.

For the floor lemma let `b = c(x)` be a monomial `ε ∏ z_i^(m_i)` of `C'`. The elements `y ≠ 0` of `F` with `v^e coeff_e τ(y) / y ∈ R'` for every `e` form a group (`Charts.rescaledUnits`). The unit `ε` belongs to it because `ε⁻¹ ∈ R'`, and the Laurent monomial `∏ z_i^(m_i)` belongs to it by the hypothesis on the `z_i`. So `v^e coeff_e τ(b) / b ∈ R' ⊆ T`, and the Taylor identity gives `D_e(c) / b = (x / v)^e · v^e coeff_e τ(b) / b ∈ T`.
-/

universe u

namespace Singularity.Charts

open scoped Classical

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Floor

variable {F : IntermediateField k (HahnSeries ℝ κ)} {τ : F →+* PowerSeries F}
  {M : Subalgebra k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}

/-- The Taylor identity: if `τ` fixes `M ⊆ F` and sends `x` to `x + X`, then for a polynomial `c` over `M` in one variable the coefficient of `Y^e` in `c(x (1 + Y))` is `x^e coeff_e τ(c(x))`. -/
theorem coeff_expandAt_eq_seriesCoeff (hMF : ∀ y ∈ M, y ∈ F) (hxF : x ∈ F)
    (hτM : ∀ y (hy : y ∈ M), τ ⟨y, hMF y hy⟩ = PowerSeries.C ⟨y, hMF y hy⟩)
    (hτx : τ ⟨x, hxF⟩ = PowerSeries.C ⟨x, hxF⟩ + PowerSeries.X)
    {c : MvPolynomial Unit (HahnSeries ℝ κ)} (hc : ∀ n, c.coeff n ∈ M) (e : ℕ) :
    (expandAt (fun _ : Unit => x) c).coeff (Finsupp.single () e) =
      x ^ e * seriesCoeff F τ e (MvPolynomial.eval (fun _ : Unit => x) c) := by
  obtain ⟨c₀, rfl⟩ : c ∈ Set.range (MvPolynomial.map M.val.toRingHom) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun y hy => ?_
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hy
    exact ⟨⟨_, hc n⟩, rfl⟩
  let ιM : M →+* F :=
    { toFun := fun y => ⟨y, hMF y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hval : F.val.toRingHom.comp (MvPolynomial.eval₂Hom ιM fun _ => ⟨x, hxF⟩) =
      (MvPolynomial.eval fun _ : Unit => x).comp (MvPolynomial.map M.val.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [ιM]
    · simp
  have hser : MvPolynomial.coeToMvPowerSeries.ringHom.comp
      ((MvPolynomial.bind₁ fun i : Unit =>
        MvPolynomial.C x * (1 + MvPolynomial.X i)).toRingHom.comp
          (MvPolynomial.map M.val.toRingHom)) =
      (PowerSeries.rescale x).comp ((PowerSeries.map F.val.toRingHom).comp
        (τ.comp (MvPolynomial.eval₂Hom ιM fun _ => ⟨x, hxF⟩))) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 : τ (ιM r) = PowerSeries.C ⟨r, hMF r r.2⟩ := hτM r r.2
      refine PowerSeries.ext fun n => ?_
      simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, h1]
      simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C, ← PowerSeries.C_apply]
      split_ifs with hn <;> simp [hn]
    · cases i
      refine PowerSeries.ext fun n => ?_
      simp [hτx, PowerSeries.coeff_rescale, PowerSeries.coeff_C, PowerSeries.coeff_X,
        ← PowerSeries.C_apply, ← PowerSeries.X_apply]
      rcases n with _ | _ | n <;> simp
  have hval' : ((MvPolynomial.eval₂Hom ιM (fun _ => ⟨x, hxF⟩) c₀ : F) : HahnSeries ℝ κ) =
      MvPolynomial.eval (fun _ : Unit => x) (MvPolynomial.map M.val.toRingHom c₀) := by
    have h := RingHom.congr_fun hval c₀
    rw [RingHom.comp_apply, RingHom.comp_apply] at h
    exact h
  have hof : ofAmbient F (MvPolynomial.eval (fun _ : Unit => x)
      (MvPolynomial.map M.val.toRingHom c₀)) = MvPolynomial.eval₂Hom ιM (fun _ => ⟨x, hxF⟩) c₀ := by
    rw [ofAmbient_of_mem (hval' ▸ SetLike.coe_mem _)]
    exact Subtype.ext hval'.symm
  have h := congrArg (PowerSeries.coeff e) (RingHom.congr_fun hser c₀)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    ← PowerSeries.coeff_coeToMvPowerSeries, MvPolynomial.coeff_coe, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map] at h
  rw [seriesCoeff, hof]
  exact h

/-- The floor lemma: condition (BL) for one push variable `x` holds at a chart `C'` on which `τ` is integral after rescaling by `v`, relative to any subring `T` containing the ring of `C'` and `x / v`. -/
theorem hasTwistBL_of_floor {C' : Chart k κ} {A : Subring (HahnSeries ℝ κ)} {v : HahnSeries ℝ κ}
    (hz : ∀ i, C'.z i ≠ 0) (hzF : ∀ i, C'.z i ∈ F) (hRF : ∀ f ∈ C'.ring, f ∈ F)
    (hMF : ∀ y ∈ M, y ∈ F) (hxF : x ∈ F)
    (hτ0 : ∀ f : F, PowerSeries.constantCoeff (τ f) = f)
    (hτM : ∀ y (hy : y ∈ M), τ ⟨y, hMF y hy⟩ = PowerSeries.C ⟨y, hMF y hy⟩)
    (hτx : τ ⟨x, hxF⟩ = PowerSeries.C ⟨x, hxF⟩ + PowerSeries.X)
    (hv : v ≠ 0) (hvF : v ∈ F)
    (hint : ∀ f ∈ C'.ring, ∀ e, v ^ e * seriesCoeff F τ e f ∈ C'.ring)
    (hint_z : ∀ i e, v ^ e * seriesCoeff F τ e (C'.z i) / C'.z i ∈ C'.ring)
    {T : Subring (HahnSeries ℝ κ)} (hT : ∀ f ∈ C'.ring, f ∈ T) (hxv : x / v ∈ T) :
    HasTwistBL C' A M (fun _ : Unit => x) T := by
  intro c hc _ hmono n
  obtain ⟨e, rfl⟩ : ∃ e, n = Finsupp.single () e := ⟨n (), Finsupp.unique_single n⟩
  set b := MvPolynomial.eval (fun _ : Unit => x) c with hbdef
  have hb0 : b ≠ 0 := hmono.ne_zero hz
  obtain ⟨ε, hε, m, hb⟩ := hmono
  have hεF : ε ∈ F := hRF ε hε.1
  have hpF : ∏ i, C'.z i ^ m i ∈ F := prod_mem fun i _ => zpow_mem (hzF i) _
  have hp0 : ∏ i, C'.z i ^ m i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz i)
  have hεR : ∀ e, ((⟨v, hvF⟩ : F) : HahnSeries ℝ κ) ^ e * seriesCoeff F τ e ε / ε ∈ C'.ring :=
    fun e => by
      rw [div_eq_mul_inv]
      exact mul_mem (hint ε hε.1 e) hε.2.2
  have hpR := rescaled_div_mem_prod_zpow τ hτ0 ⟨v, hvF⟩ C'.ring hzF hz hint_z m
  have key : v ^ e * seriesCoeff F τ e b / b ∈ C'.ring := by
    rw [hb]
    exact rescaled_div_mem_mul τ hτ0 ⟨v, hvF⟩ C'.ring hεF hpF hε.2.1 hp0 hεR hpR e
  have hdiv : x ^ e * seriesCoeff F τ e b / b = (x / v) ^ e * (v ^ e * seriesCoeff F τ e b / b) := by
    rw [div_pow]
    field_simp
  rw [coeff_expandAt_eq_seriesCoeff hMF hxF hτM hτx hc, ← hbdef, hdiv]
  exact mul_mem (pow_mem hxv _) (hT _ key)

end Floor

namespace Datum

variable {D : Datum k κ}

/-- The new variables of a solution of Statement `C♭` are nonzero: `|u_b| = c_b > 0`, since `u` is a Gauss tuple with radii `c`. -/
theorem Solution.IsFlatSolution.u_ne_zero {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {S : D.Solution} (hS : S.IsFlatSolution G) (b : Fin S.d) : S.u b ≠ 0 := by
  intro h0
  have h := hS.gauss (MvPolynomial.X b)
  simp only [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton,
    MvPolynomial.coeff_X, Finsupp.prod_single_index, pow_one, pow_zero, ↓reduceIte,
    IntermediateField.coe_one, map_one, one_mul, h0, map_zero] at h
  exact (hS.radius_pos b).ne h

/-- **(BL) for one push variable from a solution**, for Statement `C♭`. Let `S` be a solution, `l` a translation and `v = u_{ℓ(l)}`. If the extension `α'_l` fixes a `k`-subalgebra `M ⊆ K(u)` and sends `x ∈ K(u)` to `x + X`, then (BL) holds at the chart of `S` for `M` and `x`, relative to every subring `T` containing the ring of the chart and `x / v`. Clause (3b) of `S` gives the integrality hypotheses of `Charts.hasTwistBL_of_floor`. -/
theorem Solution.IsFlatSolution.hasTwistBL_of_floor
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {S : D.Solution} (hS : S.IsFlatSolution G)
    (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    (l : Fin D.m) {M : Subalgebra k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    (hMF : ∀ y ∈ M, y ∈ S.field) (hxF : x ∈ S.field)
    (hτM : ∀ y (hy : y ∈ M), S.α' l ⟨y, hMF y hy⟩ = PowerSeries.C ⟨y, hMF y hy⟩)
    (hτx : S.α' l ⟨x, hxF⟩ = PowerSeries.C ⟨x, hxF⟩ + PowerSeries.X)
    {A T : Subring (HahnSeries ℝ κ)} (hT : ∀ f ∈ S.C.ring, f ∈ T)
    (hxv : x / S.u (S.ℓ l) ∈ T) :
    HasTwistBL S.C A M (fun _ : Unit => x) T := by
  have hRF : ∀ f ∈ S.C.ring, f ∈ S.field := fun f hf =>
    hS.chart.model.localRing_subset hf
  exact Charts.hasTwistBL_of_floor (F := S.field) (τ := S.α' l) hS.chart.z_ne_zero
    (fun i => hRF _ (hS.chart.z_mem i)) hRF hMF hxF
    (Solution.constantCoeff_α' hα0 hS.extension hS.extension_fix l) hτM hτx
    (hS.u_ne_zero _) (mem_adjoinTuple D.field S.u _) (hS.integral l) (hS.integral_z l) hT hxv

/-- **(BL) for one push variable from a solution**, for Statement C: the same as `Charts.Datum.Solution.IsFlatSolution.hasTwistBL_of_floor` for a solution of Statement C. -/
theorem Solution.IsSolution.hasTwistBL_of_floor
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {S : D.Solution} (hS : S.IsSolution G)
    (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    (l : Fin D.m) {M : Subalgebra k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    (hMF : ∀ y ∈ M, y ∈ S.field) (hxF : x ∈ S.field)
    (hτM : ∀ y (hy : y ∈ M), S.α' l ⟨y, hMF y hy⟩ = PowerSeries.C ⟨y, hMF y hy⟩)
    (hτx : S.α' l ⟨x, hxF⟩ = PowerSeries.C ⟨x, hxF⟩ + PowerSeries.X)
    {A T : Subring (HahnSeries ℝ κ)} (hT : ∀ f ∈ S.C.ring, f ∈ T)
    (hxv : x / S.u (S.ℓ l) ∈ T) :
    HasTwistBL S.C A M (fun _ : Unit => x) T :=
  hS.isFlatSolution.hasTwistBL_of_floor hα0 l hMF hxF hτM hτx hT hxv

end Datum

end Singularity.Charts
