/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.IsometricDefs
import Singularity.Flows.Proof.Model.LimitLinear

/-!
# Fibre and quotient coordinates after a base change

This file is part 1 of item F26-6 of the plan for Statement F (issue #1434). Let `S` be a model at
level `j` over an isometric embedding `η : K → P` into a large valued field `(P, w)`, and let `S₀` be
its base change to a big isometric extension `E₀` of `P`. Fibre coordinates and quotient
coordinates of `S` pass to `S₀`.

* Composite extensions. A big extension of `E₀` is, through `E₀`, a big extension of `P`
  (`Singularity.Hull.BigIsometricExtension.trans`), and base changes compose
  (`Singularity.Model.PowerSeriesModel.IsBaseChange.trans`).
* Orthonormal spans. Over the spherically complete field `P`, whose absolute value takes all
  values, a family of an isometric extension `Q` orthonormal over `P` is part of an orthonormal
  family whose span contains a given finite set of `Q`
  (`Singularity.Model.exists_orthonormal_extend`). Starting from the empty family, every finite set
  of `Q` lies in the span of a family of `Q` that is orthonormal over `P`
  (`Singularity.Model.exists_orthonormal_span`).
* Fibre coordinates. If the coefficients of every polynomial `G` over `P` are bounded by those of
  `G(y)`, the same holds over `Q` for the image of `y` (`Singularity.Model.exists_coeff_aeval_map`).
  Write the coefficients of a polynomial over `Q` in an orthonormal family over `P`; each coordinate
  is a polynomial over `P`, and orthonormality turns the bounds for the coordinates into the bound
  for the polynomial.
* Quotient coordinates. The image of `W` is a quotient polydisc over `E₀` and over every big
  extension of `E₀` by the field `isQuotientPolydisc_baseChange` at `E₀` and at the composites.
  Artin-Schreier towers and the factorization of the base map pass along the isometry, and the
  separation fields of `S₀` are those of `S` at `E₀` and at the composites.

## Main results

* `Singularity.Model.exists_coeff_aeval_map`: the polynomial bound of fibre coordinates passes to an
  isometric extension.
* `Singularity.Model.PowerSeriesModel.HasFibreCoordinates.of_isBaseChange` and
  `Singularity.Model.PowerSeriesModel.IsQuotientCoordinates.of_isBaseChange`: fibre and quotient
  coordinates pass to base changes.
* `Singularity.Model.IsLevelModel.of_isBaseChange`: both together, for a model at a level of the
  descent.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Hull

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- A big isometric extension `E'` of a big isometric extension `E₀` of `P` is, through `E₀`, a big
isometric extension of `P`. -/
def BigIsometricExtension.trans (E₀ : BigIsometricExtension k w)
    (E' : BigIsometricExtension k E₀.val) : BigIsometricExtension k w where
  Q := E'.Q
  val := E'.val
  isLarge := E'.isLarge
  i := E'.i.comp E₀.i
  val_i x := by rw [AlgHom.comp_apply, E'.val_i, E₀.val_i]

/-- Mapping the coefficients to the composite extension is mapping them in two steps. -/
theorem BigIsometricExtension.map_trans {σ : Type*} (E₀ : BigIsometricExtension k w)
    (E' : BigIsometricExtension k E₀.val) (f : MvPowerSeries σ P) :
    MvPowerSeries.map ((E₀.trans E').i : P →+* (E₀.trans E').Q) f =
      MvPowerSeries.map (E'.i : E₀.Q →+* E'.Q) (MvPowerSeries.map (E₀.i : P →+* E₀.Q) f) := by
  ext u
  rw [coeff_map]
  change _ = (E'.i : E₀.Q →+* E'.Q) (coeff u (MvPowerSeries.map (E₀.i : P →+* E₀.Q) f))
  rw [coeff_map]
  rfl

end Hull

namespace Polydisc

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0}
  (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x)

include hφ

theorem HasIntegralCoeffs.map {σ : Type*} {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f) :
    HasIntegralCoeffs w' (MvPowerSeries.map φ f) := fun u => by
  rw [coeff_map, hφ]
  exact hf u

theorem IsUnitBounded.map {σ : Type*} {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) :
    IsUnitBounded w' (MvPowerSeries.map φ f) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, fun t => ?_⟩
  have := hM t
  simpa [gaussTerm, coeff_map, seminormOfValuation_apply, hφ] using this

theorem IsUnitPolydiscAutomorphism.map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ι → MvPowerSeries ι P} (hτ : IsUnitPolydiscAutomorphism w τ) :
    IsUnitPolydiscAutomorphism w' fun a => MvPowerSeries.map φ (τ a) := by
  refine ⟨fun a u => ?_, fun a => ?_, ?_⟩
  · rw [coeff_map, hφ]
    exact hτ.1 a u
  · rw [constantCoeff_map, hφ]
    exact hτ.2.1 a
  · have : (Matrix.of fun a b => coeff (Finsupp.single b 1) (MvPowerSeries.map φ (τ a))) =
        φ.mapMatrix (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)) := by
      ext a b
      simp [coeff_map]
    rw [this, ← RingHom.map_det, hφ]
    exact hτ.2.2

omit hφ in
/-- An Artin-Schreier substitution has constant terms `0`. -/
theorem constantCoeff_artinSchreierSubst {j : ℕ} {p : ℕ} (hp : p ≠ 0) (a : Fin j) (π : P)
    (m : Fin j) : constantCoeff (artinSchreierSubst p a π m) = 0 := by
  unfold artinSchreierSubst
  split_ifs <;> simp [hp]

omit hφ in
/-- The members of an Artin-Schreier tower have constant terms `0`. -/
theorem IsArtinSchreierTower.constantCoeff_eq_zero {j p r : ℕ} (hp : p ≠ 0)
    {W : Fin j → MvPowerSeries (Fin j) P} (h : IsArtinSchreierTower w p r W) :
    ∀ m, constantCoeff (W m) = 0 := by
  induction h with
  | base V _ hV0 => exact hV0
  | step r W a π V _ _ _ _ hV0 ih =>
    intro m
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih
      (constantCoeff_subst_eq_zero
        (hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π))
        (constantCoeff_artinSchreierSubst hp a π) (hV0 m))

omit hφ in
theorem map_artinSchreierSubst {j p : ℕ} (a : Fin j) (π : P) :
    (fun m => MvPowerSeries.map φ (artinSchreierSubst p a π m)) =
      artinSchreierSubst p a (φ π) := by
  funext m
  unfold artinSchreierSubst
  split_ifs <;> simp

/-- An Artin-Schreier tower passes along an isometric embedding. -/
theorem IsArtinSchreierTower.map {j p r : ℕ} (hp : p ≠ 0) {W : Fin j → MvPowerSeries (Fin j) P}
    (h : IsArtinSchreierTower w p r W) :
    IsArtinSchreierTower w' p r fun m => MvPowerSeries.map φ (W m) := by
  induction h with
  | base V hV hV0 =>
    exact .base _ (hV.map φ hφ) fun m => by rw [constantCoeff_map, hV0, map_zero]
  | step r W a π V hW hπ hπ1 hV hV0 ih =>
    have hWs : HasSubst W := hasSubst_of_constantCoeff_zero (hW.constantCoeff_eq_zero hp)
    have hAs : HasSubst (artinSchreierSubst p a π) :=
      hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π)
    have : (fun m => MvPowerSeries.map φ (subst W (subst (artinSchreierSubst p a π) (V m)))) =
        fun m => subst (fun m => MvPowerSeries.map φ (W m))
          (subst (artinSchreierSubst p a (φ π)) (MvPowerSeries.map φ (V m))) := by
      funext m
      rw [map_subst hWs, map_subst hAs, map_artinSchreierSubst]
    rw [this]
    refine .step r _ a (φ π) _ ih ((map_ne_zero φ).2 hπ) (by rw [hφ]; exact hπ1) (hV.map φ hφ)
      fun m => ?_
    rw [constantCoeff_map, hV0, map_zero]

end Polydisc

namespace Model

open Polydisc Hull

section Orthonormal

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0}
  (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x)

/-- The max norm of a row vector of length `r + 1` is the larger of the max norm of its first `r`
entries and the absolute value of its last entry. -/
theorem rowNorm_eq_max_last {r : ℕ} (a : Fin (r + 1) → P) :
    rowNorm w a = max (rowNorm w fun i => a (Fin.castSucc i)) (w (a (Fin.last r))) := by
  refine le_antisymm (rowNorm_le_iff.2 fun i => ?_)
    (max_le (rowNorm_le_iff.2 fun i => valuation_le_rowNorm a _) (valuation_le_rowNorm a _))
  cases i using Fin.lastCases with
  | last => exact le_max_right _ _
  | cast i => exact le_max_of_le_left (valuation_le_rowNorm (fun i => a (Fin.castSucc i)) i)

/-- Over a spherically complete field, every element of an isometric extension has a best
approximation in the span of a family that is orthonormal over the field. -/
theorem exists_best_approx_of_orthonormal (hP : IsSphericallyComplete w) {r : ℕ} {e : Fin r → Q}
    (he : ∀ a : Fin r → P, w' (∑ i, φ (a i) * e i) = rowNorm w a) (x : Q) :
    ∃ z : Fin r → P, ∀ y : Fin r → P,
      w' (x - ∑ i, φ (z i) * e i) ≤ w' (x - ∑ i, φ (y i) * e i) := by
  have hsub : ∀ y y' : Fin r → P, ∑ i, φ ((y - y') i) * e i =
      (x - ∑ i, φ (y' i) * e i) - (x - ∑ i, φ (y i) * e i) := fun y y' => by
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hdist : ∀ y y' : Fin r → P, rowNorm w (y - y') ≤
      max (w' (x - ∑ i, φ (y i) * e i)) (w' (x - ∑ i, φ (y' i) * e i)) := fun y y' => by
    rw [← he, hsub, max_comm]
    exact w'.map_sub _ _
  choose z hz using fun i => hP.exists_forall (fun y : Fin r → P => y i)
    (fun y => w' (x - ∑ i, φ (y i) * e i)) fun y y' =>
      (valuation_le_rowNorm (y - y') i).trans (hdist y y')
  refine ⟨z, fun y => ?_⟩
  have hzy : rowNorm w (y - z) ≤ w' (x - ∑ i, φ (y i) * e i) := by
    rw [rowNorm_sub_comm]
    exact rowNorm_le_iff.2 fun i => hz i y
  have : x - ∑ i, φ (z i) * e i = (x - ∑ i, φ (y i) * e i) + ∑ i, φ ((y - z) i) * e i := by
    rw [hsub]
    ring
  rw [this]
  refine (w'.map_add _ _).trans (max_le le_rfl ?_)
  rw [he]
  exact hzy

include hφ in
/-- **Orthonormal extensions.** Over a spherically complete field `P` whose absolute value takes
all values, a family `e₀` of an isometric extension `Q` that is orthonormal over `P` is part of an
orthonormal family whose span over `P` contains a given finite set of `Q`. -/
theorem exists_orthonormal_extend (hP : IsSphericallyComplete w) (hw : Function.Surjective w)
    {r₀ : ℕ} {e₀ : Fin r₀ → Q} (he₀ : ∀ a : Fin r₀ → P, w' (∑ i, φ (a i) * e₀ i) = rowNorm w a)
    (s : Finset Q) : ∃ (r : ℕ) (e : Fin r → Q) (f : Fin r₀ → Fin r), Function.Injective f ∧
      (∀ i, e (f i) = e₀ i) ∧ (∀ a : Fin r → P, w' (∑ i, φ (a i) * e i) = rowNorm w a) ∧
        ∀ x ∈ s, ∃ a : Fin r → P, x = ∑ i, φ (a i) * e i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r₀, e₀, id, Function.injective_id, fun _ => rfl, he₀, by simp⟩
  | insert x s _ ih =>
    obtain ⟨r, e, f, hf, hfe, he, hs⟩ := ih
    obtain ⟨z, hz⟩ := exists_best_approx_of_orthonormal φ hP he x
    set d := x - ∑ i, φ (z i) * e i with hd_def
    by_cases hd : d = 0
    · refine ⟨r, e, f, hf, hfe, he, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨z, sub_eq_zero.1 hd⟩
      · exact hs y hy
    obtain ⟨c, hc⟩ := hw (w' d)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Valuation.zero_iff] at hc
      exact hd hc
    have hφc : φ c ≠ 0 := (map_ne_zero φ).2 hc0
    refine ⟨r + 1, Fin.snoc e (d * (φ c)⁻¹), Fin.castSucc ∘ f, (Fin.castSucc_injective r).comp hf,
      fun i => by simp only [Function.comp_apply, Fin.snoc_castSucc, hfe], fun a => ?_,
      fun y hy => ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      set a' : Fin r → P := fun i => a (Fin.castSucc i)
      set b := a (Fin.last r)
      rw [rowNorm_eq_max_last]
      change w' (∑ i, φ (a' i) * e i + φ b * (d * (φ c)⁻¹)) = max (rowNorm w a') (w b)
      by_cases hb : b = 0
      · rw [hb, map_zero, zero_mul, add_zero, he, map_zero, max_eq_left zero_le]
      set β := b * c⁻¹
      have hβ : β ≠ 0 := mul_ne_zero hb (inv_ne_zero hc0)
      have hφβ : φ β ≠ 0 := (map_ne_zero φ).2 hβ
      have h1 : ∑ i, φ (a' i) * e i + φ b * (d * (φ c)⁻¹) =
          φ β * (x - ∑ i, φ ((z - β⁻¹ • a') i) * e i) := by
        have hb' : φ b = φ β * φ c := by
          rw [← map_mul]
          congr 1
          simp only [β]
          field_simp
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_inv₀, sub_mul,
          Finset.sum_sub_distrib, hb', hd_def]
        rw [show ∑ i, (φ β)⁻¹ * φ (a' i) * e i = (φ β)⁻¹ * ∑ i, φ (a' i) * e i by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring]
        field_simp
        ring
      have hwβ : w β * w' d = w b := by
        rw [← hc]
        simp only [β, map_mul, map_inv₀]
        field_simp [(Valuation.ne_zero_iff w).2 hc0]
      have hV : w b ≤ w' (∑ i, φ (a' i) * e i + φ b * (d * (φ c)⁻¹)) := by
        rw [h1, map_mul, hφ, ← hwβ]
        exact mul_le_mul' le_rfl (hz _)
      have hlast : w' (φ b * (d * (φ c)⁻¹)) = w b := by
        rw [map_mul, map_mul, map_inv₀, hφ, hφ, ← hc]
        field_simp [(Valuation.ne_zero_iff w).2 hc0]
      refine le_antisymm ?_ (max_le ?_ hV)
      · refine (w'.map_add _ _).trans (max_le_max ?_ hlast.le)
        rw [he]
      · rw [← he]
        have hX := w'.map_sub (∑ i, φ (a' i) * e i + φ b * (d * (φ c)⁻¹)) (φ b * (d * (φ c)⁻¹))
        rw [add_sub_cancel_right] at hX
        exact hX.trans (max_le le_rfl (hlast.le.trans hV))
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · refine ⟨Fin.snoc z c, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hd_def]
        field_simp
        ring
      · obtain ⟨a, rfl⟩ := hs y hy
        refine ⟨Fin.snoc a 0, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp

include hφ in
/-- **Orthonormal spans.** Over a spherically complete field `P` whose absolute value takes all
values, every finite set of an isometric extension `Q` lies in the span over `P` of a family of `Q`
that is orthonormal over `P`. -/
theorem exists_orthonormal_span (hP : IsSphericallyComplete w) (hw : Function.Surjective w)
    (s : Finset Q) : ∃ (r : ℕ) (e : Fin r → Q),
      (∀ a : Fin r → P, w' (∑ i, φ (a i) * e i) = rowNorm w a) ∧
        ∀ x ∈ s, ∃ a : Fin r → P, x = ∑ i, φ (a i) * e i := by
  obtain ⟨r, e, -, -, -, he, hs⟩ :=
    exists_orthonormal_extend φ hφ hP hw (e₀ := Fin.elim0) (fun a => by simp [rowNorm]) s
  exact ⟨r, e, he, hs⟩

include hφ in
/-- **The polynomial bound passes to an isometric extension.** Let `P` be spherically complete with
absolute value onto `ℝ≥0`, and let the coefficients of every polynomial `G` over `P` be bounded by
those of `G(y)`. Then the same holds over an isometric extension `Q` for the image of `y`. -/
theorem exists_coeff_aeval_map (hP : IsSphericallyComplete w) (hw : Function.Surjective w)
    {ι σ : Type*} (y : ι → MvPowerSeries σ P)
    (hy : ∀ (G : MvPolynomial ι P) (u : ι →₀ ℕ),
      ∃ u', w (G.coeff u) ≤ w (coeff u' (MvPolynomial.aeval y G)))
    (G : MvPolynomial ι Q) (u : ι →₀ ℕ) :
    ∃ u', w' (G.coeff u) ≤
      w' (coeff u' (MvPolynomial.aeval (fun l => MvPowerSeries.map φ (y l)) G)) := by
  classical
  obtain ⟨r, e, he, hs⟩ := exists_orthonormal_span φ hφ hP hw (G.support.image G.coeff)
  have hex : ∀ d ∈ G.support, ∃ a : Fin r → P, G.coeff d = ∑ i, φ (a i) * e i := fun d hd =>
    hs _ (Finset.mem_image_of_mem _ hd)
  let c : (ι →₀ ℕ) → Fin r → P := fun d => if hd : d ∈ G.support then (hex d hd).choose else 0
  have hc : ∀ d, G.coeff d = ∑ i, φ (c d i) * e i := fun d => by
    by_cases hd : d ∈ G.support
    · simp only [c, dite_eq_left hd]
      exact (hex d hd).choose_spec
    · simp only [c, dite_eq_right hd, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
      exact MvPolynomial.notMem_support_iff.1 hd
  have hc0 : ∀ d, d ∉ G.support → c d = 0 := fun d hd => by simp only [c, dite_eq_right hd]
  let Gi : Fin r → MvPolynomial ι P := fun i => ∑ d ∈ G.support, MvPolynomial.monomial d (c d i)
  have hGi : ∀ i d, (Gi i).coeff d = c d i := fun i d => by
    simp only [Gi, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · rw [hc0 d hd, Pi.zero_apply]
  have hG : G = ∑ i, MvPolynomial.C (e i) * (Gi i).map φ := by
    ext d
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hGi, hc]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hC : (algebraMap Q (MvPowerSeries σ Q)).comp φ =
      (MvPowerSeries.map φ).comp (algebraMap P (MvPowerSeries σ P)) := by
    ext x : 1
    exact (MvPowerSeries.map_C (f := φ) x).symm
  have haeval : ∀ i, MvPolynomial.aeval (fun l => MvPowerSeries.map φ (y l)) ((Gi i).map φ) =
      MvPowerSeries.map φ (MvPolynomial.aeval y (Gi i)) := fun i => by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_comp_left, hC]
    rfl
  have hcoeff : ∀ u', coeff u' (MvPolynomial.aeval (fun l => MvPowerSeries.map φ (y l)) G) =
      ∑ i, φ (coeff u' (MvPolynomial.aeval y (Gi i))) * e i := fun u' => by
    conv_lhs => rw [hG]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, haeval, ← MvPowerSeries.c_eq_algebraMap, coeff_C_mul,
      coeff_map, mul_comm]
  by_cases hu : G.coeff u = 0
  · exact ⟨0, by rw [hu, map_zero]; exact zero_le⟩
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra hr
    rw [not_nonempty_iff] at hr
    exact hu (by rw [hc u, Finset.univ_eq_empty, Finset.sum_empty])
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup _ hne fun i => w (c u i)
  obtain ⟨u', hu'⟩ := hy (Gi i₀) u
  refine ⟨u', ?_⟩
  rw [hc u, he, hcoeff u', he]
  change Finset.univ.sup (fun i => w (c u i)) ≤ _
  rw [hi₀, ← hGi i₀ u]
  exact hu'.trans (valuation_le_rowNorm (fun i => coeff u' (MvPolynomial.aeval y (Gi i))) i₀)

end Orthonormal

section BaseChange

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

/-- Restricting to the fibre variables commutes with mapping the coefficients. -/
theorem restrictVars_map {σ R R' : Type*} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (q : σ → Prop) (f : MvPowerSeries σ R) :
    restrictVars q (MvPowerSeries.map φ f) = MvPowerSeries.map φ (restrictVars q f) := by
  ext u
  simp [coeff_restrictVars, coeff_map]

namespace PowerSeriesModel

variable {S : PowerSeriesModel p w η t j}

/-- Base changes compose: a base change of a base change of `S` is a base change of `S` to the
composite extension. -/
theorem IsBaseChange.trans {E₀ : BigIsometricExtension k w} {E' : BigIsometricExtension k E₀.val}
    {S₀ : PowerSeriesModel p E₀.val (E₀.i.comp η) t j}
    {S' : PowerSeriesModel p E'.val (E'.i.comp (E₀.i.comp η)) t j} (h₀ : S.IsBaseChange E₀ S₀)
    (h' : S₀.IsBaseChange E' S') : S.IsBaseChange (E₀.trans E') S' := by
  refine ⟨h'.1.trans h₀.1, fun h h'' hh => ?_⟩
  have hmem : (h : K) ∈ S₀.M := by
    rw [h₀.1]
    exact h.2
  have e1 := h'.2 ⟨h, hmem⟩ h'' hh
  rw [h₀.2 h ⟨h, hmem⟩ rfl] at e1
  exact e1.trans (BigIsometricExtension.map_trans E₀ E' _).symm

/-- The base map of a base change is the image of the base map. -/
theorem IsBaseChange.baseMap_eq {E : BigIsometricExtension k w}
    {S' : PowerSeriesModel p E.val (E.i.comp η) t j} (h : S.IsBaseChange E S') (hj : j ≤ n)
    (m : Fin j) :
    S'.baseMap hj m = MvPowerSeries.map (E.i : P →+* E.Q) (S.baseMap hj m) := by
  unfold baseMap
  rw [h.2 ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl]
  ext J
  exact coeff_map _ _ _

/-- **Fibre coordinates pass to base changes.** -/
theorem HasFibreCoordinates.of_isBaseChange (hP : IsLargeValuedField k w)
    {E : BigIsometricExtension k w} {S' : PowerSeriesModel p E.val (E.i.comp η) t j}
    (h : S.IsBaseChange E S') (hS : S.HasFibreCoordinates) : S'.HasFibreCoordinates := by
  obtain ⟨Y, hY, hG⟩ := hS
  refine ⟨fun l => MvPowerSeries.map (E.i : P →+* E.Q) (Y l), fun l => ⟨?_, fun u => ?_⟩,
    fun G u => ?_⟩
  · refine Submodule.span_induction (p := fun f _ => MvPowerSeries.map (E.i : P →+* E.Q) f ∈
      Submodule.span E.Q (Set.range S'.Φ)) ?_ ?_ ?_ ?_ (hY l).1
    · rintro _ ⟨g, rfl⟩
      have hmem : (g : K) ∈ S'.M := by
        rw [h.1]
        exact g.2
      exact Submodule.subset_span ⟨⟨g, hmem⟩, h.2 g ⟨g, hmem⟩ rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro f g _ _ hf hg
      rw [map_add]
      exact Submodule.add_mem _ hf hg
    · intro a f _ hf
      have : MvPowerSeries.map (E.i : P →+* E.Q) (a • f) =
          E.i a • MvPowerSeries.map (E.i : P →+* E.Q) f := by
        ext u
        simp [coeff_map]
      rw [this]
      exact Submodule.smul_mem _ _ hf
  · rw [coeff_map]
    exact (E.val_i _).trans_le ((hY l).2 u)
  · simp only [restrictVars_map]
    exact exists_coeff_aeval_map (E.i : P →+* E.Q) E.val_i hP.isSphericallyComplete hP.surjective
      (fun l => restrictVars (fun m : Fin n => j ≤ (m : ℕ)) (Y l)) hG G u

/-- **Quotient coordinates pass to base changes.** Mapped along `E₀`, quotient coordinates of `S`
are quotient coordinates of the same kind for every base change of `S` to `E₀`. -/
theorem IsQuotientCoordinates.of_isBaseChange (hp : p ≠ 0) {hj : j ≤ n} {κ : QuotientKind}
    {W β : Fin j → MvPowerSeries (Fin j) P} (hW : S.IsQuotientCoordinates hj κ W β)
    {E₀ : BigIsometricExtension k w} {S₀ : PowerSeriesModel p E₀.val (E₀.i.comp η) t j}
    (h₀ : S.IsBaseChange E₀ S₀) :
    S₀.IsQuotientCoordinates hj κ (fun m => MvPowerSeries.map (E₀.i : P →+* E₀.Q) (W m))
      (fun m => MvPowerSeries.map (E₀.i : P →+* E₀.Q) (β m)) where
  isQuotientPolydisc := hW.isQuotientPolydisc_baseChange E₀
  isQuotientPolydisc_baseChange E' := by
    simp only [← BigIsometricExtension.map_trans]
    exact hW.isQuotientPolydisc_baseChange (E₀.trans E')
  exists_isArtinSchreierTower := by
    obtain ⟨r, hr⟩ := hW.exists_isArtinSchreierTower
    exact ⟨r, hr.map (E₀.i : P →+* E₀.Q) E₀.val_i hp⟩
  baseMap_eq m := by
    refine ⟨(hW.baseMap_eq m).1.map (E₀.i : P →+* E₀.Q) E₀.val_i, ?_⟩
    rw [h₀.baseMap_eq hj m, (hW.baseMap_eq m).2,
      map_subst (hasSubst_of_constantCoeff_zero fun m => (hW.isQuotientPolydisc.1 m).2)]
  separates a a' ha ha' := hW.separates_baseChange E₀ S₀ h₀ a a' ha ha'
  separates_baseChange E' S' h' a a' ha ha' := by
    simp only [← BigIsometricExtension.map_trans]
    exact hW.separates_baseChange (E₀.trans E') S' (h₀.trans h') a a' ha ha'

end PowerSeriesModel

/-- A state frame has a nonzero exponent `p`: for `p = 0` the approximation property of the graded
`p`-basis would make every element of absolute value less than `1` have absolute value `1`. -/
theorem StateFrame.p_ne_zero {v : Valuation K ℝ≥0} {s : ℕ} (h : StateFrame k p v t s) : p ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx0, hx1⟩ := h.isNontrivial.exists_val_nontrivial
  have hx : x ≠ 0 := fun h => hx0 (by rw [h, map_zero])
  obtain ⟨y, hy, hy1⟩ : ∃ y : K, y ≠ 0 ∧ v y < 1 := by
    rcases lt_or_gt_of_ne hx1 with h1 | h1
    · exact ⟨x, hx, h1⟩
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h1
  set c : K := ∑ I : BaseIndex n s → Fin 0, ∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)
  have key : ∀ g : K, g ≠ 0 → v (g - c) < v g := fun g hg => by
    obtain ⟨a, ha⟩ := h.isGradedPBasis.2.2 g hg
    simpa [c] using ha
  have h1 : v c = 1 := by
    have := key 1 one_ne_zero
    rw [map_one] at this
    rw [show c = 1 - (1 - c) by ring, Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one]),
      map_one]
  have h2 : v c = v y := by
    rw [show c = y - (y - c) by ring, Valuation.map_sub_eq_of_lt_left _ (key y hy)]
  exact (h1 ▸ h2 ▸ hy1).false

/-- **The state of a level model passes to base changes.** For a model at a level of the descent and
a base change `S₀` of it to a big extension `E₀`, `S₀` has fibre coordinates, and the images of
`W, β` are quotient coordinates of the same kind for `S₀`. -/
theorem IsLevelModel.of_isBaseChange {v : Valuation K ℝ≥0} {s : ℕ} {hj : j ≤ n}
    {κ : QuotientKind} {S : PowerSeriesModel p w η t j} {W β : Fin j → MvPowerSeries (Fin j) P}
    (hS : IsLevelModel k p v w η t s j hj κ S W β) {E₀ : BigIsometricExtension k w}
    {S₀ : PowerSeriesModel p E₀.val (E₀.i.comp η) t j} (h₀ : S.IsBaseChange E₀ S₀) :
    S₀.HasFibreCoordinates ∧
      S₀.IsQuotientCoordinates hj κ (fun m => MvPowerSeries.map (E₀.i : P →+* E₀.Q) (W m))
        (fun m => MvPowerSeries.map (E₀.i : P →+* E₀.Q) (β m)) :=
  ⟨hS.hasFibreCoordinates.of_isBaseChange hS.isLarge h₀,
    hS.isQuotientCoordinates.of_isBaseChange hS.stateFrame.p_ne_zero h₀⟩

end BaseChange

end Model

end Singularity
