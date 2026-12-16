/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubePushField
import Singularity.Frames.GaussFixed

/-!
# Bounds on rational functions descend along a restriction of cube frames

This file is part of item PC.9 of Statement P on issue #1432 (Theorem 7.12 of Volume 10, the cell decomposition). Let `q : X_{S′} ⟶ X_S` be a restriction of cube frames of `A`, where `S′` is `S` with the new variables `t_{ν i}` added, and let `η` be a point of the link of `X_{S′}` that is graded in the monomials `t^n`. If `|κ y|_η ≤ c` for a rational function `y` on `X_S`, then `|y| ≤ c` at the restriction of `η` along `q`. The bound `NormLE.comap` goes the other way, up the restriction.

## The proof

Write `κ y = A / B` with `A`, `B` sections of `X_{S′}` over the torus stable affine open set `U_x` at the centre `x` of `η`, and `|A|_η ≤ c |B|_η`. Over `U_x` these are polynomials `A = ∑_d P_d t^d` and `B = ∑_d Q_d t^d` in the new coordinates, with coefficients that are sections of `X_S` over `U_{q x}`. Since `T_i ↦ t_{ν i}` is injective on the polynomials over the function field of `X_S`, `y Q_d = P_d` for every `d`. Each coefficient is in turn a sum of terms `a t^m` with `a` from the local ring of `X`, so `A` is a sum of terms `a t^m t^d` with distinct exponents, and the grading of `η` bounds the norm of `P_d t^d` by `|A|_η`. Take `d₀` with `|Q_{d₀} t^{d₀}|_η` largest. Then `|B|_η ≤ |Q_{d₀} t^{d₀}|_η` by the ultrametric inequality, and `|P_{d₀}| |t^{d₀}| ≤ |A| ≤ c |B| ≤ c |Q_{d₀}| |t^{d₀}|` at `η`, so `P_{d₀} / Q_{d₀}` is a witness for `|y| ≤ c` at the restriction.

## Main results

* `LinkFrame.CubeFrame.Restricts.normLE_restrictLink`: the bound `|y| ≤ c` descends from `η` to its restriction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- A bound `|y|_w ≤ c` has a witness `F / G` with `F`, `G` sections over an affine open set `U` containing the centre: write the witnesses from the local ring as fractions of sections and clear the denominators, which are units at the centre. -/
private theorem BethPoint.NormLE.exists_germ {X : Scheme.{u}} [IsIntegral X] {w : BethPoint X}
    {U : X.Opens} (hU : IsAffineOpen U) (hw : w.centre ∈ U) {y : X.functionField} {c : ℝ}
    (h : w.NormLE y c) : ∃ F G : Γ(X, U), 0 < w.seminorm (X.presheaf.germ U _ hw G) ∧
      y * algebraMap _ X.functionField (X.presheaf.germ U _ hw G) =
        algebraMap _ X.functionField (X.presheaf.germ U _ hw F) ∧
      w.seminorm (X.presheaf.germ U _ hw F) ≤ c * w.seminorm (X.presheaf.germ U _ hw G) := by
  obtain ⟨a, b, hb, hab, hle⟩ := h
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨w.centre, hw⟩
  have := hU.isLocalization_stalk ⟨w.centre, hw⟩
  have eg : ∀ f, X.presheaf.germ U w.centre hw f = algebraMap Γ(X, U) _ f := fun _ => rfl
  have hpos (t : (hU.primeIdealOf ⟨w.centre, hw⟩).asIdeal.primeCompl) :
      0 < w.seminorm (algebraMap Γ(X, U) _ t) := by
    obtain ⟨v, hv⟩ := IsLocalization.map_units (X.presheaf.stalk w.centre) t
    refine lt_of_le_of_ne (apply_nonneg _ _) fun h0 => ?_
    have h1 := map_mul w.seminorm (v : X.presheaf.stalk w.centre) ↑v⁻¹
    rw [Units.mul_inv, map_one, hv, ← h0, zero_mul] at h1
    exact one_ne_zero h1
  obtain ⟨⟨sa, ta⟩, ha⟩ := IsLocalization.surj (hU.primeIdealOf ⟨w.centre, hw⟩).asIdeal.primeCompl a
  obtain ⟨⟨sb, tb⟩, hb'⟩ := IsLocalization.surj (hU.primeIdealOf ⟨w.centre, hw⟩).asIdeal.primeCompl b
  refine ⟨sa * tb, sb * ta, ?_, ?_, ?_⟩
  · simp only [eg, map_mul]
    rw [← hb', map_mul]
    exact mul_pos (mul_pos hb (hpos tb)) (hpos ta)
  · simp only [eg, map_mul]
    rw [← ha, ← hb']
    simp only [map_mul]
    rw [← hab]
    ring
  · simp only [eg, map_mul]
    rw [← ha, ← hb', map_mul, map_mul]
    calc _ = w.seminorm a * (w.seminorm (algebraMap Γ(X, U) _ ta) *
          w.seminorm (algebraMap Γ(X, U) _ tb)) := by ring
      _ ≤ (c * w.seminorm b) * (w.seminorm (algebraMap Γ(X, U) _ ta) *
          w.seminorm (algebraMap Γ(X, U) _ tb)) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      _ = _ := by ring

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S S' : Finset Patching.Var}

/-- The graded inequality for a sum indexed by any type: the exponents only need to be distinct on `S`. -/
private theorem IsGaussGraded.le_sum {C : A.CubeFrame S} {u : C.frame.Link}
    (h : C.IsGaussGraded u) {ι : Type*} (s : Finset ι) (e : ι → Patching.Var → ℕ)
    (c : ι → C.frame.X.presheaf.stalk u.centre) (hc : ∀ i ∈ s, ∃ a, C.proj.stalkMap u.centre a = c i)
    (he : ∀ i ∈ s, ∀ j ∈ s, (∀ x ∈ S, e i x = e j x) → i = j) {m : ι} (hm : m ∈ s) :
    u.seminorm (c m * C.germMonomial u.centre (e m)) ≤
      u.seminorm (∑ i ∈ s, c i * C.germMonomial u.centre (e i)) := by
  classical
  let r : ι → S → ℕ := fun i v => e i v
  have hr (i : ι) : C.germMonomial u.centre (extendExp (r i)) = C.germMonomial u.centre (e i) :=
    Finset.prod_congr rfl fun v hv => congrArg (C.coordGerm u.centre v ^ ·) (extendExp_apply (r i) ⟨v, hv⟩)
  have hinj : Set.InjOn r s := fun i hi j hj hij => he i hi j hj fun x hx => congrFun hij ⟨x, hx⟩
  let c₀ : (S → ℕ) → C.frame.X.presheaf.stalk u.centre := fun f => ∑ i ∈ s.filter (r · = f), c i
  have hc₀ (i : ι) (hi : i ∈ s) : c₀ (r i) = c i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨hi, rfl⟩) fun j hj hji =>
      absurd (hinj (Finset.mem_filter.1 hj).1 hi (Finset.mem_filter.1 hj).2) hji
  have key := h (S → ℕ) (s.image r) extendExp c₀ (fun f hf => ?_) (fun f _ f' _ hff => funext fun v => ?_)
    (r m) (Finset.mem_image_of_mem r hm)
  · have e₂ : ∑ i ∈ s, c₀ (r i) * C.germMonomial u.centre (extendExp (r i)) =
        ∑ i ∈ s, c i * C.germMonomial u.centre (e i) :=
      Finset.sum_congr rfl fun i hi => by rw [hc₀ i hi, hr]
    rwa [Finset.sum_image hinj, e₂, hc₀ m hm, hr] at key
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨a, ha⟩ := hc i hi
    exact ⟨a, ha.trans (hc₀ i hi).symm⟩
  · have h' := hff v v.2
    rwa [extendExp_apply, extendExp_apply] at h'

variable {C : A.CubeFrame S} {C' : A.CubeFrame S'} {q : C'.frame.X ⟶ C.frame.X}
  {s : ℕ} {ν : Fin s → S'} {κ : C.frame.X.functionField →+* C'.frame.X.functionField}

/-- **Bounds descend along a restriction.** Let `q : X_{S′} ⟶ X_S` be a restriction of cube frames, where `S′` is `S` with the variables `ν i` added, and `κ` the map of function fields. If `η` is a point of the link of `X_{S′}` graded in the monomials `t^n` and `|κ y|_η ≤ c`, then `|y| ≤ c` at the restriction of `η` along `q`. -/
theorem Restricts.normLE_restrictLink (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C'.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hν : Function.Injective ν) (hνS : ∀ i, (ν i : Patching.Var) ∉ S)
    (hS' : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) {η : C'.frame.Link}
    (hg : C'.IsGaussGraded η) {y : C.frame.X.functionField} {c : ℝ}
    (h : η.toBethPoint.NormLE (κ y) c) : (restrictLink hq η).toBethPoint.NormLE y c := by
  classical
  obtain ⟨hST, hp, -, -⟩ := id hq
  have hU := hq.stableOpen_eq η.centre
  have hx := C'.frame.mem_stableOpen η.centre
  have hx₀ : q η.centre ∈ (C.frame.stableOpen (q η.centre) : C.frame.X.Opens) := hU.le hx
  obtain ⟨F, G, hG, hFG, hle⟩ := BethPoint.NormLE.exists_germ (C'.frame.stableOpen η.centre).2 hx h
  have hb := hq.bijective_mvEval₂_appLE hν hνS hS' (C.frame.stableOpen (q η.centre)).2 hU
  obtain ⟨P, rfl⟩ := hb.2 F
  obtain ⟨Q, rfl⟩ := hb.2 G
  -- the coefficients: `y Q_d = P_d`
  have hcoef (d : ULift.{u} (Fin s) →₀ ℕ) :
      y * algebraMap _ _ (C.frame.X.presheaf.germ _ _ hx₀ (Q.coeff d)) =
        algebraMap _ _ (C.frame.X.presheaf.germ _ _ hx₀ (P.coeff d)) := by
    have e : MvPolynomial.C y * Q.map (sectionsToFunctionField _ _ hx₀) =
        P.map (sectionsToFunctionField _ _ hx₀) := by
      refine hq.injective_pushEval hκ hν hνS hS' ?_
      rw [map_mul, ← sectionsToFunctionField_mvEval₂_appLE hκ ν hU.le _ hx,
        ← sectionsToFunctionField_mvEval₂_appLE hκ ν hU.le _ hx]
      exact (congrArg (· * _) (MvPolynomial.eval₂Hom_C _ _ y)).trans hFG
    have e' := congrArg (·.coeff d) e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at e'
    exact e'
  -- the germ of a polynomial in the new coordinates
  let Ξ (d : ULift.{u} (Fin s) →₀ ℕ) : C'.frame.X.presheaf.stalk η.centre :=
    ∏ i, C'.coordGerm η.centre (ν i.down) ^ d i
  have hexp (R : MvPolynomial (ULift.{u} (Fin s)) Γ(C.frame.X, C.frame.stableOpen (q η.centre))) :
      C'.frame.X.presheaf.germ _ _ hx (MvPolynomial.eval₂ (q.appLE _ _ hU.le).hom
        (fun i => C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord (ν i.down))) R) =
          ∑ d ∈ R.support, q.stalkMap η.centre
            (C.frame.X.presheaf.germ _ _ hx₀ (R.coeff d)) * Ξ d := by
    rw [MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_prod]
    congr 1
    · rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply,
        Scheme.Hom.germ_stalkMap_apply]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, TopCat.Presheaf.germ_res_apply, coordGerm_of_mem]
  -- the exponent of `a t^m t^d` with `m` on `S` and `d` on the new variables
  let E (d : ULift.{u} (Fin s) →₀ ℕ) (m : S → ℕ) (v : Patching.Var) : ℕ :=
    extendExp m v + ∑ i, if ((ν i.down : S') : Patching.Var) = v then d i else 0
  have hE₁ (d : ULift.{u} (Fin s) →₀ ℕ) (m : S → ℕ) (v : S) : E d m v = m v := by
    have h2 : ∑ i : ULift.{u} (Fin s), (if ((ν i.down : S') : Patching.Var) = v then d i else 0) =
        0 := Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => (hνS i.down (h ▸ v.2)).elim
    show extendExp m _ + _ = _
    rw [extendExp_apply, h2, add_zero]
  have hE₂ (d : ULift.{u} (Fin s) →₀ ℕ) (m : S → ℕ) (i : ULift.{u} (Fin s)) :
      E d m (ν i.down) = d i := by
    have h1 : extendExp m ((ν i.down : S') : Patching.Var) = 0 := by simp [extendExp, hνS i.down]
    have h2 : ∑ j : ULift.{u} (Fin s),
        (if ((ν j.down : S') : Patching.Var) = ν i.down then d j else 0) = d i := by
      rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right_iff.2 fun h =>
        (hji (ULift.down_injective (hν (Subtype.ext h)))).elim) fun h => (h (Finset.mem_univ i)).elim]
      simp
    show extendExp m _ + _ = _
    rw [h1, h2, zero_add]
  have hmon (d : ULift.{u} (Fin s) →₀ ℕ) (m : S → ℕ) :
      (∏ v ∈ S, C'.coordGerm η.centre v ^ extendExp m v) * Ξ d =
        C'.germMonomial η.centre (E d m) := by
    simp only [germMonomial, E, pow_add, Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_subset hST fun v _ hv => by
        rw [show extendExp m v = 0 by simp [extendExp, hv], pow_zero]
    · simp_rw [Ξ, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_eq_single_of_mem ((ν i.down : S') : Patching.Var) (ν i.down).2
        fun v _ hv => by rw [ite_eq_right_iff.2 fun h => (hv h.symm).elim, pow_zero]]
      simp
  -- the grading: `|P_d t^d|_η ≤ |A|_η`
  have hgauss (d : ULift.{u} (Fin s) →₀ ℕ) :
      η.seminorm (q.stalkMap η.centre (C.frame.X.presheaf.germ _ _ hx₀ (P.coeff d)) * Ξ d) ≤
        η.seminorm (C'.frame.X.presheaf.germ _ _ hx (MvPolynomial.eval₂ (q.appLE _ _ hU.le).hom
          (fun i => C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord (ν i.down))) P)) := by
    by_cases hd : d ∉ P.support
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, map_zero, zero_mul, map_zero]
      exact apply_nonneg _ _
    have hV := C.stableOpen_eq (q η.centre)
    have hpx := A.mem_stableOpen (C.proj (q η.centre))
    choose sm b hsm using fun d => C.exists_germ_eq_sum (A.stableOpen (C.proj (q η.centre))).2 hV
      hx₀ hpx (P.coeff d)
    let γ (d : ULift.{u} (Fin s) →₀ ℕ) (m : S → ℕ) : C'.frame.X.presheaf.stalk η.centre :=
      q.stalkMap η.centre (C.proj.stalkMap (q η.centre) (A.X.presheaf.germ _ _ hpx (b d m)))
    have hT (d : ULift.{u} (Fin s) →₀ ℕ) :
        q.stalkMap η.centre (C.frame.X.presheaf.germ _ _ hx₀ (P.coeff d)) * Ξ d =
          ∑ m ∈ sm d, γ d m * C'.germMonomial η.centre (E d m) := by
      rw [hsm, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, mul_assoc, hq.stalkMap_germMonomial, hmon]
    have hsum := hexp P
    rw [Finset.sum_congr rfl fun d _ => hT d, Finset.sum_sigma'] at hsum
    rw [hsum, hT]
    refine seminorm_sum_le η.le_one _ _ (apply_nonneg _ _) fun n hn => ?_
    refine IsGaussGraded.le_sum hg (P.support.sigma sm) (fun p => E p.1 p.2) (fun p => γ p.1 p.2)
      (fun p _ => ?_) ?_ (m := (⟨d, n⟩ : Σ _ : ULift.{u} (Fin s) →₀ ℕ, S → ℕ))
      (Finset.mem_sigma.2 ⟨not_not.1 hd, hn⟩)
    · obtain ⟨a, ha⟩ := exists_eq_stalkMap_comp hp η.centre (A.X.presheaf.germ _ _ hpx (b p.1 p.2))
      exact ⟨a, ha.symm⟩
    · rintro ⟨d₁, m₁⟩ - ⟨d₂, m₂⟩ - h12
      have hm : m₁ = m₂ := funext fun v =>
        (hE₁ d₁ m₁ v).symm.trans ((h12 v (hST v.2)).trans (hE₁ d₂ m₂ v))
      have hd : d₁ = d₂ := Finsupp.ext fun i =>
        (hE₂ d₁ m₁ i).symm.trans ((h12 _ (ν i.down).2).trans (hE₂ d₂ m₂ i))
      subst hm hd
      rfl
  -- the largest term of `B`
  have hQ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [MvPolynomial.coe_eval₂Hom, hexp Q, h0, Finset.sum_empty, map_zero] at hG
    exact lt_irrefl _ hG
  obtain ⟨d₀, -, hmax⟩ := Finset.exists_max_image Q.support (fun d => η.seminorm
    (q.stalkMap η.centre (C.frame.X.presheaf.germ _ _ hx₀ (Q.coeff d)) * Ξ d)) hQ
  have hBle : η.seminorm (C'.frame.X.presheaf.germ _ _ hx (MvPolynomial.eval₂ (q.appLE _ _ hU.le).hom
      (fun i => C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord (ν i.down))) Q)) ≤
        η.seminorm (q.stalkMap η.centre (C.frame.X.presheaf.germ _ _ hx₀ (Q.coeff d₀))) *
          η.seminorm (Ξ d₀) := by
    rw [hexp Q, ← map_mul]
    exact seminorm_sum_le η.le_one _ _ (apply_nonneg _ _) hmax
  have hA := hgauss d₀
  rw [map_mul] at hA
  have ht : 0 < η.seminorm (Ξ d₀) := lt_of_le_of_ne (apply_nonneg _ _) fun h0 => by
    rw [← h0, mul_zero] at hBle
    exact (hG.trans_le hBle).false
  have hb0 : 0 < η.seminorm (q.stalkMap η.centre (C.frame.X.presheaf.germ _ _ hx₀ (Q.coeff d₀))) :=
    lt_of_le_of_ne (apply_nonneg _ _) fun h0 => by
      rw [← h0, zero_mul] at hBle
      exact (hG.trans_le hBle).false
  have hc : 0 ≤ c := le_of_mul_le_mul_right (by rw [zero_mul]; exact (apply_nonneg _ _).trans hle) hG
  refine ⟨C.frame.X.presheaf.germ _ _ hx₀ (P.coeff d₀), C.frame.X.presheaf.germ _ _ hx₀ (Q.coeff d₀),
    hb0, hcoef d₀, le_of_mul_le_mul_right ?_ ht⟩
  calc _ ≤ _ := hA
    _ ≤ _ := hle
    _ ≤ c * (η.seminorm (q.stalkMap η.centre (C.frame.X.presheaf.germ _ _ hx₀ (Q.coeff d₀))) *
          η.seminorm (Ξ d₀)) := mul_le_mul_of_nonneg_left hBle hc
    _ = c * η.seminorm (q.stalkMap η.centre (C.frame.X.presheaf.germ _ _ hx₀ (Q.coeff d₀))) *
          η.seminorm (Ξ d₀) := by ring

end LinkFrame.CubeFrame

end Singularity
