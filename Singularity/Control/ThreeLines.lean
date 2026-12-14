/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.PrimeBranches
import Singularity.Control.ValidLocus
import Singularity.Link.AffineLink
import Singularity.Link.Gauss
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.Normalization

/-!
# A valid locus that is not open

This file proves the part of Proposition 9.4.2(b) of Volume 10 of the handbook that shows the valid locus `Val(𝒪)` of `(𝔸², x y (x + y))` is not open: the point `w₀ = e^{-ord_x}` is a limit of points of the link centred at the origin, and no point of `Val(𝒪)` is centred at the origin.

A normalized blowup of a normal integral scheme along the unit ideal is an isomorphism, so the unit ideal is good at a point `w` only when the centre of `w` is log regular (`mem_logRegularLocus_of_isGoodAt_top`). The origin of `𝔸²` is not log regular for `x y (x + y)` (`originPoint_notMem_logRegularLocus`), so no point of `Val(𝒪)` is centred there.

For `0 ≤ b < 1/3` let `w_b` be the monomial point with `|x| = e^{-(1 - 2b)}` and `|y| = e^{-b}` (`planePoint`), the Gauss seminorm of `k[x, y]` with these radii over the trivial absolute value of `k` (Definition 7.2.2). Then `|x + y| = e^{-b}`, so `|x y (x + y)| = e^{-1}` and `w_b` lies in the normalized link. For `b > 0` both `|x|` and `|y|` are below `1`, so `w_b` is centred at the origin. The point `w₀` has `|y| = 1`, so it is centred at the generic point of the line `x = 0`. By Proposition 7.3.4(1) the topology of the link of an affine scheme is that of pointwise convergence on the ring of sections, and every value `|f|_{w_b}` is a maximum of finitely many exponentials in `b`, so `b ↦ w_b` is continuous (`continuous_planePoint`) and `w_b → w₀`.

## Main results

* `IsNormalizedBlowup.isIso_of_top`: a normalized blowup along the unit ideal of an integral locally Noetherian scheme with integrally closed local rings is an isomorphism.
* `mem_logRegularLocus_of_isGoodAt_top`: if the unit ideal is good at `w` for `π`, the centre of `w` is in the log regular locus of `π`.
* `planePoint`, `continuous_planePoint`: the monomial points `w_b` of the normalized link of `(𝔸², x y (x + y))`, continuous in `b`.
* `planePoint_centre_eq_originPoint`, `planePoint_zero_centre_ne_originPoint`: `w_b` is centred at the origin for `b > 0`, and `w₀` is not.
* `validLocus_top_threeLines_subset`: no point of `Val(𝒪)` is centred at the origin.
* `planePoint_zero_notMem_interior_validLocus`: Proposition 9.4.2(b), `w₀` is not in the interior of `Val(𝒪)`.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Filter Topology

universe u

namespace Singularity

section Unit

variable {X Y : Scheme.{u}}

/-- A normalized blowup `f : Y ⟶ X` along the unit ideal of an integral locally Noetherian scheme with integrally closed local rings is an isomorphism, since it is an isomorphism over the complement of the support of the unit ideal, which is all of `X`. -/
theorem IsNormalizedBlowup.isIso_of_top [IsLocallyNoetherian X] [IsIntegral X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {f : Y ⟶ X}
    (hf : IsNormalizedBlowup f ⊤) : IsIso f := by
  have h := hf.isIso_restrict_supportCompl hX
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun _ : PUnit.{u + 1} => supportCompl (⊤ : X.IdealSheafData)) ?_ fun _ => h
  ext x
  simp [supportCompl]

/-- If the unit ideal is good at a point `w` of `X^beth` for `π`, the centre of `w` is in the log regular locus of `π`: the normalized blowup along the unit ideal is an isomorphism (`IsNormalizedBlowup.isIso_of_top`), and its local ring at the centre of the point over `w` has a log chart. -/
theorem mem_logRegularLocus_of_isGoodAt_top [IsLocallyNoetherian X] [IsIntegral X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {p : ℕ} {π : X.IdealSheafData}
    {w : BethPoint X} (hw : IsGoodAt p π ⊤ w) : w.centre ∈ logRegularLocus π := by
  obtain ⟨Y, f, hf, w', ⟨hc, -⟩, C, -⟩ := hw
  have := hf.isIso_of_top hX
  let ψ := (asIso (f.stalkMap w'.centre)).commRingCatIsoToRingEquiv
  have hmap : (stalkIdeal π (f w'.centre)).map ψ = pullbackIdealAt f π w'.centre := rfl
  have hR : IsLogRegular (X.presheaf.stalk (f w'.centre)) (stalkIdeal π (f w'.centre)) :=
    ⟨C.mapEquiv ψ.symm (by rw [← hmap]; exact Ideal.map_of_equiv ψ)⟩
  rw [← hc]
  exact hR

end Unit

section Plane

variable (k : Type u) [Field k]

/-- The trivial absolute value of a field is ultrametric. -/
theorem isNonarchimedean_one_mulRingSeminorm [DecidableEq k] :
    IsNonarchimedean (1 : MulRingSeminorm k) := by
  intro a b
  simp only [MulRingSeminorm.apply_one]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · simp only [ha, hb, ite_false, max_self]
      split_ifs <;> norm_num

/-- The radii `(e^{-(1 - 2b)}, e^{-b})` of the monomial point `w_b` of Proposition 9.4.2(b). -/
noncomputable def planeRadii (b : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-(1 - 2 * b)), Real.exp (-b)]

theorem planeRadii_pos (b : ℝ) (i : Fin 2) : 0 < planeRadii b i := by
  fin_cases i <;> simp [planeRadii, Real.exp_pos]

theorem continuous_planeRadii (i : Fin 2) : Continuous fun b => planeRadii b i := by
  fin_cases i
  · exact Real.continuous_exp.comp (by fun_prop)
  · exact Real.continuous_exp.comp (by fun_prop)

/-- The monomial seminorm of `k[x, y]` with `|x| = e^{-(1 - 2b)}` and `|y| = e^{-b}`: the Gauss seminorm with these radii over the trivial absolute value of `k` (Definition 7.2.2). -/
noncomputable def planeSeminorm (b : ℝ) : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  open scoped Classical in
  gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) (planeRadii b) (planeRadii_pos b)

theorem planeSeminorm_X (b : ℝ) (i : Fin 2) : planeSeminorm k b (X i) = planeRadii b i :=
  gaussSeminorm_X _ _ _ _ i

theorem isNonarchimedean_planeSeminorm (b : ℝ) : IsNonarchimedean (planeSeminorm k b) :=
  isNonarchimedean_gaussSeminorm _ _ _ _

theorem planeSeminorm_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 3)
    (q : MvPolynomial (Fin 2) k) : planeSeminorm k b q ≤ 1 := by
  classical
  refine gaussSeminorm_le_one _ _ _ _ (fun a => ?_) (fun i => ?_) q
  · simp only [MulRingSeminorm.apply_one]
    split_ifs <;> norm_num
  · fin_cases i <;> simp [planeRadii] <;> linarith

/-- For `0 ≤ b < 1/3`, `|x + y|_{w_b} = e^{-b}`, since `|x| < |y|` and the seminorm is ultrametric. -/
theorem planeSeminorm_X_add_X {b : ℝ} (hb : b < 1 / 3) :
    planeSeminorm k b (X 0 + X 1) = Real.exp (-b) := by
  have hlt : Real.exp (-(1 - 2 * b)) < Real.exp (-b) := Real.exp_lt_exp.mpr (by linarith)
  have h0 := planeSeminorm_X k b 0
  have h1 := planeSeminorm_X k b 1
  simp only [planeRadii, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hna := isNonarchimedean_planeSeminorm k b
  refine le_antisymm ((hna _ _).trans (by rw [h0, h1]; exact max_le hlt.le le_rfl)) ?_
  by_contra hcon
  push Not at hcon
  have h := hna (X 0 + X 1) (-X 0)
  rw [add_neg_cancel_comm, map_neg_eq_map, h1, h0] at h
  exact absurd h (not_le.mpr (max_lt hcon hlt))

/-- `|x y (x + y)|_{w_b} = e^{-1}` for `0 ≤ b < 1/3`. -/
theorem planeSeminorm_threeLines {b : ℝ} (hb : b < 1 / 3) :
    planeSeminorm k b (X 0 * X 1 * (X 0 + X 1)) = Real.exp (-1) := by
  rw [map_mul, map_mul, planeSeminorm_X_add_X k hb, planeSeminorm_X, planeSeminorm_X]
  simp only [planeRadii, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The value of `w_b` at a nonzero polynomial is the maximum of `r^t` over its monomials `t`. -/
theorem planeSeminorm_eq_sup' (b : ℝ) {q : MvPolynomial (Fin 2) k} (hq : q.support.Nonempty) :
    planeSeminorm k b q = q.support.sup' hq fun t => t.prod (planeRadii b · ^ ·) := by
  classical
  have hpos : ∀ t : Fin 2 →₀ ℕ, 0 < t.prod (planeRadii b · ^ ·) := fun t =>
    Finset.prod_pos fun i _ => pow_pos (planeRadii_pos b i) _
  have hterm : ∀ t, (1 : MulRingSeminorm k) (q.coeff t) * t.prod (planeRadii b · ^ ·) ≤
      q.support.sup' hq fun t => t.prod (planeRadii b · ^ ·) := by
    intro t
    by_cases ht : t ∈ q.support
    · simp only [MulRingSeminorm.apply_one, mem_support_iff.mp ht, ↓reduceIte, one_mul]
      exact Finset.le_sup' (fun t => t.prod (planeRadii b · ^ ·)) ht
    · rw [notMem_support_iff.mp ht, map_zero, zero_mul]
      exact (hpos _).le.trans (Finset.le_sup' (fun t => t.prod (planeRadii b · ^ ·))
        hq.choose_spec)
  have hval : planeSeminorm k b q =
      ⨆ t, (1 : MulRingSeminorm k) (q.coeff t) * t.prod (planeRadii b · ^ ·) := by
    simp [planeSeminorm, gaussSeminorm_apply, MvPowerSeries.gaussNorm]
  rw [hval]
  refine le_antisymm (ciSup_le hterm) (Finset.sup'_le hq _ fun t ht => ?_)
  refine le_trans ?_ (le_ciSup ⟨_, Set.forall_mem_range.mpr hterm⟩ t)
  simp only [MulRingSeminorm.apply_one, mem_support_iff.mp ht, ↓reduceIte, one_mul, le_refl]

/-- For every polynomial `q`, the value `|q|_{w_b}` is continuous in `b`. -/
theorem continuous_planeSeminorm (q : MvPolynomial (Fin 2) k) :
    Continuous fun b => planeSeminorm k b q := by
  rcases q.support.eq_empty_or_nonempty with hq | hq
  · have : q = 0 := support_eq_empty.mp hq
    subst this
    simp only [map_zero]
    exact continuous_const
  · simp only [planeSeminorm_eq_sup' k _ hq]
    refine Continuous.finset_sup'_apply hq fun t _ => ?_
    exact continuous_finsetProd _ fun i _ => (continuous_planeRadii i).pow _

/-- The seminorm of `w_b` on the ring of sections of `𝔸² = Spec k[x, y]`. -/
noncomputable def planeSectionSeminorm (b : ℝ) :
    MulRingSeminorm Γ(Spec (.of (MvPolynomial (Fin 2) k)), ⊤) where
  toFun f := planeSeminorm k b ((Scheme.ΓSpecIso _).hom.hom f)
  map_zero' := by simp
  add_le' f g := by rw [map_add]; exact map_add_le_add _ _ _
  neg' f := by rw [map_neg, map_neg_eq_map]
  map_one' := by simp
  map_mul' f g := by rw [map_mul, map_mul]

theorem planeSectionSeminorm_apply (b : ℝ) (f : Γ(Spec (.of (MvPolynomial (Fin 2) k)), ⊤)) :
    planeSectionSeminorm k b f = planeSeminorm k b ((Scheme.ΓSpecIso _).hom.hom f) :=
  rfl

/-- The clamped parameter `min (max b 0) (1/4)`, so that `w_b` is defined for every real `b`. -/
noncomputable def planeParam (b : ℝ) : ℝ :=
  min (max b 0) (1 / 4)

theorem planeParam_nonneg (b : ℝ) : 0 ≤ planeParam b :=
  le_min (le_max_right _ _) (by norm_num)

theorem planeParam_lt (b : ℝ) : planeParam b < 1 / 3 :=
  (min_le_right _ _).trans_lt (by norm_num)

theorem planeParam_of_mem {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 4) : planeParam b = b := by
  rw [planeParam, max_eq_left hb0, min_eq_left hb]

/-- The point `w_b` of `𝔸²^beth` with `|x| = e^{-(1 - 2b)}` and `|y| = e^{-b}`, for `b` clamped to `[0, 1/4]`. -/
noncomputable def planeBethPoint (b : ℝ) : BethPoint (Spec (.of (MvPolynomial (Fin 2) k))) :=
  BethPoint.ofSeminorm (isAffineOpen_top _) (planeSectionSeminorm k (planeParam b))
    fun _ => planeSeminorm_le_one k (planeParam_nonneg b) (planeParam_lt b) _

theorem planeBethPoint_centre_mem (b : ℝ) :
    (planeBethPoint k b).centre ∈ (⊤ : (Spec (.of (MvPolynomial (Fin 2) k))).Opens) :=
  trivial

theorem planeBethPoint_sectionValue (b : ℝ) (f : Γ(Spec (.of (MvPolynomial (Fin 2) k)), ⊤)) :
    BethPoint.sectionValue ⊤ (planeBethPoint k b) f =
      planeSeminorm k (planeParam b) ((Scheme.ΓSpecIso _).hom.hom f) :=
  (BethPoint.sectionValue_of_mem (planeBethPoint_centre_mem k b) f).trans
    (BethPoint.ofSeminorm_germ _ _ _ (planeBethPoint_centre_mem k b) f)

/-- Proposition 9.4.2(b) of Volume 10 of the handbook: the monomial point `w_b` of the normalized link `L(𝔸², x y (x + y))` with `|x| = e^{-(1 - 2b)}` and `|y| = e^{-b}`, for `b` clamped to `[0, 1/4]`. It lies in the link since `|x y (x + y)|_{w_b} = e^{-1}`. -/
noncomputable def planePoint (b : ℝ) : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (threeLinesIdeal k) where
  toBethPoint := planeBethPoint k b
  idealNorm_boundary := by
    set A := CommRingCat.of (MvPolynomial (Fin 2) k)
    set f : MvPolynomial (Fin 2) k := X 0 * X 1 * (X 0 + X 1)
    have hs : (threeLinesIdeal k).ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span (({(Scheme.ΓSpecIso A).inv.hom f} : Finset _) : Set Γ(Spec A, ⊤)) := by
      simp [threeLinesIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, f, A]
    rw [BethPoint.idealNorm_eq_sup' _ (planeBethPoint_centre_mem k b) _
      (Finset.singleton_nonempty _) hs, Finset.sup'_singleton,
      ← BethPoint.sectionValue_of_mem, planeBethPoint_sectionValue]
    have hf : (Scheme.ΓSpecIso A).hom.hom ((Scheme.ΓSpecIso A).inv.hom f) = f :=
      Iso.inv_hom_id_apply (Scheme.ΓSpecIso A) f
    rw [hf]
    exact planeSeminorm_threeLines k (planeParam_lt b)

/-- Proposition 9.4.2(b) of Volume 10 of the handbook, the limit `w_b → w₀`: the map `b ↦ w_b` into the normalized link `L(𝔸², x y (x + y))` is continuous. The topology of the link of an affine scheme is that of pointwise convergence on the ring of sections (Proposition 7.3.4(1), `LinkPoint.isEmbedding_sectionValue_top`), and every value `|f|_{w_b}` is continuous in `b`. -/
theorem continuous_planePoint : Continuous (planePoint k) := by
  refine LinkPoint.isEmbedding_sectionValue_top.continuous_iff.mpr (continuous_pi fun f => ?_)
  simp only [Function.comp_def]
  change Continuous fun b => BethPoint.sectionValue ⊤ (planeBethPoint k b) f
  simp only [planeBethPoint_sectionValue]
  exact (continuous_planeSeminorm k _).comp
    ((continuous_id.max continuous_const).min continuous_const)

/-- The centre of `w_b`, as a prime ideal of `k[x, y]`, is `{q | |q|_{w_b} < 1}`. -/
theorem mem_planePoint_centre_iff (b : ℝ) (q : MvPolynomial (Fin 2) k) :
    q ∈ (planePoint k b).centre.asIdeal ↔ planeSeminorm k (planeParam b) q < 1 := by
  set A := CommRingCat.of (MvPolynomial (Fin 2) k)
  have h := BethPoint.sectionValue_lt_one_iff (U := ⊤) (w := planeBethPoint k b)
    (planeBethPoint_centre_mem k b)
    ((Scheme.ΓSpecIso A).inv.hom q)
  rw [planeBethPoint_sectionValue, basicOpen_eq_of_affine] at h
  have hq : (Scheme.ΓSpecIso A).hom.hom ((Scheme.ΓSpecIso A).inv.hom q) = q :=
    Iso.inv_hom_id_apply (Scheme.ΓSpecIso A) q
  rw [hq] at h
  rw [h]
  exact ((PrimeSpectrum.mem_basicOpen _ _).not.trans not_not).symm

/-- For `0 < b ≤ 1/4` the point `w_b` is centred at the origin of `𝔸²`, since `|x| < 1` and `|y| < 1`. -/
theorem planePoint_centre_eq_originPoint {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 4) :
    (planePoint k b).centre = originPoint k := by
  have hp := planeParam_of_mem hb0.le hb
  have hle : planeOriginIdeal k ≤ (planePoint k b).centre.asIdeal := by
    rw [planeOriginIdeal_eq_span, Ideal.span_le]
    rintro _ (rfl | rfl) <;> refine (mem_planePoint_centre_iff k b _).mpr ?_ <;>
      simp only [hp, planeSeminorm_X, planeRadii, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.exp_lt_one_iff] <;> linarith
  have heq := (planeOriginIdeal_isMaximal k).eq_of_le (planePoint k b).centre.isPrime.ne_top hle
  exact PrimeSpectrum.ext heq.symm

/-- The point `w₀` is not centred at the origin of `𝔸²`, since `|y|_{w₀} = 1`. -/
theorem planePoint_zero_centre_ne_originPoint : (planePoint k 0).centre ≠ originPoint k := by
  intro h
  have hy : (X 1 : MvPolynomial (Fin 2) k) ∈ (planePoint k 0).centre.asIdeal := by
    rw [h]
    change X 1 ∈ planeOriginIdeal k
    rw [planeOriginIdeal_eq_span]
    exact Ideal.subset_span (by simp)
  rw [mem_planePoint_centre_iff, planeParam_of_mem le_rfl (by norm_num), planeSeminorm_X] at hy
  simp [planeRadii] at hy

/-- The local rings of `𝔸² = Spec k[x, y]` are integrally closed, since `k[x, y]` is a unique factorization domain. -/
theorem isIntegrallyClosed_stalk_plane (x : Spec (.of (MvPolynomial (Fin 2) k))) :
    IsIntegrallyClosed ((Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalk x) := by
  have : IsIntegrallyClosed Γ(Spec (.of (MvPolynomial (Fin 2) k)), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm
  exact isIntegrallyClosed_stalk_of_isAffineOpen (isAffineOpen_top _) x trivial

/-- Proposition 9.4.2(b) of Volume 10 of the handbook: no point of the valid locus `Val(𝒪)` of `(𝔸², x y (x + y))` is centred at the origin, since the unit ideal is good only at points with log regular centre (`mem_logRegularLocus_of_isGoodAt_top`) and the origin is not log regular (`originPoint_notMem_logRegularLocus`). -/
theorem validLocus_top_threeLines_subset (p : ℕ) :
    validLocus p (threeLinesIdeal k) ⊤ ⊆ {w | w.centre ≠ originPoint k} := by
  intro w hw hc
  have := mem_logRegularLocus_of_isGoodAt_top (isIntegrallyClosed_stalk_plane k) hw
  rw [hc] at this
  exact originPoint_notMem_logRegularLocus k this

/-- Proposition 9.4.2(b) of Volume 10 of the handbook: the point `w₀ = e^{-ord_x}` of the link of `(𝔸², x y (x + y))` is not in the interior of the valid locus `Val(𝒪)`. It is the limit of the points `w_b`, `b → 0⁺` (`continuous_planePoint`), which are centred at the origin (`planePoint_centre_eq_originPoint`) and so are not in `Val(𝒪)` (`validLocus_top_threeLines_subset`). -/
theorem planePoint_zero_notMem_interior_validLocus (p : ℕ) :
    planePoint k 0 ∉ interior (validLocus p (threeLinesIdeal k) ⊤) := by
  intro h
  have hev : ∀ᶠ b in 𝓝[>] (0 : ℝ), planePoint k b ∈ interior (validLocus p (threeLinesIdeal k) ⊤) :=
    nhdsWithin_le_nhds ((continuous_planePoint k).continuousAt (isOpen_interior.mem_nhds h))
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧ b ≤ 1 / 4 :=
    (eventually_nhdsWithin_of_forall fun b hb => hb).and
      (nhdsWithin_le_nhds (eventually_le_nhds (by norm_num)))
  obtain ⟨b, hb, hb0, hb4⟩ := (hev.and hsmall).exists
  exact validLocus_top_threeLines_subset k p (interior_subset hb)
    (planePoint_centre_eq_originPoint k hb0 hb4)

end Plane

end Singularity
