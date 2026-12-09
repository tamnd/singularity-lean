/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingVisible

/-!
# The skeleton point `w_{1/2}` is not interior to the visible set

Example 9.4.6 of Volume 10 of the handbook works on the plane `𝔸²_k = Spec k[x, y]` with the boundary `π = (x y)`, with `I = 𝒪` and `J = (x + y, x²)`. By `Singularity.visibleSet_sumSquareIdeal`, `Vis_𝒪(J) = {w : |x + y|_w ≥ e^{-1/2}}`. This file shows that the skeleton point `w_{1/2}` lies in `Vis_𝒪(J)` but not in its interior.

Put `z = x + y`, so that `(x, z)` is a regular system of parameters at the origin. For `t ≥ 0` the point `w'_t` is the monomial point in `(x, z)` with `|x| = e^{-1/2}` and `|z| = e^{-1/2 - t}`: the value of a polynomial `f` is the Gauss norm of `f(x, z - x)` with these radii. Then `|y|_{w'_t} = |z - x|_{w'_t} = e^{-1/2}`, so `|x y|_{w'_t} = e⁻¹` and `w'_t` is a point of the link. The point `w'_0` is the monomial point with equal weights `1/2` in `(x, z)`, which is `w_{1/2} = e^{-ord_0/2}`, and `|x + y|_{w'_0} = e^{-1/2}`, so it lies in `Vis_𝒪(J)`. For `t > 0`, `|x + y|_{w'_t} = e^{-1/2 - t} < e^{-1/2}`, so `w'_t` is not in `Vis_𝒪(J)`. Every value `|f|_{w'_t}` is continuous in `t`, so `w'_t → w'_0` as `t → 0` (Proposition 7.3.4(1)), and `w'_0` is a limit of points outside the visible set.

## Main definitions

* `Singularity.crossShear`: the substitution `f(x, y) ↦ f(x, z - x)` of `k[x, y]`, with `z` the second variable.
* `Singularity.crossPoint`: the point `w'_t` of the link of `(𝔸², x y)`, for `t` clamped to `[0, ∞)`.

## Main results

* `Singularity.le_gaussSeminorm_one`, `Singularity.gaussSeminorm_one_eq_sup'`: over the trivial absolute value, the Gauss seminorm of a nonzero polynomial is the largest value `r^t` of its monomials.
* `Singularity.continuous_crossPoint`: the map `t ↦ w'_t` into the link is continuous.
* `Singularity.crossPoint_zero_mem_visibleSet`: Example 9.4.6, `w'_0 = w_{1/2}` lies in `Vis_𝒪(J)`.
* `Singularity.crossPoint_notMem_visibleSet`: for `t > 0`, `w'_t` does not lie in `Vis_𝒪(J)`.
* `Singularity.crossPoint_zero_notMem_interior_visibleSet`: Example 9.4.6, `w_{1/2}` is not an interior point of `Vis_𝒪(J)`.
* `Singularity.not_isOpen_visibleSet_sumSquareIdeal`: `Vis_𝒪(J)` is not open.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Filter Topology

universe u

namespace Singularity

section Gauss

variable {k : Type u} [Field k] {σ : Type*}

/-- Over the trivial absolute value, the Gauss seminorm with radii `r ≤ 1` of a polynomial `q` is at least `r^t` for every monomial `t` of `q`. -/
theorem le_gaussSeminorm_one [DecidableEq k] (r : σ → ℝ) (hr : ∀ i, 0 < r i)
    (hr1 : ∀ i, r i ≤ 1) (q : MvPolynomial σ k) {t : σ →₀ ℕ} (ht : q.coeff t ≠ 0) :
    t.prod (r · ^ ·) ≤ gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) r hr q := by
  have hbd : MvPowerSeries.HasGaussNorm (1 : MulRingSeminorm k) r (q : MvPowerSeries σ k) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hprod : s.prod (r · ^ ·) ≤ 1 := Finset.prod_le_one₀
      (fun i _ => pow_nonneg (hr i).le _) fun i _ => pow_le_one₀ (hr i).le (hr1 i)
    have hv : (1 : MulRingSeminorm k) (MvPowerSeries.coeff s (q : MvPowerSeries σ k)) ≤ 1 := by
      simp only [MulRingSeminorm.apply_one]
      split_ifs <;> norm_num
    exact (mul_le_mul hv hprod (Finset.prod_nonneg fun i _ => pow_nonneg (hr i).le _)
      zero_le_one).trans_eq (mul_one 1)
  have h := MvPowerSeries.le_gaussNorm (1 : MulRingSeminorm k) r (q : MvPowerSeries σ k) hbd t
  rw [MvPolynomial.coeff_coe, MulRingSeminorm.apply_one, ite_eq_right ht, one_mul] at h
  exact h

/-- Over the trivial absolute value, the Gauss seminorm with radii `r` of a nonzero polynomial `q` is the largest value `r^t` of the monomials `t` of `q`. -/
theorem gaussSeminorm_one_eq_sup' [DecidableEq k] (r : σ → ℝ) (hr : ∀ i, 0 < r i)
    {q : MvPolynomial σ k} (hq : q.support.Nonempty) :
    gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) r hr q =
      q.support.sup' hq fun t => t.prod (r · ^ ·) := by
  have hpos : ∀ t : σ →₀ ℕ, 0 < t.prod (r · ^ ·) := fun t =>
    Finset.prod_pos fun i _ => pow_pos (hr i) _
  have hterm : ∀ t, (1 : MulRingSeminorm k) (q.coeff t) * t.prod (r · ^ ·) ≤
      q.support.sup' hq fun t => t.prod (r · ^ ·) := by
    intro t
    by_cases ht : t ∈ q.support
    · simp only [MulRingSeminorm.apply_one, mem_support_iff.mp ht, ↓reduceIte, one_mul]
      exact Finset.le_sup' (fun t => t.prod (r · ^ ·)) ht
    · rw [notMem_support_iff.mp ht, map_zero, zero_mul]
      exact (hpos _).le.trans (Finset.le_sup' (fun t => t.prod (r · ^ ·)) hq.choose_spec)
  have hval : gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) r hr q =
      ⨆ t, (1 : MulRingSeminorm k) (q.coeff t) * t.prod (r · ^ ·) := by
    simp [gaussSeminorm_apply, MvPowerSeries.gaussNorm]
  rw [hval]
  refine le_antisymm (ciSup_le hterm) (Finset.sup'_le hq _ fun t ht => ?_)
  refine le_trans ?_ (le_ciSup ⟨_, Set.forall_mem_range.mpr hterm⟩ t)
  simp only [MulRingSeminorm.apply_one, mem_support_iff.mp ht, ↓reduceIte, one_mul, le_refl]

end Gauss

section Cross

variable (k : Type u) [Field k]

/-- The substitution `f(x, y) ↦ f(x, z - x)` of `k[x, y]`, where the second variable is read as `z = x + y`. -/
noncomputable def crossShear : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
  (aeval (R := k) ![X 0, X 1 - X 0]).toRingHom

theorem crossShear_X_zero : crossShear k (X 0) = X 0 := by
  simp [crossShear]

theorem crossShear_X_one : crossShear k (X 1) = X 1 - X 0 := by
  simp [crossShear]

theorem crossShear_X_add_X : crossShear k (X 0 + X 1) = X 1 := by
  rw [map_add, crossShear_X_zero, crossShear_X_one, add_sub_cancel]

/-- The radii `(e^{-1/2}, e^{-1/2 - t})` of the monomial point `w'_t` in `(x, z)`. -/
noncomputable def crossRadii (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-1 / 2), Real.exp (-1 / 2 - t)]

theorem crossRadii_pos (t : ℝ) (i : Fin 2) : 0 < crossRadii t i := by
  fin_cases i <;> simp [crossRadii, Real.exp_pos]

theorem crossRadii_le_one {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) : crossRadii t i ≤ 1 := by
  fin_cases i
  · exact Real.exp_le_one_iff.mpr (by norm_num)
  · exact Real.exp_le_one_iff.mpr (by linarith)

theorem continuous_crossRadii (i : Fin 2) : Continuous fun t => crossRadii t i := by
  fin_cases i
  · exact continuous_const
  · exact Real.continuous_exp.comp (by fun_prop)

/-- The monomial seminorm of `k[x, z]` with `|x| = e^{-1/2}` and `|z| = e^{-1/2 - t}`: the Gauss seminorm with these radii over the trivial absolute value of `k`. -/
noncomputable def crossSeminorm (t : ℝ) : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  open scoped Classical in
  gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) (crossRadii t) (crossRadii_pos t)

theorem crossSeminorm_X (t : ℝ) (i : Fin 2) : crossSeminorm k t (X i) = crossRadii t i :=
  gaussSeminorm_X _ _ _ _ i

theorem crossSeminorm_le_one {t : ℝ} (ht : 0 ≤ t) (q : MvPolynomial (Fin 2) k) :
    crossSeminorm k t q ≤ 1 := by
  classical
  refine gaussSeminorm_le_one _ _ _ _ (fun a => ?_) (crossRadii_le_one ht) q
  simp only [MulRingSeminorm.apply_one]
  split_ifs <;> norm_num

/-- For every polynomial `q`, the value `|q|_{w'_t}` is continuous in `t`. -/
theorem continuous_crossSeminorm (q : MvPolynomial (Fin 2) k) :
    Continuous fun t => crossSeminorm k t q := by
  classical
  rcases q.support.eq_empty_or_nonempty with hq | hq
  · have : q = 0 := support_eq_empty.mp hq
    subst this
    simp only [map_zero]
    exact continuous_const
  · simp only [crossSeminorm, gaussSeminorm_one_eq_sup' _ _ hq]
    refine Continuous.finset_sup'_apply hq fun t _ => ?_
    exact continuous_finsetProd _ fun i _ => (continuous_crossRadii i).pow _

/-- `|x|_{w'_t} = e^{-1/2}`. -/
theorem crossSeminorm_shear_X_zero (t : ℝ) :
    crossSeminorm k t (crossShear k (X 0)) = Real.exp (-1 / 2) := by
  rw [crossShear_X_zero, crossSeminorm_X]
  rfl

/-- `|x + y|_{w'_t} = |z|_{w'_t} = e^{-1/2 - t}`. -/
theorem crossSeminorm_shear_X_add_X (t : ℝ) :
    crossSeminorm k t (crossShear k (X 0 + X 1)) = Real.exp (-1 / 2 - t) := by
  rw [crossShear_X_add_X, crossSeminorm_X]
  rfl

/-- For `t ≥ 0`, `|y|_{w'_t} = |z - x|_{w'_t} = e^{-1/2}`. It is at most `max(|z|, |x|)` by the ultrametric inequality, and at least `|x| = e^{-1/2}` since `x` is a monomial of `z - x`. -/
theorem crossSeminorm_shear_X_one {t : ℝ} (ht : 0 ≤ t) :
    crossSeminorm k t (crossShear k (X 1)) = Real.exp (-1 / 2) := by
  classical
  rw [crossShear_X_one]
  refine le_antisymm ?_ ?_
  · have h := isNonarchimedean_gaussSeminorm (1 : MulRingSeminorm k)
      (isNonarchimedean_one_mulRingSeminorm k) (crossRadii t) (crossRadii_pos t) (X 1) (-X 0)
    rw [← sub_eq_add_neg, map_neg_eq_map, gaussSeminorm_X, gaussSeminorm_X] at h
    refine (h.trans (max_le ?_ le_rfl)).trans_eq rfl
    exact Real.exp_le_exp.mpr (by linarith)
  · have hc : (X 1 - X 0 : MvPolynomial (Fin 2) k).coeff (Finsupp.single 0 1) ≠ 0 := by
      rw [coeff_sub, coeff_X, coeff_X, ite_eq_right, ite_eq_left rfl]
      · norm_num
      · intro h
        exact absurd (Finsupp.single_left_injective one_ne_zero h) (by decide)
    have h := le_gaussSeminorm_one (crossRadii t) (crossRadii_pos t) (crossRadii_le_one ht) _ hc
    rw [Finsupp.prod_single_index (by simp), pow_one] at h
    exact h

/-- The seminorm of `w'_t` on the ring of sections of `𝔸² = Spec k[x, y]`. -/
noncomputable def crossSectionSeminorm (t : ℝ) :
    MulRingSeminorm Γ(Spec (.of (MvPolynomial (Fin 2) k)), ⊤) where
  toFun f := crossSeminorm k t (crossShear k ((Scheme.ΓSpecIso _).hom.hom f))
  map_zero' := by simp
  add_le' f g := by rw [map_add, map_add]; exact map_add_le_add _ _ _
  neg' f := by rw [map_neg, map_neg, map_neg_eq_map]
  map_one' := by simp
  map_mul' f g := by rw [map_mul, map_mul, map_mul]

/-- The point `w'_t` of `𝔸²^beth`, for `t` clamped to `[0, ∞)`. -/
noncomputable def crossBethPoint (t : ℝ) : BethPoint (Spec (.of (MvPolynomial (Fin 2) k))) :=
  BethPoint.ofSeminorm (isAffineOpen_top _) (crossSectionSeminorm k (max t 0))
    fun _ => crossSeminorm_le_one k (le_max_right t 0) _

theorem crossBethPoint_sectionValue (t : ℝ) (q : MvPolynomial (Fin 2) k) :
    BethPoint.sectionValue ⊤ (crossBethPoint k t) (planeSection k q) =
      crossSeminorm k (max t 0) (crossShear k q) := by
  refine (BethPoint.sectionValue_of_mem (U := ⊤) (w := crossBethPoint k t) trivial _).trans ?_
  refine (BethPoint.ofSeminorm_germ (isAffineOpen_top _) (crossSectionSeminorm k (max t 0))
    (fun _ => crossSeminorm_le_one k (le_max_right t 0) _) trivial _).trans ?_
  exact congrArg (fun g => crossSeminorm k (max t 0) (crossShear k g))
    (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k))) q)

/-- Example 9.4.6 of Volume 10 of the handbook: the monomial point `w'_t` of the link `L(𝔸², x y)` in the parameters `(x, z)`, `z = x + y`, with `|x| = e^{-1/2}` and `|z| = e^{-1/2 - t}`, for `t` clamped to `[0, ∞)`. It lies in the link since `|x|_{w'_t} = |y|_{w'_t} = e^{-1/2}`. -/
noncomputable def crossPoint (t : ℝ) : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k) where
  toBethPoint := crossBethPoint k t
  idealNorm_boundary := by
    change (crossBethPoint k t).idealNorm (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {planeSection k (X 0 * X 1)})) = _
    rw [idealNorm_ofIdealTop_span_singleton, crossBethPoint_sectionValue, map_mul, map_mul,
      crossSeminorm_shear_X_zero, crossSeminorm_shear_X_one k (le_max_right t 0),
      ← Real.exp_add]
    norm_num

theorem crossPoint_sectionValue (t : ℝ) (q : MvPolynomial (Fin 2) k) :
    BethPoint.sectionValue ⊤ (crossPoint k t).toBethPoint (planeSection k q) =
      crossSeminorm k (max t 0) (crossShear k q) :=
  crossBethPoint_sectionValue k t q

/-- Example 9.4.6 of Volume 10 of the handbook: the map `t ↦ w'_t` into the link `L(𝔸², x y)` is continuous. The topology of the link of an affine scheme is that of pointwise convergence on the ring of sections (Proposition 7.3.4(1)), and every value `|f|_{w'_t}` is continuous in `t`. -/
theorem continuous_crossPoint : Continuous (crossPoint k) := by
  refine LinkPoint.isEmbedding_sectionValue_top.continuous_iff.mpr (continuous_pi fun f => ?_)
  simp only [Function.comp_def]
  change Continuous fun t => BethPoint.sectionValue ⊤ (crossBethPoint k t) f
  have h : ∀ t, BethPoint.sectionValue ⊤ (crossBethPoint k t) f =
      crossSeminorm k (max t 0) (crossShear k ((Scheme.ΓSpecIso _).hom.hom f)) := fun t => by
    have := crossBethPoint_sectionValue k t ((Scheme.ΓSpecIso _).hom.hom f)
    rwa [planeSection, Iso.hom_inv_id_apply] at this
  simp only [h]
  exact (continuous_crossSeminorm k _).comp (continuous_id.max continuous_const)

/-- The point `w'_0` has `|x| = |y| = |x + y| = e^{-1/2}`: it is the monomial point with equal weights `1/2` in `(x, z)`, the skeleton point `w_{1/2} = e^{-ord_0/2}` of Example 9.4.6. -/
theorem crossPoint_zero_sectionValue :
    BethPoint.sectionValue ⊤ (crossPoint k 0).toBethPoint (planeSection k (X 0)) =
        Real.exp (-1 / 2) ∧
      BethPoint.sectionValue ⊤ (crossPoint k 0).toBethPoint (planeSection k (X 1)) =
        Real.exp (-1 / 2) ∧
      BethPoint.sectionValue ⊤ (crossPoint k 0).toBethPoint (planeSection k (X 0 + X 1)) =
        Real.exp (-1 / 2) := by
  simp only [crossPoint_sectionValue, max_self]
  refine ⟨crossSeminorm_shear_X_zero k 0, crossSeminorm_shear_X_one k le_rfl, ?_⟩
  rw [crossSeminorm_shear_X_add_X, sub_zero]

variable {k} {p : ℕ} (G : GaussPointOnLink p (crossingIdeal k))

include G in
/-- Example 9.4.6 of Volume 10 of the handbook: for `k` F-finite of characteristic `p`, the skeleton point `w_{1/2} = w'_0` lies in the visible set `Vis_𝒪(J)` of `J = (x + y, x²)` on the link of `(𝔸²_k, x y)`, since `|x + y|_{w_{1/2}} = e^{-1/2}`. -/
theorem crossPoint_zero_mem_visibleSet [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) :
    crossPoint k 0 ∈ visibleSet p (crossingIdeal k) ⊤ (sumSquareIdeal k) := by
  rw [visibleSet_sumSquareIdeal k G hk]
  exact (crossPoint_zero_sectionValue k).2.2.symm.le

include G in
/-- Example 9.4.6 of Volume 10 of the handbook: for `k` F-finite of characteristic `p` and `t > 0`, the point `w'_t` does not lie in the visible set `Vis_𝒪(J)` of `J = (x + y, x²)`, since `|x + y|_{w'_t} = e^{-1/2 - t} < e^{-1/2}`. -/
theorem crossPoint_notMem_visibleSet [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {t : ℝ} (ht : 0 < t) :
    crossPoint k t ∉ visibleSet p (crossingIdeal k) ⊤ (sumSquareIdeal k) := by
  rw [visibleSet_sumSquareIdeal k G hk]
  intro h
  have h' : Real.exp (-1 / 2) ≤
      BethPoint.sectionValue ⊤ (crossPoint k t).toBethPoint (planeSection k (X 0 + X 1)) := h
  rw [crossPoint_sectionValue, max_eq_left ht.le, crossSeminorm_shear_X_add_X] at h'
  exact absurd (Real.exp_le_exp.mp h') (by linarith)

include G in
/-- Example 9.4.6 of Volume 10 of the handbook: for `k` F-finite of characteristic `p`, the skeleton point `w_{1/2}` is not an interior point of the visible set `Vis_𝒪(J)` of `J = (x + y, x²)` on the link of `(𝔸²_k, x y)`. It is the limit of the points `w'_t`, `t → 0⁺` (`continuous_crossPoint`), which are not in `Vis_𝒪(J)` (`crossPoint_notMem_visibleSet`). -/
theorem crossPoint_zero_notMem_interior_visibleSet [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) :
    crossPoint k 0 ∉ interior (visibleSet p (crossingIdeal k) ⊤ (sumSquareIdeal k)) := by
  intro h
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      crossPoint k t ∈ interior (visibleSet p (crossingIdeal k) ⊤ (sumSquareIdeal k)) :=
    nhdsWithin_le_nhds ((continuous_crossPoint k).continuousAt (isOpen_interior.mem_nhds h))
  obtain ⟨t, ht, ht0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  exact crossPoint_notMem_visibleSet G hk ht0 (interior_subset ht)

include G in
/-- Example 9.4.6 of Volume 10 of the handbook: for `k` F-finite of characteristic `p`, the visible set `Vis_𝒪(J)` of `J = (x + y, x²)` on the link of `(𝔸²_k, x y)` is not open, since `w_{1/2}` lies in it but not in its interior. -/
theorem not_isOpen_visibleSet_sumSquareIdeal [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) :
    ¬ IsOpen (visibleSet p (crossingIdeal k) ⊤ (sumSquareIdeal k)) := fun h =>
  crossPoint_zero_notMem_interior_visibleSet G hk
    (h.interior_eq.symm ▸ crossPoint_zero_mem_visibleSet G hk)

end Cross

end Singularity
