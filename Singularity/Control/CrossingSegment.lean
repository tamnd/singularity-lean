/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Real.Irrational
import Singularity.Control.CrossingInteriorSet

/-!
# The segment of the link of the coordinate cross

Example 7.5.6 of Volume 10 of the handbook computes the link of the coordinate cross E6, the pair `(𝔸²_k, x y)`, and Example 7.3.9 studies its tube of the origin. This file proves the parts of these examples that concern the skeleton segment and do not use the retraction of Theorem 7.5.3 as a map.

For `0 ≤ a ≤ 1` the point `w_a` is the monomial point with `|x| = e^{-a}` and `|y| = e^{-(1 - a)}`. On polynomials it is the Gauss seminorm with these radii over the trivial absolute value of `k`, so `|∑ c_{ij} x^i y^j|_{w_a} = max {e^{-(a i + (1 - a) j)} : c_{ij} ≠ 0}`. For a point `w` of the link put `a(w) = -log |x|_w`. Since `|x|_w |y|_w = e⁻¹`, `|y|_w = e^{-(1 - a(w))}` and `0 ≤ a(w) ≤ 1`.

* Example 7.3.9: every value `|f|_{w_a}` is continuous in `a`, so `a ↦ w_a` is continuous into the link; `w_a` is centred at the origin exactly when `0 < a < 1`. So `w_a → w_0` as `a → 0`, the tube of the origin contains the open segment but not its endpoints, and it is not closed.
* Example 7.5.6(2), maximality: `|f|_w ≤ |f|_{w_{a(w)}}` for every point `w` of the link and every polynomial `f`.
* Example 7.5.6(3), irrational points: if `a(w)` is irrational, then `w = w_{a(w)}`. The weights `a` and `1 - a` are then linearly independent over `ℚ`, so distinct monomials have distinct values, and the strict ultrametric inequality gives `|f|_w = |f|_{w_a}`.
* Example 7.5.6(4), centres: a point `w` of the link is centred at the origin exactly when `|x|_w < 1` and `|y|_w < 1`, that is `0 < a(w) < 1`.

## Main definitions

* `Singularity.segmentWeight a t`: the weight `a t₀ + (1 - a) t₁` of an exponent `t`.
* `Singularity.segmentSeminorm k a`: the seminorm of `w_a` on `k[x, y]`.
* `Singularity.segmentPoint k a`: the point `w_a` of the link `L(𝔸², x y)`, for `a` clamped to `[0, 1]`.
* `Singularity.segmentParam w`: the parameter `a(w) = -log |x|_w` of a point of the link.

## Main results

* `Singularity.segmentSeminorm_eq_sup'`: `|f|_{w_a}` is the largest value `e^{-(a t₀ + (1 - a) t₁)}` over the monomials `t` of `f`.
* `Singularity.apply_le_segmentSeminorm`: Proposition 7.2.5 for `w_a`, a bounded ultrametric multiplicative seminorm with `|x| ≤ e^{-a}` and `|y| ≤ e^{-(1 - a)}` is at most `w_a`.
* `Singularity.eq_segmentSeminorm_of_irrational`: for irrational `a`, such a seminorm with equalities is `w_a`.
* `Singularity.continuous_segmentPoint`: Example 7.3.9, `a ↦ w_a` is continuous.
* `Singularity.segmentPoint_centre_eq_originPoint_iff`: Example 7.3.9, `w_a` is centred at the origin exactly when `0 < a < 1`.
* `Singularity.planeValue_le_segmentPoint`: Example 7.5.6(2), `|f|_w ≤ |f|_{w_{a(w)}}`.
* `Singularity.eq_segmentPoint_of_irrational`: Example 7.5.6(3), `w = w_{a(w)}` when `a(w)` is irrational.
* `Singularity.centre_eq_originPoint_iff_segmentParam`: Example 7.5.6(4), `w` is centred at the origin exactly when `0 < a(w) < 1`.

## Choices

The book states (2) and (3) through the retraction `r(w) = w_{a(w)}` onto the skeleton. Here they are stated with the point `w_{a(w)}` itself; the retraction of Theorem 7.5.3 is the relation `LinkPoint.IsRetraction` of `Singularity/Link/Skeleton.lean`, and its identification with `w ↦ w_{a(w)}` for this pair is not proved here. The fibres over rational points, parts (6) and (7) of Example 7.5.6, are not treated.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Topology

universe u

namespace Singularity

section Ring

variable (k : Type u) [Field k]

/-- The weight `a t₀ + (1 - a) t₁` of the monomial `x^{t₀} y^{t₁}` at `w_a`. -/
def segmentWeight (a : ℝ) (t : Fin 2 →₀ ℕ) : ℝ :=
  a * t 0 + (1 - a) * t 1

/-- The radii `(e^{-a}, e^{-(1 - a)})` of the point `w_a`. -/
noncomputable def segmentRadii (a : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-a), Real.exp (-(1 - a))]

theorem segmentRadii_pos (a : ℝ) (i : Fin 2) : 0 < segmentRadii a i := by
  fin_cases i <;> simp [segmentRadii, Real.exp_pos]

theorem segmentRadii_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (i : Fin 2) :
    segmentRadii a i ≤ 1 := by
  fin_cases i <;> simp [segmentRadii] <;> linarith

/-- `e^{-(a t₀ + (1 - a) t₁)} = (e^{-a})^{t₀} (e^{-(1 - a)})^{t₁}`. -/
theorem exp_segmentWeight (a : ℝ) (t : Fin 2 →₀ ℕ) :
    Real.exp (-segmentWeight a t) = Real.exp (-a) ^ t 0 * Real.exp (-(1 - a)) ^ t 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, segmentWeight]
  congr 1
  ring

theorem prod_segmentRadii (a : ℝ) (t : Fin 2 →₀ ℕ) :
    t.prod (segmentRadii a · ^ ·) = Real.exp (-segmentWeight a t) := by
  have h0 : segmentRadii a 0 = Real.exp (-a) := rfl
  have h1 : segmentRadii a 1 = Real.exp (-(1 - a)) := by simp [segmentRadii]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, h0, h1,
    exp_segmentWeight]

/-- The point `w_a` of Example 7.3.9 on `k[x, y]`: the Gauss seminorm with radii `(e^{-a}, e^{-(1 - a)})` over the trivial absolute value of `k` (Definition 7.2.2), so that `|∑ c_t x^{t₀} y^{t₁}| = max {e^{-(a t₀ + (1 - a) t₁)} : c_t ≠ 0}`. -/
noncomputable def segmentSeminorm (a : ℝ) : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  open scoped Classical in
  gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) (segmentRadii a) (segmentRadii_pos a)

variable {k}

theorem segmentSeminorm_X (a : ℝ) (i : Fin 2) :
    segmentSeminorm k a (X i) = segmentRadii a i :=
  gaussSeminorm_X _ _ _ _ i

/-- `|x|_{w_a} = e^{-a}`. -/
theorem segmentSeminorm_X_zero (a : ℝ) : segmentSeminorm k a (X 0) = Real.exp (-a) :=
  segmentSeminorm_X a 0

/-- `|y|_{w_a} = e^{-(1 - a)}`. -/
theorem segmentSeminorm_X_one (a : ℝ) : segmentSeminorm k a (X 1) = Real.exp (-(1 - a)) :=
  segmentSeminorm_X a 1

/-- `|x y|_{w_a} = e⁻¹`. -/
theorem segmentSeminorm_X_mul_X (a : ℝ) : segmentSeminorm k a (X 0 * X 1) = Real.exp (-1) := by
  rw [map_mul, segmentSeminorm_X_zero, segmentSeminorm_X_one, ← Real.exp_add]
  congr 1
  ring

theorem isNonarchimedean_segmentSeminorm (a : ℝ) : IsNonarchimedean (segmentSeminorm k a) :=
  isNonarchimedean_gaussSeminorm _ _ _ _

theorem segmentSeminorm_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (q : MvPolynomial (Fin 2) k) :
    segmentSeminorm k a q ≤ 1 := by
  classical
  refine gaussSeminorm_le_one _ _ _ _ (fun c => ?_) (segmentRadii_le_one ha0 ha1) q
  simp only [MulRingSeminorm.apply_one]
  split_ifs <;> norm_num

/-- The value of `w_a` at a nonzero polynomial `q` is the largest value `e^{-(a t₀ + (1 - a) t₁)}` over the monomials `t` of `q`. -/
theorem segmentSeminorm_eq_sup' (a : ℝ) {q : MvPolynomial (Fin 2) k} (hq : q.support.Nonempty) :
    segmentSeminorm k a q = q.support.sup' hq fun t => Real.exp (-segmentWeight a t) := by
  classical
  simp only [segmentSeminorm, gaussSeminorm_one_eq_sup' _ _ hq, prod_segmentRadii]

/-- A monomial `t` of `q` has `e^{-(a t₀ + (1 - a) t₁)} ≤ |q|_{w_a}`. -/
theorem exp_segmentWeight_le (a : ℝ) {q : MvPolynomial (Fin 2) k} {t : Fin 2 →₀ ℕ}
    (ht : t ∈ q.support) : Real.exp (-segmentWeight a t) ≤ segmentSeminorm k a q := by
  rw [segmentSeminorm_eq_sup' a ⟨t, ht⟩]
  exact Finset.le_sup' (fun t => Real.exp (-segmentWeight a t)) ht

/-- Example 7.3.9: for every polynomial `q`, the value `|q|_{w_a}` is continuous in `a`, as a maximum of finitely many continuous functions of `a`. -/
theorem continuous_segmentSeminorm (q : MvPolynomial (Fin 2) k) :
    Continuous fun a => segmentSeminorm k a q := by
  rcases q.support.eq_empty_or_nonempty with hq | hq
  · have : q = 0 := support_eq_empty.mp hq
    subst this
    simp only [map_zero]
    exact continuous_const
  · simp only [segmentSeminorm_eq_sup' _ hq]
    refine Continuous.finset_sup'_apply hq fun t _ => ?_
    exact Real.continuous_exp.comp (by unfold segmentWeight; fun_prop)

/-- The monomial `c x^{t₀} y^{t₁}` is `C c * x^{t₀} * y^{t₁}`. -/
private theorem monomial_eq_C_mul_X_pow (t : Fin 2 →₀ ℕ) (c : k) :
    monomial t c = C c * X 0 ^ t 0 * X 1 ^ t 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

/-- Proposition 7.2.5 for the point `w_a` (Example 7.5.6(2)): a bounded ultrametric multiplicative seminorm `v` on `k[x, y]` with `v(x) ≤ e^{-a}` and `v(y) ≤ e^{-(1 - a)}` is at most `w_a`. Each monomial `c x^{t₀} y^{t₁}` has value at most `e^{-(a t₀ + (1 - a) t₁)}`. -/
theorem apply_le_segmentSeminorm (a : ℝ) (v : MulRingSeminorm (MvPolynomial (Fin 2) k))
    (hna : IsNonarchimedean v) (hb : ∀ f, v f ≤ 1) (hx : v (X 0) ≤ Real.exp (-a))
    (hy : v (X 1) ≤ Real.exp (-(1 - a))) (f : MvPolynomial (Fin 2) k) :
    v f ≤ segmentSeminorm k a f := by
  rcases f.support.eq_empty_or_nonempty with hf | hf
  · rw [support_eq_empty.mp hf, map_zero, map_zero]
  rw [segmentSeminorm_eq_sup' a hf]
  conv_lhs => rw [f.as_sum]
  refine (hna.apply_sum_le_sup hf).trans (Finset.sup'_mono_fun fun t _ => ?_)
  rw [monomial_eq_C_mul_X_pow, map_mul, map_mul, map_pow, map_pow, exp_segmentWeight]
  calc v (C (f.coeff t)) * v (X 0) ^ t 0 * v (X 1) ^ t 1
      ≤ 1 * Real.exp (-a) ^ t 0 * Real.exp (-(1 - a)) ^ t 1 :=
        mul_le_mul (mul_le_mul (hb _) (pow_le_pow_left₀ (apply_nonneg _ _) hx _)
          (pow_nonneg (apply_nonneg _ _) _) zero_le_one)
          (pow_le_pow_left₀ (apply_nonneg _ _) hy _) (pow_nonneg (apply_nonneg _ _) _)
          (by positivity)
    _ = Real.exp (-a) ^ t 0 * Real.exp (-(1 - a)) ^ t 1 := by rw [one_mul]

/-- Example 7.5.6(3): for irrational `a`, distinct monomials have distinct weights at `w_a`, since `a` and `1 - a` are linearly independent over `ℚ`. -/
theorem segmentWeight_injective {a : ℝ} (ha : Irrational a) :
    Function.Injective (segmentWeight a) := by
  intro s t h
  simp only [segmentWeight] at h
  have h1 : ((((s 0 : ℤ) - s 1) - ((t 0 : ℤ) - t 1) : ℤ) : ℝ) * a = (((t 1 : ℤ) - s 1 : ℤ) : ℝ) := by
    push_cast
    linear_combination h
  have h2 : ((s 0 : ℤ) - s 1) - ((t 0 : ℤ) - t 1) = 0 := by
    by_contra hne
    exact (ha.intCast_mul hne).ne_int _ h1
  have h3 : (t 1 : ℤ) - s 1 = 0 := by
    have : (((t 1 : ℤ) - s 1 : ℤ) : ℝ) = 0 := by rw [← h1, h2]; simp
    exact_mod_cast this
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> omega

/-- Example 7.5.6(3) on polynomials: for irrational `a`, a bounded ultrametric multiplicative seminorm `v` on `k[x, y]` with `v(x) = e^{-a}` and `v(y) = e^{-(1 - a)}` is `w_a`. A nonzero `f` has a unique monomial `m` of largest value at `w_a`, and `v(m) = |m|_{w_a}`; the rest `f - m` has `v(f - m) ≤ |f - m|_{w_a} < v(m)` by maximality, so `v(f) = v(m)` by the strict ultrametric inequality. -/
theorem eq_segmentSeminorm_of_irrational {a : ℝ} (ha : Irrational a)
    (v : MulRingSeminorm (MvPolynomial (Fin 2) k)) (hna : IsNonarchimedean v)
    (hb : ∀ f, v f ≤ 1) (hx : v (X 0) = Real.exp (-a)) (hy : v (X 1) = Real.exp (-(1 - a))) :
    v = segmentSeminorm k a := by
  ext f
  rcases f.support.eq_empty_or_nonempty with hf | hf
  · rw [support_eq_empty.mp hf, map_zero, map_zero]
  obtain ⟨t₀, ht₀, hmax⟩ := f.support.exists_max_image (fun t => Real.exp (-segmentWeight a t)) hf
  have hval : segmentSeminorm k a f = Real.exp (-segmentWeight a t₀) :=
    le_antisymm (by rw [segmentSeminorm_eq_sup' a hf]; exact Finset.sup'_le _ _ hmax)
      (exp_segmentWeight_le a ht₀)
  have hc₀ : f.coeff t₀ ≠ 0 := mem_support_iff.mp ht₀
  have hvm : v (monomial t₀ (f.coeff t₀)) = Real.exp (-segmentWeight a t₀) := by
    rw [monomial_eq_C_mul_X_pow, map_mul, map_mul, map_pow, map_pow, hx, hy,
      exp_segmentWeight]
    have := seminorm_map_C_of_ne_zero v hb (RingHom.id _) hc₀
    rw [RingHom.id_apply] at this
    rw [this, one_mul]
  have hrest : segmentSeminorm k a (f - monomial t₀ (f.coeff t₀)) <
      Real.exp (-segmentWeight a t₀) := by
    rcases (f - monomial t₀ (f.coeff t₀)).support.eq_empty_or_nonempty with hg | hg
    · rw [support_eq_empty.mp hg, map_zero]
      exact Real.exp_pos _
    rw [segmentSeminorm_eq_sup' a hg, Finset.sup'_lt_iff]
    intro t ht
    have htt : t ≠ t₀ := by
      rintro rfl
      exact mem_support_iff.mp ht (by simp)
    have htf : t ∈ f.support := by
      rw [mem_support_iff] at ht ⊢
      simpa [coeff_monomial, Ne.symm htt] using ht
    refine lt_of_le_of_ne (hmax t htf) fun h => htt (segmentWeight_injective ha ?_)
    exact neg_inj.mp (Real.exp_injective h)
  have hlt : v (f - monomial t₀ (f.coeff t₀)) < v (monomial t₀ (f.coeff t₀)) := by
    rw [hvm]
    exact (apply_le_segmentSeminorm a v hna hb hx.le hy.le _).trans_lt hrest
  rw [hval, ← hvm]
  calc v f = v (monomial t₀ (f.coeff t₀) + (f - monomial t₀ (f.coeff t₀))) := by
        congr 1
        ring
    _ = v (monomial t₀ (f.coeff t₀)) :=
        IsNonarchimedean.add_eq_left_of_lt (f_neg := fun x => map_neg_eq_map v x) (h_lt := hlt)
          (hna := hna)

end Ring

section Link

variable (k : Type u) [Field k]

/-- The parameter `a` clamped to `[0, 1]`, so that `w_a` is a point of the link for every real `a`. -/
noncomputable def segmentClamp (a : ℝ) : ℝ :=
  min (max a 0) 1

theorem segmentClamp_nonneg (a : ℝ) : 0 ≤ segmentClamp a :=
  le_min (le_max_right _ _) zero_le_one

theorem segmentClamp_le_one (a : ℝ) : segmentClamp a ≤ 1 :=
  min_le_right _ _

theorem segmentClamp_of_mem {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : segmentClamp a = a := by
  rw [segmentClamp, max_eq_left ha0, min_eq_left ha1]

theorem continuous_segmentClamp : Continuous segmentClamp :=
  (continuous_id.max continuous_const).min continuous_const

/-- The seminorm of `w_a` on the ring of sections of `𝔸² = Spec k[x, y]`. -/
noncomputable def segmentSectionSeminorm (a : ℝ) :
    MulRingSeminorm Γ(Spec (.of (MvPolynomial (Fin 2) k)), ⊤) where
  toFun f := segmentSeminorm k a ((Scheme.ΓSpecIso _).hom.hom f)
  map_zero' := by simp
  add_le' f g := by rw [map_add]; exact map_add_le_add _ _ _
  neg' f := by rw [map_neg, map_neg_eq_map]
  map_one' := by simp
  map_mul' f g := by rw [map_mul, map_mul]

/-- The point `w_a` of `𝔸²^beth`, for `a` clamped to `[0, 1]`. -/
noncomputable def segmentBethPoint (a : ℝ) : BethPoint (Spec (.of (MvPolynomial (Fin 2) k))) :=
  BethPoint.ofSeminorm (isAffineOpen_top _) (segmentSectionSeminorm k (segmentClamp a))
    fun _ => segmentSeminorm_le_one (segmentClamp_nonneg a) (segmentClamp_le_one a) _

theorem segmentBethPoint_sectionValue (a : ℝ) (q : MvPolynomial (Fin 2) k) :
    BethPoint.sectionValue ⊤ (segmentBethPoint k a) (planeSection k q) =
      segmentSeminorm k (segmentClamp a) q := by
  refine (BethPoint.sectionValue_of_mem (U := ⊤) (w := segmentBethPoint k a) trivial _).trans ?_
  refine (BethPoint.ofSeminorm_germ (isAffineOpen_top _) (segmentSectionSeminorm k (segmentClamp a))
    (fun _ => segmentSeminorm_le_one (segmentClamp_nonneg a) (segmentClamp_le_one a) _)
    trivial _).trans ?_
  exact congrArg (fun g => segmentSeminorm k (segmentClamp a) g)
    (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k))) q)

/-- Examples 7.3.9 and 7.5.6 of Volume 10 of the handbook: the point `w_a` of the link `L(𝔸², x y)` of the coordinate cross, the monomial point with `|x| = e^{-a}` and `|y| = e^{-(1 - a)}`, for `a` clamped to `[0, 1]`. These points form the skeleton segment. -/
noncomputable def segmentPoint (a : ℝ) : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k) where
  toBethPoint := segmentBethPoint k a
  idealNorm_boundary := by
    change (segmentBethPoint k a).idealNorm (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {planeSection k (X 0 * X 1)})) = _
    rw [idealNorm_ofIdealTop_span_singleton, segmentBethPoint_sectionValue,
      segmentSeminorm_X_mul_X]

variable {k}

/-- The value of `w_a` at a polynomial `q` is `|q|_{w_a}`, for `a` clamped to `[0, 1]`. -/
theorem planeValue_segmentPoint (a : ℝ) (q : MvPolynomial (Fin 2) k) :
    planeValue (segmentPoint k a) q = segmentSeminorm k (segmentClamp a) q :=
  segmentBethPoint_sectionValue k a q

/-- Two points of the link of `(𝔸², x y)` with the same value at every polynomial are equal (Proposition 7.3.4(1)). -/
theorem eq_of_planeValue_eq {w w' : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k)} (h : ∀ q, planeValue w q = planeValue w' q) : w = w' := by
  refine LinkPoint.isEmbedding_sectionValue_top.injective (funext fun f => ?_)
  have := h ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k))).hom.hom f)
  rwa [planeValue, planeValue, planeSection, Iso.hom_inv_id_apply] at this

variable (k) in
/-- Example 7.3.9 of Volume 10 of the handbook: the map `a ↦ w_a` into the link `L(𝔸², x y)` is continuous. The topology of the link of an affine scheme is that of pointwise convergence on the ring of sections (Proposition 7.3.4(1)), and every value `|f|_{w_a}` is continuous in `a`. In particular `w_a → w_0` as `a → 0` and `w_a → w_1` as `a → 1`. -/
theorem continuous_segmentPoint : Continuous (segmentPoint k) := by
  refine LinkPoint.isEmbedding_sectionValue_top.continuous_iff.mpr (continuous_pi fun f => ?_)
  simp only [Function.comp_def]
  change Continuous fun a => BethPoint.sectionValue ⊤ (segmentBethPoint k a) f
  have h : ∀ a, BethPoint.sectionValue ⊤ (segmentBethPoint k a) f =
      segmentSeminorm k (segmentClamp a) ((Scheme.ΓSpecIso _).hom.hom f) := fun a => by
    have := segmentBethPoint_sectionValue k a ((Scheme.ΓSpecIso _).hom.hom f)
    rwa [planeSection, Iso.hom_inv_id_apply] at this
  simp only [h]
  exact (continuous_segmentSeminorm _).comp continuous_segmentClamp

/-- A point of the link of `(𝔸², x y)` has `|q|_w < 1` exactly when `q` lies in the prime of its centre (Proposition 7.1.3(3)). -/
theorem planeValue_lt_one_iff (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k)) (q : MvPolynomial (Fin 2) k) :
    planeValue w q < 1 ↔ q ∈ w.centre.asIdeal :=
  sectionValue_lt_one_iff_mem w.toBethPoint q

/-- Example 7.5.6(4) of Volume 10 of the handbook: a point `w` of the link of `(𝔸², x y)` is centred at the origin exactly when `|x|_w < 1` and `|y|_w < 1` (Proposition 7.1.6(4) with `I_F = (x, y)`). -/
theorem centre_eq_originPoint_iff (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k)) :
    w.centre = originPoint k ↔ planeValue w (X 0) < 1 ∧ planeValue w (X 1) < 1 := by
  rw [planeValue_lt_one_iff, planeValue_lt_one_iff]
  constructor
  · intro h
    rw [h]
    change X 0 ∈ planeOriginIdeal k ∧ X 1 ∈ planeOriginIdeal k
    rw [planeOriginIdeal_eq_span]
    exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩
  · rintro ⟨h0, h1⟩
    have hle : planeOriginIdeal k ≤ w.centre.asIdeal := by
      rw [planeOriginIdeal_eq_span, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact h0
      · exact h1
    have heq := (planeOriginIdeal_isMaximal k).eq_of_le w.centre.isPrime.ne_top hle
    exact PrimeSpectrum.ext heq.symm

/-- Example 7.3.9 of Volume 10 of the handbook: for `0 ≤ a ≤ 1`, the point `w_a` is centred at the origin exactly when `0 < a < 1`. So the tube of the origin contains the open segment, and the endpoints `w_0 = lim_{a → 0} w_a` and `w_1` are not in it: the tube is not closed. -/
theorem segmentPoint_centre_eq_originPoint_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (segmentPoint k a).centre = originPoint k ↔ 0 < a ∧ a < 1 := by
  rw [centre_eq_originPoint_iff, planeValue_segmentPoint, planeValue_segmentPoint,
    segmentClamp_of_mem ha0 ha1, segmentSeminorm_X_zero, segmentSeminorm_X_one,
    Real.exp_lt_one_iff, Real.exp_lt_one_iff]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- The parameter `a(w) = -log |x|_w` of a point `w` of the link of `(𝔸², x y)` (Example 7.5.6(1)). -/
noncomputable def segmentParam (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k)) : ℝ :=
  -Real.log (planeValue w (X 0))

variable (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))

theorem planeValue_le_one (q : MvPolynomial (Fin 2) k) : planeValue w q ≤ 1 := by
  rw [planeValue_eq]
  exact w.toBethPoint.le_one _

theorem planeValue_X_mul_X : planeValue w (X 0) * planeValue w (X 1) = Real.exp (-1) :=
  sectionValue_X_mul_X w

theorem planeValue_X_zero_pos : 0 < planeValue w (X 0) := by
  refine (planeValue_nonneg w _).lt_of_ne fun h => ?_
  have := planeValue_X_mul_X w
  rw [← h, zero_mul] at this
  exact (Real.exp_pos _).ne this

/-- `|x|_w = e^{-a(w)}`. -/
theorem planeValue_X_zero_eq : planeValue w (X 0) = Real.exp (-segmentParam w) := by
  rw [segmentParam, neg_neg, Real.exp_log (planeValue_X_zero_pos w)]

/-- `|y|_w = e^{-(1 - a(w))}`, since `|x|_w |y|_w = e⁻¹`. -/
theorem planeValue_X_one_eq : planeValue w (X 1) = Real.exp (-(1 - segmentParam w)) := by
  have h := planeValue_X_mul_X w
  rw [planeValue_X_zero_eq] at h
  have h' : Real.exp (-segmentParam w) * Real.exp (-(1 - segmentParam w)) = Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact mul_left_cancel₀ (Real.exp_pos _).ne' (h.trans h'.symm)

theorem segmentParam_nonneg : 0 ≤ segmentParam w := by
  have h := planeValue_le_one w (X 0)
  rw [planeValue_X_zero_eq, Real.exp_le_one_iff] at h
  linarith

theorem segmentParam_le_one : segmentParam w ≤ 1 := by
  have h := planeValue_le_one w (X 1)
  rw [planeValue_X_one_eq, Real.exp_le_one_iff] at h
  linarith

/-- The seminorm `q ↦ |q|_w` of a point of the link on `k[x, y]`. -/
noncomputable def planeValueSeminorm : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  comapSeminorm w.toBethPoint.seminorm (planeGerm w)

theorem planeValueSeminorm_apply (q : MvPolynomial (Fin 2) k) :
    planeValueSeminorm w q = planeValue w q :=
  (planeValue_eq w q).symm

theorem isNonarchimedean_planeValueSeminorm : IsNonarchimedean (planeValueSeminorm w) := fun f g => by
  simp only [planeValueSeminorm, comapSeminorm_apply, map_add]
  exact seminorm_add_le_max _ w.toBethPoint.le_one _ _

/-- Example 7.5.6(2) of Volume 10 of the handbook, maximality: `|f|_w ≤ |f|_{w_{a(w)}}` for every point `w` of the link of `(𝔸², x y)` and every polynomial `f` (Theorem 7.5.3(3) on polynomials). -/
theorem planeValue_le_segmentPoint (f : MvPolynomial (Fin 2) k) :
    planeValue w f ≤ planeValue (segmentPoint k (segmentParam w)) f := by
  rw [planeValue_segmentPoint, segmentClamp_of_mem (segmentParam_nonneg w) (segmentParam_le_one w),
    ← planeValueSeminorm_apply]
  refine apply_le_segmentSeminorm _ _ (isNonarchimedean_planeValueSeminorm w)
    (fun q => (planeValueSeminorm_apply w q).trans_le (planeValue_le_one w q)) ?_ ?_ f
  · rw [planeValueSeminorm_apply, planeValue_X_zero_eq]
  · rw [planeValueSeminorm_apply, planeValue_X_one_eq]

/-- Example 7.5.6(3) of Volume 10 of the handbook, irrational points: if `a(w)` is irrational, then `w = w_{a(w)}`. So the only point of the link with `|x| = e^{-a}` for an irrational `a` is `w_a` (Theorem 7.5.3(4)). -/
theorem eq_segmentPoint_of_irrational (ha : Irrational (segmentParam w)) :
    w = segmentPoint k (segmentParam w) := by
  have h := eq_segmentSeminorm_of_irrational ha (planeValueSeminorm w)
    (isNonarchimedean_planeValueSeminorm w)
    (fun q => (planeValueSeminorm_apply w q).trans_le (planeValue_le_one w q))
    ((planeValueSeminorm_apply w _).trans (planeValue_X_zero_eq w))
    ((planeValueSeminorm_apply w _).trans (planeValue_X_one_eq w))
  refine eq_of_planeValue_eq fun q => ?_
  rw [planeValue_segmentPoint, segmentClamp_of_mem (segmentParam_nonneg w) (segmentParam_le_one w),
    ← h, planeValueSeminorm_apply]

/-- Example 7.5.6(4) of Volume 10 of the handbook: a point `w` of the link of `(𝔸², x y)` is centred at the origin exactly when `0 < a(w) < 1`. -/
theorem centre_eq_originPoint_iff_segmentParam :
    w.centre = originPoint k ↔ 0 < segmentParam w ∧ segmentParam w < 1 := by
  rw [centre_eq_originPoint_iff, planeValue_X_zero_eq, planeValue_X_one_eq, Real.exp_lt_one_iff,
    Real.exp_lt_one_iff]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

end Link

end Singularity
