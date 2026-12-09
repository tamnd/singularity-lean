/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingInterior

/-!
# The interior of the visible set in Example 9.4.6

Example 9.4.6 of Volume 10 of the handbook works on the plane `𝔸²_k = Spec k[x, y]` with the boundary `π = (x y)`, with `I = 𝒪` and `J = (x + y, x²)`. By `Singularity.visibleSet_sumSquareIdeal`, `Vis_𝒪(J) = {w : |x + y|_w ≥ e^{-1/2}}`, and by `Singularity.crossPoint_zero_notMem_interior_visibleSet` the skeleton point `w_{1/2} = w'_0` is in `Vis_𝒪(J)` but not in its interior. This file shows that every other point of `Vis_𝒪(J)` is interior, so the interior of `Vis_𝒪(J)` is `Vis_𝒪(J) ∖ {w_{1/2}}`.

Let `w ∈ Vis_𝒪(J)` with `w ≠ w_{1/2}`, and put `r = e^{-1/2}` and `z = x + y`. If `|z|_w > r`, then `{|z| > r}` is an open neighbourhood of `w` in `Vis_𝒪(J)`. Otherwise `|z|_w = r`, and since `|x|_w |y|_w = r²` this forces `|x|_w = |y|_w = r`. Every polynomial `f` is a polynomial `q(x, z)`, so `|f|_w ≤ max_m r^{m₀ + m₁} = |f|_{w_{1/2}}` over the monomials `m` of `q`. As `w ≠ w_{1/2}`, some `f` has `|f|_w < |f|_{w_{1/2}} = r^d`, where `d` is the least degree of a monomial of `q`. Let `g = g(x, z)` be the part of `q` of degree `d`, and let `n` be its monomial of least degree in `z`. The terms of degree more than `d` have value at most `r^{d + 1}`, so `|g|_w < r^d = |x|_w^{n₀} |z|_w^{n₁}`, and `U = {v : |g|_v < |x|_v^{n₀} |z|_v^{n₁}}` is an open neighbourhood of `w`. If `v ∈ U` had `|z|_v < r`, then `|x|_v = r`, and the term `x^{n₀} z^{n₁}` would dominate `g` at `v`, giving `|g|_v = r^{n₀} |z|_v^{n₁}`. So `U ⊆ Vis_𝒪(J)`. The book argues with the blowup of the origin, where `U` comes from the tube of the centre of `w` on the exceptional curve; here the neighbourhoods are written directly with polynomials on `𝔸²`.

## Main definitions

* `Singularity.planeValue`: the value `|q|_w` of a polynomial `q` at a point `w` of the link of `(𝔸², x y)`.

## Main results

* `Singularity.map_eq_sum_crossShear`: every polynomial `f(x, y)` is `q(x, x + y)` for `q = f(x, z - x)`.
* `Singularity.planeValue_le_crossPoint_zero`: if `|x|_w ≤ e^{-1/2}` and `|x + y|_w ≤ e^{-1/2}`, then `|f|_w ≤ |f|_{w_{1/2}}` for every polynomial `f`.
* `Singularity.mem_interior_setOf_planeValue`: every point `w ≠ w_{1/2}` with `|x + y|_w ≥ e^{-1/2}` is interior to this set.
* `Singularity.interior_visibleSet_sumSquareIdeal`: Example 9.4.6, the interior of `Vis_𝒪(J)` is `Vis_𝒪(J) ∖ {w_{1/2}}`.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Topology

universe u

namespace Singularity

section Expansion

variable {k : Type u} [Field k] {R : Type*} [CommRing R]

theorem crossShear_C (c : k) : crossShear k (C c) = C c := by
  simp [crossShear]

/-- `f(x, y) = q(x, x + y)` for `q = f(x, z - x)`, evaluated through any ring map `φ`. -/
theorem eval₂_crossShear (φ : MvPolynomial (Fin 2) k →+* R) (f : MvPolynomial (Fin 2) k) :
    eval₂ (φ.comp C) ![φ (X 0), φ (X 0 + X 1)] (crossShear k f) = φ f := by
  have h : (eval₂Hom (φ.comp C) ![φ (X 0), φ (X 0 + X 1)]).comp (crossShear k) = φ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [RingHom.comp_apply, crossShear_C, coe_eval₂Hom, eval₂_C, RingHom.comp_apply]
    · rw [RingHom.comp_apply, crossShear_X_zero, coe_eval₂Hom, eval₂_X]
      rfl
    · rw [RingHom.comp_apply, crossShear_X_one, coe_eval₂Hom, eval₂_sub, eval₂_X, eval₂_X,
        map_add]
      simp
  exact RingHom.congr_fun h f

/-- Every polynomial `f(x, y)` is `q(x, x + y)` for `q = f(x, z - x)`: under any ring map `φ`, `φ f` is the sum of the terms `φ(c_m) φ(x)^{m₀} φ(x + y)^{m₁}` over the monomials `m` of `q`. -/
theorem map_eq_sum_crossShear (φ : MvPolynomial (Fin 2) k →+* R) (f : MvPolynomial (Fin 2) k) :
    φ f = ∑ m ∈ (crossShear k f).support,
      φ (C ((crossShear k f).coeff m)) * (φ (X 0) ^ m 0 * φ (X 0 + X 1) ^ m 1) := by
  rw [← eval₂_crossShear φ f, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two, RingHom.comp_apply]
  rfl

variable (v : MulRingSeminorm R)

/-- A multiplicative seminorm bounded by `1` takes the value `1` at the image of a nonzero constant. -/
theorem seminorm_map_C_of_ne_zero (hv : ∀ a, v a ≤ 1) (φ : MvPolynomial (Fin 2) k →+* R)
    {c : k} (hc : c ≠ 0) : v (φ (C c)) = 1 := by
  have h : v (φ (C c)) * v (φ (C c⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, ← C_mul, mul_inv_cancel₀ hc, C_1, map_one, map_one]
  refine le_antisymm (hv _) ?_
  nlinarith [hv (φ (C c⁻¹)), apply_nonneg v (φ (C c)), apply_nonneg v (φ (C c⁻¹))]

/-- The value of a term `c_m a^{m₀} b^{m₁}` with `c_m ≠ 0`, for a multiplicative seminorm bounded by `1`. -/
theorem seminorm_map_monomial_term (hv : ∀ a, v a ≤ 1) (φ : MvPolynomial (Fin 2) k →+* R)
    {q : MvPolynomial (Fin 2) k} {m : Fin 2 →₀ ℕ} (hm : m ∈ q.support)
    {a b : MvPolynomial (Fin 2) k} :
    v (φ (C (q.coeff m)) * (φ a ^ m 0 * φ b ^ m 1)) = v (φ a) ^ m 0 * v (φ b) ^ m 1 := by
  rw [map_mul, map_mul, map_pow, map_pow,
    seminorm_map_C_of_ne_zero v hv φ (mem_support_iff.mp hm), one_mul]

end Expansion

section Values

variable {k : Type u} [Field k]

/-- For `t ≥ 0`, the product of the radii of `w'_0` over a monomial `m` is `e^{-(m₀ + m₁)/2}`. -/
theorem prod_crossRadii_zero (m : Fin 2 →₀ ℕ) :
    m.prod (crossRadii 0 · ^ ·) = Real.exp (-1 / 2) ^ (m 0 + m 1) := by
  have h0 : crossRadii 0 0 = Real.exp (-1 / 2) := rfl
  have h1 : crossRadii 0 1 = Real.exp (-1 / 2) := by simp [crossRadii]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, h0, h1, pow_add]

/-- The value at `w_{1/2} = w'_0` of a polynomial `q(x, z)` whose monomials have degree at least `d` is at most `e^{-d/2}`. -/
theorem crossSeminorm_zero_le {q : MvPolynomial (Fin 2) k} {d : ℕ}
    (hd : ∀ m ∈ q.support, d ≤ m 0 + m 1) :
    crossSeminorm k 0 q ≤ Real.exp (-1 / 2) ^ d := by
  classical
  rcases q.support.eq_empty_or_nonempty with hq | hq
  · rw [support_eq_empty.mp hq, map_zero]
    exact pow_nonneg (Real.exp_pos _).le _
  · simp only [crossSeminorm, gaussSeminorm_one_eq_sup' _ _ hq]
    refine Finset.sup'_le hq _ fun m hm => ?_
    rw [prod_crossRadii_zero]
    exact pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
      (hd m hm)

/-- The strict inequality `r^a s^{j + e} < r^{a + e} s^j` for `0 ≤ s < r` and `e ≠ 0`, when `s^j > 0`. -/
theorem pow_mul_pow_lt_pow_mul_pow {r s : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hsr : s < r)
    {a j e : ℕ} (he : e ≠ 0) (hj : j = 0 ∨ 0 < s) :
    r ^ a * s ^ (j + e) < r ^ (a + e) * s ^ j := by
  have h1 : 0 < r ^ a * s ^ j := by
    refine mul_pos (pow_pos hr a) ?_
    rcases hj with rfl | h
    · rw [pow_zero]
      exact one_pos
    · exact pow_pos h j
  calc r ^ a * s ^ (j + e) = r ^ a * s ^ j * s ^ e := by ring
    _ < r ^ a * s ^ j * r ^ e := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsr hs0 he) h1
    _ = r ^ (a + e) * s ^ j := by ring

/-- If `a b = r²` for `a, b ≥ 0` and `c ≤ r`, where `c = max(a, b)` when `a ≠ b`, then `a = b = r`. -/
theorem eq_of_mul_eq_of_le {a b c r : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hr0 : 0 < r)
    (hab : a * b = r * r) (hne : a ≠ b → c = max a b) (hc : c ≤ r) : a = r ∧ b = r := by
  by_cases h : a = b
  · have ha : a = r := (mul_self_inj ha0 hr0.le).mp (by rw [← hab, h])
    exact ⟨ha, h.symm.trans ha⟩
  · have hm : max a b ≤ r := (hne h).symm.trans_le hc
    have key : ∀ x y : ℝ, 0 ≤ x → x ≤ r → y ≤ r → x * y = r * r → r ≤ x :=
      fun x y hx hxr hyr hxy => not_lt.mp fun hlt => by
        have : x * y < r * r :=
          (mul_le_mul_of_nonneg_left hyr hx).trans_lt (mul_lt_mul_of_pos_right hlt hr0)
        exact absurd hxy this.ne
    have ha := (le_max_left a b).trans hm
    have hb := (le_max_right a b).trans hm
    exact ⟨le_antisymm ha (key a b ha0 ha hb hab),
      le_antisymm hb (key b a hb0 hb ha (by rw [mul_comm]; exact hab))⟩

/-- The value `|q|_w` of a polynomial `q` at a point `w` of the link of `(𝔸², x y)`. -/
noncomputable def planeValue
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (q : MvPolynomial (Fin 2) k) : ℝ :=
  BethPoint.sectionValue ⊤ w.toBethPoint (planeSection k q)

/-- The ring map from `k[x, y]` to the local ring at the centre of a point `w` of the link. -/
noncomputable def planeGerm
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)) :
    MvPolynomial (Fin 2) k →+*
      (Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalk w.toBethPoint.centre :=
  ((Spec (.of (MvPolynomial (Fin 2) k))).presheaf.germ ⊤ w.toBethPoint.centre trivial).hom.comp
    (planeSection k)

theorem planeValue_eq (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (q : MvPolynomial (Fin 2) k) : planeValue w q = w.toBethPoint.seminorm (planeGerm w q) :=
  sectionValue_top_eq w.toBethPoint (planeSection k q)

theorem planeValue_nonneg (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (q : MvPolynomial (Fin 2) k) : 0 ≤ planeValue w q := by
  rw [planeValue_eq]
  exact apply_nonneg _ _

/-- For every polynomial `q`, the value `w ↦ |q|_w` is continuous on the link (Proposition 7.3.4(1)). -/
theorem continuous_planeValue (q : MvPolynomial (Fin 2) k) :
    Continuous fun w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) =>
      planeValue w q :=
  (continuous_apply (planeSection k q)).comp LinkPoint.isEmbedding_sectionValue_top.continuous

theorem planeValue_crossPoint (t : ℝ) (q : MvPolynomial (Fin 2) k) :
    planeValue (crossPoint k t) q = crossSeminorm k (max t 0) (crossShear k q) :=
  crossPoint_sectionValue k t q

/-- At a point `w` of the link of `(𝔸², x y)` with `|x + y|_w ≤ e^{-1/2}`, `|x|_w = |y|_w = e^{-1/2}`. Indeed `|x|_w |y|_w = e⁻¹`, and if `|x|_w ≠ |y|_w`, then `|x + y|_w = max(|x|_w, |y|_w)`. -/
theorem planeValue_X_eq_of_le
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (h : planeValue w (X 0 + X 1) ≤ Real.exp (-1 / 2)) :
    planeValue w (X 0) = Real.exp (-1 / 2) ∧ planeValue w (X 1) = Real.exp (-1 / 2) := by
  have he : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hab : planeValue w (X 0) * planeValue w (X 1) = Real.exp (-1) := sectionValue_X_mul_X w
  refine eq_of_mul_eq_of_le (planeValue_nonneg w _) (planeValue_nonneg w _) (Real.exp_pos _)
    (hab.trans he.symm) (fun hne => ?_) h
  rw [planeValue_eq, planeValue_eq] at hne
  rw [planeValue_eq, planeValue_eq, planeValue_eq, map_add]
  exact seminorm_add_eq_max_of_ne _ w.toBethPoint.le_one hne

/-- Example 9.4.6 of Volume 10 of the handbook: if `|x|_w ≤ e^{-1/2}` and `|x + y|_w ≤ e^{-1/2}` at a point `w` of the link of `(𝔸², x y)`, then `|f|_w ≤ |f|_{w_{1/2}}` for every polynomial `f`. Write `f = q(x, x + y)`; each term `c_m x^{m₀} (x + y)^{m₁}` of `q` has value at most `e^{-(m₀ + m₁)/2}` at `w`, and `|f|_{w_{1/2}}` is the largest of these numbers. -/
theorem planeValue_le_crossPoint_zero
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (h0 : planeValue w (X 0) ≤ Real.exp (-1 / 2))
    (h1 : planeValue w (X 0 + X 1) ≤ Real.exp (-1 / 2)) (f : MvPolynomial (Fin 2) k) :
    planeValue w f ≤ planeValue (crossPoint k 0) f := by
  classical
  rw [planeValue_crossPoint, max_self, planeValue_eq w f, map_eq_sum_crossShear (planeGerm w) f]
  rw [planeValue_eq] at h0 h1
  refine seminorm_sum_le w.toBethPoint.le_one _ _ (apply_nonneg _ _) fun m hm => ?_
  rw [seminorm_map_monomial_term _ w.toBethPoint.le_one _ hm]
  calc _ ≤ Real.exp (-1 / 2) ^ m 0 * Real.exp (-1 / 2) ^ m 1 :=
        mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) h0 _)
          (pow_le_pow_left₀ (apply_nonneg _ _) h1 _) (pow_nonneg (apply_nonneg _ _) _)
          (pow_nonneg (Real.exp_pos _).le _)
    _ = m.prod (crossRadii 0 · ^ ·) := by rw [prod_crossRadii_zero, pow_add]
    _ ≤ crossSeminorm k 0 (crossShear k f) :=
        le_gaussSeminorm_one _ (crossRadii_pos 0) (crossRadii_le_one le_rfl) _
          (mem_support_iff.mp hm)

/-- Example 9.4.6 of Volume 10 of the handbook: every point `w ≠ w_{1/2}` of the link of `(𝔸², x y)` with `|x + y|_w ≥ e^{-1/2}` is an interior point of the set of such points. If `|x + y|_w > e^{-1/2}`, the set `{|x + y| > e^{-1/2}}` is a neighbourhood. Otherwise `|x|_w = |x + y|_w = e^{-1/2}`, a polynomial `f` with `|f|_w < |f|_{w_{1/2}}` gives the part `g` of lowest degree `d` of `f(x, z - x)`, its monomial `n` of lowest degree in `z`, and the neighbourhood `{v : |g(x, x + y)|_v < |x|_v^{n₀} |x + y|_v^{n₁}}`, on which `|x + y| ≥ e^{-1/2}` since the term `x^{n₀} (x + y)^{n₁}` would dominate `g(x, x + y)` otherwise. -/
theorem mem_interior_setOf_planeValue
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (hw : Real.exp (-1 / 2) ≤ planeValue w (X 0 + X 1)) (hne : w ≠ crossPoint k 0) :
    w ∈ interior {v | Real.exp (-1 / 2) ≤ planeValue v (X 0 + X 1)} := by
  classical
  have hr0 := Real.exp_pos (-1 / 2)
  have hr1 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rcases hw.lt_or_eq with hlt | heq
  · exact interior_maximal (t := {v | Real.exp (-1 / 2) < planeValue v (X 0 + X 1)})
      (fun v hv => (show Real.exp (-1 / 2) < planeValue v (X 0 + X 1) from hv).le)
      (isOpen_lt continuous_const (continuous_planeValue _)) hlt
  have hx := (planeValue_X_eq_of_le w heq.ge).1
  obtain ⟨f, hf⟩ : ∃ f, planeValue w f ≠ planeValue (crossPoint k 0) f := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    refine hne (LinkPoint.isEmbedding_sectionValue_top.injective (funext fun s => ?_))
    have h := hcon ((Scheme.ΓSpecIso _).hom.hom s)
    rwa [planeValue, planeValue, planeSection, Iso.hom_inv_id_apply] at h
  have hlt := (planeValue_le_crossPoint_zero w hx.le heq.ge f).lt_of_ne hf
  rw [planeValue_crossPoint, max_self] at hlt
  obtain ⟨q, hq⟩ : ∃ q, crossShear k f = q := ⟨_, rfl⟩
  rw [hq] at hlt
  have hqs : q.support.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun h => ?_
    rw [support_eq_empty.mp h, map_zero] at hlt
    exact absurd hlt (not_lt.mpr (planeValue_nonneg w f))
  obtain ⟨m₀, hm₀, hmin₀⟩ := q.support.exists_min_image (fun m => m 0 + m 1) hqs
  obtain ⟨d, hd⟩ : ∃ d, m₀ 0 + m₀ 1 = d := ⟨_, rfl⟩
  have hdle : ∀ m ∈ q.support, d ≤ m 0 + m 1 := fun m hm => by
    rw [← hd]
    exact hmin₀ m hm
  obtain ⟨n, hn, hminn⟩ := (q.support.filter fun m => m 0 + m 1 = d).exists_min_image
    (fun m => m 1) ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, hd⟩⟩
  have hnS := (Finset.mem_filter.mp hn).1
  have hnd := (Finset.mem_filter.mp hn).2
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin 2) k,
      g = ∑ m ∈ q.support.filter fun m => m 0 + m 1 = d,
      C (q.coeff m) * (X 0 ^ m 0 * (X 0 + X 1) ^ m 1) := ⟨_, rfl⟩
  have hgv : ∀ v : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k),
      planeGerm v g = ∑ m ∈ q.support.filter fun m => m 0 + m 1 = d,
        planeGerm v (C (q.coeff m)) * (planeGerm v (X 0) ^ m 0 * planeGerm v (X 0 + X 1) ^ m 1) :=
    fun v => by
      rw [hg, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_mul, map_pow, map_pow]
  have hpw : ∀ v : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k),
      planeValue v (X 0) = Real.exp (-1 / 2) → ∀ m ∈ q.support,
        v.toBethPoint.seminorm (planeGerm v (C (q.coeff m)) *
          (planeGerm v (X 0) ^ m 0 * planeGerm v (X 0 + X 1) ^ m 1)) =
        Real.exp (-1 / 2) ^ m 0 * planeValue v (X 0 + X 1) ^ m 1 := fun v hv m hm => by
    rw [seminorm_map_monomial_term _ v.toBethPoint.le_one _ hm, ← planeValue_eq v (X 0),
      ← planeValue_eq v (X 0 + X 1), hv]
  have hwU : planeValue w g < planeValue w (X 0) ^ n 0 * planeValue w (X 0 + X 1) ^ n 1 := by
    rw [hx, ← heq, ← pow_add, hnd]
    have hdec : planeGerm w f = planeGerm w g +
        ∑ m ∈ q.support.filter fun m => ¬(m 0 + m 1 = d), planeGerm w (C (q.coeff m)) *
          (planeGerm w (X 0) ^ m 0 * planeGerm w (X 0 + X 1) ^ m 1) := by
      rw [hgv w, map_eq_sum_crossShear (planeGerm w) f, hq]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hrest : w.toBethPoint.seminorm (∑ m ∈ q.support.filter fun m => ¬(m 0 + m 1 = d),
        planeGerm w (C (q.coeff m)) * (planeGerm w (X 0) ^ m 0 * planeGerm w (X 0 + X 1) ^ m 1))
          ≤ Real.exp (-1 / 2) ^ (d + 1) := by
      refine seminorm_sum_le w.toBethPoint.le_one _ _ (pow_nonneg hr0.le _) fun m hm => ?_
      obtain ⟨hmS, hmd⟩ := Finset.mem_filter.mp hm
      rw [hpw w hx m hmS, ← heq, ← pow_add]
      have := hdle m hmS
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    rw [planeValue_eq w g, eq_add_neg_of_add_eq hdec.symm]
    refine (seminorm_add_le_max _ w.toBethPoint.le_one _ _).trans_lt (max_lt ?_ ?_)
    · rw [← planeValue_eq w f]
      exact hlt.trans_le (crossSeminorm_zero_le hdle)
    · rw [map_neg_eq_map]
      refine hrest.trans_lt ?_
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hr0 d) hr1
  refine interior_maximal
    (t := {v | planeValue v g < planeValue v (X 0) ^ n 0 * planeValue v (X 0 + X 1) ^ n 1})
    (fun v hv => ?_) (isOpen_lt (continuous_planeValue g)
      (((continuous_planeValue _).pow _).mul ((continuous_planeValue _).pow _))) hwU
  have hv' : planeValue v g < planeValue v (X 0) ^ n 0 * planeValue v (X 0 + X 1) ^ n 1 := hv
  show Real.exp (-1 / 2) ≤ planeValue v (X 0 + X 1)
  refine not_lt.mp fun hs => ?_
  have hxv := (planeValue_X_eq_of_le v hs.le).1
  have hs0 := planeValue_nonneg v (X 0 + X 1)
  rw [hxv] at hv'
  by_cases hpos : n 1 = 0 ∨ 0 < planeValue v (X 0 + X 1)
  · have hmax : ∀ m ∈ q.support.filter (fun m => m 0 + m 1 = d), m ≠ n →
        v.toBethPoint.seminorm (planeGerm v (C (q.coeff m)) *
          (planeGerm v (X 0) ^ m 0 * planeGerm v (X 0 + X 1) ^ m 1)) <
        v.toBethPoint.seminorm (planeGerm v (C (q.coeff n)) *
          (planeGerm v (X 0) ^ n 0 * planeGerm v (X 0 + X 1) ^ n 1)) := by
      intro m hm hmn
      obtain ⟨hmS, hmd⟩ := Finset.mem_filter.mp hm
      rw [hpw v hxv m hmS, hpw v hxv n hnS]
      have h1 : n 1 < m 1 := lt_of_le_of_ne (hminn m hm) fun h =>
        hmn (Finsupp.ext (Fin.forall_fin_two.mpr ⟨by omega, h.symm⟩))
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt h1
      rw [show m 1 = n 1 + (e + 1) by omega, show n 0 = m 0 + (e + 1) by omega]
      exact pow_mul_pow_lt_pow_mul_pow hr0 hs0 hs (Nat.succ_ne_zero e) hpos
    have hna : IsNonarchimedean v.toBethPoint.seminorm :=
      fun a b => seminorm_add_le_max _ v.toBethPoint.le_one a b
    have hsum := hna.apply_sum_eq_of_lt
      (g := fun m => planeGerm v (C (q.coeff m)) *
        (planeGerm v (X 0) ^ m 0 * planeGerm v (X 0 + X 1) ^ m 1))
      (fun a => map_neg_eq_map _ a) hn hmax
    rw [planeValue_eq v g, hgv v, hsum, hpw v hxv n hnS] at hv'
    exact lt_irrefl _ hv'
  · rw [not_or, not_lt] at hpos
    rw [le_antisymm hpos.2 hs0, zero_pow hpos.1, mul_zero] at hv'
    exact absurd hv' (not_lt.mpr (planeValue_nonneg v g))

end Values

variable {k : Type u} [Field k] {p : ℕ} (G : GaussPointOnLink p (crossingIdeal k))

include G in
/-- Example 9.4.6 of Volume 10 of the handbook: for `k` F-finite of characteristic `p`, the interior of the visible set `Vis_𝒪(J)` of `J = (x + y, x²)` on the link of `(𝔸²_k, x y)` is `Vis_𝒪(J) ∖ {w_{1/2}}`. The point `w_{1/2}` is not interior (`crossPoint_zero_notMem_interior_visibleSet`), and every other point of `Vis_𝒪(J) = {|x + y| ≥ e^{-1/2}}` is interior (`mem_interior_setOf_planeValue`). -/
theorem interior_visibleSet_sumSquareIdeal [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) :
    interior (visibleSet p (crossingIdeal k) ⊤ (sumSquareIdeal k)) =
      visibleSet p (crossingIdeal k) ⊤ (sumSquareIdeal k) \ {crossPoint k 0} := by
  refine subset_antisymm (fun w hw => ⟨interior_subset hw, fun h => ?_⟩) ?_
  · rw [visibleSet_sumSquareIdeal k G hk]
    rintro w ⟨hw, hne⟩
    exact mem_interior_setOf_planeValue w hw hne
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact crossPoint_zero_notMem_interior_visibleSet G hk hw

end Singularity
