/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingBlowupVertex
import Singularity.Link.RetractionBound

/-!
# The tube of the origin of E6 under the blowup of the origin

This file proves the tube part of Example 7.6.7(1) of Volume 10. Let `p : W = Bl_0 𝔸² → 𝔸²` be
the blowup of the origin with `π = (xy)`, and for a point `w` of the link put `a = -log |x|_w`, so
that `w` retracts to `w_a`. The tube of the origin of `𝔸²`, the points with `0 < a < 1`, splits on
`W` as follows.

* The points centred at the origin of the chart `(x, y₁)`, `y = x y₁`, are those with
  `0 < a < 1/2`, and those centred at the origin of the chart `x = x₁ y` are those with
  `1/2 < a < 1`.
* The points centred on the orbit of the ray through `(1, 1)`, the exceptional line `E` minus the
  two chart origins, are those with `a = 1/2`.
* The only point centred at the generic point `η_E` of `E` is `w_{1/2}`.

The proof is toric. For a point `w` of the link of `(X_Σ, p^* π)` with `Σ` regular, let `n` be the
vector `∑_D α_D(w) v_D`, summed over the components `D` through the centre of `w`. Its weights
`α_D(w)` are positive and the `v_D` span the cone `τ_x` of the orbit of the centre, so `n` lies in
the relative interior of `τ_x`. As the relative interiors of the cones of a fan are disjoint, the
centre lies on the orbit of `τ` exactly when `n` lies in the relative interior of `τ`
(`Singularity.Fan.isOrbitCone_centre_iff`). For E6, `n = (a, 1 - a)`. The orbit of a cone of full
dimension is a single point (`Singularity.Fan.eq_orbitPoint_of_isOrbitCone`).

## Main results

* `Singularity.Fan.isOrbitCone_centre_iff`: the centre of a point of the link of a regular toric
  resolution lies on the orbit of `τ` exactly when `n` lies in the relative interior of `τ`.
* `Singularity.Fan.eq_orbitPoint_of_isOrbitCone`: the orbit of a cone of full dimension is a point.
* `Singularity.CrossingBlowup.tube_blowup`: Example 7.6.7(1), the tube of the origin of E6 on
  `Bl_0 𝔸²`.
-/

open AlgebraicGeometry CategoryTheory
open scoped Matrix

universe u

namespace Singularity

open Toric

section Relint

variable {r : ℕ}

/-- The point `n` lies in the relative interior of the cone `τ`, stated dually: `n ∈ τ`, and a
form `m ≥ 0` on `τ` that vanishes at `n` vanishes on `τ`. -/
def MemRelint (τ : PointedCone ℝ (Fin r → ℝ)) (n : Fin r → ℝ) : Prop :=
  n ∈ τ ∧ ∀ m ∈ dual τ, m ⬝ᵥ n = 0 → ∀ u ∈ τ, m ⬝ᵥ u = 0

/-- A point of the cone `⟨a, b⟩` is a combination of `a` and `b` with nonnegative coefficients. -/
theorem mem_hull_sup_hull_iff {a b u : Fin r → ℝ} :
    u ∈ PointedCone.hull ℝ {a} ⊔ PointedCone.hull ℝ {b} ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ u = s • a + t • b := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨s, hs, rfl⟩ := PointedCone.mem_hull_singleton.1 hy
    obtain ⟨t, ht, rfl⟩ := PointedCone.mem_hull_singleton.1 hz
    exact ⟨s, t, hs, ht, rfl⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    exact ⟨s • a, PointedCone.mem_hull_singleton.2 ⟨s, hs, rfl⟩, t • b,
      PointedCone.mem_hull_singleton.2 ⟨t, ht, rfl⟩, rfl⟩

/-- The relative interior of the cone `⟨a, b⟩`, when `a` and `b` have a dual pair `m_a`, `m_b`:
the combinations of `a` and `b` with positive coefficients. -/
theorem memRelint_hull_sup_hull_iff {a b n ma mb : Fin r → ℝ} (haa : ma ⬝ᵥ a = 1)
    (hab : ma ⬝ᵥ b = 0) (hba : mb ⬝ᵥ a = 0) (hbb : mb ⬝ᵥ b = 1) :
    MemRelint (PointedCone.hull ℝ {a} ⊔ PointedCone.hull ℝ {b}) n ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ n = s • a + t • b := by
  have ha : a ∈ PointedCone.hull ℝ {a} ⊔ PointedCone.hull ℝ {b} :=
    mem_hull_sup_hull_iff.2 ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  have hb : b ∈ PointedCone.hull ℝ {a} ⊔ PointedCone.hull ℝ {b} :=
    mem_hull_sup_hull_iff.2 ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  constructor
  · rintro ⟨hn, hrel⟩
    obtain ⟨s, t, hs, ht, rfl⟩ := mem_hull_sup_hull_iff.1 hn
    have hdual : ∀ m : Fin r → ℝ, 0 ≤ m ⬝ᵥ a → 0 ≤ m ⬝ᵥ b →
        m ∈ dual (PointedCone.hull ℝ {a} ⊔ PointedCone.hull ℝ {b}) := fun m h1 h2 =>
      mem_dual.2 fun u hu => by
        obtain ⟨s', t', hs', ht', rfl⟩ := mem_hull_sup_hull_iff.1 hu
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        exact add_nonneg (mul_nonneg hs' h1) (mul_nonneg ht' h2)
    refine ⟨s, t, lt_of_le_of_ne hs fun h => ?_, lt_of_le_of_ne ht fun h => ?_, rfl⟩
    · have := hrel ma (hdual ma (by rw [haa]; exact zero_le_one) hab.ge)
        (by rw [dotProduct_add, dotProduct_smul, dotProduct_smul, haa, hab, ← h]; simp) a ha
      rw [haa] at this
      exact one_ne_zero this
    · have := hrel mb (hdual mb hba.ge (by rw [hbb]; exact zero_le_one))
        (by rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hba, hbb, ← h]; simp) b hb
      rw [hbb] at this
      exact one_ne_zero this
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨mem_hull_sup_hull_iff.2 ⟨s, t, hs.le, ht.le, rfl⟩, fun m hm h0 u hu => ?_⟩
    have h1 : 0 ≤ m ⬝ᵥ a := mem_dual.1 hm a ha
    have h2 : 0 ≤ m ⬝ᵥ b := mem_dual.1 hm b hb
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
    have e1 : m ⬝ᵥ a = 0 := by
      have : s * (m ⬝ᵥ a) = 0 := by nlinarith [mul_nonneg hs.le h1, mul_nonneg ht.le h2]
      exact (mul_eq_zero.1 this).resolve_left hs.ne'
    have e2 : m ⬝ᵥ b = 0 := by
      have : t * (m ⬝ᵥ b) = 0 := by nlinarith [mul_nonneg hs.le h1, mul_nonneg ht.le h2]
      exact (mul_eq_zero.1 this).resolve_left ht.ne'
    obtain ⟨s', t', -, -, rfl⟩ := mem_hull_sup_hull_iff.1 hu
    simp [dotProduct_add, dotProduct_smul, e1, e2]

/-- The relative interior of the ray `⟨a⟩`, when `m_a ⬝ a = 1`: the positive multiples of `a`. -/
theorem memRelint_hull_iff {a n ma : Fin r → ℝ} (haa : ma ⬝ᵥ a = 1) :
    MemRelint (PointedCone.hull ℝ {a}) n ↔ ∃ s : ℝ, 0 < s ∧ n = s • a := by
  have ha : a ∈ PointedCone.hull ℝ {a} :=
    PointedCone.mem_hull_singleton.2 ⟨1, zero_le_one, one_smul _ _⟩
  constructor
  · rintro ⟨hn, hrel⟩
    obtain ⟨s, hs, rfl⟩ := PointedCone.mem_hull_singleton.1 hn
    refine ⟨s, lt_of_le_of_ne hs fun h => ?_, rfl⟩
    have hd : ma ∈ dual (PointedCone.hull ℝ {a}) := mem_dual.2 fun u hu => by
      obtain ⟨c, hc, rfl⟩ := PointedCone.mem_hull_singleton.1 hu
      rw [dotProduct_smul, haa, smul_eq_mul, mul_one]
      exact hc
    have := hrel ma hd (by rw [← h, zero_smul, dotProduct_zero]) a ha
    rw [haa] at this
    exact one_ne_zero this
  · rintro ⟨s, hs, rfl⟩
    refine ⟨PointedCone.mem_hull_singleton.2 ⟨s, hs.le, rfl⟩, fun m hm h0 u hu => ?_⟩
    rw [dotProduct_smul, smul_eq_mul] at h0
    have e : m ⬝ᵥ a = 0 := (mul_eq_zero.1 h0).resolve_left hs.ne'
    obtain ⟨c, -, rfl⟩ := PointedCone.mem_hull_singleton.1 hu
    rw [dotProduct_smul, e, smul_zero]

end Relint

namespace Fan

variable {r : ℕ} {F : Fan r} {k : Type u} [Field k]

/-- The orbit of a cone `τ` with `S_τ ∩ τ^⊥ = 0`, for instance a cone of full dimension, is the
single point `orbitPoint τ`: the ideal `I_{τ,τ}` of `k[S_τ]` is then the ideal of the elements
with constant term `0`, which is maximal. -/
theorem eq_orbitPoint_of_isOrbitCone {τ : F.cones}
    (hτ : ∀ m : monoid (τ : PointedCone ℝ (Fin r → ℝ)),
      (∀ u ∈ (τ : PointedCone ℝ (Fin r → ℝ)), toReal (m : Fin r → ℤ) ⬝ᵥ u = 0) → m = 0)
    {x : F.toricVariety k} (hx : F.IsOrbitCone k x τ) : x = F.orbitPoint k τ := by
  classical
  have hself := hx.mem_orbitClosure_self
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hx.1
  have hy := (F.ι_mem_orbitClosure_iff k y).1 hself
  have hmem : ∀ g : toricRing k (τ : PointedCone ℝ (Fin r → ℝ)), g.coeff 0 = 0 →
      g ∈ orbitIdeal k (τ : PointedCone ℝ (Fin r → ℝ)) (τ : PointedCone ℝ (Fin r → ℝ)) :=
    fun g hg => (mem_orbitIdeal_iff le_rfl).2 fun m hm => by
      by_contra h
      push Not at h
      obtain rfl := hτ m h
      exact Finsupp.mem_support_iff.1 hm hg
  rw [orbitPoint]
  congr 1
  refine PrimeSpectrum.ext (le_antisymm (fun f hf => hmem f ?_) hy)
  by_contra hc
  have h1 : f - AddMonoidAlgebra.single 0 (f.coeff 0) ∈ y.asIdeal :=
    hy (hmem _ (by simp [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single]))
  have h2 : AddMonoidAlgebra.single 0 (f.coeff 0) ∈ y.asIdeal := by
    have := y.asIdeal.sub_mem hf h1
    rwa [sub_sub_cancel] at this
  have hu : IsUnit (AddMonoidAlgebra.single (0 : monoid (τ : PointedCone ℝ (Fin r → ℝ)))
      (f.coeff 0)) :=
    IsUnit.of_mul_eq_one (AddMonoidAlgebra.single 0 (f.coeff 0)⁻¹) (by
      rw [AddMonoidAlgebra.single_mul_single, add_zero, mul_inv_cancel₀ hc,
        AddMonoidAlgebra.one_def])
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 hu)

variable {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) (hF : ∀ τ ∈ F.cones, τ ≤ σ)
  {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (m₀ : monoid σ)
  (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)))

include hσ hτ hm₀ in
/-- For a point `w` of the link of `(X_Σ, p^* π)`, `Σ` regular, the vector
`n = ∑_D α_D(w) v_D` over the components `D` through the centre of `w` lies in the relative
interior of the cone `τ_x` of the orbit of the centre: the weights `α_D(w)` are positive and the
`v_D` span `τ_x`. -/
theorem memRelint_of_isOrbitCone_centre (hreg : IsRegularFan F.cones)
    (w : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)))
    {T : Finset (Set (F.toricVariety k))} {z : T → (F.toricVariety k).presheaf.stalk w.centre}
    (hz : IsLocalEquations ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) w.centre T z)
    {τx : F.cones} (hx : F.IsOrbitCone k w.centre τx) :
    MemRelint (τx : PointedCone ℝ (Fin r → ℝ))
      (∑ i : T, w.componentWeight i.1 • toReal (F.rayVector k i.1)) := by
  have hπ := isSncPair_comap_toricBoundary (k := k) hσ hF hτ m₀ hm₀ hreg
  have hhull := hull_image_rayVector_componentsThrough (k := k) hσ hF hτ m₀ hm₀ hreg hx
  have hv : ∀ i : T, toReal (F.rayVector k i.1) ∈ (τx : PointedCone ℝ (Fin r → ℝ)) := fun i => by
    rw [← hhull]
    refine Submodule.subset_span ⟨i.1, ?_, rfl⟩
    rw [← hz.1]
    exact i.2
  have hα : ∀ i : T, 0 < w.componentWeight i.1 := LinkPoint.componentWeight_pos hπ w hz
  refine ⟨Submodule.sum_mem _ fun i _ => PointedCone.smul_mem _ (hα i).le (hv i),
    fun m hm h0 u hu => ?_⟩
  rw [dotProduct_sum] at h0
  simp only [dotProduct_smul, smul_eq_mul] at h0
  have hzero : ∀ i : T, m ⬝ᵥ toReal (F.rayVector k i.1) = 0 := fun i =>
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hα i).le (mem_dual.1 hm _ (hv i))).1 h0 i (Finset.mem_univ _))).resolve_left
        (hα i).ne'
  rw [← hhull] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Z, hZ, rfl⟩ := hx
    rw [← hz.1] at hZ
    exact hzero ⟨Z, hZ⟩
  | zero => exact dotProduct_zero m
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx =>
    change m ⬝ᵥ ((c : ℝ) • x) = 0
    rw [dotProduct_smul, hx, smul_zero]

include hσ hτ hm₀ in
/-- The centre of a point `w` of the link of `(X_Σ, p^* π)`, `Σ` regular, lies on the orbit of
the cone `τ'` of `Σ` exactly when the vector `n = ∑_D α_D(w) v_D` lies in the relative interior
of `τ'`: the relative interiors of the cones of a fan are disjoint. -/
theorem isOrbitCone_centre_iff (hreg : IsRegularFan F.cones)
    (w : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)))
    {T : Finset (Set (F.toricVariety k))} {z : T → (F.toricVariety k).presheaf.stalk w.centre}
    (hz : IsLocalEquations ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) w.centre T z)
    (τ' : F.cones) :
    F.IsOrbitCone k w.centre τ' ↔ MemRelint (τ' : PointedCone ℝ (Fin r → ℝ))
      (∑ i : T, w.componentWeight i.1 • toReal (F.rayVector k i.1)) := by
  refine ⟨fun hx => memRelint_of_isOrbitCone_centre hσ hF hτ m₀ hm₀ hreg w hz hx,
    fun ⟨hn, hrel⟩ => ?_⟩
  obtain ⟨τx, hx⟩ := F.exists_isOrbitCone k w.centre
  obtain ⟨hnx, hcore⟩ := memRelint_of_isOrbitCone_centre hσ hF hτ m₀ hm₀ hreg w hz hx
  obtain ⟨⟨m, hm, hface⟩, ⟨m', hm', hface'⟩⟩ := F.isFan.2.2.2 _ τ'.2 _ τx.2
  have hnn := Submodule.mem_inf.2 ⟨hn, hnx⟩
  have h1 : (τx : PointedCone ℝ (Fin r → ℝ)) ≤ τ' := fun u hu =>
    (Submodule.mem_inf.1 ((hface' u).2 ⟨hu, hcore m' hm' ((hface' _).1 hnn).2 u hu⟩)).1
  have h2 : (τ' : PointedCone ℝ (Fin r → ℝ)) ≤ τx := fun u hu =>
    (Submodule.mem_inf.1 ((hface u).2 ⟨hu, hrel m hm ((hface _).1 hnn).2 u hu⟩)).2
  obtain rfl : τx = τ' := Subtype.ext (le_antisymm h1 h2)
  exact hx

end Fan

namespace CrossingBlowup

theorem toReal_one_one : toReal (![1, 1] : Fin 2 → ℤ) = ![1, 1] := by
  funext i
  fin_cases i <;> simp [toReal]

theorem toReal_zero_one : toReal (![0, 1] : Fin 2 → ℤ) = ![0, 1] := by
  funext i
  fin_cases i <;> simp [toReal]

theorem toReal_one_zero : toReal (![1, 0] : Fin 2 → ℤ) = ![1, 0] := by
  funext i
  fin_cases i <;> simp [toReal]

theorem dotProduct_fin_two (m n : Fin 2 → ℝ) : m ⬝ᵥ n = m 0 * n 0 + m 1 * n 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- The ray `⟨(0, 1)⟩` is a face of the quadrant `σ₀`, cut out by `(1, 0)`. -/
theorem isFace_hull_zero_one :
    IsFace (PointedCone.hull ℝ {toReal (![0, 1] : Fin 2 → ℤ)}) quadrant := by
  refine ⟨![1, 0], mem_dual.2 fun u hu => ?_, fun u => ?_⟩
  · rw [mem_quadrant] at hu
    rw [dotProduct_fin_two]
    simpa using hu.1
  · rw [toReal_zero_one, PointedCone.mem_hull_singleton, mem_quadrant, dotProduct_fin_two]
    constructor
    · rintro ⟨c, hc, rfl⟩
      simp [hc]
    · rintro ⟨⟨-, h1⟩, h0⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h0
      refine ⟨u 1, h1, funext fun i => ?_⟩
      fin_cases i <;> simp [h0]

/-- The ray `⟨(1, 0)⟩` is a face of the quadrant `σ₀`, cut out by `(0, 1)`. -/
theorem isFace_hull_one_zero :
    IsFace (PointedCone.hull ℝ {toReal (![1, 0] : Fin 2 → ℤ)}) quadrant := by
  refine ⟨![0, 1], mem_dual.2 fun u hu => ?_, fun u => ?_⟩
  · rw [mem_quadrant] at hu
    rw [dotProduct_fin_two]
    simpa using hu.2
  · rw [toReal_one_zero, PointedCone.mem_hull_singleton, mem_quadrant, dotProduct_fin_two]
    constructor
    · rintro ⟨c, hc, rfl⟩
      simp [hc]
    · rintro ⟨⟨h0, -⟩, h1⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, zero_add] at h1
      refine ⟨u 0, h0, funext fun i => ?_⟩
      fin_cases i <;> simp [h1]

/-- The cone `⟨(0, 1), (1, 1)⟩ = {0 ≤ n₁ ≤ n₂}` of `Σ`, whose chart is the chart `y = x y₁` of
`Bl_0 𝔸²`, with coordinates `(x, y₁)`. -/
noncomputable def coneLeft : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ {toReal (![0, 1] : Fin 2 → ℤ)} ⊔
    PointedCone.hull ℝ {toReal (![1, 1] : Fin 2 → ℤ)}

/-- The cone `⟨(1, 0), (1, 1)⟩ = {0 ≤ n₂ ≤ n₁}` of `Σ`, whose chart is the chart `x = x₁ y` of
`Bl_0 𝔸²`, with coordinates `(x₁, y)`. -/
noncomputable def coneRight : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ {toReal (![1, 0] : Fin 2 → ℤ)} ⊔
    PointedCone.hull ℝ {toReal (![1, 1] : Fin 2 → ℤ)}

theorem one_one_mem_quadrant : toReal (![1, 1] : Fin 2 → ℤ) ∈ quadrant := by
  rw [mem_quadrant]
  simp [toReal]

theorem coneLeft_mem : coneLeft ∈ fan.cones := by
  change _ ∈ fanCones
  rw [fanCones_eq.1]
  refine Or.inr ⟨_, isFace_hull_zero_one, fun h => ?_,
    ⟨quadrant, isFace_refl _, isFace_hull_zero_one.le, one_one_mem_quadrant⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := PointedCone.mem_hull_singleton.1 h
  have h0 := congrFun hc 0
  simp [toReal] at h0

theorem coneRight_mem : coneRight ∈ fan.cones := by
  change _ ∈ fanCones
  rw [fanCones_eq.1]
  refine Or.inr ⟨_, isFace_hull_one_zero, fun h => ?_,
    ⟨quadrant, isFace_refl _, isFace_hull_one_zero.le, one_one_mem_quadrant⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := PointedCone.mem_hull_singleton.1 h
  have h1 := congrFun hc 1
  simp [toReal] at h1

theorem memRelint_coneLeft_iff (a : ℝ) : MemRelint coneLeft ![a, 1 - a] ↔ 0 < a ∧ a < 1 / 2 := by
  rw [coneLeft, memRelint_hull_sup_hull_iff (ma := ![-1, 1]) (mb := ![1, 0])
    (by simp [toReal_zero_one]) (by simp [toReal_one_one])
    (by simp [toReal_zero_one]) (by simp [toReal_one_one]),
    toReal_zero_one, toReal_one_one]
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨1 - 2 * a, a, by linarith, h0, funext fun i => ?_⟩
    fin_cases i <;> simp
    ring

theorem memRelint_coneRight_iff (a : ℝ) :
    MemRelint coneRight ![a, 1 - a] ↔ 1 / 2 < a ∧ a < 1 := by
  rw [coneRight, memRelint_hull_sup_hull_iff (ma := ![1, -1]) (mb := ![0, 1])
    (by simp [toReal_one_zero]) (by simp [toReal_one_one])
    (by simp [toReal_one_zero]) (by simp [toReal_one_one]),
    toReal_one_zero, toReal_one_one]
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨2 * a - 1, 1 - a, by linarith, by linarith, funext fun i => ?_⟩
    fin_cases i <;> simp
    ring

theorem memRelint_ray_iff (a : ℝ) :
    MemRelint (PointedCone.hull ℝ {toReal (![1, 1] : Fin 2 → ℤ)}) ![a, 1 - a] ↔ a = 1 / 2 := by
  rw [memRelint_hull_iff (ma := ![1, 0]) (by simp [toReal_one_one]),
    toReal_one_one]
  constructor
  · rintro ⟨s, -, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    linarith
  · rintro rfl
    refine ⟨1 / 2, by norm_num, funext fun i => ?_⟩
    fin_cases i <;> simp
    norm_num

/-- An element of `S_τ ∩ τ^⊥` is `0` when the cone `τ ⊆ ℝ²` contains `(1, 1)` and `(0, 1)`, or
`(1, 1)` and `(1, 0)`. -/
theorem eq_zero_of_perp {τ : PointedCone ℝ (Fin 2 → ℝ)} {v : Fin 2 → ℤ}
    (hv : toReal v ∈ τ) (hv' : v = ![0, 1] ∨ v = ![1, 0])
    (h11 : toReal (![1, 1] : Fin 2 → ℤ) ∈ τ) (m : monoid τ)
    (hm : ∀ u ∈ τ, toReal (m : Fin 2 → ℤ) ⬝ᵥ u = 0) : m = 0 := by
  have e1 := hm _ h11
  have e2 := hm _ hv
  have h0 : ((m : Fin 2 → ℤ) 0 : ℝ) + (m : Fin 2 → ℤ) 1 = 0 := by
    simpa [toReal, dotProduct_fin_two] using e1
  have h1 : ((m : Fin 2 → ℤ) 0 : ℝ) = 0 ∨ ((m : Fin 2 → ℤ) 1 : ℝ) = 0 := by
    rcases hv' with rfl | rfl
    · right
      simpa [toReal, dotProduct_fin_two] using e2
    · left
      simpa [toReal, dotProduct_fin_two] using e2
  have h0' : (m : Fin 2 → ℤ) 0 + (m : Fin 2 → ℤ) 1 = 0 := by exact_mod_cast h0
  have h1' : (m : Fin 2 → ℤ) 0 = 0 ∨ (m : Fin 2 → ℤ) 1 = 0 := by
    rcases h1 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  refine Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp only [AddSubmonoid.coe_zero, Pi.zero_apply] <;> omega

/-- The character `x = χ^{(1, 0)}` of `𝔸² = U_{σ₀}`. -/
def charX : monoid quadrant :=
  ⟨![1, 0], (SetLike.ext_iff.1 (monoid_cone_basisVec Finset.univ) _).2 fun i _ => by
    fin_cases i <;> simp⟩

variable (k : Type u) [Field k]

/-- **Example 7.6.7(1)** of Volume 10, the tube of the origin. Let `p : W = Bl_0 𝔸² → 𝔸²` be the
blowup of the origin, as the toric morphism of the star subdivision of the quadrant at `(1, 1)`,
and `π = (xy)`. For a point `w` of the link of `(W, π 𝒪_W)` put `a = -log |x|_w`, so that
`|y|_w = e^{-(1 - a)}` and `w` retracts to `w_a`.

1. The centre of `w` is the origin of the chart `(x, y₁)`, `y = x y₁`, exactly when `0 < a < 1/2`.
2. The centre of `w` is the origin of the chart `(x₁, y)`, `x = x₁ y`, exactly when `1/2 < a < 1`.
3. The centre of `w` lies on the orbit of the ray through `(1, 1)`, the exceptional line `E`
   minus the two chart origins, exactly when `a = 1/2`.
4. The centre of `w` is the generic point `η_E` of `E` exactly when `w` is `w_{1/2}`.

So the tube of the origin of `𝔸²`, `0 < a < 1`, splits into the tubes of the two chart origins,
the point `w_{1/2}` and the tubes of the closed points of `E` other than the chart origins. -/
theorem tube_blowup :
    let p := fan.toricMorphism k quadrant (fan.le_of_support_eq support_fan)
    let π := (toricBoundary k quadrant charXY).comap p
    ∀ w : LinkPoint (fan.toricVariety k) π,
      let a := -Real.log (BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
        (toricSection k quadrant (AddMonoidAlgebra.single charX 1)))
      (w.centre = fan.orbitPoint k ⟨coneLeft, coneLeft_mem⟩ ↔ 0 < a ∧ a < 1 / 2) ∧
      (w.centre = fan.orbitPoint k ⟨coneRight, coneRight_mem⟩ ↔ 1 / 2 < a ∧ a < 1) ∧
      (fan.IsOrbitCone k w.centre ⟨_, hull_one_one_mem⟩ ↔ a = 1 / 2) ∧
      (w.centre = fan.orbitPoint k ⟨_, hull_one_one_mem⟩ ↔
        ∀ f : toricRing k quadrant,
          BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint (toricSection k quadrant f) =
            segmentSeminorm k (1 / 2) (orthantAlgEquiv k f)) := by
  intro p π
  have hF := fan.le_of_support_eq support_fan
  have hreg : IsRegularFan fan.cones := fan.isRegular
  obtain ⟨-, hp, hπ, -⟩ := skeleton_blowup k
  have cX : ((charX : monoid quadrant) : Fin 2 → ℤ) = ![1, 0] := rfl
  have cXY : ((charXY : monoid quadrant) : Fin 2 → ℤ) = ![1, 1] := rfl
  -- The vector `n(w) = ∑_D α_D(w) v_D` is `(a, 1 - a)`.
  have key : ∀ w : LinkPoint (fan.toricVariety k) π, ∃ a : ℝ,
      a = -Real.log (BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
        (toricSection k quadrant (AddMonoidAlgebra.single charX 1))) ∧
      ∀ τ' : fan.cones, fan.IsOrbitCone k w.centre τ' ↔
        MemRelint (τ' : PointedCone ℝ (Fin 2 → ℝ)) ![a, 1 - a] := by
    intro w
    obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations w.centre
    have hx := Fan.neg_log_sectionValue_single isToricCone_orthant hF hull_one_one_mem charXY
      interior_charXY hreg w hz charX
    have hxy := Fan.neg_log_sectionValue_single isToricCone_orthant hF hull_one_one_mem charXY
      interior_charXY hreg w hz charXY
    set n := ∑ i : T, w.componentWeight i.1 • toReal (fan.rayVector k i.1) with hn
    rw [toricValue_boundary, Real.log_exp, neg_neg, cXY, toReal_one_one,
      dotProduct_fin_two] at hxy
    rw [cX, toReal_one_zero, dotProduct_fin_two] at hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero] at hx hxy
    refine ⟨_, rfl, fun τ' => ?_⟩
    have e : ![-Real.log (BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
        (toricSection k quadrant (AddMonoidAlgebra.single charX 1))), 1 - -Real.log
          (BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
            (toricSection k quadrant (AddMonoidAlgebra.single charX 1)))] = n := by
      rw [hx]
      funext i
      fin_cases i
      · rfl
      · show 1 - n 0 = n 1
        linarith
    rw [e]
    exact Fan.isOrbitCone_centre_iff isToricCone_orthant hF hull_one_one_mem charXY
      interior_charXY hreg w hz τ'
  have hspanL := eq_zero_of_perp (τ := coneLeft) (v := ![0, 1])
    (Submodule.mem_sup_left (PointedCone.mem_hull_singleton.2 ⟨1, zero_le_one, one_smul _ _⟩))
    (Or.inl rfl)
    (Submodule.mem_sup_right (PointedCone.mem_hull_singleton.2 ⟨1, zero_le_one, one_smul _ _⟩))
  have hspanR := eq_zero_of_perp (τ := coneRight) (v := ![1, 0])
    (Submodule.mem_sup_left (PointedCone.mem_hull_singleton.2 ⟨1, zero_le_one, one_smul _ _⟩))
    (Or.inr rfl)
    (Submodule.mem_sup_right (PointedCone.mem_hull_singleton.2 ⟨1, zero_le_one, one_smul _ _⟩))
  -- The generic point `η_E` of `E` is the orbit point of the ray through `(1, 1)`.
  obtain ⟨η, E, hη, -, -, wE, hwc, hwd, hwv⟩ := divisorialPoint_blowup k
  have hηE : η = fan.orbitPoint k ⟨_, hull_one_one_mem⟩ := by
    obtain ⟨b, hb, hwb⟩ := key wE
    have hb' : b = 1 / 2 := by
      rw [hb, hwv, ← toricNorm_eq_segmentSeminorm, toricNorm_single _ _ one_ne_zero,
        Real.log_exp, neg_neg, weight, cX, toReal_one_zero, dotProduct_fin_two]
      norm_num
    have hx := (hwb ⟨_, hull_one_one_mem⟩).2 ((memRelint_ray_iff b).2 hb')
    rw [hwc] at hx
    exact ((Fan.isStratumPoint_iff isToricCone_orthant hF hull_one_one_mem charXY interior_charXY
      hreg hx).1 hη).2
  intro w a
  obtain ⟨a', ha', hw⟩ := key w
  have haa : a = a' := ha'.symm
  rw [haa]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    (hw ⟨_, hull_one_one_mem⟩).trans (memRelint_ray_iff a'), ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine (memRelint_coneLeft_iff a').1 ((hw ⟨coneLeft, coneLeft_mem⟩).1 ?_)
    rw [h]
    exact Fan.isOrbitCone_orbitPoint _
  · exact Fan.eq_orbitPoint_of_isOrbitCone (τ := ⟨coneLeft, coneLeft_mem⟩) hspanL
      ((hw ⟨coneLeft, coneLeft_mem⟩).2 ((memRelint_coneLeft_iff a').2 h))
  · refine (memRelint_coneRight_iff a').1 ((hw ⟨coneRight, coneRight_mem⟩).1 ?_)
    rw [h]
    exact Fan.isOrbitCone_orbitPoint _
  · exact Fan.eq_orbitPoint_of_isOrbitCone (τ := ⟨coneRight, coneRight_mem⟩) hspanR
      ((hw ⟨coneRight, coneRight_mem⟩).2 ((memRelint_coneRight_iff a').2 h))
  · rw [hwd.eq_of_centre_eq (h.trans (hηE.symm.trans hwc.symm))]
    exact hwv
  · have e : w = wE := Fan.eq_of_sectionValue_toricSection isToricCone_orthant hF charXY hp
      fun f => (h f).trans (hwv f).symm
    rw [e, hwc, hηE]

end CrossingBlowup

end Singularity
