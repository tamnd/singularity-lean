/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Toric
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Star subdivisions of simplicial fans

This file proves Theorem 6.4.5(1) of Volume 10 for simplicial fans (`StarSubdivisionIsFan.simplicial`): for a fan `F` whose cones are simplicial and a primitive vector `v ∈ |F|`, the star subdivision `F^*(v)` is again a fan of simplicial cones, and it subdivides `F`.

## The proof

Write `x` for `v` as a real vector. The cones of `F^*(v)` are the cones `σ ∈ F` with `x ∉ σ`, and the cones `⟨τ, x⟩ = τ + ℝ≥0 x` with `τ ∈ F`, `x ∉ τ` and `τ ⊆ σ₀` for a cone `σ₀ ∈ F` that contains `x`. Most of the argument only uses that `F` is a fan.

* A face `ρ` of `⟨τ, x⟩`, cut out by a linear form `m`, is a face of `τ` when `m(x) > 0`, and it is `⟨ρ ∩ τ, x⟩` when `m(x) = 0` (`mem_starSubdivision_of_isFace`).
* For `σ ∈ F` with `x ∉ σ`, the face `σ ∩ σ₀ = σ₀ ∩ m₀^⊥` of `σ₀` has `m₀(x) > 0`, so `σ ∩ ⟨τ, x⟩ = σ ∩ τ`, and `m₀` cuts it out of `⟨τ, x⟩` (`inf_sup_hull_eq`, `isFace_inf_sup_hull`).
* Two cones `⟨τ, x⟩` and `⟨τ', x⟩` meet in `⟨τ ∩ τ', x⟩`: if `y + a x = y' + a' x` with `y ∈ τ`, `y' ∈ τ'` and `a ≥ a'`, a form cutting `τ' ∩ σ₀` out of `σ₀` is positive at `x` and forces `a = a'` (`sup_hull_inf_sup_hull`). A face `ρ` of `τ` gives the face `⟨ρ, x⟩` of `⟨τ, x⟩`, with the form of `ρ` extended by `0` at `x`, since `x` is not in the span of `τ` (`isFace_sup_hull`).

The simplicial hypothesis enters twice. A face of the simplicial cone `σ₀ = ⟨s₀⟩` is spanned by a subset `t` of `s₀`, and `⟨τ, x⟩ = ⟨t ∪ {v}⟩` is simplicial (`isSimplicial_sup_hull`). A point `u = ∑ a_w w` of `σ₀ ∋ x = ∑ c_w w` is `y + λ x` with `λ = min a_w / c_w` over `c_w > 0` and `y` in the face spanned by `s₀` minus a vector where the minimum is reached, so the new cones cover `|F|` (`exists_mem_starSubdivision`).

## Main results

* `Toric.IsSimplicialFan`: a fan of simplicial cones.
* `Toric.IsFace.exists_subset`, `Toric.isFace_cone_of_subset`: the faces of the cone spanned by linearly independent integer vectors are the cones spanned by its subsets.
* `StarSubdivisionIsFan.simplicial`: Theorem 6.4.5(1) for simplicial fans.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

section Linear

variable {K : Type*} [Field K]

/-- The vector of a linear form on `K^r`, so that the form is the dot product with it. -/
def vecOf (g : (Fin r → K) →ₗ[K] K) : Fin r → K := fun i => g (Pi.single i 1)

lemma apply_eq_dotProduct (g : (Fin r → K) →ₗ[K] K) (u : Fin r → K) : g u = vecOf g ⬝ᵥ u := by
  have hu : u = ∑ i, u i • (Pi.single i (1 : K) : Fin r → K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  simp [map_sum, vecOf, dotProduct, mul_comm]

/-- The dot product with `m` as a linear form. -/
def dotL (m : Fin r → K) : (Fin r → K) →ₗ[K] K where
  toFun u := m ⬝ᵥ u
  map_add' := dotProduct_add m
  map_smul' c u := by simp [dotProduct_smul]

@[simp] lemma dotL_apply (m u : Fin r → K) : dotL m u = m ⬝ᵥ u := rfl

end Linear

/-- A rational vector as a real vector. -/
def ratToReal (m : Fin r → ℚ) : Fin r → ℝ := fun i => (m i : ℝ)

/-- An integer vector as a rational vector. -/
def toRat (v : Fin r → ℤ) : Fin r → ℚ := fun i => (v i : ℚ)

lemma ratToReal_dotProduct_toReal (m : Fin r → ℚ) (v : Fin r → ℤ) :
    ratToReal m ⬝ᵥ toReal v = ((m ⬝ᵥ toRat v : ℚ) : ℝ) := by
  simp [dotProduct, ratToReal, toReal, toRat]

lemma toReal_injective : Function.Injective (toReal : (Fin r → ℤ) → Fin r → ℝ) := by
  intro a b h
  funext i
  have := congrFun h i
  simpa [toReal] using this

lemma toReal_ne_zero {v : Fin r → ℤ} (hv : IsPrimitive v) : toReal v ≠ 0 := by
  intro h
  have h0 : v = 0 := toReal_injective (by rw [h]; funext i; simp [toReal])
  exact zero_ne_one (hv 0 v (by rw [h0]; simp))

lemma mem_dual {σ : PointedCone ℝ (Fin r → ℝ)} {m : Fin r → ℝ} :
    m ∈ dual σ ↔ ∀ u ∈ σ, 0 ≤ m ⬝ᵥ u := Iff.rfl

lemma smul_mem_of_nonneg {σ : PointedCone ℝ (Fin r → ℝ)} {a : ℝ} (ha : 0 ≤ a) {x : Fin r → ℝ}
    (hx : x ∈ σ) : a • x ∈ σ :=
  PointedCone.smul_mem σ ha hx

lemma hull_singleton_le {σ : PointedCone ℝ (Fin r → ℝ)} {x : Fin r → ℝ} (hx : x ∈ σ) :
    PointedCone.hull ℝ {x} ≤ σ :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)

lemma mem_hull_singleton_self (x : Fin r → ℝ) : x ∈ PointedCone.hull ℝ {x} :=
  Submodule.subset_span (Set.mem_singleton x)

/-- The points of `τ + ℝ≥0 x`. -/
lemma mem_sup_hull {τ : PointedCone ℝ (Fin r → ℝ)} {x u : Fin r → ℝ} :
    u ∈ τ ⊔ PointedCone.hull ℝ {x} ↔ ∃ y ∈ τ, ∃ a : ℝ, 0 ≤ a ∧ u = y + a • x := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨y, hy, a, a.2, by rw [Nonneg.coe_smul]⟩
  · rintro ⟨y, hy, a, ha, rfl⟩
    exact ⟨y, hy, a • x, smul_mem_of_nonneg ha (mem_hull_singleton_self x), rfl⟩

lemma subset_cone {s : Finset (Fin r → ℤ)} {w : Fin r → ℤ} (hw : w ∈ s) : toReal w ∈ cone s :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- The points of the cone spanned by a finite set of integer vectors. -/
lemma mem_cone {s : Finset (Fin r → ℤ)} {u : Fin r → ℝ} :
    u ∈ cone s ↔ ∃ c : (Fin r → ℤ) → ℝ, (∀ w ∈ s, 0 ≤ c w) ∧ u = ∑ w ∈ s, c w • toReal w := by
  classical
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      refine ⟨fun w' => if w' = w then 1 else 0, fun w' _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp [ite_smul, Finset.sum_ite_eq', Finset.mem_coe.mp hw]
    | zero => exact ⟨0, fun _ _ => le_rfl, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      exact ⟨c + d, fun w hw => add_nonneg (hc w hw) (hd w hw),
        by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul a x _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      refine ⟨fun w => (a : ℝ) * c w, fun w hw => mul_nonneg a.2 (hc w hw), ?_⟩
      rw [← Nonneg.coe_smul, Finset.smul_sum]
      simp [smul_smul]
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ fun w hw => smul_mem_of_nonneg (hc w hw) (subset_cone hw)

lemma cone_mono {s t : Finset (Fin r → ℤ)} (h : s ⊆ t) : cone s ≤ cone t :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

lemma mem_dual_cone {s : Finset (Fin r → ℤ)} {m : Fin r → ℝ} :
    m ∈ dual (cone s) ↔ ∀ w ∈ s, 0 ≤ m ⬝ᵥ toReal w := by
  constructor
  · intro hm w hw
    exact mem_dual.mp hm _ (subset_cone hw)
  · intro h u hu
    obtain ⟨c, hc, rfl⟩ := mem_cone.mp hu
    rw [dotProduct_sum]
    exact Finset.sum_nonneg fun w hw => by
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (hc w hw) (h w hw)

lemma dotProduct_eq_zero_of_mem_cone {t : Finset (Fin r → ℤ)} {m : Fin r → ℝ}
    (h : ∀ w ∈ t, m ⬝ᵥ toReal w = 0) {u : Fin r → ℝ} (hu : u ∈ cone t) : m ⬝ᵥ u = 0 := by
  obtain ⟨c, -, rfl⟩ := mem_cone.mp hu
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun w hw => by rw [dotProduct_smul, h w hw, smul_zero]

/-- The face of `⟨s⟩` cut out by `m` is spanned by the vectors of `s` where `m` vanishes. -/
lemma mem_cone_filter {s : Finset (Fin r → ℤ)} {m : Fin r → ℝ} (hm : m ∈ dual (cone s))
    (u : Fin r → ℝ) :
    u ∈ cone (s.filter fun w => m ⬝ᵥ toReal w = 0) ↔ u ∈ cone s ∧ m ⬝ᵥ u = 0 := by
  classical
  constructor
  · intro hu
    refine ⟨cone_mono (Finset.filter_subset _ _) hu,
      dotProduct_eq_zero_of_mem_cone (fun w hw => (Finset.mem_filter.mp hw).2) hu⟩
  · rintro ⟨hu, hmu⟩
    obtain ⟨c, hc, rfl⟩ := mem_cone.mp hu
    have hpos : ∀ w ∈ s, 0 ≤ c w * (m ⬝ᵥ toReal w) := fun w hw =>
      mul_nonneg (hc w hw) (mem_dual_cone.mp hm w hw)
    have h0 : ∀ w ∈ s, c w * (m ⬝ᵥ toReal w) = 0 := by
      rw [dotProduct_sum] at hmu
      simp only [dotProduct_smul, smul_eq_mul] at hmu
      exact (Finset.sum_eq_zero_iff_of_nonneg hpos).mp hmu
    refine mem_cone.mpr ⟨c, fun w hw => hc w (Finset.mem_filter.mp hw).1, ?_⟩
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    split_ifs with h
    · rfl
    · rcases mul_eq_zero.mp (h0 w hw) with h' | h'
      · simp [h']
      · exact absurd h' h

lemma IsFace.le {τ σ : PointedCone ℝ (Fin r → ℝ)} (h : IsFace τ σ) : τ ≤ σ := by
  obtain ⟨m, -, hm⟩ := h
  exact fun u hu => ((hm u).mp hu).1

/-- A face of the cone spanned by a finite set `s` is spanned by a subset of `s`. -/
lemma IsFace.exists_subset {τ : PointedCone ℝ (Fin r → ℝ)} {s : Finset (Fin r → ℤ)}
    (h : IsFace τ (cone s)) : ∃ t ⊆ s, τ = cone t := by
  obtain ⟨m, hm, hτ⟩ := h
  exact ⟨_, Finset.filter_subset _ _, SetLike.ext fun u => (hτ u).trans (mem_cone_filter hm u).symm⟩

lemma linearIndepOn_toRat {s : Set (Fin r → ℤ)} (hs : LinearIndepOn ℝ toReal s) :
    LinearIndepOn ℚ toRat s := by
  let φ : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℝ) :=
    LinearMap.pi fun i => (Algebra.linearMap ℚ ℝ).comp (LinearMap.proj i)
  have hφ : ∀ v, φ (toRat v) = toReal v := fun v => by
    funext i
    simp [φ, toRat, toReal]
  have h1 : LinearIndependent ℚ (fun x : s => toReal (x : Fin r → ℤ)) :=
    LinearIndependent.restrict_scalars' ℚ hs
  refine LinearIndependent.of_comp φ ?_
  convert h1 using 1
  funext x
  exact hφ x

/-- For linearly independent integer vectors `s` and a subset `t`, a rational linear form that vanishes on `t` and is `1` on the rest of `s`. It cuts the face `⟨t⟩` out of `⟨s⟩`. -/
lemma exists_face_functional {s t : Finset (Fin r → ℤ)}
    (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))) (hts : t ⊆ s) :
    ∃ m : Fin r → ℚ, ratToReal m ∈ dual (cone s) ∧
      (∀ w ∈ s, ratToReal m ⬝ᵥ toReal w = if w ∈ t then 0 else 1) ∧
      ∀ u, u ∈ cone t ↔ u ∈ cone s ∧ ratToReal m ⬝ᵥ u = 0 := by
  classical
  have hq : LinearIndependent ℚ (fun x : (s : Set (Fin r → ℤ)) => toRat (x : Fin r → ℤ)) :=
    linearIndepOn_toRat hs
  let p := Submodule.span ℚ (Set.range fun x : (s : Set (Fin r → ℤ)) => toRat (x : Fin r → ℤ))
  let f : p →ₗ[ℚ] ℚ := (Finsupp.linearCombination ℚ fun x : (s : Set (Fin r → ℤ)) =>
    if (x : Fin r → ℤ) ∈ t then (0 : ℚ) else 1) ∘ₗ hq.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  have hval : ∀ w ∈ s, ratToReal (vecOf g) ⬝ᵥ toReal w = if w ∈ t then 0 else 1 := by
    intro w hw
    have hmem : toRat w ∈ p := Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
    have h1 : g (toRat w) = f ⟨toRat w, hmem⟩ := LinearMap.congr_fun hg ⟨toRat w, hmem⟩
    have h2 : hq.repr ⟨toRat w, hmem⟩ = Finsupp.single ⟨w, hw⟩ 1 := hq.repr_eq_single _ _ rfl
    rw [ratToReal_dotProduct_toReal, ← apply_eq_dotProduct, h1]
    by_cases h : w ∈ t <;> simp [f, h2, h]
  have hdual : ratToReal (vecOf g) ∈ dual (cone s) := mem_dual_cone.mpr fun w hw => by
    rw [hval w hw]
    split_ifs <;> norm_num
  have hfilter : (s.filter fun w => ratToReal (vecOf g) ⬝ᵥ toReal w = 0) = t := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h0⟩
      rw [hval w hw] at h0
      by_contra h
      simp [h] at h0
    · intro hw
      exact ⟨hts hw, by rw [hval w (hts hw), if_pos hw]⟩
  refine ⟨vecOf g, hdual, hval, fun u => ?_⟩
  rw [← mem_cone_filter hdual, hfilter]

/-- A subset of a linearly independent set spans a face. -/
lemma isFace_cone_of_subset {s t : Finset (Fin r → ℤ)}
    (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))) (hts : t ⊆ s) : IsFace (cone t) (cone s) := by
  obtain ⟨m, hdual, -, hm⟩ := exists_face_functional hs hts
  exact ⟨ratToReal m, hdual, hm⟩

lemma cone_insert (v : Fin r → ℤ) (t : Finset (Fin r → ℤ)) :
    cone (insert v t) = cone t ⊔ PointedCone.hull ℝ {toReal v} := by
  classical
  show Submodule.span _ _ = Submodule.span _ _ ⊔ Submodule.span _ _
  rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Adding to a face `⟨t⟩` of a simplicial cone `⟨s⟩` a vector of `⟨s⟩` outside `⟨t⟩` keeps the vectors linearly independent. -/
lemma linearIndepOn_insert_of_mem {s t : Finset (Fin r → ℤ)} {v : Fin r → ℤ}
    (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))) (hts : t ⊆ s) (hv : toReal v ∈ cone s)
    (hvt : toReal v ∉ cone t) :
    LinearIndepOn ℝ toReal ((insert v t : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) := by
  classical
  obtain ⟨m, -, hval, hm⟩ := exists_face_functional hs hts
  have hvt' : v ∉ (t : Set (Fin r → ℤ)) := fun h => hvt (subset_cone h)
  rw [Finset.coe_insert, linearIndepOn_insert hvt']
  refine ⟨hs.mono (Finset.coe_subset.mpr hts), fun hspan => hvt ?_⟩
  have hker : Submodule.span ℝ (toReal '' (t : Set (Fin r → ℤ))) ≤ LinearMap.ker (dotL (ratToReal m)) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, dotL_apply, hval w (hts hw), if_pos (Finset.mem_coe.mp hw)]
  have h0 : ratToReal m ⬝ᵥ toReal v = 0 := hker hspan
  exact (hm _).mpr ⟨hv, h0⟩

/-- A fan whose cones are all simplicial. -/
def IsSimplicialFan (F : Set (PointedCone ℝ (Fin r → ℝ))) : Prop :=
  IsFan F ∧ ∀ σ ∈ F, IsSimplicial σ

section Fan

variable {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- If `x ∉ σ`, then `σ` meets `τ + ℝ≥0 x` only in `τ`. -/
lemma inf_sup_hull_eq (hF : IsFan F) {σ τ σ₀ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F)
    (hσ₀ : σ₀ ∈ F) (hτσ₀ : τ ≤ σ₀) {x : Fin r → ℝ} (hx₀ : x ∈ σ₀) (hxσ : x ∉ σ) :
    σ ⊓ (τ ⊔ PointedCone.hull ℝ {x}) = σ ⊓ τ := by
  obtain ⟨m₀, hm₀, h₀⟩ := (hF.2.2.2 σ hσ σ₀ hσ₀).2
  apply le_antisymm
  · intro u hu
    obtain ⟨huσ, huB⟩ := Submodule.mem_inf.mp hu
    obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp huB
    have hyσ₀ := hτσ₀ hy
    have hu₀ : y + a • x ∈ σ₀ := σ₀.add_mem hyσ₀ (smul_mem_of_nonneg ha hx₀)
    have hdot := ((h₀ _).mp (Submodule.mem_inf.mpr ⟨huσ, hu₀⟩)).2
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
    have h1 := mem_dual.mp hm₀ y hyσ₀
    have h2 := mem_dual.mp hm₀ x hx₀
    have hax : a * (m₀ ⬝ᵥ x) = 0 := by linarith [mul_nonneg ha h2]
    rcases mul_eq_zero.mp hax with ha0 | hx
    · rw [ha0, zero_smul, add_zero] at huσ ⊢
      exact Submodule.mem_inf.mpr ⟨huσ, hy⟩
    · exact absurd (Submodule.mem_inf.mp ((h₀ x).mpr ⟨hx₀, hx⟩)).1 hxσ
  · exact inf_le_inf_left σ le_sup_left

/-- If `x ∉ σ`, the form cutting `σ ∩ σ₀` out of `σ₀` cuts `σ ∩ (τ + ℝ≥0 x)` out of `τ + ℝ≥0 x`. -/
lemma isFace_inf_sup_hull (hF : IsFan F) {σ τ σ₀ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F)
    (hσ₀ : σ₀ ∈ F) (hτσ₀ : τ ≤ σ₀) {x : Fin r → ℝ} (hx₀ : x ∈ σ₀) :
    IsFace (σ ⊓ (τ ⊔ PointedCone.hull ℝ {x})) (τ ⊔ PointedCone.hull ℝ {x}) := by
  obtain ⟨m₀, hm₀, h₀⟩ := (hF.2.2.2 σ hσ σ₀ hσ₀).2
  have hB : τ ⊔ PointedCone.hull ℝ {x} ≤ σ₀ := sup_le hτσ₀ (hull_singleton_le hx₀)
  refine ⟨m₀, mem_dual.mpr fun u hu => mem_dual.mp hm₀ u (hB hu), fun u => ⟨fun hu => ?_, ?_⟩⟩
  · obtain ⟨huσ, huB⟩ := Submodule.mem_inf.mp hu
    exact ⟨huB, ((h₀ u).mp (Submodule.mem_inf.mpr ⟨huσ, hB huB⟩)).2⟩
  · rintro ⟨huB, hmu⟩
    exact Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp ((h₀ u).mpr ⟨hB huB, hmu⟩)).1, huB⟩

/-- If `y' = y + a x` with `y ∈ σ₀`, `y' ∈ τ'`, `x ∈ σ₀` and `x ∉ τ'`, then `a = 0`. -/
lemma coeff_eq_zero (hF : IsFan F) {τ' σ₀ : PointedCone ℝ (Fin r → ℝ)} (hτ' : τ' ∈ F)
    (hσ₀ : σ₀ ∈ F) {x : Fin r → ℝ} (hx₀ : x ∈ σ₀) (hxτ' : x ∉ τ') {y y' : Fin r → ℝ}
    (hy : y ∈ σ₀) (hy' : y' ∈ τ') {a : ℝ} (ha : 0 ≤ a) (h : y' = y + a • x) : a = 0 := by
  obtain ⟨m, hm, hface⟩ := (hF.2.2.2 τ' hτ' σ₀ hσ₀).2
  have hy'₀ : y' ∈ σ₀ := by
    rw [h]
    exact σ₀.add_mem hy (smul_mem_of_nonneg ha hx₀)
  have hdot := ((hface y').mp (Submodule.mem_inf.mpr ⟨hy', hy'₀⟩)).2
  rw [h, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  have h1 := mem_dual.mp hm y hy
  have h2 := mem_dual.mp hm x hx₀
  have hax : a * (m ⬝ᵥ x) = 0 := by linarith [mul_nonneg ha h2]
  rcases mul_eq_zero.mp hax with ha0 | hx
  · exact ha0
  · exact absurd (Submodule.mem_inf.mp ((hface x).mpr ⟨hx₀, hx⟩)).1 hxτ'

/-- Two new cones `τ + ℝ≥0 x` and `τ' + ℝ≥0 x` meet in `τ ∩ τ' + ℝ≥0 x`. -/
lemma sup_hull_inf_sup_hull (hF : IsFan F) {τ τ' σ₀ σ₀' : PointedCone ℝ (Fin r → ℝ)}
    (hτ : τ ∈ F) (hτ' : τ' ∈ F) (hσ₀ : σ₀ ∈ F) (hσ₀' : σ₀' ∈ F) (hτσ₀ : τ ≤ σ₀)
    (hτσ₀' : τ' ≤ σ₀') {x : Fin r → ℝ} (hx₀ : x ∈ σ₀) (hx₀' : x ∈ σ₀') (hxτ : x ∉ τ)
    (hxτ' : x ∉ τ') :
    (τ ⊔ PointedCone.hull ℝ {x}) ⊓ (τ' ⊔ PointedCone.hull ℝ {x}) =
      (τ ⊓ τ') ⊔ PointedCone.hull ℝ {x} := by
  apply le_antisymm
  · intro u hu
    obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
    obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp hu1
    obtain ⟨y', hy', a', ha', hyy⟩ := mem_sup_hull.mp hu2
    have key : a = a' := by
      rcases le_total a' a with h | h
      · have e : y' = y + (a - a') • x := by
          calc y' = y' + a' • x - a' • x := by abel
            _ = y + a • x - a' • x := by rw [hyy]
            _ = y + (a - a') • x := by rw [sub_smul]; abel
        have := coeff_eq_zero hF hτ' hσ₀ hx₀ hxτ' (hτσ₀ hy) hy' (sub_nonneg.mpr h) e
        linarith
      · have e : y = y' + (a' - a) • x := by
          calc y = y + a • x - a • x := by abel
            _ = y' + a' • x - a • x := by rw [hyy]
            _ = y' + (a' - a) • x := by rw [sub_smul]; abel
        have := coeff_eq_zero hF hτ hσ₀' hx₀' hxτ (hτσ₀' hy') hy (sub_nonneg.mpr h) e
        linarith
    subst key
    have hyy' : y = y' := add_right_cancel hyy
    subst hyy'
    exact mem_sup_hull.mpr ⟨y, Submodule.mem_inf.mpr ⟨hy, hy'⟩, a, ha, rfl⟩
  · exact le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)

end Fan

/-- If `ρ` is a face of `τ`, `τ` a face of `σ₀`, and `x ∈ σ₀ \ τ`, then `ρ + ℝ≥0 x` is a face of `τ + ℝ≥0 x`. The form of `ρ` is extended by `0` at `x`, which is not in the span of `τ`. -/
lemma isFace_sup_hull {ρ τ σ₀ : PointedCone ℝ (Fin r → ℝ)} (hρ : IsFace ρ τ) (hτ : IsFace τ σ₀)
    {x : Fin r → ℝ} (hx₀ : x ∈ σ₀) (hxτ : x ∉ τ) :
    IsFace (ρ ⊔ PointedCone.hull ℝ {x}) (τ ⊔ PointedCone.hull ℝ {x}) := by
  obtain ⟨mρ, hmρ, hρ'⟩ := hρ
  obtain ⟨mτ, -, hτ'⟩ := hτ
  set p := Submodule.span ℝ (τ : Set (Fin r → ℝ))
  have hxp : x ∉ p := by
    intro hx
    have hker : p ≤ LinearMap.ker (dotL mτ) := by
      rw [Submodule.span_le]
      intro u hu
      rw [SetLike.mem_coe, LinearMap.mem_ker, dotL_apply]
      exact ((hτ' u).mp hu).2
    exact hxτ ((hτ' x).mpr ⟨hx₀, hker hx⟩)
  obtain ⟨g, hg, hgx⟩ := LinearMap.exists_extend_of_notMem ((dotL mρ).comp p.subtype) hxp 0
  have hgy : ∀ y ∈ τ, vecOf g ⬝ᵥ y = mρ ⬝ᵥ y := fun y hy => by
    rw [← apply_eq_dotProduct]
    exact LinearMap.congr_fun hg ⟨y, Submodule.subset_span hy⟩
  have hgx' : vecOf g ⬝ᵥ x = 0 := by rw [← apply_eq_dotProduct, hgx]
  have hval : ∀ y ∈ τ, ∀ a : ℝ, vecOf g ⬝ᵥ (y + a • x) = mρ ⬝ᵥ y := fun y hy a => by
    rw [dotProduct_add, dotProduct_smul, hgx', smul_zero, add_zero, hgy y hy]
  refine ⟨vecOf g, mem_dual.mpr fun u hu => ?_, fun u => ⟨fun hu => ?_, fun ⟨hu, hu0⟩ => ?_⟩⟩
  · obtain ⟨y, hy, a, -, rfl⟩ := mem_sup_hull.mp hu
    rw [hval y hy a]
    exact mem_dual.mp hmρ y hy
  · obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp hu
    have hyτ := (hρ' y).mp hy
    exact ⟨mem_sup_hull.mpr ⟨y, hyτ.1, a, ha, rfl⟩, by rw [hval y hyτ.1 a]; exact hyτ.2⟩
  · obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp hu
    rw [hval y hy a] at hu0
    exact mem_sup_hull.mpr ⟨y, (hρ' y).mpr ⟨hy, hu0⟩, a, ha, rfl⟩

section Star

variable {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- A face of a new cone `τ + ℝ≥0 x` of the star subdivision is again a cone of the star subdivision. -/
lemma mem_starSubdivision_of_isFace (hF : IsFan F) {τ σ₀ : PointedCone ℝ (Fin r → ℝ)}
    (hτ : τ ∈ F) (hσ₀ : σ₀ ∈ F) (hτσ₀ : τ ≤ σ₀) {v : Fin r → ℤ} (hx₀ : toReal v ∈ σ₀)
    (hxτ : toReal v ∉ τ) {ρ : PointedCone ℝ (Fin r → ℝ)}
    (hρ : IsFace ρ (τ ⊔ PointedCone.hull ℝ {toReal v})) : ρ ∈ starSubdivision F v := by
  obtain ⟨m, hm, hρ'⟩ := hρ
  have hxB : toReal v ∈ τ ⊔ PointedCone.hull ℝ {toReal v} :=
    Submodule.mem_sup_right (mem_hull_singleton_self _)
  have hmτ : m ∈ dual τ := mem_dual.mpr fun u hu => mem_dual.mp hm u (Submodule.mem_sup_left hu)
  by_cases hmx : m ⬝ᵥ toReal v = 0
  · have hface : IsFace (ρ ⊓ τ) τ := by
      refine ⟨m, hmτ, fun u => ⟨fun hu => ?_, fun ⟨hu, h0⟩ => ?_⟩⟩
      · obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
        exact ⟨hu2, ((hρ' u).mp hu1).2⟩
      · exact Submodule.mem_inf.mpr ⟨(hρ' u).mpr ⟨Submodule.mem_sup_left hu, h0⟩, hu⟩
    have hρτ : ρ ⊓ τ ∈ F := hF.2.2.1 τ hτ _ hface
    have heq : ρ = ρ ⊓ τ ⊔ PointedCone.hull ℝ {toReal v} := by
      apply le_antisymm
      · intro u hu
        obtain ⟨huB, hmu⟩ := (hρ' u).mp hu
        obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp huB
        rw [dotProduct_add, dotProduct_smul, hmx, smul_zero, add_zero] at hmu
        exact mem_sup_hull.mpr ⟨y, Submodule.mem_inf.mpr
          ⟨(hρ' y).mpr ⟨Submodule.mem_sup_left hy, hmu⟩, hy⟩, a, ha, rfl⟩
      · exact sup_le inf_le_left (hull_singleton_le ((hρ' _).mpr ⟨hxB, hmx⟩))
    exact Or.inr ⟨ρ ⊓ τ, hρτ, fun h => hxτ (Submodule.mem_inf.mp h).2,
      ⟨σ₀, hσ₀, le_trans inf_le_right hτσ₀, hx₀⟩, heq⟩
  · have hface : IsFace ρ τ := by
      refine ⟨m, hmτ, fun u => ⟨fun hu => ?_, fun ⟨hu, h0⟩ => (hρ' u).mpr ⟨Submodule.mem_sup_left hu, h0⟩⟩⟩
      obtain ⟨huB, hmu⟩ := (hρ' u).mp hu
      obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp huB
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hmu
      have h1 := mem_dual.mp hmτ y hy
      have h2 := mem_dual.mp hm _ hxB
      have hax : a * (m ⬝ᵥ toReal v) = 0 := by linarith [mul_nonneg ha h2]
      have ha0 : a = 0 := (mul_eq_zero.mp hax).resolve_right hmx
      simp only [ha0, zero_smul, zero_mul, add_zero] at hmu ⊢
      exact ⟨hy, hmu⟩
    exact Or.inl ⟨hF.2.2.1 τ hτ ρ hface, fun h => hmx ((hρ' _).mp h).2⟩

/-- A new cone of the star subdivision of a simplicial fan is simplicial. -/
lemma isSimplicial_sup_hull (hF : IsSimplicialFan F) {τ σ₀ : PointedCone ℝ (Fin r → ℝ)}
    (hτ : τ ∈ F) (hσ₀ : σ₀ ∈ F) (hτσ₀ : τ ≤ σ₀) {v : Fin r → ℤ} (hx₀ : toReal v ∈ σ₀)
    (hxτ : toReal v ∉ τ) : IsSimplicial (τ ⊔ PointedCone.hull ℝ {toReal v}) := by
  classical
  obtain ⟨s₀, hs₀, rfl⟩ := hF.2 σ₀ hσ₀
  have hface : IsFace τ (cone s₀) := by
    have := (hF.1.2.2.2 τ hτ _ hσ₀).2
    rwa [inf_eq_left.mpr hτσ₀] at this
  obtain ⟨t, hts, rfl⟩ := hface.exists_subset
  exact ⟨insert v t, linearIndepOn_insert_of_mem hs₀ hts hx₀ hxτ, (cone_insert v t).symm⟩

/-- In a simplicial fan, every point of a cone that contains `x` lies in a new cone `τ + ℝ≥0 x`. -/
lemma exists_mem_starSubdivision (hF : IsSimplicialFan F) {v : Fin r → ℤ} (hv : toReal v ≠ 0)
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : toReal v ∈ σ) {u : Fin r → ℝ}
    (hu : u ∈ σ) : ∃ ρ ∈ starSubdivision F v, u ∈ ρ := by
  classical
  obtain ⟨s₀, hs₀, rfl⟩ := hF.2 σ hσ
  obtain ⟨a, ha, rfl⟩ := mem_cone.mp hu
  obtain ⟨c, hc, hxc⟩ := mem_cone.mp hx
  set P := s₀.filter fun w => 0 < c w
  have hP : P.Nonempty := by
    by_contra hP
    rw [Finset.not_nonempty_iff_eq_empty] at hP
    apply hv
    rw [hxc]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hcw : c w = 0 := by
      refine le_antisymm (not_lt.mp fun h => ?_) (hc w hw)
      have : w ∈ P := Finset.mem_filter.mpr ⟨hw, h⟩
      simp [hP] at this
    rw [hcw, zero_smul]
  obtain ⟨w₀, hw₀P, hmin⟩ := Finset.exists_min_image P (fun w => a w / c w) hP
  obtain ⟨hw₀, hcw₀⟩ := Finset.mem_filter.mp hw₀P
  set lam := a w₀ / c w₀ with hlam_def
  have hlam : 0 ≤ lam := div_nonneg (ha w₀ hw₀) hcw₀.le
  let b : (Fin r → ℤ) → ℝ := fun w => a w - lam * c w
  have hb : ∀ w ∈ s₀, 0 ≤ b w := by
    intro w hw
    rcases (hc w hw).lt_or_eq with h | h
    · have h1 := hmin w (Finset.mem_filter.mpr ⟨hw, h⟩)
      have h2 := (le_div_iff₀ h).mp h1
      simp only [b]
      linarith
    · simp only [b, ← h, mul_zero, sub_zero]
      exact ha w hw
  have hbw₀ : b w₀ = 0 := by
    simp only [b, lam]
    rw [div_mul_cancel₀ _ hcw₀.ne', sub_self]
  set t := s₀.erase w₀
  have hu' : ∑ w ∈ s₀, a w • toReal w = (∑ w ∈ t, b w • toReal w) + lam • toReal v := by
    rw [Finset.sum_erase _ (by simp only [hbw₀, zero_smul]), hxc]
    simp only [b, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    abel
  have hy : ∑ w ∈ t, b w • toReal w ∈ cone t :=
    mem_cone.mpr ⟨b, fun w hw => hb w (Finset.mem_of_mem_erase hw), rfl⟩
  have hface : IsFace (cone t) (cone s₀) := isFace_cone_of_subset hs₀ (Finset.erase_subset _ _)
  have hτ : cone t ∈ F := hF.1.2.2.1 _ hσ _ hface
  obtain ⟨m, -, hval, hm⟩ := exists_face_functional hs₀ (Finset.erase_subset w₀ s₀)
  have hxt : toReal v ∉ cone t := by
    intro h
    have h0 := ((hm _).mp h).2
    rw [hxc, dotProduct_sum, Finset.sum_eq_single w₀] at h0
    · rw [dotProduct_smul, hval w₀ hw₀, if_neg (Finset.notMem_erase w₀ s₀), smul_eq_mul,
        mul_one] at h0
      exact hcw₀.ne' h0
    · intro w hw hne
      rw [dotProduct_smul, hval w hw, if_pos (Finset.mem_erase.mpr ⟨hne, hw⟩), smul_zero]
    · intro h
      exact absurd hw₀ h
  exact ⟨cone t ⊔ PointedCone.hull ℝ {toReal v},
    Or.inr ⟨cone t, hτ, hxt, ⟨cone s₀, hσ, hface.le, hx⟩, rfl⟩,
    mem_sup_hull.mpr ⟨_, hy, lam, hlam, hu'⟩⟩

end Star

end Toric

open Toric

/-- Theorem 6.4.5(1) for simplicial fans: for a fan `F` of simplicial cones and a primitive vector `v ∈ |F|`, the star subdivision `F^*(v)` is a fan of simplicial cones, and it subdivides `F`. -/
theorem StarSubdivisionIsFan.simplicial {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))}
    {v : Fin r → ℤ} (hF : IsSimplicialFan F) (hv : IsPrimitive v) (_hvF : toReal v ∈ support F) :
    IsSimplicialFan (starSubdivision F v) ∧ Subdivides (starSubdivision F v) F := by
  have hF' := hF.1
  set x := toReal v with hx_def
  -- every cone of the star subdivision lies in a cone of `F`
  have hle : ∀ σ' ∈ starSubdivision F v, ∃ σ ∈ F, σ' ≤ σ := by
    rintro σ' (⟨hσ', -⟩ | ⟨τ, -, -, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩)
    · exact ⟨σ', hσ', le_rfl⟩
    · exact ⟨σ₀, hσ₀, sup_le hτσ₀ (hull_singleton_le hx₀)⟩
  -- a cone of `F` inside a cone of `F` is a face of it
  have hfaceF : ∀ τ ∈ F, ∀ σ ∈ F, τ ≤ σ → IsFace τ σ := fun τ hτ σ hσ h => by
    have := (hF'.2.2.2 τ hτ σ hσ).2
    rwa [inf_eq_left.mpr h] at this
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, hle, ?_⟩
  · refine (hF'.1.union (hF'.1.image fun τ => τ ⊔ PointedCone.hull ℝ {x})).subset ?_
    rintro ρ (h | ⟨τ, hτ, -, -, rfl⟩)
    · exact Or.inl h.1
    · exact Or.inr ⟨τ, hτ, rfl⟩
  · rintro σ' (⟨hσ', -⟩ | ⟨τ, hτ, hxτ, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩)
    · exact hF'.2.1 σ' hσ'
    · obtain ⟨s, -, hs⟩ := isSimplicial_sup_hull hF hτ hσ₀ hτσ₀ hx₀ hxτ
      refine ⟨⟨s, hs⟩, fun u hu hnu => (hF'.2.1 σ₀ hσ₀).2 u ?_ ?_⟩
      · exact sup_le hτσ₀ (hull_singleton_le hx₀) hu
      · exact sup_le hτσ₀ (hull_singleton_le hx₀) hnu
  · rintro σ' (⟨hσ', hxσ'⟩ | ⟨τ, hτ, hxτ, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩) ρ hρ
    · exact Or.inl ⟨hF'.2.2.1 σ' hσ' ρ hρ, fun h => hxσ' (hρ.le h)⟩
    · exact mem_starSubdivision_of_isFace hF' hτ hσ₀ hτσ₀ hx₀ hxτ hρ
  · rintro σ₁ (⟨hσ₁, hxσ₁⟩ | ⟨τ, hτ, hxτ, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩)
      σ₂ (⟨hσ₂, hxσ₂⟩ | ⟨τ', hτ', hxτ', ⟨σ₀', hσ₀', hτσ₀', hx₀'⟩, rfl⟩)
    · exact hF'.2.2.2 σ₁ hσ₁ σ₂ hσ₂
    · refine ⟨?_, isFace_inf_sup_hull hF' hσ₁ hσ₀' hτσ₀' hx₀'⟩
      rw [inf_sup_hull_eq hF' hσ₁ hσ₀' hτσ₀' hx₀' hxσ₁]
      exact (hF'.2.2.2 σ₁ hσ₁ τ' hτ').1
    · rw [inf_comm]
      refine ⟨isFace_inf_sup_hull hF' hσ₂ hσ₀ hτσ₀ hx₀, ?_⟩
      rw [inf_sup_hull_eq hF' hσ₂ hσ₀ hτσ₀ hx₀ hxσ₂]
      exact (hF'.2.2.2 σ₂ hσ₂ τ hτ).1
    · rw [sup_hull_inf_sup_hull hF' hτ hτ' hσ₀ hσ₀' hτσ₀ hτσ₀' hx₀ hx₀' hxτ hxτ']
      exact ⟨isFace_sup_hull (hF'.2.2.2 τ hτ τ' hτ').1 (hfaceF τ hτ σ₀ hσ₀ hτσ₀) hx₀ hxτ,
        isFace_sup_hull (hF'.2.2.2 τ hτ τ' hτ').2 (hfaceF τ' hτ' σ₀' hσ₀' hτσ₀') hx₀' hxτ'⟩
  · rintro σ' (⟨hσ', -⟩ | ⟨τ, hτ, hxτ, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩)
    · exact hF.2 σ' hσ'
    · exact isSimplicial_sup_hull hF hτ hσ₀ hτσ₀ hx₀ hxτ
  · apply Set.Subset.antisymm
    · intro u hu
      obtain ⟨σ', hσ', hu⟩ := Set.mem_iUnion₂.mp hu
      obtain ⟨σ, hσ, h⟩ := hle σ' hσ'
      exact Set.mem_iUnion₂.mpr ⟨σ, hσ, h hu⟩
    · intro u hu
      obtain ⟨σ, hσ, hu⟩ := Set.mem_iUnion₂.mp hu
      by_cases hxσ : x ∈ σ
      · obtain ⟨ρ, hρ, huρ⟩ := exists_mem_starSubdivision hF (toReal_ne_zero hv) hσ hxσ hu
        exact Set.mem_iUnion₂.mpr ⟨ρ, hρ, huρ⟩
      · exact Set.mem_iUnion₂.mpr ⟨σ, Or.inl ⟨hσ, hxσ⟩, hu⟩

end Singularity
