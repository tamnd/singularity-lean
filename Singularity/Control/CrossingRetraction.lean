/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingSegment
import Singularity.Link.MonomialMax
import Singularity.Link.RetractionSkeleton

/-!
# The retraction of the link of the coordinate cross

Example 7.5.6(1) of Volume 10 of the handbook computes the retraction `r` of Theorem 7.5.3 for the coordinate cross E6, the pair `(𝔸²_k, x y)`: `r(w) = w_{a(w)}`, with `a(w) = -log |x|_w`. This file proves it for the general retraction, the relation `LinkPoint.IsRetraction` of Definition 7.5.2: `w.IsRetraction (segmentPoint k (segmentParam w))` for every point `w` of the link.

## The proof

The boundary `V(x y)` has two components, the axes `V(x)` and `V(y)` (`Singularity.mem_boundaryComponents_crossingIdeal`). The strata have generic points the origin, with both axes through it, and the generic points `(x)` and `(y)` of the axes, with one axis each. Let `c` be the centre of `w`. The generic point `η` of the stratum through `c` is the origin when `0 < a(w) < 1`, the point `(x)` when `a(w) = 1`, and the point `(y)` when `a(w) = 0`. The local equation of an axis `V(x_i)` through `η` is the germ of `x_i` (`Singularity.stalkIdeal_componentIdeal_planeAxis`). The weights are `α_x(w) = a(w)` and `α_y(w) = 1 - a(w)` (`Singularity.componentWeight_planeAxis_zero`, `Singularity.componentWeight_planeAxis_one`). The weight of an axis not through `η` is `0`.

It remains to see that `w_a` is the monomial point at `η` with these weights (`Singularity.isMonomialAt_of_mem_monomialIdeal`). An element `f` of the local ring at `η` satisfies `f s = r` for polynomials `r` and `s` with `s(η) ≠ 0`. Proposition 7.2.5 gives `|f|_{w_a} ≤ |f|_α`. Conversely, `|s|_{w_a} = 1`, so `|f|_{w_a} = |r|_{w_a} = e^{-m}`, where `m` is the least weight `a t₀ + (1 - a) t₁` of a monomial of `r`. Each monomial `x^{t₀} y^{t₁}` is a monomial in the local equations at `η` of weight `a t₀ + (1 - a) t₁`, times a unit. So `f` lies in the ideal `I_m` of Definition 7.2.1, and `|f|_α ≤ e^{-m}`.

## Main definitions

* `Singularity.planeAxis k i`: the axis `V(x_i)` of `𝔸²_k`.
* `Singularity.planeAxisPoint k i`: its generic point, the prime `(x_i)`.
* `Singularity.planeStalkGerm p`: the germ at `p` of a polynomial.

## Main results

* `Singularity.mem_boundaryComponents_crossingIdeal`: the components of `V(x y)` are the two axes.
* `Singularity.isStratumPoint_originPoint`, `Singularity.isStratumPoint_planeAxisPoint`: the origin and the generic points of the axes are the generic points of strata.
* `Singularity.stalkIdeal_componentIdeal_planeAxis`: the axis `V(x_i)` has local equation `x_i`.
* `Singularity.isMonomialAt_of_mem_monomialIdeal`: a criterion for `w_a` to be a monomial point.
* `Singularity.isRetraction_segmentPoint`: Example 7.5.6(1), `r(w) = w_{a(w)}`.
* `Singularity.eq_segmentPoint_of_isRetraction`: if `(𝔸², x y)` is an snc pair, then `w_{a(w)}` is the only image of `w`.

## Choices

The proof does not use the snc condition (`IsSncPair`) for `(𝔸², x y)`, which is not proved here. The uniqueness of `r(w)` (`LinkPoint.IsRetraction.unique`) needs it, so `Singularity.eq_segmentPoint_of_isRetraction` takes it as a hypothesis.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Topology

universe u

namespace Singularity

section Axes

variable (k : Type u) [Field k]

/-- The axis `V(x_i)` of `𝔸²_k = Spec k[x, y]`: the axis `V(x)` for `i = 0` and `V(y)` for `i = 1`. -/
def planeAxis (i : Fin 2) : Set (Spec (.of (MvPolynomial (Fin 2) k))) :=
  {p | X i ∈ p.asIdeal}

/-- The generic point of the axis `V(x_i)`: the prime ideal `(x_i)` of `k[x, y]`. -/
noncomputable def planeAxisPoint (i : Fin 2) : Spec (.of (MvPolynomial (Fin 2) k)) :=
  (⟨Ideal.span {X i}, (Ideal.span_singleton_prime (X_ne_zero i)).mpr X_prime⟩ :
    PrimeSpectrum (MvPolynomial (Fin 2) k))

/-- The germ at a point `p` of `𝔸²_k` of a polynomial. -/
noncomputable def planeStalkGerm (p : Spec (.of (MvPolynomial (Fin 2) k))) :
    MvPolynomial (Fin 2) k →+* (Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalk p :=
  ((Spec (.of (MvPolynomial (Fin 2) k))).presheaf.germ ⊤ p trivial).hom.comp (planeSection k)

variable {k}

theorem mem_planeAxis {i : Fin 2} {p : Spec (.of (MvPolynomial (Fin 2) k))} :
    p ∈ planeAxis k i ↔ X i ∈ p.asIdeal :=
  Iff.rfl

/-- The coordinate `x_j` vanishes at the generic point of `V(x_i)` exactly when `j = i`. -/
theorem X_mem_planeAxisPoint_iff (i j : Fin 2) :
    (X j : MvPolynomial (Fin 2) k) ∈ (planeAxisPoint k i).asIdeal ↔ j = i := by
  change X j ∈ Ideal.span {X i} ↔ _
  rw [Ideal.mem_span_singleton, X_dvd_X]
  exact eq_comm

/-- A point `p` of `𝔸²_k` specializes to `q` exactly when the prime of `p` lies in the prime of `q`. -/
theorem specializes_iff_asIdeal_le {p q : Spec (.of (MvPolynomial (Fin 2) k))} :
    p ⤳ q ↔ p.asIdeal ≤ q.asIdeal :=
  (PrimeSpectrum.le_iff_specializes (R := MvPolynomial (Fin 2) k) p q).symm

/-- The closure of the generic point of the axis `V(x_i)` is the axis. -/
theorem closure_planeAxisPoint (i : Fin 2) : closure {planeAxisPoint k i} = planeAxis k i := by
  ext p
  rw [← specializes_iff_mem_closure, specializes_iff_asIdeal_le, mem_planeAxis]
  exact Ideal.span_singleton_le_iff_mem _

theorem isClosed_planeAxis (i : Fin 2) : IsClosed (planeAxis k i) :=
  closure_planeAxisPoint (k := k) i ▸ isClosed_closure

theorem isIrreducible_planeAxis (i : Fin 2) : IsIrreducible (planeAxis k i) :=
  closure_planeAxisPoint (k := k) i ▸ isIrreducible_singleton.closure

theorem planeAxisPoint_mem_planeAxis (i : Fin 2) : planeAxisPoint k i ∈ planeAxis k i :=
  (X_mem_planeAxisPoint_iff i i).mpr rfl

theorem planeAxis_injective : Function.Injective (planeAxis k) := fun i j h => by
  have := planeAxisPoint_mem_planeAxis (k := k) i
  rw [h, mem_planeAxis, X_mem_planeAxisPoint_iff] at this
  exact this.symm

/-- A point of `𝔸²_k` lies in the support of the ideal sheaf generated by a polynomial `q` exactly when `q` lies in its prime. -/
theorem mem_support_ofIdealTop_planeSection (q : MvPolynomial (Fin 2) k)
    (p : Spec (.of (MvPolynomial (Fin 2) k))) :
    p ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {planeSection k q})).support ↔
      q ∈ p.asIdeal := by
  change p ∈ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {planeSection k q})).support :
    Set (Spec (.of (MvPolynomial (Fin 2) k)))) ↔ _
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
    Scheme.zeroLocus_singleton, Set.mem_compl_iff]
  change p ∉ (Spec (.of (MvPolynomial (Fin 2) k))).basicOpen
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k))).inv.hom q) ↔ _
  rw [basicOpen_eq_of_affine]
  exact (PrimeSpectrum.mem_basicOpen _ _).not.trans not_not

/-- The boundary `V(x y)` is the union of the two axes. -/
theorem coe_support_crossingIdeal :
    ((crossingIdeal k).support : Set (Spec (.of (MvPolynomial (Fin 2) k)))) =
      planeAxis k 0 ∪ planeAxis k 1 := by
  ext p
  rw [SetLike.mem_coe, Set.mem_union, mem_planeAxis, mem_planeAxis]
  exact (mem_support_ofIdealTop_planeSection (X 0 * X 1) p).trans
    p.isPrime.mul_mem_iff_mem_or_mem

/-- The components of the boundary `V(x y)` are the two axes `V(x)` and `V(y)`. -/
theorem mem_boundaryComponents_crossingIdeal {Z : Set (Spec (.of (MvPolynomial (Fin 2) k)))} :
    Z ∈ boundaryComponents (crossingIdeal k) ↔ ∃ i, Z = planeAxis k i := by
  have hsub : ∀ Z : Set (Spec (.of (MvPolynomial (Fin 2) k))), IsIrreducible Z →
      Z ⊆ (crossingIdeal k).support → ∃ i, Z ⊆ planeAxis k i := by
    intro Z hZ hZs
    rw [coe_support_crossingIdeal] at hZs
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hZ.isPreirreducible _ _
      (isClosed_planeAxis 0) (isClosed_planeAxis 1) hZs with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  have hmax : ∀ i, Maximal (fun Z : Set (Spec (.of (MvPolynomial (Fin 2) k))) =>
      IsIrreducible Z ∧ Z ⊆ (crossingIdeal k).support) (planeAxis k i) := by
    intro i
    refine ⟨⟨isIrreducible_planeAxis i, ?_⟩, fun Z hZ hiZ => ?_⟩
    · rw [coe_support_crossingIdeal]
      fin_cases i
      exacts [Set.subset_union_left, Set.subset_union_right]
    · obtain ⟨j, hj⟩ := hsub Z hZ.1 hZ.2
      have hji := hj (hiZ (planeAxisPoint_mem_planeAxis i))
      rw [mem_planeAxis, X_mem_planeAxisPoint_iff] at hji
      rw [← hji]
      exact hj
  constructor
  · intro hZ
    obtain ⟨i, hi⟩ := hsub Z hZ.1.1 hZ.1.2
    exact ⟨i, le_antisymm hi (hZ.2 (hmax i).1 hi)⟩
  · rintro ⟨i, rfl⟩
    exact hmax i

/-- The components of the boundary through a point `p` are the axes `V(x_i)` with `x_i ∈ p`. -/
theorem mem_componentsThrough_crossingIdeal {p : Spec (.of (MvPolynomial (Fin 2) k))}
    {Z : Set (Spec (.of (MvPolynomial (Fin 2) k)))} :
    Z ∈ componentsThrough (crossingIdeal k) p ↔ ∃ i, X i ∈ p.asIdeal ∧ Z = planeAxis k i := by
  change Z ∈ boundaryComponents _ ∧ p ∈ Z ↔ _
  rw [mem_boundaryComponents_crossingIdeal]
  constructor
  · rintro ⟨⟨i, rfl⟩, hp⟩
    exact ⟨i, hp, rfl⟩
  · rintro ⟨i, hp, rfl⟩
    exact ⟨⟨i, rfl⟩, hp⟩

/-- The generic point `(x_i)` of the axis `V(x_i)` is the generic point of a stratum. -/
theorem isStratumPoint_planeAxisPoint (i : Fin 2) :
    IsStratumPoint (crossingIdeal k) (planeAxisPoint k i) := by
  have hcomp : componentsThrough (crossingIdeal k) (planeAxisPoint k i) = {planeAxis k i} := by
    ext Z
    rw [mem_componentsThrough_crossingIdeal, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [X_mem_planeAxisPoint_iff] at hj
      rw [hj]
    · rintro rfl
      exact ⟨i, (X_mem_planeAxisPoint_iff i i).mpr rfl, rfl⟩
  refine ⟨⟨planeAxis k i, by rw [hcomp]; exact Set.mem_singleton _⟩, ?_⟩
  rw [hcomp, Set.sInter_singleton, closure_planeAxisPoint,
    (isIrreducible_planeAxis (k := k) i).2.isPreconnected.connectedComponentIn
      (planeAxisPoint_mem_planeAxis i)]

theorem X_mem_originPoint (i : Fin 2) : (X i : MvPolynomial (Fin 2) k) ∈ (originPoint k).asIdeal := by
  change X i ∈ planeOriginIdeal k
  rw [planeOriginIdeal_eq_span]
  fin_cases i
  exacts [Ideal.subset_span (by simp), Ideal.subset_span (by simp)]

/-- The origin is the generic point of a stratum. -/
theorem isStratumPoint_originPoint : IsStratumPoint (crossingIdeal k) (originPoint k) := by
  have hinter : ⋂₀ componentsThrough (crossingIdeal k) (originPoint k) = {originPoint k} := by
    ext p
    rw [Set.mem_sInter, Set.mem_singleton_iff]
    constructor
    · intro hp
      have : p.asIdeal.IsPrime := p.isPrime
      have h0 := hp _ (mem_componentsThrough_crossingIdeal.mpr ⟨0, X_mem_originPoint 0, rfl⟩)
      have h1 := hp _ (mem_componentsThrough_crossingIdeal.mpr ⟨1, X_mem_originPoint 1, rfl⟩)
      exact PrimeSpectrum.ext ((eq_span_X_of_mem h0 h1).trans (planeOriginIdeal_eq_span k).symm)
    · rintro rfl Z hZ
      obtain ⟨i, -, rfl⟩ := mem_componentsThrough_crossingIdeal.mp hZ
      exact X_mem_originPoint i
  have hclosed : IsClosed ({originPoint k} : Set (Spec (.of (MvPolynomial (Fin 2) k)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (originPoint k)).mpr
      (by change (planeOriginIdeal k).IsMaximal; infer_instance)
  refine ⟨⟨planeAxis k 0, mem_componentsThrough_crossingIdeal.mpr ⟨0, X_mem_originPoint 0, rfl⟩⟩,
    ?_⟩
  rw [hinter, hclosed.closure_eq,
    isPreconnected_singleton.connectedComponentIn (Set.mem_singleton _)]

/-- The ideal sheaf of the axis `V(x_i)` has the same stalks as the ideal sheaf generated by `x_i`, since `(x_i)` is prime. -/
theorem stalkIdeal_componentIdeal_planeAxis (i : Fin 2) (p : Spec (.of (MvPolynomial (Fin 2) k))) :
    stalkIdeal (componentIdeal (planeAxis k i)) p =
      stalkIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span {planeSection k (X i)})) p := by
  have hZ : (⟨closure (planeAxis k i), isClosed_closure⟩ :
      TopologicalSpace.Closeds (Spec (.of (MvPolynomial (Fin 2) k)))) =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {planeSection k (X i)})).support := by
    ext q
    change q ∈ closure (planeAxis k i) ↔ _
    rw [(isClosed_planeAxis i).closure_eq, mem_planeAxis]
    exact (mem_support_ofIdealTop_planeSection _ q).symm
  have hprime : Prime (planeSection k (X i)) :=
    (MulEquiv.prime_iff
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k))).commRingCatIsoToRingEquiv.symm).mpr X_prime
  have hI : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {planeSection k (X i)})).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {planeSection k (X i)} := by
    simp [Scheme.IdealSheafData.ofIdealTop_ideal]
  have hrad : (Ideal.span {planeSection k (X i)}).radical = Ideal.span {planeSection k (X i)} :=
    ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime).radical
  rw [componentIdeal, hZ, Scheme.IdealSheafData.vanishingIdeal_support,
    stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ trivial,
    stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ trivial,
    Scheme.IdealSheafData.radical_ideal, hI, hrad]

/-- The value at a point `w` of `𝔸²^beth` of the ideal sheaf of the axis `V(x_i)` is `|x_i|_w`. -/
theorem idealNorm_componentIdeal_planeAxis (w : BethPoint (Spec (.of (MvPolynomial (Fin 2) k))))
    (i : Fin 2) :
    w.idealNorm (componentIdeal (planeAxis k i)) =
      BethPoint.sectionValue ⊤ w (planeSection k (X i)) := by
  rw [← idealNorm_ofIdealTop_span_singleton]
  unfold BethPoint.idealNorm
  rw [stalkIdeal_componentIdeal_planeAxis]

/-- The weight `α_i(w)` of a point `w` of the link along the axis `V(x_i)` is `-log |x_i|_w`. -/
theorem componentWeight_planeAxis (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k)) (i : Fin 2) :
    w.componentWeight (planeAxis k i) = -Real.log (planeValue w (X i)) := by
  rw [LinkPoint.componentWeight, idealNorm_componentIdeal_planeAxis]
  rfl

/-- The weight of a point `w` of the link along the axis `V(x)` is `a(w)`. -/
theorem componentWeight_planeAxis_zero (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k)) : w.componentWeight (planeAxis k 0) = segmentParam w :=
  componentWeight_planeAxis w 0

/-- The weight of a point `w` of the link along the axis `V(y)` is `1 - a(w)`. -/
theorem componentWeight_planeAxis_one (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
    (crossingIdeal k)) : w.componentWeight (planeAxis k 1) = 1 - segmentParam w := by
  rw [componentWeight_planeAxis, planeValue_X_one_eq, Real.log_exp, neg_neg]

end Axes

section Germ

variable {k : Type u} [Field k]

/-- An element `f` of the local ring of `𝔸²_k` at `p` satisfies `f s = r` for polynomials `r` and `s` with `s ∉ p`. -/
theorem exists_mul_planeStalkGerm (p : Spec (.of (MvPolynomial (Fin 2) k)))
    (f : (Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalk p) :
    ∃ r s, s ∉ p.asIdeal ∧ f * planeStalkGerm k p s = planeStalkGerm k p r := by
  have : p.asIdeal.IsPrime := p.isPrime
  let e := (Spec.stalkIso (.of (MvPolynomial (Fin 2) k)) p).commRingCatIsoToRingEquiv
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl (e f)
  refine ⟨r, s, s.2, ?_⟩
  have h := congrArg e.symm (IsLocalization.mk'_spec (Localization.AtPrime p.asIdeal) r s)
  dsimp only at hrs
  rw [map_mul, hrs, e.symm_apply_apply, stalkIso_symm_algebraMap,
    stalkIso_symm_algebraMap] at h
  exact h

/-- The germ at `p` of a polynomial `s ∉ p` is a unit. -/
theorem isUnit_planeStalkGerm {p : Spec (.of (MvPolynomial (Fin 2) k))}
    {s : MvPolynomial (Fin 2) k} (hs : s ∉ p.asIdeal) : IsUnit (planeStalkGerm k p s) := by
  have : p.asIdeal.IsPrime := p.isPrime
  let e := (Spec.stalkIso (.of (MvPolynomial (Fin 2) k)) p).commRingCatIsoToRingEquiv
  have h := (IsLocalization.map_units (Localization.AtPrime p.asIdeal)
    (⟨s, hs⟩ : p.asIdeal.primeCompl)).map e.symm
  rw [stalkIso_symm_algebraMap] at h
  exact h

/-- For a point `w` of the link and a generization `p` of its centre, the seminorm of `w` at the germ at `p` of a polynomial `q` is `|q|_w`. -/
theorem seminorm_stalkSpecializes_planeStalkGerm
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    {p : Spec (.of (MvPolynomial (Fin 2) k))} (h : w.centre ⤳ p) (q : MvPolynomial (Fin 2) k) :
    w.seminorm (((Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalkSpecializes h).hom
      (planeStalkGerm k p q)) = planeValue w q := by
  rw [planeValue_eq]
  exact congrArg (fun φ => w.seminorm (φ.hom (planeSection k q)))
    ((Spec (.of (MvPolynomial (Fin 2) k))).presheaf.germ_stalkSpecializes (U := ⊤) trivial h)

/-- A criterion for `w_a` to be a monomial point: let `u` be a point of the link with `|q|_u = |q|_{w_a}` on polynomials, and `p` a generization of its centre. Let `z_i` be elements of the local ring at `p` with `|z_i|_u ≤ e^{-α_i}`, such that the germ of every monomial `x^{t₀} y^{t₁}` lies in the ideal `I_t` of Definition 7.2.1 with `t = a t₀ + (1 - a) t₁`. Then `u` is the monomial point at `p` with weights `α` in the `z_i`. -/
theorem isMonomialAt_of_mem_monomialIdeal
    (u : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu : ∀ q, planeValue u q = segmentSeminorm k a q)
    {p : Spec (.of (MvPolynomial (Fin 2) k))} (h : u.centre ⤳ p) {ι : Type*} [Fintype ι]
    (z : ι → (Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalk p) (α : ι → ℝ)
    (hz : ∀ i, u.seminorm (((Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalkSpecializes h).hom
      (z i)) ≤ Real.exp (-α i))
    (hmono : ∀ t, planeStalkGerm k p (monomial t 1) ∈ monomialIdeal z α (segmentWeight a t)) :
    u.IsMonomialAt p z α := by
  set φ := ((Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalkSpecializes h).hom with hφ
  refine ⟨h, fun f => le_antisymm ?_ ?_⟩
  · refine apply_le_monomialNorm (comapSeminorm u.seminorm φ) (fun f g => ?_)
      (fun f => u.le_one _) hz f
    simp only [comapSeminorm_apply, map_add]
    exact seminorm_add_le_max _ u.le_one _ _
  obtain ⟨r, s, hs, hfs⟩ := exists_mul_planeStalkGerm p f
  have hsu := isUnit_planeStalkGerm hs
  have hs1 : u.seminorm (φ (planeStalkGerm k p s)) = 1 := by
    rw [hφ, seminorm_stalkSpecializes_planeStalkGerm]
    refine le_antisymm (planeValue_le_one u s) (not_lt.mp fun hlt => hs ?_)
    exact specializes_iff_asIdeal_le.mp h ((planeValue_lt_one_iff u s).mp hlt)
  have hf : u.seminorm (φ f) = segmentSeminorm k a r := by
    rw [← hu, ← seminorm_stalkSpecializes_planeStalkGerm u h, ← hfs, map_mul, map_mul, hs1,
      mul_one]
  have hf' : f = planeStalkGerm k p r * ↑hsu.unit⁻¹ := by
    rw [← hfs, mul_assoc, IsUnit.mul_val_inv, mul_one]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [hf', map_zero, zero_mul, monomialNorm_zero]
    exact apply_nonneg _ _
  have hq : r.support.Nonempty := support_nonempty.mpr hr
  obtain ⟨t₀, -, hmax⟩ := Finset.exists_mem_eq_sup' hq fun t => Real.exp (-segmentWeight a t)
  have hm0 : 0 ≤ segmentWeight a t₀ :=
    add_nonneg (mul_nonneg ha0 (Nat.cast_nonneg _)) (mul_nonneg (sub_nonneg.mpr ha1)
      (Nat.cast_nonneg _))
  have hmem : f ∈ monomialIdeal z α (segmentWeight a t₀) := by
    rw [hf']
    refine Ideal.mul_mem_right _ _ ?_
    rw [r.as_sum, map_sum]
    refine Ideal.sum_mem _ fun t ht => ?_
    have hle : segmentWeight a t₀ ≤ segmentWeight a t := by
      have h1 := exp_segmentWeight_le (k := k) a ht
      rw [segmentSeminorm_eq_sup' a hq, hmax, Real.exp_le_exp] at h1
      linarith
    rw [← mul_one (r.coeff t), ← C_mul_monomial, map_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.span_mono (fun g => ?_) (hmono t))
    rintro ⟨β, hβ, rfl⟩
    exact ⟨β, hle.trans hβ, rfl⟩
  calc monomialNorm z α f ≤ Real.exp (-segmentWeight a t₀) :=
        monomialNorm_le_exp z α (t := ⟨segmentWeight a t₀, hm0⟩) hmem
    _ = u.seminorm (φ f) := by rw [hf, segmentSeminorm_eq_sup' a hq, hmax]

end Germ

section Retraction

variable {k : Type u} [Field k]

/-- Example 7.5.6(1) at a stratum: let `w` be a point of the link and `η` the generic point of a stratum that generizes the centre of `w`, with the same coordinates vanishing at `η` and at the centre. Then `r(w) = w_{a(w)}`, with local equations the germs at `η` of the coordinates that vanish there. -/
theorem isRetraction_segmentPoint_of_isStratumPoint
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    {η : Spec (.of (MvPolynomial (Fin 2) k))} (hη : IsStratumPoint (crossingIdeal k) η)
    (hηc : η ⤳ w.centre)
    (hS : ∀ i, (X i : MvPolynomial (Fin 2) k) ∈ η.asIdeal ↔ X i ∈ w.centre.asIdeal) :
    w.IsRetraction (segmentPoint k (segmentParam w)) := by
  classical
  have ha0 := segmentParam_nonneg w
  have ha1 := segmentParam_le_one w
  have hcS : ∀ i, X i ∉ η.asIdeal → w.componentWeight (planeAxis k i) = 0 := by
    intro i hi
    rw [hS] at hi
    have h1 : planeValue w (X i) = 1 := le_antisymm (planeValue_le_one w _)
      (not_lt.mp fun hlt => hi ((planeValue_lt_one_iff w _).mp hlt))
    rw [componentWeight_planeAxis, h1, Real.log_one, neg_zero]
  have hweight : ∀ t : Fin 2 →₀ ℕ,
      segmentWeight (segmentParam w) t = ∑ i, w.componentWeight (planeAxis k i) * t i := by
    intro t
    rw [Fin.sum_univ_two, componentWeight_planeAxis_zero, componentWeight_planeAxis_one]
    rfl
  have hX : ∀ i, segmentSeminorm k (segmentParam w) (X i) =
      Real.exp (-w.componentWeight (planeAxis k i)) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [segmentSeminorm_X_zero, componentWeight_planeAxis_zero]
    · rw [segmentSeminorm_X_one, componentWeight_planeAxis_one]
  let S : Finset (Fin 2) := Finset.univ.filter fun i => X i ∈ η.asIdeal
  let T : Finset (Set (Spec (.of (MvPolynomial (Fin 2) k)))) := S.image (planeAxis k)
  let idx : Set (Spec (.of (MvPolynomial (Fin 2) k))) → Fin 2 :=
    fun Z => if Z = planeAxis k 0 then 0 else 1
  have hidx : ∀ i, idx (planeAxis k i) = i := by
    intro i
    fin_cases i
    · simp [idx]
    · simp [idx, (planeAxis_injective (k := k)).ne (show (1 : Fin 2) ≠ 0 by decide)]
  let z : T → (Spec (.of (MvPolynomial (Fin 2) k))).presheaf.stalk η :=
    fun Z => planeStalkGerm k η (X (idx Z.1))
  have hTmem : ∀ Z : T, ∃ i, X i ∈ η.asIdeal ∧ Z.1 = planeAxis k i := fun Z => by
    obtain ⟨i, hi, hZ⟩ := Finset.mem_image.mp Z.2
    exact ⟨i, (Finset.mem_filter.mp hi).2, hZ.symm⟩
  have hcomp : componentsThrough (crossingIdeal k) η =
      componentsThrough (crossingIdeal k) w.centre := by
    ext Z
    simp only [mem_componentsThrough_crossingIdeal, hS]
  have hT : (T : Set (Set (Spec (.of (MvPolynomial (Fin 2) k))))) =
      componentsThrough (crossingIdeal k) η := by
    ext Z
    rw [Finset.coe_image, mem_componentsThrough_crossingIdeal]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hloc : IsLocalEquations (crossingIdeal k) η T z := by
    refine ⟨hT, fun Z => ?_⟩
    obtain ⟨i, -, hZ⟩ := hTmem Z
    change stalkIdeal (componentIdeal Z.1) η = Ideal.span {planeStalkGerm k η (X (idx Z.1))}
    rw [hZ, hidx, stalkIdeal_componentIdeal_planeAxis, stalkIdeal_ofIdealTop_span,
      Set.image_singleton]
    rfl
  have hu : ∀ q, planeValue (segmentPoint k (segmentParam w)) q =
      segmentSeminorm k (segmentParam w) q := fun q => by
    rw [planeValue_segmentPoint, segmentClamp_of_mem ha0 ha1]
  have hcentre : (segmentPoint k (segmentParam w)).centre ⤳ η := by
    rw [specializes_iff_asIdeal_le]
    intro q hq
    have hlt : segmentSeminorm k (segmentParam w) q < 1 := by
      rw [← hu]
      exact (planeValue_lt_one_iff _ q).mpr hq
    rw [q.as_sum]
    refine Ideal.sum_mem _ fun t ht => ?_
    have hpos : ∃ i, 0 < w.componentWeight (planeAxis k i) * t i := by
      have h1 := (exp_segmentWeight_le (k := k) (segmentParam w) ht).trans_lt hlt
      rw [Real.exp_lt_one_iff, hweight, Fin.sum_univ_two] at h1
      by_contra hn
      simp only [not_exists, not_lt] at hn
      linarith [hn 0, hn 1]
    obtain ⟨i, hi⟩ := hpos
    have hηi : X i ∈ η.asIdeal := by
      by_contra hn
      rw [hcS i hn, zero_mul] at hi
      exact lt_irrefl _ hi
    have hti : t i ≠ 0 := fun h0 => by
      rw [h0, Nat.cast_zero, mul_zero] at hi
      exact lt_irrefl _ hi
    obtain ⟨g, hg⟩ := (X_dvd_monomial (j := t) (r := q.coeff t)).mpr (Or.inr hti)
    rw [hg]
    exact Ideal.mul_mem_right _ _ hηi
  refine ⟨η, hη, hηc, hcomp, T, z, hloc, ?_⟩
  refine isMonomialAt_of_mem_monomialIdeal _ ha0 ha1 hu hcentre z _ (fun Z => ?_) fun t => ?_
  · obtain ⟨i, -, hZ⟩ := hTmem Z
    change (segmentPoint k (segmentParam w)).seminorm (((Spec _).presheaf.stalkSpecializes
      hcentre).hom (planeStalkGerm k η (X (idx Z.1)))) ≤ _
    rw [hZ, hidx, seminorm_stalkSpecializes_planeStalkGerm, hu, hX]
  · let β : T → ℕ := fun Z => t (idx Z.1)
    have hprod : ∏ Z : T, z Z ^ β Z = ∏ i ∈ S, planeStalkGerm k η (X i) ^ t i := by
      change ∏ Z : T, (fun Y => planeStalkGerm k η (X (idx Y)) ^ t (idx Y)) Z.1 = _
      rw [Finset.prod_coe_sort T (fun Y => planeStalkGerm k η (X (idx Y)) ^ t (idx Y)),
        Finset.prod_image fun i _ j _ hij => planeAxis_injective hij]
      simp only [hidx]
    have hsum : exponentWeight (fun Z : T => w.componentWeight Z.1) β =
        segmentWeight (segmentParam w) t := by
      rw [exponentWeight]
      change ∑ Z : T, (fun Y => w.componentWeight Y * (t (idx Y) : ℝ)) Z.1 = _
      rw [Finset.sum_coe_sort T (fun Y => w.componentWeight Y * (t (idx Y) : ℝ)),
        Finset.sum_image fun i _ j _ hij => planeAxis_injective hij]
      simp only [hidx]
      rw [Finset.sum_filter_of_ne fun i _ hi => ?_, hweight]
      by_contra hn
      exact hi (by rw [hcS i hn, zero_mul])
    have hgerm : planeStalkGerm k η (monomial t 1) =
        (∏ Z : T, z Z ^ β Z) *
          ∏ i ∈ Finset.univ.filter (fun i => X i ∉ η.asIdeal), planeStalkGerm k η (X i) ^ t i := by
      rw [hprod, Finset.prod_filter_mul_prod_filter_not, monomial_eq, C_1, one_mul,
        Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod]
      simp only [map_pow]
    rw [hgerm, ← hsum]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨β, le_rfl, rfl⟩)

/-- Example 7.5.6(1) of Volume 10 of the handbook: for every point `w` of the link of `(𝔸², x y)`, the retraction of Theorem 7.5.3 sends `w` to `w_{a(w)}`. The stratum through the centre of `w` is the origin when `0 < a(w) < 1`, the axis `V(x)` when `a(w) = 1`, and the axis `V(y)` when `a(w) = 0`. -/
theorem isRetraction_segmentPoint
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)) :
    w.IsRetraction (segmentPoint k (segmentParam w)) := by
  by_cases h0 : (X 0 : MvPolynomial (Fin 2) k) ∈ w.centre.asIdeal <;>
    by_cases h1 : (X 1 : MvPolynomial (Fin 2) k) ∈ w.centre.asIdeal
  · have : w.centre.asIdeal.IsPrime := w.centre.isPrime
    have hc : w.centre = originPoint k :=
      PrimeSpectrum.ext ((eq_span_X_of_mem h0 h1).trans (planeOriginIdeal_eq_span k).symm)
    refine isRetraction_segmentPoint_of_isStratumPoint w isStratumPoint_originPoint
      (by rw [hc]) fun i => by rw [hc]
  · refine isRetraction_segmentPoint_of_isStratumPoint w (isStratumPoint_planeAxisPoint 0) ?_
      fun i => ?_
    · rw [specializes_iff_asIdeal_le]
      exact (Ideal.span_singleton_le_iff_mem _).mpr h0
    · rw [X_mem_planeAxisPoint_iff]
      fin_cases i <;> simp [h0, h1]
  · refine isRetraction_segmentPoint_of_isStratumPoint w (isStratumPoint_planeAxisPoint 1) ?_
      fun i => ?_
    · rw [specializes_iff_asIdeal_le]
      exact (Ideal.span_singleton_le_iff_mem _).mpr h1
    · rw [X_mem_planeAxisPoint_iff]
      fin_cases i <;> simp [h0, h1]
  · exfalso
    have hv : ∀ i, (X i : MvPolynomial (Fin 2) k) ∉ w.centre.asIdeal → planeValue w (X i) = 1 :=
      fun i hi => le_antisymm (planeValue_le_one w _)
        (not_lt.mp fun hlt => hi ((planeValue_lt_one_iff w _).mp hlt))
    have h := planeValue_X_mul_X w
    rw [hv 0 h0, hv 1 h1, one_mul] at h
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne' h

/-- Example 7.5.6(1) with uniqueness: if `(𝔸², x y)` is an snc pair, then `w_{a(w)}` is the only point `u` with `r(w) = u` (`LinkPoint.IsRetraction.unique`). -/
theorem eq_segmentPoint_of_isRetraction (hπ : IsSncPair (crossingIdeal k))
    {w u : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)}
    (hwu : w.IsRetraction u) : u = segmentPoint k (segmentParam w) :=
  LinkPoint.IsRetraction.unique
    (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))) hπ hwu
    (isRetraction_segmentPoint w)

end Retraction

end Singularity
