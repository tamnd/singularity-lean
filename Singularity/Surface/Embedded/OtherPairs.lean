/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.ContactChart
import Mathlib.Tactic.LinearCombination

/-!
# The other pairs of components in the chart of a blowup

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file proves more of Steps 3 and 4 of the proof of Volume 4, Theorem 3.1.8, part 2 of the handbook, in the chart model `B = R[T]/(u T - v)` of `Singularity/Surface/Embedded/ContactChart.lean`, with `t` the root. The file `ContactChart.lean` treats a pair of components with the same tangent line. Here we treat the other cases at the center `Q` of the blowup.

Let `R` be a local ring with maximal ideal `𝔪 = (u, v)`. A component through `Q` has a local equation `a = c u + d v + q` with `q ∈ 𝔪^2`. In `B` we have `a = u a'` with `a' = c + d t + u z`, the equation of the strict transform. The exceptional curve is `E = V(u)`.

* If `d` is a unit, then `(u, a')` is a maximal ideal of `B`. So the strict transform meets `E` in this chart at one point, transversally, and the contact of the strict transform with `E` there is `1`.
* If `d ∈ 𝔪` and `c` is a unit, then `(u, a') = B`. So the strict transform does not meet `E` in this chart. Its tangent line is `V(u)`, and it meets `E` in the other chart.
* Let `b = c' u + d' v + q'` be the equation of a second component through `Q`. If `ℓ_Q = ℓ(R/(a, b)) = 1`, and `u, v` are independent modulo `𝔪^2`, then `c d' - c' d` is a unit, and `(u, a', b') = B`. So the two strict transforms do not meet over `Q` in this chart. Two components through `Q` with distinct tangent lines are separated by the blowup. In Step 4 this applies to each pair of the components through a point of `r ≥ 3` components.
* If `a` is a unit, the component does not pass through `Q`, and `(a) = B` in the chart.

## Main results

* `Singularity.blowupChart_exists_strict`: if `a = c u + d v + q` with `q ∈ (u, v)^2`, then `a = u (c + d t + u z)` in `B` for some `z ∈ B`.
* `Singularity.span_add_mul_pair_eq_top`: in a commutative ring, if `c d' - c' d` is a unit, then `(U, c + d T + U z, c' + d' T + U z')` is the unit ideal.
* `Singularity.span_pair_add_mul_eq`: if `d e = 1`, then `(U, c + d T + U z) = (U, T + e c)`.
* `Singularity.blowupChart_exists_sub_mem_span`: each `x ∈ B` is `s + (t - r₀) y` for some `s ∈ R` and `y ∈ B`.
* `Singularity.blowupChart_span_root_sub_isMaximal`: if `𝔪 = (u, v)`, then `(u, t - r₀)` is a maximal ideal of `B`. It is the kernel of the map `B → R/𝔪`, `t ↦ r₀`.
* `Singularity.blowupChart_strict_isMaximal`: a component through `Q` whose tangent line is not `V(u)` meets `E` in the chart at one point, transversally.
* `Singularity.blowupChart_strict_eq_top`: a component through `Q` with tangent line `V(u)` does not meet `E` in the chart.
* `Singularity.isUnit_det_of_sup_eq_maximalIdeal`: if `(a, b) = 𝔪` and `u, v` are independent modulo `𝔪^2`, then the tangent lines of `a` and `b` are distinct: `c d' - c' d` is a unit.
* `Singularity.blowupChart_strict_separated`: two components through `Q` with `ℓ_Q = 1` have strict transforms that do not meet over `Q` in the chart.
* `Singularity.blowupChart_span_of_isUnit_eq_top`: a component that does not pass through `Q` does not meet anything in the chart over `Q`.

## What is not proved

The scheme statements are not proved. The facts that the blowup is covered by the two charts `R[v/u]` and `R[u/v]`, that the strict transform of `V(a)` is `V(a')`, that the points of `E` in the two charts glue to `E ≅ ℙ^1_k`, and that the blowup is an isomorphism away from `Q` (so the pairs that do not pass through `Q` do not change) are not in this file. The fact that `u, v` are independent modulo `𝔪^2` when they form a regular system of parameters is a hypothesis. The count of Steps 3 and 4 from these local rules is in `Singularity/Surface/Embedded/SncCount.lean`, and the conclusion that the reduced total transform `D_n` has simple normal crossings in the sense of Definition 3.1.2 is not proved as a statement on schemes.

## References

* [Har] R. Hartshorne, Algebraic Geometry, Section V.3.
-/

namespace Singularity

open Polynomial IsLocalRing

section CommRingLemmas

variable {B : Type*} [CommRing B]

/-- **Two components with distinct tangent lines are separated** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). In a commutative ring, if `c d' - c' d` is a unit, then the ideal `(U, c + d T + U z, c' + d' T + U z')` is the unit ideal. Indeed `c d' - c' d = d' (c + d T + U z) - d (c' + d' T + U z') - U (d' z - d z')`. -/
theorem span_add_mul_pair_eq_top {U T c d c' d' : B} (z z' : B)
    (hdet : IsUnit (c * d' - c' * d)) :
    Ideal.span {U, c + d * T + U * z, c' + d' * T + U * z'} = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ ?_ hdet
  have hU : U ∈ Ideal.span {U, c + d * T + U * z, c' + d' * T + U * z'} :=
    Ideal.subset_span (Set.mem_insert _ _)
  have ha : c + d * T + U * z ∈ Ideal.span {U, c + d * T + U * z, c' + d' * T + U * z'} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hb : c' + d' * T + U * z' ∈ Ideal.span {U, c + d * T + U * z, c' + d' * T + U * z'} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hmem : d' * (c + d * T + U * z) - d * (c' + d' * T + U * z') - U * (d' * z - d * z') ∈
      Ideal.span {U, c + d * T + U * z, c' + d' * T + U * z'} :=
    Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb))
      (Ideal.mul_mem_right _ _ hU)
  have heq : d' * (c + d * T + U * z) - d * (c' + d' * T + U * z') - U * (d' * z - d * z') =
      c * d' - c' * d := by
    ring
  rw [heq] at hmem
  exact hmem

/-- **A component that does not meet the exceptional curve** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). In a commutative ring, if `c` is a unit, then `(U, c + U w)` is the unit ideal. -/
theorem span_add_mul_eq_top_of_isUnit {U c : B} (w : B) (hc : IsUnit c) :
    Ideal.span {U, c + U * w} = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ ?_ hc
  have hmem : (c + U * w) - w * U ∈ Ideal.span {U, c + U * w} :=
    Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  have heq : (c + U * w) - w * U = c := by ring
  rw [heq] at hmem
  exact hmem

/-- **The point of the strict transform on the exceptional curve** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). In a commutative ring, if `d e = 1`, then `(U, c + d T + U z) = (U, T + e c)`. -/
theorem span_pair_add_mul_eq {U T c d e : B} (z : B) (he : d * e = 1) :
    Ideal.span {U, c + d * T + U * z} = Ideal.span {U, T + e * c} := by
  have hU : U ∈ Ideal.span {U, T + e * c} := Ideal.subset_span (Set.mem_insert _ _)
  have hT : T + e * c ∈ Ideal.span {U, T + e * c} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hU' : U ∈ Ideal.span {U, c + d * T + U * z} := Ideal.subset_span (Set.mem_insert _ _)
  have ha : c + d * T + U * z ∈ Ideal.span {U, c + d * T + U * z} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hU, ?_⟩
    have hmem : d * (T + e * c) + z * U ∈ Ideal.span {U, T + e * c} :=
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hT) (Ideal.mul_mem_left _ _ hU)
    have heq : d * (T + e * c) + z * U = c + d * T + U * z := by
      linear_combination c * he
    rw [heq] at hmem
    exact hmem
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hU', ?_⟩
    have hmem : e * (c + d * T + U * z) - (e * z) * U ∈ Ideal.span {U, c + d * T + U * z} :=
      Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hU')
    have heq : e * (c + d * T + U * z) - (e * z) * U = T + e * c := by
      linear_combination T * he
    rw [heq] at hmem
    exact hmem

end CommRingLemmas

section Chart

variable {R : Type*} [CommRing R]

/-- **The strict transform of a component in the chart** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `a = c u + d v + q` with `q ∈ (u, v)^2`. Then `a = u (c + d t + u z)` in the chart `B = R[T]/(u T - v)` for some `z ∈ B`. -/
theorem blowupChart_exists_strict {u v a c d q : R} (ha : a = c * u + d * v + q)
    (hq : q ∈ Ideal.span {u, v} ^ 2) :
    ∃ z : AdjoinRoot (C u * X - C v),
      AdjoinRoot.of (C u * X - C v) a = AdjoinRoot.of (C u * X - C v) u *
        (AdjoinRoot.of (C u * X - C v) c + AdjoinRoot.of (C u * X - C v) d *
          AdjoinRoot.root (C u * X - C v) + AdjoinRoot.of (C u * X - C v) u * z) := by
  obtain ⟨z, hz⟩ := blowupChart_exists_mul_of_mem_sq u v hq
  refine ⟨z, ?_⟩
  rw [ha, map_add, map_add, map_mul, map_mul, hz, ← blowupChart_root_mul u v]
  ring

/-- **A component that does not pass through the center** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). If `a` is a unit of `R`, then `(a, x)` is the unit ideal of the chart `B` for each `x ∈ B`. -/
theorem blowupChart_span_of_isUnit_eq_top (u v : R) {a : R} (ha : IsUnit a)
    (x : AdjoinRoot (C u * X - C v)) :
    Ideal.span {AdjoinRoot.of (C u * X - C v) a, x} = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (ha.map _)

/-- Each element of the chart `B = R[T]/(u T - v)` is congruent to an element of `R` modulo `t - r₀` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). For `x = p(t)`, take `s = p(r₀)`. -/
theorem blowupChart_exists_sub_mem_span (u v r₀ : R) (x : AdjoinRoot (C u * X - C v)) :
    ∃ s : R, x - AdjoinRoot.of (C u * X - C v) s ∈
      Ideal.span {AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀} := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    obtain ⟨g, hg⟩ : X - C r₀ ∣ p - C (p.eval r₀) := X_sub_C_dvd_sub_C_eval
    refine ⟨p.eval r₀, Ideal.mem_span_singleton'.mpr ⟨AdjoinRoot.mk (C u * X - C v) g, ?_⟩⟩
    have h := congrArg (AdjoinRoot.mk (C u * X - C v)) hg
    rw [map_sub, map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at h
    rw [h]
    ring

end Chart

section Local

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **A point of the exceptional curve in the chart** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `R` be a local ring with maximal ideal `(u, v)` and let `r₀ ∈ R`. Then `(u, t - r₀)` is a maximal ideal of the chart `B = R[T]/(u T - v)`. It is the kernel of the map `B → R/𝔪` with `t ↦ r₀`. -/
theorem blowupChart_span_root_sub_isMaximal {u v : R} (hm : maximalIdeal R = Ideal.span {u, v})
    (r₀ : R) :
    (Ideal.span {AdjoinRoot.of (C u * X - C v) u,
      AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀}).IsMaximal := by
  have hu : u ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert u {v})
  have hv : v ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hf : (C u * X - C v).eval₂ (residue R) (residue R r₀) = 0 := by
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, (residue_eq_zero_iff u).mpr hu,
      (residue_eq_zero_iff v).mpr hv, zero_mul, sub_zero]
  let φ := AdjoinRoot.lift (f := C u * X - C v) (residue R) (residue R r₀) hf
  have hφof : ∀ r : R, φ (AdjoinRoot.of (C u * X - C v) r) = residue R r :=
    fun _ => AdjoinRoot.lift_of hf
  have hφroot : φ (AdjoinRoot.root (C u * X - C v)) = residue R r₀ := AdjoinRoot.lift_root hf
  have hku : AdjoinRoot.of (C u * X - C v) u ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, hφof, residue_eq_zero_iff]
    exact hu
  have hkt : AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀ ∈
      RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, hφof, hφroot, sub_self]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨r, rfl⟩ := residue_surjective y
    exact ⟨AdjoinRoot.of (C u * X - C v) r, hφof r⟩
  have hU : AdjoinRoot.of (C u * X - C v) u ∈ Ideal.span {AdjoinRoot.of (C u * X - C v) u,
      AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀} :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hT : AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀ ∈
      Ideal.span {AdjoinRoot.of (C u * X - C v) u,
        AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have heq : Ideal.span {AdjoinRoot.of (C u * X - C v) u,
      AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀} = RingHom.ker φ := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hku, hkt⟩
    · intro x hx
      obtain ⟨s, hs⟩ := blowupChart_exists_sub_mem_span u v r₀ x
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hs
      have hxs : x = y * (AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀) +
          AdjoinRoot.of (C u * X - C v) s := by
        rw [hy]
        ring
      have hks : AdjoinRoot.of (C u * X - C v) s ∈ RingHom.ker φ := by
        have hsx : AdjoinRoot.of (C u * X - C v) s = x -
            y * (AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) r₀) := by
          rw [hxs]
          ring
        rw [hsx]
        exact Ideal.sub_mem _ hx (Ideal.mul_mem_left _ _ hkt)
      rw [RingHom.mem_ker, hφof, residue_eq_zero_iff, hm] at hks
      obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp hks
      have hsu : AdjoinRoot.of (C u * X - C v) s = AdjoinRoot.of (C u * X - C v) u *
          (AdjoinRoot.of (C u * X - C v) α + AdjoinRoot.of (C u * X - C v) β *
            AdjoinRoot.root (C u * X - C v)) := by
        rw [← hαβ, map_add, map_mul, map_mul, ← blowupChart_root_mul u v]
        ring
      rw [hxs, hsu]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hT) (Ideal.mul_mem_right _ _ hU)
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective φ hsurj

/-- **A component through the center meets the exceptional curve transversally** (Volume 4, Theorem 3.1.8, Steps 3 and 4 of the proof, in the handbook). Let `R` be a local ring with maximal ideal `𝔪 = (u, v)`, let `a = c u + d v + q` with `q ∈ 𝔪^2` and `d` a unit. Then `a = u a'` in the chart `B = R[T]/(u T - v)`, and `(u, a')` is a maximal ideal of `B`. So the strict transform `V(a')` meets `E = V(u)` in the chart at one point, and there `u, a'` generate the maximal ideal: the contact of `V(a')` and `E` is `1`. -/
theorem blowupChart_strict_isMaximal {u v a c d q : R} (hm : maximalIdeal R = Ideal.span {u, v})
    (ha : a = c * u + d * v + q) (hq : q ∈ maximalIdeal R ^ 2) (hd : IsUnit d) :
    ∃ a' : AdjoinRoot (C u * X - C v),
      AdjoinRoot.of (C u * X - C v) a = AdjoinRoot.of (C u * X - C v) u * a' ∧
      (Ideal.span {AdjoinRoot.of (C u * X - C v) u, a'}).IsMaximal := by
  rw [hm] at hq
  obtain ⟨z, hz⟩ := blowupChart_exists_strict ha hq
  obtain ⟨e, he⟩ := hd.exists_right_inv
  refine ⟨_, hz, ?_⟩
  have he' : AdjoinRoot.of (C u * X - C v) d * AdjoinRoot.of (C u * X - C v) e = 1 := by
    rw [← map_mul, he, map_one]
  have hroot : AdjoinRoot.root (C u * X - C v) +
      AdjoinRoot.of (C u * X - C v) e * AdjoinRoot.of (C u * X - C v) c =
      AdjoinRoot.root (C u * X - C v) - AdjoinRoot.of (C u * X - C v) (-(e * c)) := by
    rw [map_neg, map_mul]
    ring
  rw [span_pair_add_mul_eq z he', hroot]
  exact blowupChart_span_root_sub_isMaximal hm _

/-- **A component with tangent line `V(u)` does not meet the exceptional curve in the chart** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `R` be a local ring with maximal ideal `𝔪 = (u, v)`, let `a = c u + d v + q` with `q ∈ 𝔪^2`, `c` a unit and `d ∈ 𝔪`. Then `a = u a'` in the chart `B = R[T]/(u T - v)`, and `(u, a')` is the unit ideal of `B`. -/
theorem blowupChart_strict_eq_top {u v a c d q : R} (hm : maximalIdeal R = Ideal.span {u, v})
    (ha : a = c * u + d * v + q) (hq : q ∈ maximalIdeal R ^ 2) (hc : IsUnit c)
    (hd : d ∈ maximalIdeal R) :
    ∃ a' : AdjoinRoot (C u * X - C v),
      AdjoinRoot.of (C u * X - C v) a = AdjoinRoot.of (C u * X - C v) u * a' ∧
      Ideal.span {AdjoinRoot.of (C u * X - C v) u, a'} = ⊤ := by
  rw [hm] at hq hd
  obtain ⟨z, hz⟩ := blowupChart_exists_strict ha hq
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp hd
  refine ⟨_, hz, ?_⟩
  have hdu : AdjoinRoot.of (C u * X - C v) d = AdjoinRoot.of (C u * X - C v) u *
      (AdjoinRoot.of (C u * X - C v) α + AdjoinRoot.of (C u * X - C v) β *
        AdjoinRoot.root (C u * X - C v)) := by
    rw [← hαβ, map_add, map_mul, map_mul, ← blowupChart_root_mul u v]
    ring
  have heq : AdjoinRoot.of (C u * X - C v) c + AdjoinRoot.of (C u * X - C v) d *
      AdjoinRoot.root (C u * X - C v) + AdjoinRoot.of (C u * X - C v) u * z =
      AdjoinRoot.of (C u * X - C v) c + AdjoinRoot.of (C u * X - C v) u *
        ((AdjoinRoot.of (C u * X - C v) α + AdjoinRoot.of (C u * X - C v) β *
          AdjoinRoot.root (C u * X - C v)) * AdjoinRoot.root (C u * X - C v) + z) := by
    rw [hdu]
    ring
  rw [heq]
  exact span_add_mul_eq_top_of_isUnit _ (hc.map _)

/-- **Contact `1` means distinct tangent lines** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `A` be a local ring with maximal ideal `𝔪 = (u, v)`, and let `u, v` be independent modulo `𝔪^2`: if `x u + y v ∈ 𝔪^2`, then `x, y ∈ 𝔪`. Let `a = c u + d v + q` and `b = c' u + d' v + q'` with `q, q' ∈ 𝔪^2`. If `(a) + (b) = 𝔪`, that is `ℓ(A/(a, b)) = 1`, then `c d' - c' d` is a unit. -/
theorem isUnit_det_of_sup_eq_maximalIdeal {u v a b c d c' d' q q' : R}
    (hm : maximalIdeal R = Ideal.span {u, v})
    (hind : ∀ x y : R, x * u + y * v ∈ maximalIdeal R ^ 2 →
      x ∈ maximalIdeal R ∧ y ∈ maximalIdeal R)
    (ha : a = c * u + d * v + q) (hb : b = c' * u + d' * v + q')
    (hq : q ∈ maximalIdeal R ^ 2) (hq' : q' ∈ maximalIdeal R ^ 2)
    (hab : Ideal.span {a} ⊔ Ideal.span {b} = maximalIdeal R) : IsUnit (c * d' - c' * d) := by
  have hu : u ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert u {v})
  have hv : v ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hpair : Ideal.span {a, b} = maximalIdeal R := by
    rw [Ideal.span_insert]
    exact hab
  rw [← hpair] at hu hv
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp hu
  obtain ⟨γ, δ, hγδ⟩ := Ideal.mem_span_pair.mp hv
  have h1 := hind (α * c + β * c' - 1) (α * d + β * d') (by
    have heq : (α * c + β * c' - 1) * u + (α * d + β * d') * v = (-α) * q + (-β) * q' := by
      linear_combination hαβ - α * ha - β * hb
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hq) (Ideal.mul_mem_left _ _ hq'))
  have h2 := hind (γ * c + δ * c') (γ * d + δ * d' - 1) (by
    have heq : (γ * c + δ * c') * u + (γ * d + δ * d' - 1) * v = (-γ) * q + (-δ) * q' := by
      linear_combination hγδ - γ * ha - δ * hb
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hq) (Ideal.mul_mem_left _ _ hq'))
  have r1 : residue R (α * c + β * c') = 1 := by
    have h := (residue_eq_zero_iff _).mpr h1.1
    rw [map_sub, map_one, sub_eq_zero] at h
    exact h
  have r2 : residue R (α * d + β * d') = 0 := (residue_eq_zero_iff _).mpr h1.2
  have r3 : residue R (γ * c + δ * c') = 0 := (residue_eq_zero_iff _).mpr h2.1
  have r4 : residue R (γ * d + δ * d') = 1 := by
    have h := (residue_eq_zero_iff _).mpr h2.2
    rw [map_sub, map_one, sub_eq_zero] at h
    exact h
  have key : residue R (α * δ - β * γ) * residue R (c * d' - c' * d) = 1 := by
    rw [← map_mul, show (α * δ - β * γ) * (c * d' - c' * d) =
      (α * c + β * c') * (γ * d + δ * d') - (α * d + β * d') * (γ * c + δ * c') by ring,
      map_sub, map_mul, map_mul, r1, r2, r3, r4, one_mul, mul_zero, sub_zero]
  have hne : residue R (c * d' - c' * d) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    exact zero_ne_one key
  exact (residue_ne_zero_iff_isUnit _).mp hne

/-- **Two components with contact `1` are separated by the blowup** (Volume 4, Theorem 3.1.8, Steps 3 and 4 of the proof, in the handbook). Let `R` be a local ring with maximal ideal `𝔪 = (u, v)`, with `u, v` independent modulo `𝔪^2`. Let `a = c u + d v + q` and `b = c' u + d' v + q'` with `q, q' ∈ 𝔪^2`, and let `(a) + (b) = 𝔪`. Then in the chart `B = R[T]/(u T - v)` we have `a = u a'`, `b = u b'` and `(u, a', b') = B`. So the strict transforms do not meet on the exceptional curve in this chart. -/
theorem blowupChart_strict_separated {u v a b c d c' d' q q' : R}
    (hm : maximalIdeal R = Ideal.span {u, v})
    (hind : ∀ x y : R, x * u + y * v ∈ maximalIdeal R ^ 2 →
      x ∈ maximalIdeal R ∧ y ∈ maximalIdeal R)
    (ha : a = c * u + d * v + q) (hb : b = c' * u + d' * v + q')
    (hq : q ∈ maximalIdeal R ^ 2) (hq' : q' ∈ maximalIdeal R ^ 2)
    (hab : Ideal.span {a} ⊔ Ideal.span {b} = maximalIdeal R) :
    ∃ a' b' : AdjoinRoot (C u * X - C v),
      AdjoinRoot.of (C u * X - C v) a = AdjoinRoot.of (C u * X - C v) u * a' ∧
      AdjoinRoot.of (C u * X - C v) b = AdjoinRoot.of (C u * X - C v) u * b' ∧
      Ideal.span {AdjoinRoot.of (C u * X - C v) u, a', b'} = ⊤ := by
  have hdet := isUnit_det_of_sup_eq_maximalIdeal hm hind ha hb hq hq' hab
  rw [hm] at hq hq'
  obtain ⟨z, hz⟩ := blowupChart_exists_strict ha hq
  obtain ⟨z', hz'⟩ := blowupChart_exists_strict hb hq'
  refine ⟨_, _, hz, hz', ?_⟩
  have hdet' := hdet.map (AdjoinRoot.of (C u * X - C v))
  rw [map_sub, map_mul, map_mul] at hdet'
  exact span_add_mul_pair_eq_top z z' hdet'

end Local

end Singularity
