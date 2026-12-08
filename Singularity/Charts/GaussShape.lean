/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent

/-!
# The shape of the charts of Theorem 20.4.1

Theorem 20.4.1 of Volume 10 of the handbook gives, after adjoining a Gauss tuple `b` to a field `L` with LM, charts of `L(b)` with property (P): the ring is the localization at its centre of a ring `D = R_0[ξ_1, …, ξ_M]`, where `R_0` is the ring of a monomial chart of `L`, and each `ξ_l` and each monomial coordinate has the form `λ b^β` with `λ ∈ L^×` and `β ∈ ℤ^N`. This file sets up property (P) (`Charts.HasGaussShape`) and the facts of the proof that do not depend on the chart constructions.

Step 2 of the proof, localization at the centre: for subalgebras `D ≤ T ≤ R_D` the local rings `R_T` and `R_D` agree (`Charts.localRing_eq_of_le`). So adjoining elements to `R_D` and localizing at the centre is the same as adjoining them to `D` and localizing (`Charts.localRing_adjoin_localRing_union`). Two consequences are used in the proof: a chart of `L` has property (P) with `D = R_0` and `M = 0`, which starts the induction of Step 1 (`Charts.hasGaussShape_self`), and a chart whose ring is the local ring of a model of a chart with property (P) with finitely many elements of the form `λ b^β` adjoined has property (P) (`Charts.HasGaussShape.of_adjoin`).
-/

universe u

namespace Singularity

namespace Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section LocalRing

/-- The local ring at the centre is monotone in the ring. -/
theorem localRing_mono {A B : Subalgebra k (HahnSeries ℝ κ)} (h : A ≤ B) :
    localRing A ≤ localRing B := by
  rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
  exact ⟨a, h ha, s, h hs, hs1, rfl⟩

/-- Step 2 of the proof of Theorem 20.4.1 of Volume 10: if `D ≤ T ≤ R_D`, then `R_T = R_D`. An element `t / s` of `R_T` with `t = a / u` and `s = c / v` for `a, u, c, v ∈ D` and `|u| = |v| = 1` has `|c| = 1`, and it is `a v / (u c)`. -/
theorem localRing_eq_of_le {D T : Subalgebra k (HahnSeries ℝ κ)} (h1 : D ≤ T)
    (h2 : T ≤ localRing D) : localRing T = localRing D := by
  refine le_antisymm ?_ (localRing_mono h1)
  rintro _ ⟨t, ht, s, hs, hs1, rfl⟩
  obtain ⟨a, ha, u, hu, hu1, rfl⟩ := h2 ht
  obtain ⟨c, hc, v, hv, hv1, rfl⟩ := h2 hs
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  have hc1 : absVal c = 1 := by rwa [map_div₀, hv1, div_one] at hs1
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc1
  refine ⟨a * v, mul_mem ha hv, u * c, mul_mem hu hc, by rw [map_mul, hu1, hc1, one_mul], ?_⟩
  field_simp

/-- The local ring of a local ring at the centre is itself. -/
theorem localRing_localRing (A : Subalgebra k (HahnSeries ℝ κ)) :
    localRing (localRing A) = localRing A :=
  localRing_eq_of_le (fun _ => mem_localRing_of_mem) le_rfl

/-- Step 2 of the proof of Theorem 20.4.1 of Volume 10, in the form it is used: adjoining a set `E` to `R_D` and localizing at the centre is the same as adjoining `E` to `D` and localizing. -/
theorem localRing_adjoin_localRing_union (D : Subalgebra k (HahnSeries ℝ κ))
    (E : Set (HahnSeries ℝ κ)) :
    localRing (Algebra.adjoin k ((localRing D : Set (HahnSeries ℝ κ)) ∪ E)) =
      localRing (Algebra.adjoin k ((D : Set (HahnSeries ℝ κ)) ∪ E)) :=
  localRing_eq_of_le
    (Algebra.adjoin_mono (Set.union_subset_union_left _ fun _ => mem_localRing_of_mem))
    (Algebra.adjoin_le (Set.union_subset
      (localRing_mono fun _ hx => Algebra.subset_adjoin (Or.inl hx))
      (Set.subset_union_right.trans (Algebra.subset_adjoin.trans fun _ => mem_localRing_of_mem))))

end LocalRing

section Shape

variable {ι : Type*} [Fintype ι]

/-- The element `f` has the form `λ b^β` with `λ ∈ L^×` and `β ∈ ℤ^ι`, as in property (P) of Theorem 20.4.1 of Volume 10. -/
def IsLaurentIn (L : IntermediateField k (HahnSeries ℝ κ)) (b : ι → HahnSeries ℝ κ)
    (f : HahnSeries ℝ κ) : Prop :=
  ∃ c ∈ L, c ≠ 0 ∧ ∃ β : ι → ℤ, f = c * ∏ i, b i ^ β i

/-- Property (P) of Theorem 20.4.1 of Volume 10 for a chart `C`, relative to a subfield `L`, a ring `R_0` and a tuple `b`: the ring of `C` is the local ring at the centre of `D = R_0[ξ]` for a finite set `ξ` of elements of the form `λ b^β` with `λ ∈ L^×`, and each monomial coordinate of `C` has this form. In the theorem `R_0` is the ring of a monomial chart of `L`. -/
def HasGaussShape (L : IntermediateField k (HahnSeries ℝ κ)) (R₀ : Subalgebra k (HahnSeries ℝ κ))
    (b : ι → HahnSeries ℝ κ) (C : Chart k κ) : Prop :=
  ∃ Ξ : Finset (HahnSeries ℝ κ), (∀ ξ ∈ Ξ, IsLaurentIn L b ξ) ∧ (∀ i, IsLaurentIn L b (C.z i)) ∧
    C.ring = localRing (Algebra.adjoin k ((R₀ : Set (HahnSeries ℝ κ)) ∪ Ξ))

variable {L : IntermediateField k (HahnSeries ℝ κ)} {b : ι → HahnSeries ℝ κ}

/-- The start of the induction in Step 1 of the proof of Theorem 20.4.1 of Volume 10: a regular local chart of `L` has property (P) with `R_0` its own ring, `D = R_0` and no `ξ`, and each monomial coordinate `z_i = z_i b^0`. -/
theorem hasGaussShape_self {C : Chart k κ} (hC : IsRegularLocalChart L C) :
    HasGaussShape L C.ring b C := by
  refine ⟨∅, by simp, fun i => ⟨C.z i, hC.model.localRing_subset (hC.z_mem i), hC.z_ne_zero i,
    0, by simp⟩, ?_⟩
  rw [Finset.coe_empty, Set.union_empty, Algebra.adjoin_eq]
  exact (localRing_localRing _).symm

/-- Step 2 of the proof of Theorem 20.4.1 of Volume 10 applied to the charts of the proof: if `C` has property (P), and `C'` has as ring the local ring at the centre of the model of `C` with a finite set `H` of elements of the form `λ b^β` adjoined, and its monomial coordinates have this form, then `C'` has property (P), with `ξ` enlarged by `H`. -/
theorem HasGaussShape.of_adjoin {R₀ : Subalgebra k (HahnSeries ℝ κ)} {C C' : Chart k κ}
    (hC : HasGaussShape L R₀ b C) (H : Finset (HahnSeries ℝ κ))
    (hH : ∀ η ∈ H, IsLaurentIn L b η) (hz : ∀ i, IsLaurentIn L b (C'.z i))
    (hR : C'.ring = localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ H))) :
    HasGaussShape L R₀ b C' := by
  classical
  obtain ⟨Ξ, hΞ, -, hCR⟩ := hC
  refine ⟨Ξ ∪ H, fun ξ hξ => (Finset.mem_union.1 hξ).elim (hΞ ξ) (hH ξ), hz, ?_⟩
  have hadj : Algebra.adjoin k
      ((Algebra.adjoin k ((R₀ : Set (HahnSeries ℝ κ)) ∪ Ξ) : Set (HahnSeries ℝ κ)) ∪ H) =
      Algebra.adjoin k ((R₀ : Set (HahnSeries ℝ κ)) ∪ ↑(Ξ ∪ H)) := by
    rw [Finset.coe_union, ← Set.union_assoc]
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset
      (SetLike.coe_subset_coe.2 (Algebra.adjoin_mono Set.subset_union_left))
      (Set.subset_union_right.trans Algebra.subset_adjoin)))
      (Algebra.adjoin_mono (Set.union_subset_union_left _ Algebra.subset_adjoin))
  rw [hR, ← localRing_adjoin_localRing_union, show localRing C.model = C.ring from rfl, hCR,
    localRing_adjoin_localRing_union, hadj]

end Shape

end Charts

end Singularity
