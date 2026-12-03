/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.Multiplicity
import Mathlib.RingTheory.AdjoinRoot

/-!
# The contact of two components in the chart of a blowup

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file proves more of Step 3 of the proof of Volume 4, Theorem 3.1.8, part 2 of the handbook, in a chart model. Step 3 lowers the contact `ℓ_Q = ℓ(𝒪_Q/(a, b))` of two components `D_1 = V(a)` and `D_2 = V(b)` through a point `Q` with `ℓ_Q ≥ 2`. The proof chooses a regular system of parameters `u, v` at `Q` with `a = v`, writes `b = c v + q` with `c` a unit and `q ∈ 𝔪_Q^2`, and blows up `Q`. In the chart `B = R[v/u]`, with `t = v/u`, the strict transforms are `V(t)` and `V(b/u)`. The ring `B/(t)` is `R/(v)`, a discrete valuation ring with uniformizer `u`, and so the new contact is `ℓ_Q - 1`.

We use the chart model `B = R[T]/(u T - v)` of the handbook (Lemma 3.1.7, part 1), as `AdjoinRoot (C u * X - C v)`, with `t` the root. Here `R` is any commutative ring and `u, v ∈ R`. In the local statements `R` is a local ring with maximal ideal `(u, v)`.

## Main results

* `Singularity.blowupChart_root_mul`: in `B`, `u t = v`.
* `Singularity.blowupChartQuotRootEquiv`: the identification `B/(t) ≅ R/(v)` of Step 3, as an isomorphism of `R`-algebras. It holds for every commutative ring `R` and all `u, v ∈ R`.
* `Singularity.blowupChart_length_quotient_root_sup_of`: for `b ∈ R`, `ℓ_B(B/(t, b)) = ℓ_R(R/(v, b))`. So the contact of `V(t)` and `V(b)` in the chart is the contact `ℓ_Q` of `V(v)` and `V(b)` at `Q`.
* `Singularity.mem_span_sup_maximalIdeal_sq_of_two_le_length`: let `R` be a local ring with maximal ideal `(u, v)`. If `ℓ(R/(v, b)) ≥ 2`, then `b ∈ (v) + 𝔪^2`. This is the claim `b ∈ (v) + 𝔪_Q^2` of Step 3.
* `Singularity.exists_isUnit_mul_add_of_two_le_length`: if moreover `b ∉ 𝔪^2`, then `b = c v + q` with `c` a unit and `q ∈ 𝔪^2`.
* `Singularity.blowupChart_exists_mul_of_mem_sq`: if `q ∈ (u, v)^2`, then `q = u^2 q'` in `B`.
* `Singularity.blowupChart_contact_add_one`: if `R/(v)` is a discrete valuation ring with uniformizer `u` and `b = u b'` in `B`, then `ℓ_B(B/(t, b')) + 1 = ℓ_R(R/(v, b))`.
* `Singularity.blowupChart_contact_step`: Step 3 for one pair of components in the chart. Let `R` be a local ring with maximal ideal `(u, v)`, let `R/(v)` be a discrete valuation ring with uniformizer `u`, let `b ∉ 𝔪^2` and `ℓ(R/(v, b)) ≥ 2`. Then there are a unit `c` of `R` and `b' ∈ B` with `b = u b'` in `B`, `b' ≡ c t` modulo `u`, and `ℓ_B(B/(t, b')) + 1 = ℓ_R(R/(v, b))`. So the new contact is `ℓ_Q - 1`.

## What is not proved

The scheme statements are not proved. In particular, the fact that the two strict transforms meet the exceptional curve only in the chart `B` at the point `t = u = 0`, and the identification of the local ring of the blowup at that point with a localization of `B`, are not in this file. Here the lengths are taken over `B` and over `R`. The fact that `R/(v)` is a discrete valuation ring with uniformizer `u` when `u, v` is a regular system of parameters of a regular local ring of dimension `2` is a hypothesis. The behaviour of the other pairs of components (pairs with distinct tangent lines and pairs that do not pass through `Q`), the facts that each blowup lowers `τ` or the number of triple points, and the conclusion that the reduced total transform `D_n` has simple normal crossings in the sense of Definition 3.1.2 are not proved.

## References

* [Har] R. Hartshorne, Algebraic Geometry, Section V.3.
-/

namespace Singularity

open Polynomial IsLocalRing

section Chart

variable {R : Type*} [CommRing R]

/-- In the chart `B = R[T]/(u T - v)` of the blowup, the root `t` satisfies `u t = v` (Volume 4, Lemma 3.1.7, part 1, and Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChart_root_mul (u v : R) :
    AdjoinRoot.of (C u * X - C v) u * AdjoinRoot.root (C u * X - C v) =
      AdjoinRoot.of (C u * X - C v) v := by
  have h := AdjoinRoot.mk_self (f := C u * X - C v)
  rw [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at h
  exact sub_eq_zero.mp h

/-- The image of `r ∈ R` in `B/(t)` is the image of `r` under the algebra map (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChart_mk_of (u v r : R) :
    Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (C u * X - C v)})
        (AdjoinRoot.of (C u * X - C v) r) =
      algebraMap R (AdjoinRoot (C u * X - C v) ⧸
        Ideal.span {AdjoinRoot.root (C u * X - C v)}) r := by
  rw [Ideal.Quotient.alg_map_eq, RingHom.comp_apply, AdjoinRoot.algebraMap_eq,
    Ideal.Quotient.algebraMap_eq]

/-- The element `v` is `0` in `B/(t)`, since `v = u t` in `B` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChart_algebraMap_quot_root (u v : R) :
    algebraMap R (AdjoinRoot (C u * X - C v) ⧸
      Ideal.span {AdjoinRoot.root (C u * X - C v)}) v = 0 := by
  rw [← blowupChart_mk_of, Ideal.Quotient.eq_zero_iff_mem, ← blowupChart_root_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- The evaluation `B → R/(v)`, `t ↦ 0` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
noncomputable def blowupChartEval (u v : R) :
    AdjoinRoot (C u * X - C v) →ₐ[R] R ⧸ Ideal.span {v} :=
  AdjoinRoot.liftAlgHom (C u * X - C v) (Ideal.Quotient.mkₐ R (Ideal.span {v})) 0 (by
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, mul_zero, zero_sub, neg_eq_zero,
      AlgHom.coe_toRingHom, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self v)

/-- The evaluation `B → R/(v)` sends `t` to `0` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChartEval_root (u v : R) :
    blowupChartEval u v (AdjoinRoot.root (C u * X - C v)) = 0 := by
  rw [blowupChartEval, AdjoinRoot.liftAlgHom_root]

/-- The evaluation `B → R/(v)` kills `t`, so it induces a map `B/(t) → R/(v)` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChartEval_eq_zero_of_mem (u v : R) (a : AdjoinRoot (C u * X - C v))
    (ha : a ∈ Ideal.span {AdjoinRoot.root (C u * X - C v)}) : blowupChartEval u v a = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [map_mul, blowupChartEval_root, zero_mul]

/-- The map `R → B/(t)` kills `v`, so it induces a map `R/(v) → B/(t)` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChart_ofId_eq_zero_of_mem (u v : R) (a : R) (ha : a ∈ Ideal.span {v}) :
    Algebra.ofId R (AdjoinRoot (C u * X - C v) ⧸
      Ideal.span {AdjoinRoot.root (C u * X - C v)}) a = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [map_mul, Algebra.ofId_apply, blowupChart_algebraMap_quot_root, zero_mul]

/-- The map `B/(t) → R/(v)` induced by the evaluation `t ↦ 0` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
noncomputable def blowupChartQuotEval (u v : R) :
    (AdjoinRoot (C u * X - C v) ⧸ Ideal.span {AdjoinRoot.root (C u * X - C v)}) →ₐ[R]
      R ⧸ Ideal.span {v} :=
  Ideal.Quotient.liftₐ (Ideal.span {AdjoinRoot.root (C u * X - C v)}) (blowupChartEval u v)
    (blowupChartEval_eq_zero_of_mem u v)

/-- The map `B/(t) → R/(v)` sends the image of `x ∈ B` to the evaluation of `x` at `t = 0` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChartQuotEval_mk (u v : R) (x : AdjoinRoot (C u * X - C v)) :
    blowupChartQuotEval u v
        (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (C u * X - C v)}) x) =
      blowupChartEval u v x :=
  rfl

/-- **The identification `B/(t) ≅ R/(v)`** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `B = R[T]/(u T - v)` be the chart of the blowup and let `t` be the root. Then `B/(t) ≅ R/(v)` as `R`-algebras. The map sends `t` to `0`, and the inverse is induced by `R → B`. -/
noncomputable def blowupChartQuotRootEquiv (u v : R) :
    (AdjoinRoot (C u * X - C v) ⧸ Ideal.span {AdjoinRoot.root (C u * X - C v)}) ≃ₐ[R]
      R ⧸ Ideal.span {v} :=
  AlgEquiv.ofAlgHom
    (blowupChartQuotEval u v)
    (Ideal.Quotient.liftₐ (Ideal.span {v}) (Algebra.ofId R (AdjoinRoot (C u * X - C v) ⧸
      Ideal.span {AdjoinRoot.root (C u * X - C v)})) (blowupChart_ofId_eq_zero_of_mem u v))
    (Ideal.Quotient.algHom_ext R (Subsingleton.elim _ _))
    (Ideal.Quotient.algHom_ext R (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
        Ideal.Quotient.mkₐ_eq_mk, blowupChartQuotEval_mk, blowupChartEval_root, map_zero, eq_comm,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _)))

/-- The isomorphism `B/(t) ≅ R/(v)` sends the image of `r ∈ R` to the image of `r` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChartQuotRootEquiv_mk_of (u v r : R) :
    blowupChartQuotRootEquiv u v (Ideal.Quotient.mk _ (AdjoinRoot.of (C u * X - C v) r)) =
      Ideal.Quotient.mk (Ideal.span {v}) r := by
  rw [blowupChart_mk_of, AlgEquiv.commutes, Ideal.Quotient.algebraMap_eq]

/-- The map `R → B/(t)` is surjective, since `B/(t) ≅ R/(v)` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChart_algebraMap_quot_root_surjective (u v : R) :
    Function.Surjective (algebraMap R (AdjoinRoot (C u * X - C v) ⧸
      Ideal.span {AdjoinRoot.root (C u * X - C v)})) := by
  intro x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (blowupChartQuotRootEquiv u v x)
  refine ⟨r, (blowupChartQuotRootEquiv u v).injective ?_⟩
  rw [AlgEquiv.commutes, Ideal.Quotient.algebraMap_eq, hr]

/-- **The contact in the chart** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `x ∈ B`. Then the length of `B/(t, x)` over `B` is the length of `(R/(v))/(x̄)` over `R/(v)`, where `x̄` is the image of `x` under `B/(t) ≅ R/(v)`. -/
theorem blowupChart_length_quotient_root_sup (u v : R) (x : AdjoinRoot (C u * X - C v)) :
    Module.length (AdjoinRoot (C u * X - C v)) (AdjoinRoot (C u * X - C v) ⧸
        (Ideal.span {AdjoinRoot.root (C u * X - C v)} ⊔ Ideal.span {x})) =
      Module.length (R ⧸ Ideal.span {v}) ((R ⧸ Ideal.span {v}) ⧸
        Ideal.span {blowupChartQuotRootEquiv u v (Ideal.Quotient.mk _ x)}) := by
  have hD : Function.Surjective (algebraMap R (R ⧸ Ideal.span {v})) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  rw [length_quotient_sup_eq_length_quotient_map, Ideal.map_span, Set.image_singleton,
    ← Module.length_eq_of_surjective (S := R) (blowupChart_algebraMap_quot_root_surjective u v),
    ← Module.length_eq_of_surjective (S := R) hD]
  exact (Ideal.quotientEquivAlg
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (C u * X - C v)}) x})
    (Ideal.span {(blowupChartQuotRootEquiv u v
      (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (C u * X - C v)}) x))})
    (blowupChartQuotRootEquiv u v)
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)).toLinearEquiv.length_eq

/-- **The contact of `V(t)` and `V(b)` in the chart** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). For `b ∈ R`, `ℓ_B(B/(t, b)) = ℓ_R(R/(v, b))`. -/
theorem blowupChart_length_quotient_root_sup_of (u v b : R) :
    Module.length (AdjoinRoot (C u * X - C v)) (AdjoinRoot (C u * X - C v) ⧸
        (Ideal.span {AdjoinRoot.root (C u * X - C v)} ⊔
          Ideal.span {AdjoinRoot.of (C u * X - C v) b})) =
      Module.length R (R ⧸ (Ideal.span {v} ⊔ Ideal.span {b})) := by
  rw [blowupChart_length_quotient_root_sup, blowupChartQuotRootEquiv_mk_of,
    length_quotient_sup_eq_length_quotient_map, Ideal.map_span, Set.image_singleton]

/-- **The contact goes down by `1` in the chart** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `R/(v)` be a discrete valuation ring with uniformizer the image of `u`. Let `b ∈ R` and `b' ∈ B` with `b = u b'` in `B`. Then `ℓ_B(B/(t, b')) + 1 = ℓ_R(R/(v, b))`. -/
theorem blowupChart_contact_add_one (u v : R) [IsDomain (R ⧸ Ideal.span {v})]
    [IsDiscreteValuationRing (R ⧸ Ideal.span {v})]
    (hu : Irreducible (Ideal.Quotient.mk (Ideal.span {v}) u)) (b : R)
    (b' : AdjoinRoot (C u * X - C v))
    (hb : AdjoinRoot.of (C u * X - C v) b = AdjoinRoot.of (C u * X - C v) u * b') :
    Module.length (AdjoinRoot (C u * X - C v)) (AdjoinRoot (C u * X - C v) ⧸
        (Ideal.span {AdjoinRoot.root (C u * X - C v)} ⊔ Ideal.span {b'})) + 1 =
      Module.length R (R ⧸ (Ideal.span {v} ⊔ Ideal.span {b})) := by
  rw [← blowupChart_length_quotient_root_sup_of u v b, hb,
    blowupChart_length_quotient_root_sup u v b',
    blowupChart_length_quotient_root_sup u v (AdjoinRoot.of (C u * X - C v) u * b'),
    map_mul, map_mul, blowupChartQuotRootEquiv_mk_of, length_quotient_span_mul_irreducible hu]

/-- If `q ∈ (u, v)^2`, then `q = u^2 q'` in the chart `B` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem blowupChart_exists_mul_of_mem_sq (u v : R) {q : R}
    (hq : q ∈ Ideal.span {u, v} ^ 2) :
    ∃ q' : AdjoinRoot (C u * X - C v),
      AdjoinRoot.of (C u * X - C v) q = AdjoinRoot.of (C u * X - C v) u ^ 2 * q' := by
  have hmap : Ideal.map (AdjoinRoot.of (C u * X - C v)) (Ideal.span {u, v}) ≤
      Ideal.span {AdjoinRoot.of (C u * X - C v) u} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rcases hr with rfl | hr
    · exact Ideal.mem_span_singleton_self _
    · rw [Set.mem_singleton_iff] at hr
      rw [hr, ← blowupChart_root_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h2 : Ideal.map (AdjoinRoot.of (C u * X - C v)) (Ideal.span {u, v} ^ 2) ≤
      Ideal.span {AdjoinRoot.of (C u * X - C v) u ^ 2} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono hmap 2
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (h2 (Ideal.mem_map_of_mem _ hq))
  exact ⟨a, by rw [← ha]; ring⟩

end Chart

section Local

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- **The claim `b ∈ (v) + 𝔪^2`** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `A` be a local ring with maximal ideal `𝔪 = (u, v)`. If `ℓ(A/(v, b)) ≥ 2`, then `b ∈ (v) + 𝔪^2`. Write `b = c u + d v`. If `c` were a unit, then `u ∈ (v, b)`, so `(v, b) = 𝔪` and the length would be `1`. -/
theorem mem_span_sup_maximalIdeal_sq_of_two_le_length {u v b : A}
    (hm : maximalIdeal A = Ideal.span {u, v})
    (hℓ : 2 ≤ Module.length A (A ⧸ (Ideal.span {v} ⊔ Ideal.span {b}))) :
    b ∈ Ideal.span {v} ⊔ maximalIdeal A ^ 2 := by
  have hne : Ideal.span {v} ⊔ Ideal.span {b} ≠ ⊤ := by
    intro h
    have h0 : Module.length A (A ⧸ (Ideal.span {v} ⊔ Ideal.span {b})) = 0 :=
      Module.length_eq_zero_iff.mpr (Ideal.Quotient.subsingleton_iff.mpr h)
    rw [h0, nonpos_iff_eq_zero] at hℓ
    exact two_ne_zero hℓ
  have hneM : Ideal.span {v} ⊔ Ideal.span {b} ≠ maximalIdeal A := by
    intro h
    have h1 := (length_quotient_eq_one_iff_eq_maximalIdeal _).mpr h
    rw [h1] at hℓ
    have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast hℓ
    omega
  have hle : Ideal.span {v} ⊔ Ideal.span {b} ≤ maximalIdeal A := le_maximalIdeal hne
  have hb : b ∈ maximalIdeal A :=
    hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
  have hu : u ∈ maximalIdeal A := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert u {v})
  rw [hm] at hb
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hb
  by_cases hc : c ∈ maximalIdeal A
  · rw [← hcd]
    refine Ideal.add_mem _ (Ideal.mem_sup_right ?_)
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self v)))
    rw [pow_two]
    exact Ideal.mul_mem_mul hc hu
  · exfalso
    have hcu : IsUnit c := by
      by_contra h
      exact hc ((mem_maximalIdeal c).mpr h)
    have hmem : c * u ∈ Ideal.span {v} ⊔ Ideal.span {b} := by
      have heq : c * u = b - d * v := by rw [← hcd]; ring
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self v)))
    have hu' : u ∈ Ideal.span {v} ⊔ Ideal.span {b} := (Ideal.unit_mul_mem_iff_mem _ hcu).mp hmem
    apply hneM
    refine le_antisymm hle ?_
    rw [hm, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hu', Ideal.mem_sup_left (Ideal.mem_span_singleton_self v)⟩

/-- Let `A` be a local ring, let `v ∈ 𝔪`, let `b ∉ 𝔪^2` and let `b - c v ∈ 𝔪^2`. Then `c` is a unit (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem isUnit_of_sub_mul_mem_maximalIdeal_sq {v b c : A} (hv : v ∈ maximalIdeal A)
    (hb : b ∉ maximalIdeal A ^ 2) (h : b - c * v ∈ maximalIdeal A ^ 2) : IsUnit c := by
  by_contra hc
  have hc' : c ∈ maximalIdeal A := (mem_maximalIdeal c).mpr hc
  have hcv : c * v ∈ maximalIdeal A ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hc' hv
  apply hb
  have heq : b = (b - c * v) + c * v := by ring
  rw [heq]
  exact Ideal.add_mem _ h hcv

/-- **The decomposition `b = c v + q` of Step 3** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `A` be a local ring with maximal ideal `𝔪 = (u, v)`, let `b ∉ 𝔪^2` and let `ℓ(A/(v, b)) ≥ 2`. Then `b = c v + q` with `c` a unit and `q ∈ 𝔪^2`. -/
theorem exists_isUnit_mul_add_of_two_le_length {u v b : A}
    (hm : maximalIdeal A = Ideal.span {u, v}) (hb : b ∉ maximalIdeal A ^ 2)
    (hℓ : 2 ≤ Module.length A (A ⧸ (Ideal.span {v} ⊔ Ideal.span {b}))) :
    ∃ c q : A, IsUnit c ∧ q ∈ maximalIdeal A ^ 2 ∧ b = c * v + q := by
  obtain ⟨y, hy, q, hq, hyq⟩ :=
    Submodule.mem_sup.mp (mem_span_sup_maximalIdeal_sq_of_two_le_length hm hℓ)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hv : v ∈ maximalIdeal A := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hsub : b - c * v ∈ maximalIdeal A ^ 2 := by
    have heq : b - c * v = q := by rw [← hyq]; ring
    rw [heq]
    exact hq
  exact ⟨c, q, isUnit_of_sub_mul_mem_maximalIdeal_sq hv hb hsub, hq, hyq.symm⟩

end Local

section Step

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **Step 3 of the proof of Theorem 3.1.8, part 2, for one pair, in the chart** (Volume 4 of the handbook). Let `R` be a local ring with maximal ideal `𝔪 = (u, v)`. Let `R/(v)` be a discrete valuation ring with uniformizer the image of `u`. Let `b ∉ 𝔪^2` with `ℓ_Q = ℓ(R/(v, b)) ≥ 2`. Let `B = R[T]/(u T - v)` be the chart of the blowup, with root `t`. Then there are a unit `c` of `R` and `b' ∈ B` such that `b = u b'` in `B`, `b' - c t ∈ (u)`, and `ℓ_B(B/(t, b')) + 1 = ℓ_Q`. So `V(b')` is the strict transform of `V(b)`, it meets `E = V(u)` where `t = 0`, and its contact with the strict transform `V(t)` of `V(v)` is `ℓ_Q - 1`. -/
theorem blowupChart_contact_step {u v b : R} (hm : maximalIdeal R = Ideal.span {u, v})
    [IsDomain (R ⧸ Ideal.span {v})] [IsDiscreteValuationRing (R ⧸ Ideal.span {v})]
    (hu : Irreducible (Ideal.Quotient.mk (Ideal.span {v}) u)) (hb : b ∉ maximalIdeal R ^ 2)
    (hℓ : 2 ≤ Module.length R (R ⧸ (Ideal.span {v} ⊔ Ideal.span {b}))) :
    ∃ c : R, IsUnit c ∧ ∃ b' : AdjoinRoot (C u * X - C v),
      AdjoinRoot.of (C u * X - C v) b = AdjoinRoot.of (C u * X - C v) u * b' ∧
      b' - AdjoinRoot.of (C u * X - C v) c * AdjoinRoot.root (C u * X - C v) ∈
        Ideal.span {AdjoinRoot.of (C u * X - C v) u} ∧
      Module.length (AdjoinRoot (C u * X - C v)) (AdjoinRoot (C u * X - C v) ⧸
        (Ideal.span {AdjoinRoot.root (C u * X - C v)} ⊔ Ideal.span {b'})) + 1 =
      Module.length R (R ⧸ (Ideal.span {v} ⊔ Ideal.span {b})) := by
  obtain ⟨c, q, hc, hq, hbq⟩ := exists_isUnit_mul_add_of_two_le_length hm hb hℓ
  rw [hm] at hq
  obtain ⟨q', hq'⟩ := blowupChart_exists_mul_of_mem_sq u v hq
  have hfac : AdjoinRoot.of (C u * X - C v) b = AdjoinRoot.of (C u * X - C v) u *
      (AdjoinRoot.of (C u * X - C v) c * AdjoinRoot.root (C u * X - C v) +
        AdjoinRoot.of (C u * X - C v) u * q') := by
    rw [hbq, map_add, map_mul, hq', ← blowupChart_root_mul]
    ring
  refine ⟨c, hc, _, hfac, ?_, blowupChart_contact_add_one u v hu b _ hfac⟩
  rw [add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end Step

end Singularity
