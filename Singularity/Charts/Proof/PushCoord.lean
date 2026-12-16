/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.Proof.PushJacobian
import Singularity.Charts.Translation
import Singularity.Monomialization.Chart.LogDual

/-!
# The coordinates of a pushed chart

Let `C` be a regular local chart of a field `K ⊆ Ω = HahnSeries ℝ κ` with coordinates `z`, let
`u ∈ Ω` be transcendental over `K`, and let `Q : K(u) → Ω` be a `k`-embedding. The pushed chart
has the coordinates `Q(z_l)` and `u = Q(u)`, with the normalizers `Q(ν_l)` and `u`. This file shows
that the pushed coordinates are a separating transcendence basis of the image `Q(K(u))` over `k`.

## Main results

* `Charts.IsPushSeries.transcendental`: the parameter of a push series is transcendental over `K`.
* `Charts.algebraicIndependent_pushCoord`, `Charts.isSeparable_pushCoord`: the pushed
  coordinates are a separating transcendence basis of `Q(K(u))` over `k`.

## Proof outline

The coordinates `z` of `C` are a separating transcendence basis of `K`, and `u` is transcendental
over `K`, so `(z, u)` is algebraically independent and `K(u)` is separable over `k(z, u)`.
Applying `Q` moves both facts to `Q(K(u))`, with the coordinates `(Q z, u)`: an element of `K` is
a root of the image of its separable minimal polynomial over `k(z)`, and the separable closure
of `k(Q z, u)` in `Q(K(u))` is a field containing `Q(K)` and `u`.

This is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {u : HahnSeries ℝ κ}

/-- The parameter of a push series is transcendental over `K`. -/
theorem IsPushSeries.transcendental {F : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ} {e : ℕ} {σ : Fin e → HahnSeries ℝ κ}
    {r t θ : NNReal} {P₀ : K →ₐ[k] HahnSeries ℝ κ} (h : IsPushSeries K F C u Q σ r t θ P₀) :
    Transcendental K u := by
  have hc : ∀ i, 0 < (Fin.cons r fun _ => t : Fin (e + 1) → NNReal) i :=
    Fin.cases h.r_pos fun _ => h.t_pos
  have hF : Transcendental F u := by
    simpa using (IsGaussTuple.algebraicIndependent h.gauss hc).transcendental 0
  exact Transcendental.of_tower_top_of_subalgebra_le (A := K.toSubalgebra) (B := F.toSubalgebra)
    h.le hF

variable (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ)

/-- The embedding `Q`, as a map onto its image. -/
noncomputable def pushOnto : adjoinTuple K ![u] →ₐ[k] Q.fieldRange where
  toFun x := ⟨Q x, x, rfl⟩
  map_one' := Subtype.ext (map_one Q)
  map_mul' x y := Subtype.ext (map_mul Q x y)
  map_zero' := Subtype.ext (map_zero Q)
  map_add' x y := Subtype.ext (map_add Q x y)
  commutes' c := Subtype.ext (Q.commutes c)

@[simp]
theorem coe_pushOnto (x : adjoinTuple K ![u]) : (pushOnto Q x : HahnSeries ℝ κ) = Q x :=
  rfl

theorem pushOnto_injective : Function.Injective (pushOnto Q) := fun _ _ h =>
  Q.toRingHom.injective (congrArg Subtype.val h)

/-- The embedding `Q` on `K`, as a map onto the image of `K(u)`. -/
noncomputable def pushBase : K →ₐ[k] Q.fieldRange :=
  (pushOnto Q).comp (IntermediateField.inclusion fun _ hx =>
    IntermediateField.subset_adjoin k _ (Or.inl hx))

theorem pushBase_apply (x : K) : pushBase Q x = pushOnto Q (toAdjoinParam K u x) :=
  rfl

variable {C : Chart k κ} (hC : IsRegularLocalChart K C)

/-- The coordinates of the pushed chart in `Q(K(u))`: `Q(z_l)` and `Q(u)`. -/
noncomputable def pushCoord : Option C.Idx → Q.fieldRange :=
  fun o => pushOnto Q (o.elim (adjoinParam K u) fun l => toAdjoinParam K u (coordIn hC l))

/-- The normalizers of the pushed chart in `Q(K(u))`: `Q(ν_l)` and `Q(u)`. -/
noncomputable def pushNorm : Option C.Idx → Q.fieldRange :=
  fun o => pushOnto Q (o.elim (adjoinParam K u) fun l => toAdjoinParam K u (normalizerIn hC l))

variable {Q hC}

theorem algebraicIndependent_pushCoord (hu : Transcendental K u) :
    AlgebraicIndependent k (pushCoord Q hC) := by
  have hz : AlgebraicIndependent k C.coord :=
    (isTranscendenceBasis_coord hC).1.map' (f := K.val) Subtype.val_injective
  have hle : Algebra.adjoin k (Set.range C.coord) ≤ K.toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨m, hm⟩ => hm ▸ hC.model.localRing_subset (coord_mem hC m)
  have hΩ : AlgebraicIndependent k fun o : Option C.Idx => o.elim u C.coord :=
    AlgebraicIndependent.option_iff.2
      ⟨hz, Transcendental.of_tower_top_of_subalgebra_le hle hu⟩
  have h' : AlgebraicIndependent k fun o : Option C.Idx =>
      o.elim (adjoinParam K u) fun l => toAdjoinParam K u (coordIn hC l) := by
    refine AlgebraicIndependent.of_comp (adjoinTuple K ![u]).val ?_
    convert hΩ using 1
    funext o
    cases o <;> rfl
  exact h'.map' (pushOnto_injective Q)

/-- A ring hom from `k(z)` to `k(Q z, u)`, the restriction of `Q`. -/
private noncomputable def pushAdjoin :
    IntermediateField.adjoin k (Set.range (coordIn hC)) →+*
      IntermediateField.adjoin k (Set.range (pushCoord Q hC)) where
  toFun x := ⟨pushBase Q x, by
    have hle : (IntermediateField.adjoin k (Set.range (coordIn hC))).map (pushBase Q) ≤
        IntermediateField.adjoin k (Set.range (pushCoord Q hC)) := by
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin k _ ⟨some l, rfl⟩
    exact hle ⟨x, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (pushBase Q) (x : K) (y : K))
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (pushBase Q) (x : K) (y : K))

theorem isSeparable_pushBase (x : K) :
    IsSeparable (IntermediateField.adjoin k (Set.range (pushCoord Q hC))) (pushBase Q x) := by
  have := isSeparable_adjoin_coordIn hC
  set E := IntermediateField.adjoin k (Set.range (pushCoord Q hC))
  set p := minpoly (IntermediateField.adjoin k (Set.range (coordIn hC))) x
  have hp : p.Separable := Algebra.IsSeparable.isSeparable _ x
  have hcomp : (algebraMap E Q.fieldRange).comp (pushAdjoin (Q := Q) (hC := hC)) =
      (pushBase Q).toRingHom.comp (algebraMap _ K) := RingHom.ext fun _ => rfl
  have hev : (p.map (pushAdjoin (Q := Q) (hC := hC))).eval₂ (algebraMap E Q.fieldRange)
      (pushBase Q x) = (pushBase Q).toRingHom (p.eval₂ (algebraMap _ K) x) := by
    rw [Polynomial.eval₂_map, hcomp, Polynomial.hom_eval₂]
    rfl
  have h0 : Polynomial.aeval (pushBase Q x) (p.map (pushAdjoin (Q := Q) (hC := hC))) = 0 := by
    rw [Polynomial.aeval_def, hev, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact (hp.map (f := pushAdjoin (Q := Q) (hC := hC))).of_dvd (minpoly.dvd E _ h0)

theorem isSeparable_pushCoord :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (pushCoord Q hC))) Q.fieldRange := by
  set E := IntermediateField.adjoin k (Set.range (pushCoord Q hC))
  let S := separableClosure E Q.fieldRange
  have hE : ∀ o, pushCoord Q hC o ∈ S := fun o =>
    S.algebraMap_mem (⟨pushCoord Q hC o, IntermediateField.subset_adjoin k _ ⟨o, rfl⟩⟩ : E)
  have hall : ∀ (x : HahnSeries ℝ κ) (hx : x ∈ adjoinTuple K ![u]), pushOnto Q ⟨x, hx⟩ ∈ S := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i, rfl⟩
      · exact mem_separableClosure_iff.2 (isSeparable_pushBase ⟨x, hx⟩)
      · obtain rfl := Fin.fin_one_eq_zero i
        exact hE none
    | algebraMap c =>
      rw [show (⟨algebraMap k _ c, _⟩ : adjoinTuple K ![u]) = algebraMap k _ c from rfl,
        AlgHom.commutes, IsScalarTower.algebraMap_apply k E Q.fieldRange]
      exact S.algebraMap_mem _
    | add x y hx hy ihx ihy =>
      rw [show (⟨x + y, _⟩ : adjoinTuple K ![u]) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
      exact S.add_mem ihx ihy
    | inv x hx ih =>
      rw [show (⟨x⁻¹, _⟩ : adjoinTuple K ![u]) = (⟨x, hx⟩ : adjoinTuple K ![u])⁻¹ from rfl,
        map_inv₀]
      exact S.inv_mem ih
    | mul x y hx hy ihx ihy =>
      rw [show (⟨x * y, _⟩ : adjoinTuple K ![u]) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
      exact S.mul_mem ihx ihy
  refine ⟨fun y => ?_⟩
  obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 y.2
  have hy : y = pushOnto Q f := Subtype.ext hf.symm
  rw [hy]
  exact mem_separableClosure_iff.1 (hall f f.2)

end Singularity.Charts
