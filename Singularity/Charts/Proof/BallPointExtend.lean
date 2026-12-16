/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Proof.Presentable
import Singularity.Charts.Proof.ChartNormal
import Singularity.Charts.Proof.Bridges
import Singularity.Monomialization.Wild.InsideExchange

/-!
# Ball points extend from the base ring to `H(C, a)`

This file is item Θ5-3 of route Θ of Statement C. Let `C` be a regular local chart of `L` and `a`
a Gauss tuple of radius `1` over `L`. The base ring `D = R_{A[a]}` is the local ring at the centre
of the model `A[a]` of `C` with `a` adjoined. It lies in `H(C, a)`, and `H(C, a)` lies in the
Hensel closure of `D`. Every ball point `π₀` of `D` extends uniquely to a ball point of `H(C, a)`
with the same coordinates `z` and bound `η` (`Charts.IsBallPoint.existsUnique_extend_chartHensel`).

## The proof

* `D` is integrally closed: `R[a]` is a polynomial ring over the normal ring `R`
  (`Charts.IsRegularLocalChart.isIntegrallyClosed_closure`), `D` is also the local ring at the
  centre of `R[a]`, and local rings at the centre of normal rings are normal
  (`Monomialization.isIntegrallyClosed_localRing`).
* A ball point is a local contraction, so the specialization of the presentable ring `P(D)` over
  `π₀` exists (`Charts.exists_specialize_presentableSubring`). Each `x ∈ P(D)` is `q(Y)` for a
  presented system with solution `Y` near the root `y₀` modulo the ball ideal, and its image is
  `q^{π₀}(y)` for a solution `y` near `π₀(y₀)`. With `b = q(y₀) ∈ D` the three distances
  `|q^{π₀}(y) - π₀ b|`, `|π₀ b - b|` and `|b - q(Y)|` are all below `1`, so the specialization
  moves `x` by less than `1` (`Charts.absVal_specialize_sub_lt`).
* The restriction to `H(C, a) ⊆ Hens(D) ⊆ P(D)` agrees with `π₀` on `D`, which contains the
  coordinates `z_i` and the image of `k`, so it is a ball point. Two ball points of `H(C, a)`
  that agree on `R` and on `a` are equal (`Charts.IsBallPoint.eq_of_chartHensel`).

## Main results

* `Charts.chartBaseRing`: the base ring `D = R_{A[a]}`.
* `Charts.chartBaseRing_le_chartHenselSubring`: `D ⊆ H(C, a)`.
* `Charts.IsRegularLocalChart.isIntegrallyClosed_chartBaseRing`: `D` is integrally closed.
* `Charts.absVal_specialize_sub_lt`: a specialization of `P(B)` over a point that moves `B` by
  less than `1` moves `P(B)` by less than `1`.
* `Charts.IsBallPoint.existsUnique_extend_chartHensel_of_isIntegrallyClosed`: the unique extension
  over a normal base ring.
* `Charts.IsBallPoint.existsUnique_extend_chartHensel`: the unique extension.
* `Charts.chartBaseRing_nil`, `Charts.IsBallPoint.existsUnique_extend_chartHensel_nil`: with no tuple
  adjoined, `D = R`, and ball points of `R` extend uniquely to `H(C, ∅)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### The specialization moves `P(B)` by less than `1` -/

section Specialize

variable {B : Subring (HahnSeries ℝ κ)} {hB : B ≤ Valuation.integer (absVal (κ := κ))}

/-- **The specialization is near.** Let `π` be a local contraction of `B` that moves every element
of `B` by less than `1`, and `σ` a ring map on `P(B)` that sends each presented `q(Y)` to `q^π(y)`
for the solutions `y` over `π`. Then `σ` moves every element of `P(B)` by less than `1`. -/
theorem absVal_specialize_sub_lt {π : B →+* Ω} (hπ : IsLocalContraction π)
    (hπB : ∀ b : B, absVal (π b - (b : Ω)) < 1) {σ : presentableSubring hB →+* Ω}
    (hσ : ∀ (S : PresentedSystem hB) (q : MvPolynomial (Fin S.sys.m) B)
      (x : presentableSubring hB), eval₂ B.subtype S.Y q = x → ∀ y, S.sys.IsSolution π y →
        σ x = eval₂ π y q)
    (x : presentableSubring hB) : absVal (σ x - (x : Ω)) < 1 := by
  obtain ⟨S, q, hq⟩ := x.2
  obtain ⟨y, hy⟩ := S.solvable π hπ
  rw [hσ S q x hq y hy, ← hq]
  have hy1 : ∀ i, absVal (y i) ≤ 1 := fun i => by
    rw [← sub_add_cancel (y i) (π (S.sys.y₀ i))]
    exact (Valuation.map_add _ _ _).trans (max_le (hy.2 i).le (hπ.1 _))
  have h1 := absVal_eval₂_sub_lt hπ.1 hy1 (fun i => hπ.1 (S.sys.y₀ i)) hy.2 q
  rw [show eval₂ π (fun i => π (S.sys.y₀ i)) q = π (aeval S.sys.y₀ q) from
    (HenselSystem.apply_aeval_eq_eval₂ π S.sys.y₀ q).symm] at h1
  have h2 := hπB (aeval S.sys.y₀ q)
  have h3 := S.absVal_sub_aeval_lt q
  have e : eval₂ π y q - eval₂ B.subtype S.Y q =
      (eval₂ π y q - π (aeval S.sys.y₀ q)) + (π (aeval S.sys.y₀ q) - ((aeval S.sys.y₀ q : B) : Ω)) -
        (eval₂ B.subtype S.Y q - ((aeval S.sys.y₀ q : B) : Ω)) := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h3)
  exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)

end Specialize

/-! ### The base ring -/

section Base

variable {N : ℕ}

/-- The **base ring** `D = R_{A[a]}`: the local ring at the centre of the model `A` of `C` with the
tuple `a` adjoined. -/
noncomputable def chartBaseRing (C : Chart k κ) (a : Fin N → Ω) : Subalgebra k Ω :=
  localRing (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a))

variable {C : Chart k κ} {a : Fin N → HahnSeries ℝ κ}

/-- The chart ring `R` and the tuple `a` lie in `D`. -/
theorem ring_union_range_subset_chartBaseRing :
    (C.ring : Set Ω) ∪ Set.range a ⊆ chartBaseRing C a := by
  rintro f (hf | ⟨i, rfl⟩)
  · exact localRing_mono (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)) hf
  · exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩))

/-- `D ⊆ H(C, a)`: the model and `a` lie in the Hensel closed ring `H(C, a)`, which then contains
the local ring at the centre. -/
theorem chartBaseRing_le_chartHenselSubring :
    (chartBaseRing C a : Set Ω) ⊆ chartHenselSubring C a := by
  unfold chartBaseRing
  refine (isHenselClosed_hensClosure _).localRing_subset ?_
  intro f hf
  have hf' : f ∈ (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a)).toSubring := hf
  rw [Algebra.adjoin_eq_ring_closure] at hf'
  refine (Subring.closure_le (t := chartHenselSubring C a)).2 ?_ hf'
  rintro g (⟨c, rfl⟩ | hg | ⟨i, rfl⟩)
  · exact mem_chartHenselSubring_of_mem_ring (C.ring.algebraMap_mem c)
  · exact mem_chartHenselSubring_of_mem_ring (mem_localRing_of_mem hg)
  · exact mem_chartHenselSubring_apply i

/-- `H(C, a) ⊆ Hens(D)`. -/
theorem chartHenselSubring_le_hensClosure :
    chartHenselSubring C a ≤ hensClosure (chartBaseRing C a).toSubring :=
  hensClosure_mono (Subring.closure_le.2 ring_union_range_subset_chartBaseRing)

/-- `D` is the local ring at the centre of `R[a]`. -/
theorem chartBaseRing_eq_localRing :
    chartBaseRing C a = localRing (Algebra.adjoin k ((C.ring : Set Ω) ∪ Set.range a)) :=
  le_antisymm (localRing_mono (Algebra.adjoin_mono
      (Set.union_subset_union_left _ fun _ hf => mem_localRing_of_mem hf)))
    (localRing_le_localRing (Algebra.adjoin_le ring_union_range_subset_chartBaseRing))

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- `|f| ≤ 1` on `D`, for a regular local chart `C` and `|a| ≤ 1`. -/
theorem IsRegularLocalChart.chartBaseRing_le_integer (hC : IsRegularLocalChart L C)
    (ha1 : ∀ i, absVal (a i) ≤ 1) :
    (chartBaseRing C a).toSubring ≤ Valuation.integer (absVal (κ := κ)) := by
  intro f hf
  refine absVal_le_one_of_mem_localRing (A := Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a))
    ?_ hf
  intro g hg
  have hg' : g ∈ (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a)).toSubring := hg
  rw [Algebra.adjoin_eq_ring_closure] at hg'
  refine (Subring.closure_le (t := Valuation.integer (absVal (κ := κ)))).2 ?_ hg'
  rintro x (⟨c, rfl⟩ | hx | ⟨i, rfl⟩)
  · exact absVal_le_one_of_mem_localRing hC.model.2.2.2 (C.ring.algebraMap_mem c)
  · exact hC.model.2.2.2 x hx
  · exact ha1 i

/-- **`D` is integrally closed**, for a regular local chart `C` and a Gauss tuple `a` of radius `1`:
`R[a]` is normal, and so is its local ring at the centre, which is `D`. -/
theorem IsRegularLocalChart.isIntegrallyClosed_chartBaseRing (hC : IsRegularLocalChart L C)
    (ha : IsGaussTuple L a fun _ => 1) (ha1 : ∀ i, absVal (a i) ≤ 1) :
    IsIntegrallyClosed (chartBaseRing C a).toSubring := by
  set T := Algebra.adjoin k ((C.ring : Set Ω) ∪ Set.range a)
  have hT : ∀ x, x ∈ T ↔ x ∈ Subring.closure ((C.ring : Set Ω) ∪ Set.range a) := fun x => by
    change x ∈ T.toSubring ↔ _
    rw [Algebra.adjoin_eq_ring_closure, ← Set.union_assoc,
      Set.union_eq_self_of_subset_left (s := Set.range (algebraMap k Ω)) (t := (C.ring : Set Ω))
        fun _ ⟨c, hc⟩ => hc ▸ C.ring.algebraMap_mem c]
  have := hC.isIntegrallyClosed_closure ha
  have : IsIntegrallyClosed T := IsIntegrallyClosed.of_equiv
    (R := Subring.closure ((C.ring : Set Ω) ∪ Set.range a))
    { toFun := fun x => ⟨x, (hT x).2 x.2⟩
      invFun := fun x => ⟨x, (hT x).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hT1 : ∀ x ∈ T, absVal x ≤ 1 := fun x hx => by
    have := hC.chartBaseRing_le_integer ha1
      (show x ∈ (chartBaseRing C a).toSubring from
        chartBaseRing_eq_localRing (C := C) (a := a) ▸ mem_localRing_of_mem hx)
    exact this
  have := isIntegrallyClosed_localRing hT1
  have := isIntegrallyClosed_subalgebra_toSubring (localRing T)
  rw [chartBaseRing_eq_localRing]
  exact this

end Base

/-! ### The extension -/

section Extend

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

/-- **Ball points extend to `H(C, a)` over a normal base ring.** Let `C` be a regular local chart of
`L`, `|a| ≤ 1`, and suppose the base ring `D = R_{A[a]}` is integrally closed. Every ball point `π₀`
of `D` extends uniquely to a ball point `π` of `H(C, a)` with the same coordinates `z` and bound
`η`. -/
theorem IsBallPoint.existsUnique_extend_chartHensel_of_isIntegrallyClosed
    (hC : IsRegularLocalChart L C) (ha1 : ∀ i, absVal (a i) ≤ 1)
    (hn : IsIntegrallyClosed (chartBaseRing C a).toSubring) {η : ℝ≥0}
    (π₀ : (chartBaseRing C a).toSubring →+* Ω) (hπ₀ : IsBallPoint k _ C.z η π₀) :
    ∃! π : chartHenselSubring C a →+* Ω, IsBallPoint k _ C.z η π ∧
      ∀ f (hf : f ∈ chartBaseRing C a),
        π ⟨f, chartBaseRing_le_chartHenselSubring hf⟩ = π₀ ⟨f, hf⟩ := by
  have hD := hC.chartBaseRing_le_integer ha1
  have := hn
  have hloc : ∀ x ∈ (chartBaseRing C a).toSubring, absVal x = 1 →
      x⁻¹ ∈ (chartBaseRing C a).toSubring := fun x hx h1 => inv_mem_localRing hx h1
  obtain ⟨σ, -, hσD, hσq⟩ := exists_specialize_presentableSubring hD (hπ₀.isLocalContraction hD)
  have hHP : chartHenselSubring C a ≤ presentableSubring hD :=
    chartHenselSubring_le_hensClosure.trans (hensClosure_le_presentableSubring hD hloc)
  set π := σ.comp (Subring.inclusion hHP)
  have hagree : ∀ f (hf : f ∈ chartBaseRing C a),
      π ⟨f, chartBaseRing_le_chartHenselSubring hf⟩ = π₀ ⟨f, hf⟩ := fun f hf => hσD ⟨f, hf⟩
  have hπ : IsBallPoint k (chartHenselSubring C a) C.z η π :=
    { near := fun f => absVal_specialize_sub_lt (hπ₀.isLocalContraction hD) hπ₀.near hσq
        (Subring.inclusion hHP f)
      coord := fun i _ => by
        have hz := ring_union_range_subset_chartBaseRing (a := a) (Or.inl (hC.z_mem i))
        rw [hagree _ hz]
        exact hπ₀.coord i hz
      ground := fun c _ => by
        have hc := (chartBaseRing C a).algebraMap_mem c
        rw [hagree _ hc]
        exact hπ₀.ground c hc }
  refine ⟨π, ⟨hπ, hagree⟩, ?_⟩
  rintro π' ⟨hπ', hagree'⟩
  refine hπ'.eq_of_chartHensel hC ha1 hπ ?_ ?_
  · intro f hf
    have hfD := ring_union_range_subset_chartBaseRing (a := a) (Or.inl hf)
    exact (hagree' f hfD).trans (hagree f hfD).symm
  · intro i
    have hiD := ring_union_range_subset_chartBaseRing (a := a) (C := C) (Or.inr ⟨i, rfl⟩)
    exact (hagree' _ hiD).trans (hagree _ hiD).symm

/-- **Ball points extend to `H(C, a)`.** Let `C` be a regular local chart of `L` and `a` a Gauss
tuple of radius `1` over `L` with `|a| ≤ 1`. Every ball point `π₀` of the base ring `D = R_{A[a]}`
extends uniquely to a ball point `π` of `H(C, a)` with the same coordinates `z` and bound `η`. -/
theorem IsBallPoint.existsUnique_extend_chartHensel (hC : IsRegularLocalChart L C)
    (ha : IsGaussTuple L a fun _ => 1) (ha1 : ∀ i, absVal (a i) ≤ 1) {η : ℝ≥0}
    (π₀ : (chartBaseRing C a).toSubring →+* Ω) (hπ₀ : IsBallPoint k _ C.z η π₀) :
    ∃! π : chartHenselSubring C a →+* Ω, IsBallPoint k _ C.z η π ∧
      ∀ f (hf : f ∈ chartBaseRing C a),
        π ⟨f, chartBaseRing_le_chartHenselSubring hf⟩ = π₀ ⟨f, hf⟩ :=
  existsUnique_extend_chartHensel_of_isIntegrallyClosed hC ha1
    (hC.isIntegrallyClosed_chartBaseRing ha ha1) π₀ hπ₀

/-- With no tuple adjoined, the base ring is the chart ring: `R_{A[∅]} = R`. -/
theorem chartBaseRing_nil : chartBaseRing C (![] : Fin 0 → Ω) = C.ring := by
  unfold chartBaseRing
  rw [Set.range_eq_empty, Set.union_empty, Algebra.adjoin_eq]
  rfl

/-- **Ball points of the chart ring extend to `H(C, ∅)`.** For a regular local chart `C`, every ball
point `π₀` of the chart ring `R` extends uniquely to a ball point `π` of the Hensel closure
`H(C, ∅)` of `R` with the same coordinates `z` and bound `η`. -/
theorem IsBallPoint.existsUnique_extend_chartHensel_nil (hC : IsRegularLocalChart L C) {η : ℝ≥0}
    (π₀ : C.ring.toSubring →+* Ω) (hπ₀ : IsBallPoint k _ C.z η π₀) :
    ∃! π : chartHenselSubring C (![] : Fin 0 → Ω) →+* Ω, IsBallPoint k _ C.z η π ∧
      ∀ f (hf : f ∈ C.ring), π ⟨f, mem_chartHenselSubring_of_mem_ring hf⟩ = π₀ ⟨f, hf⟩ := by
  have h := chartBaseRing_nil (C := C)
  have hle : (chartBaseRing C (![] : Fin 0 → Ω)).toSubring ≤ C.ring.toSubring := fun x hx => by
    rw [← h]; exact hx
  have hn : IsIntegrallyClosed (chartBaseRing C (![] : Fin 0 → Ω)).toSubring := by
    rw [h]; exact hC.isIntegrallyClosed_toSubring
  obtain ⟨π, ⟨hπ, hag⟩, huniq⟩ := existsUnique_extend_chartHensel_of_isIntegrallyClosed hC
    (fun i => Fin.elim0 i) hn (π₀.comp (Subring.inclusion hle)) (hπ₀.comp_inclusion hle)
  have hmem : ∀ f, f ∈ C.ring → f ∈ chartBaseRing C (![] : Fin 0 → Ω) := fun f hf => by
    rw [h]; exact hf
  refine ⟨π, ⟨hπ, fun f hf => hag f (hmem f hf)⟩, ?_⟩
  rintro π' ⟨hπ', hag'⟩
  exact huniq π' ⟨hπ', fun f hf => hag' f (hle hf)⟩

end Extend

end Singularity.Charts
