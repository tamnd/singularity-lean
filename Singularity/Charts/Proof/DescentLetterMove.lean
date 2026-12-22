/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentChart
import Singularity.Charts.Proof.BallPointExtend
import Singularity.Charts.Proof.BallPointHensel

/-!
# Letter moves through a centred point of `C₂`

The letter moves of the descent chart read a point of the ring of `C₁` through every point of
`C₂` that it induces. This file pins that point down when a centred point of the product chart
of `C₂` is at hand, and builds such a point from a ball point of `H(C, a)`.

## Main statements

* `Charts.Descent.isLetterMove_iff_mA`: given a centred point `πc` of the product chart of `C₂`
  that `π` induces through `ι`, a letter move of `π` is a point that agrees with `π` on `Z` and
  is, through `ι`, the extra letter move `mA` of the restriction of `πc`.
* `Charts.Descent.exists_centredPt_C₂_of_ballPoint`: a ball point of `H(C, a)` restricts to a
  centred point of the product chart of `C₂`, when each `|a j|` is `1`, the ring of `C₂` lies in
  that of `C` and the coordinates of `C₂` are monomials of `C`.

## The proofs

For the first, every point of the ring of `C₂` in `K` that `π` induces through `ι` is `πc` there,
since `ι` lands in the domain of `π` on that ring. So the lift in the letter move is taken at
`πc` alone, and the tower record identifies it with `mA` of the restriction of `πc`
(`Tower.TowerData.mA_eq`).

For the second, the product chart of `C₂` lies in that of `C`, which lies in `H(C, a)`. The ball
point restricts to a `k`-algebra map there, since it moves no element of `k`. It moves each
element by less than `1`, so it keeps the closed and the open unit discs. It keeps the absolute
value `1` of each `a j` (`IsBallPoint.absVal_map_of_absVal_eq_one`) and that of each monomial of
`C` (`IsBallPoint.absVal_map_of_isMonomial`), hence of each coordinate of `C₂`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA}

/-- **Letter moves through a centred point of `C₂`.** Let `πc` be a centred point of the
product chart of `C₂` that is `π ∘ ι` on `chartSub K C₂`, with `ι` landing in `S` there. Then
`π'` is a letter move of `π` exactly when it agrees with `π` on `Z` and is, through `ι`, the
move `mA` of the restriction of `πc` on `chartSub K C₁`. -/
theorem isLetterMove_iff_mA {ι : K → Ω} {Z : Set Ω} {S : Subring Ω} {π π' : S →+* Ω}
    (πc : ChartPt R.C₂ a) (hπc : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) πc)
    (hι : ∀ g : chartSub K R.C₂, ι g ∈ S)
    (hπι : ∀ (g : chartSub K R.C₂) (f : S), (f : Ω) = ι g →
      πc (chartPtIncl K R.C₂ a g) = π f)
    (l : Fin nA) {c : Ω} (hc : absVal c ≤ R.ρA) :
    IsLetterMove R l c ι Z π π' ↔ (∀ f : S, (f : Ω) ∈ Z → π' f = π f) ∧
      ∀ (g : chartSub K R.C₁) (f : S), (f : Ω) = ι g →
        π' f = R.mA l c (restrictChartPt πc (R.hA l).dom.ring_le) (chartPtIncl K R.C₁ a g) := by
  have hA := R.mA_eq πc hπc l c hc
  -- Name the composite, and rewrite both sides to the same form instead of unifying them.
  have hcomp : ∀ g : chartSub K R.C₂,
      ((πc : _ →+* Ω).comp (chartPtIncl K R.C₂ a)) g = πc (chartPtIncl K R.C₂ a g) :=
    fun _ => rfl
  refine and_congr_right fun _ => ⟨fun h g f hf => ?_, fun h π₂ hπ₂ g f hf => ?_⟩
  · have h1 := h ((πc : _ →+* Ω).comp (chartPtIncl K R.C₂ a))
      (fun g' f' hf' => (hcomp g').trans (hπι g' f' hf')) g f hf
    rw [h1, hA g, hcomp]
  · obtain rfl : π₂ = (πc : _ →+* Ω).comp (chartPtIncl K R.C₂ a) := RingHom.ext fun g' =>
      ((hπ₂ g' ⟨ι g', hι g'⟩ rfl).trans (hπι g' ⟨ι g', hι g'⟩ rfl).symm).trans (hcomp g').symm
    rw [h g f hf, hA g, hcomp]

/-- **A centred point of `C₂` from a ball point.** A ball point of `H(C, a)` is centred on the
product chart of `C₂`, when each `|a j|` is `1`, the ring of `C₂` lies in that of `C` and the
coordinates of `C₂` are monomials of `C`. -/
theorem exists_centredPt_C₂_of_ballPoint {L : IntermediateField k Ω} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (hC₂ : R.C₂.ring ≤ C.ring)
    (hmono₂ : ∀ i, IsMonomial C (R.C₂.z i)) (ha1 : ∀ j, absVal (a j) = 1)
    {σ : chartHenselSubring C a →+* Ω} (hσ : IsBallPoint k _ C.z 0 σ) :
    ∃ σ₂ : ChartPt R.C₂ a, IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) σ₂ ∧
      ∀ (f : (productChart R.C₂ a).ring) (x : chartHenselSubring C a), (x : Ω) = f →
        σ₂ f = σ x := by
  have hRS : C.ring.toSubring ≤ chartHenselSubring C a := fun _ hx =>
    mem_chartHenselSubring_of_mem_ring hx
  have hle : (productChart R.C₂ a).ring.toSubring ≤ chartHenselSubring C a := fun _ hx =>
    chartBaseRing_le_chartHenselSubring (productChart_ring_le hC₂ a hx)
  -- Work with `σ` on the subring of the product chart, so that no ring map is composed.
  let φ : (productChart R.C₂ a).ring.toSubring →+* Ω := σ.comp (Subring.inclusion hle)
  have hm : ∀ c : k, algebraMap k Ω c ∈ chartHenselSubring C a := fun c =>
    hle ((productChart R.C₂ a).ring.algebraMap_mem c)
  have hcomm : ∀ c : k, φ (algebraMap k (productChart R.C₂ a).ring c) = algebraMap k Ω c :=
    fun c => sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm (hσ.ground c (hm c)) zero_le))
  let σ₂ : ChartPt R.C₂ a := { φ with commutes' := hcomm }
  have hσ₂ : ∀ f : (productChart R.C₂ a).ring, σ₂ f = σ ⟨f, hle f.2⟩ := fun _ => rfl
  have hnear : ∀ f : (productChart R.C₂ a).ring, absVal (σ₂ f - (f : Ω)) < 1 := fun f => by
    rw [hσ₂]
    exact hσ.near ⟨f, hle f.2⟩
  refine ⟨σ₂, ⟨fun f hf => ?_, fun f hf => ?_, ?_⟩, fun f x hx => ?_⟩
  · rw [← sub_add_cancel (σ₂ f) (f : Ω)]
    exact Valuation.map_add_le _ (hnear f).le hf
  · rw [← sub_add_cancel (σ₂ f) (f : Ω)]
    exact Valuation.map_add_lt _ (hnear f) hf
  · rintro (i | j)
    · have hmi : IsMonomial C ((ptTuple R.mono.2.1.toIsRegularLocalChart a (Sum.inl i) :
          (productChart R.C₂ a).ring) : Ω) := by
        rw [coe_ptTuple_inl]; exact hmono₂ i
      rw [hσ₂]
      exact hσ.absVal_map_of_isMonomial hC hRS hmi
    · have ht : absVal ((ptTuple R.mono.2.1.toIsRegularLocalChart a (Sum.inr j) :
          (productChart R.C₂ a).ring) : Ω) = 1 := by
        rw [coe_ptTuple_inr]; exact ha1 j
      rw [hσ₂]
      exact (hσ.absVal_map_of_absVal_eq_one (f := ⟨_, hle (ptTuple _ a (Sum.inr j)).2⟩) ht).trans
        ht.symm
  · rw [hσ₂]
    exact congrArg σ (Subtype.ext hx.symm)

end Descent

end

end Singularity.Charts
