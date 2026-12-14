/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.ResidueField
import Singularity.Monomialization.Abhyankar.Tower
import Singularity.Monomialization.Chart.Trivial

/-!
# Kuhlmann's generalized stability theorem

Theorem 13.4.3 of Volume 10 of the handbook, Kuhlmann's generalized stability theorem [Kuh10, Theorem 1.1], for subfields of `Ω`, and the special case that the book derives from it.

A subfield `F` of `Ω` is defectless (Definition 4.4.2) when every finite extension `L` of its henselization `F^h` inside `Ω` has `[L : F^h] = e(L/F^h) f(L/F^h)`, with the ramification index `e` the index of the value groups and the inertia degree `f` the degree of the residue fields (`IsDefectlessIn`). The theorem is cited, so it enters as the named input `GeneralizedStability`: if `F` is defectless and `K/F` is finitely generated without transcendence defect, then `K` is defectless.

The main line does not use this file's results: Corollary 13.4.4 uses Theorem 13.4.3 only to show that the henselization of `κ₀(x₁, …, x_r)` has no proper finite immediate extension in `Ω`, and that case is proved without it (`mem_henselizationIn_gaussTower` of `Abhyankar/Defectless.lean`). The statement and the book's derivation of the special case stay here.

The special case is proved from it. A trivially valued subfield `F` is defectless, since every finite extension of `F^h` is trivially valued, with `e = 1` and `f = [L : F^h]` (`isDefectlessIn_of_trivial`). For `x₁, …, x_r` with `ℤ`-independent orders, the field `F(x₁, …, x_r)` over `F` has transcendence degree `r`, rational rank `r` over the value group `0` of `F`, and the residue field of `F`, so it has no transcendence defect and is defectless (`isDefectlessIn_gaussTower`).

## Main definitions

* `IsDefectlessIn F`: Definition 4.4.2, the subfield `F` of `Ω` is defectless.
* `GeneralizedStability k κ`: Theorem 13.4.3, Kuhlmann's generalized stability theorem, a cited statement that the main line no longer takes as an input.

## Main results

* `isDefectlessIn_of_trivial`: a trivially valued subfield of `Ω` is defectless.
* `isDefectlessIn_gaussTower`: the special case of Theorem 13.4.3, `F(x₁, …, x_r)` is defectless for `F` trivially valued and the orders of the `x_i` independent over `ℤ`.
-/

open Cardinal Submodule

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F K : IntermediateField k (HahnSeries ℝ κ)}

/-- For subfields `F ⊆ K` of `Ω`, `|F^×| ⊆ |K^×|`. -/
theorem valueGroup_mono (h : F ≤ K) : valueGroup F ≤ valueGroup K :=
  fun _ ⟨f, hf, hf0, hr⟩ => ⟨f, h hf, hf0, hr⟩

/-- For subfields `F ⊆ K` of `Ω`, `κ_F ⊆ κ_K`. -/
theorem residueField_mono (h : F ≤ K) : residueField F ≤ residueField K :=
  fun _ ⟨f, ⟨hf, hf1⟩, hr⟩ => ⟨f, ⟨h hf, hf1⟩, hr⟩

/-- The elements of `F^h` are algebraic over `F`. -/
theorem isAlgebraic_of_mem_henselizationIn {f : HahnSeries ℝ κ} (hf : f ∈ henselizationIn F) :
    IsAlgebraic F f :=
  not_not.1 fun h => not_mem_henselizationIn h hf

/-- A trivially valued subfield has value group `0`. -/
theorem valueGroup_eq_bot_of_trivial (hF : ∀ c ∈ F, c ≠ 0 → absVal c = 1) : valueGroup F = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ ⟨c, hc, hc0, h⟩ =>
    h ▸ order_eq_zero_of_absVal_eq_one (hF c hc hc0)

/-- Over a trivially valued subfield `F`, a non-zero element of `Ω` algebraic over `F` has absolute value `1`. -/
theorem absVal_eq_one_of_isAlgebraic_of_trivial (hF : ∀ c ∈ F, c ≠ 0 → absVal c = 1)
    {f : HahnSeries ℝ κ} (hf : f ≠ 0) (ha : IsAlgebraic F f) : absVal f = 1 := by
  have h := order_mem_span_of_isAlgebraic hf ha
  rw [valueGroup_eq_bot_of_trivial hF, AddSubgroup.coe_bot, span_zero_singleton, mem_bot] at h
  rw [absVal_of_ne_zero hf, h]
  simp

/-- **Definition 4.4.2**, for subfields of `Ω`: the subfield `F` is defectless when every finite extension `L` of its henselization `F^h` in `Ω` has `[L : F^h] = e(L/F^h) f(L/F^h)`. Here `e` is the index of the value group of `F^h` in that of `L`, and `f` is the degree of the residue field of `L` over that of `F^h`. -/
def IsDefectlessIn (F : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  ∀ L : IntermediateField k (HahnSeries ℝ κ), henselizationIn F ≤ L →
    (henselizationIn F).relfinrank L ≠ 0 →
    (henselizationIn F).relfinrank L = (valueGroup (henselizationIn F)).relIndex (valueGroup L) *
      (residueField (henselizationIn F)).relfinrank (residueField L)

variable (k κ) in
/-- **Theorem 13.4.3**, Kuhlmann's generalized stability theorem, Appendix A.4.17 of Volume 10 of the handbook [Kuh10, Theorem 1.1], for subfields of `Ω`. Let `F` be a defectless subfield of `Ω` and `K ⊇ F` a subfield finitely generated over `F`, without transcendence defect: `trdeg_F K = dim_ℚ((|K^×|/|F^×|) ⊗ ℚ) + trdeg_{κ_F} κ_K`. Then `K` is defectless. The group `(|K^×|/|F^×|) ⊗ ℚ` is the quotient of the `ℚ`-span of `|K^×|` by that of `|F^×|`. -/
def GeneralizedStability : Prop :=
  ∀ (F K : IntermediateField k (HahnSeries ℝ κ)) (hFK : F ≤ K),
    (IntermediateField.extendScalars hFK).FG → IsDefectlessIn F →
    Algebra.trdeg F (IntermediateField.extendScalars hFK) =
      lift.{u} (Module.rank ℚ (span ℚ (valueGroup K : Set ℝ) ⧸
        (span ℚ (valueGroup F : Set ℝ)).comap (span ℚ (valueGroup K : Set ℝ)).subtype)) +
      Algebra.trdeg (residueField F) (IntermediateField.extendScalars (residueField_mono hFK)) →
    IsDefectlessIn K

/-- A trivially valued subfield `F` of `Ω` is defectless: a finite extension `L` of `F^h` is trivially valued, so `e(L/F^h) = 1` and the residue map identifies `L/F^h` with the extension of residue fields. -/
theorem isDefectlessIn_of_trivial (hF : ∀ c ∈ F, c ≠ 0 → absVal c = 1) : IsDefectlessIn F := by
  set H := henselizationIn F
  have hH (c : HahnSeries ℝ κ) (hc : c ∈ H) (hc0 : c ≠ 0) : absVal c = 1 :=
    absVal_eq_one_of_isAlgebraic_of_trivial hF hc0 (isAlgebraic_of_mem_henselizationIn hc)
  intro L hHL hfin
  rw [IntermediateField.relfinrank_eq_finrank_of_le hHL] at hfin
  have : FiniteDimensional H (IntermediateField.extendScalars hHL) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  have hL (c : HahnSeries ℝ κ) (hc : c ∈ L) (hc0 : c ≠ 0) : absVal c = 1 :=
    absVal_eq_one_of_isAlgebraic_of_trivial hH hc0 (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : IntermediateField.extendScalars hHL)))
  rw [valueGroup_eq_bot_of_trivial hH, valueGroup_eq_bot_of_trivial hL, AddSubgroup.relIndex_self, one_mul]
  -- The residue map `φ : L → κ` carries each `E ⊆ L` onto the residue field of `E`.
  set φ := residueAlgHom hL
  have hmap {E : IntermediateField k (HahnSeries ℝ κ)} (hE : E ≤ L) :
      (E.comap L.val).map φ = residueField E := by
    ext y
    simp only [IntermediateField.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact mem_residueField_iff.2
        ⟨f, ⟨hf, absVal_le_one_of_trivial hL f.2⟩, (residueAlgHom_apply hL f).symm⟩
    · rintro ⟨f, ⟨hf, -⟩, rfl⟩
      exact ⟨⟨f, hE hf⟩, hf, residueAlgHom_apply hL _⟩
  rw [← hmap hHL, ← hmap le_rfl, IntermediateField.relfinrank_map_map,
    IntermediateField.relfinrank_comap_comap_eq_relfinrank_of_le _ _ _
      (IntermediateField.fieldRange_val L).ge]

/-- **Theorem 13.4.3**, the special case. Let `F ⊆ Ω` be trivially valued and `x₁, …, x_r ∈ Ω` with orders independent over `ℤ`. Then `F(x₁, …, x_r)` is defectless. By the generalized stability theorem, since `F` is defectless and `F(x)/F` has transcendence degree `r`, rational rank `r` over the value group `0` of `F`, and the residue field of `F`: there is no transcendence defect. -/
theorem isDefectlessIn_gaussTower (hS : GeneralizedStability k κ)
    (hF : ∀ c ∈ F, c ≠ 0 → absVal c = 1) {x : ℕ → HahnSeries ℝ κ} {r : ℕ}
    (hx : LinearIndependent ℤ fun i : Fin r => (x i).order) :
    IsDefectlessIn (gaussTower F x r) := by
  set K₀ := gaussTower F x r
  have hFK : F ≤ K₀ := le_gaussTower r
  set G := IntermediateField.extendScalars hFK
  set S := Set.range fun i : Fin r => x i
  have hx0 (i : Fin r) : x i ≠ 0 := ne_zero_of_linearIndependent_order hx i.2
  -- `F(x)` over `F` is generated by `x`.
  have hG : IntermediateField.adjoin F S = G := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) fun f hf => ?_
    · rintro _ ⟨i, rfl⟩
      exact mem_gaussTower i.2
    · refine gaussTower_le (E := (IntermediateField.adjoin F S).restrictScalars k)
        (fun c hc => (IntermediateField.adjoin F S).algebraMap_mem ⟨c, hc⟩)
        (fun i hi => IntermediateField.subset_adjoin F S ⟨⟨i, hi⟩, rfl⟩) hf
  -- The transcendence degree of `F(x)/F` is `r`.
  have htr : Algebra.trdeg F G = r := by
    set v : Fin r → G := fun i => ⟨x i, mem_gaussTower i.2⟩
    have hv : AlgebraicIndependent F v := AlgebraicIndependent.of_comp G.val
      (algebraicIndependent_of_linearIndependent_order (R := F) (fun c hc => hF c c.2
        (by simpa using hc)) hx0 hx)
    have htop (y : G) : y ∈ IntermediateField.adjoin F (Set.range v) := by
      have hy : (y : HahnSeries ℝ κ) ∈ (IntermediateField.adjoin F (Set.range v)).map G.val := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]
        exact hG.ge y.2
      obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
      rwa [Subtype.val_injective hzy] at hz
    have hb : IsTranscendenceBasis F v :=
      hv.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1
        ⟨fun y => isAlgebraic_algebraMap (⟨y, htop y⟩ : IntermediateField.adjoin F (Set.range v))⟩)
    simpa using hb.lift_cardinalMk_eq_trdeg.symm
  -- The `ℚ`-span of the value group of `F(x)` has dimension `r`, and that of `F` is `0`.
  have hspan : span ℚ (valueGroup K₀ : Set ℝ) = span ℚ (Set.range fun i : Fin r => (x i).order) := by
    refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
    · rintro _ ⟨f, hf, hf0, rfl⟩
      have h := order_mem_span_gaussTower hF hx le_rfl hf hf0
      rw [← Fin.range_val, ← Set.range_comp] at h
      exact span_le_restrictScalars (S := ℚ) ℤ _ h
    · rintro _ ⟨i, rfl⟩
      exact subset_span ⟨x i, mem_gaussTower i.2, hx0 i, rfl⟩
  have hq := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hx
  have hrank : Module.rank ℚ (span ℚ (valueGroup K₀ : Set ℝ) ⧸
      (span ℚ (valueGroup F : Set ℝ)).comap (span ℚ (valueGroup K₀ : Set ℝ)).subtype) = r := by
    rw [(quotEquivOfEqBot _ (by rw [valueGroup_eq_bot_of_trivial hF, AddSubgroup.coe_bot,
      span_zero_singleton, comap_bot, ker_subtype])).rank_eq, hspan,
      rank_span hq, mk_range_eq _ hq.injective, mk_fin]
  -- The residues of `F(x)` are residues of `F`.
  have hres : Algebra.trdeg (residueField F)
      (IntermediateField.extendScalars (residueField_mono hFK)) = 0 := by
    refine trdeg_eq_zero_iff.2 ⟨fun y => ?_⟩
    obtain ⟨f, ⟨hf, hf1⟩, hfy⟩ :=
      mem_residueField_iff.1 ((IntermediateField.mem_extendScalars _).1 y.2)
    have hy : (y : κ) ∈ residueField F := by
      rw [← hfy, ← IntermediateField.adjoin_self k (residueField F)]
      exact residue_mem_gaussTower hF hx le_rfl hf hf1
    rw [show y = algebraMap (residueField F) _ ⟨y, hy⟩ from Subtype.ext rfl]
    exact isAlgebraic_algebraMap _
  have hfg : G.FG := by
    rw [← hG]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  exact hS F K₀ hFK hfg (isDefectlessIn_of_trivial hF) (by rw [htr, hrank, hres]; simp)

end Singularity.Monomialization
