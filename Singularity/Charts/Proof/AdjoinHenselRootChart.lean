/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussFlow
import Singularity.Charts.MonomialChart
import Singularity.Charts.Proof.Bridges
import Singularity.Charts.Proof.Presentable
import Singularity.Monomialization.Chart.EtaleAscent

/-!
# The chart of an adjoined Hensel root

Item L5-4b (part B) of the descent `Θ5` in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Let `C` be a chart with affine model `A`, `a` a tuple, and `R₀` the local ring of `k[A ∪ a]` at its centre. Let `Ca` be a monomial chart of `L(a)` with ring `R₀` whose coordinates `z` and `y` contain those of `C`. Let `θ` be a Hensel root over `R₀`: a root of a monic `P` over `R₀` with `|P'(θ)| = 1` and `|θ - θ₀| < 1` for some `θ₀ ∈ R₀`. Then there is a monomial chart `Ĉ` of `L(a, θ)` whose ring contains the local ring of `k[A ∪ a ∪ {θ}]`, with `H(Ĉ) = H(C, a)` and the same coordinates `z` and `y` as `C`.

## Main results

* `Charts.exists_isMonomialChart_adjoin_henselRoot_of_chart`: the chart `Ĉ`.

## The proof

Put `Z = θ - θ₀` and `H(X) = P(X + θ₀)`. The coefficients of `H` lie in `R₀`, `H(Z) = 0` and `|Z| < 1`. The values `P(θ₀)` and `P'(θ₀)` are within `< 1` of `P(θ) = 0` and of `P'(θ)`, so `|H(0)| < 1` and `|H'(0)| = 1`: `H` is a unit Hensel datum over `R₀` with root `Z`. Étale ascent (`isMonomialChart_rootChart`, Proposition 13.3.4(a)) makes `Ĉ = rootChart Ca Z`, the chart `Ca` with model `B[Z]`, a monomial chart of `L(a)(Z) = L(a, θ)` with the coordinates of `Ca`. Its ring contains `R₀` and `Z`, hence `θ = Z + θ₀`. Its model lies in `Hens(R₀)`, since `θ` is a Hensel root over `R₀`, so `Hens(R_Ĉ) = Hens(R₀) = H(C, a)` (`hensClosure_eq_of_le` and `chartHensel_eq_hensClosure_localRing`).

## The choices

The chart `Ca` of `L(a)` is a hypothesis, so that this step does not depend on how that chart is built. Its coordinates enter only through an equivalence of the `z` and an embedding of the `y`, which pass unchanged to `Ĉ`. No hypothesis on `C` is needed, since `Ca` carries the bounds `|f| ≤ 1` on `R₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

/-- **The chart of an adjoined Hensel root** (item L5-4b, part B). Let `C` be a chart with affine model `A`, `R₀` the local ring of `k[A ∪ a]` at its centre, and `Ca` a monomial chart of `L(a)` with ring `R₀` whose coordinates `z` and `y` contain those of `C`. Let `θ` be a root of a monic `P` over `R₀` with `|P'(θ)| = 1` and `|θ - θ₀| < 1` for some `θ₀ ∈ R₀`. Then some monomial chart `Ĉ` of `L(a, θ)` has a ring containing the local ring of `k[A ∪ a ∪ {θ}]`, satisfies `H(Ĉ) = H(C, a)`, and has the coordinates `z` and `y` of `C`. -/
theorem exists_isMonomialChart_adjoin_henselRoot_of_chart {Ca : Chart k κ}
    (hCa : IsMonomialChart (adjoinTuple L a) Ca)
    (hring : Ca.ring =
      localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)))
    (hz : ∃ e : Fin C.r ≃ Fin Ca.r, ∀ i, Ca.z (e i) = C.z i)
    (hy : ∃ ι : Fin C.c ↪ Fin Ca.c, ∀ j, Ca.y (ι j) = C.y j)
    {P : Polynomial (HahnSeries ℝ κ)} {θ θ₀ : HahnSeries ℝ κ} (hPm : P.Monic)
    (hP : ∀ i, P.coeff i ∈
      localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)))
    (hPθ : P.eval θ = 0) (hP' : absVal (P.derivative.eval θ) = 1)
    (hθ₀ : θ₀ ∈ localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)))
    (hθθ₀ : absVal (θ - θ₀) < 1) :
    ∃ Ĉ : Chart k κ,
      IsMonomialChart (adjoinTuple L (Fin.snoc (α := fun _ => HahnSeries ℝ κ) a θ)) Ĉ ∧
      localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a ∪ {θ})) ≤
        Ĉ.ring ∧
      chartHensel Ĉ ![] = chartHensel C a ∧
      (∃ e : Fin C.r ≃ Fin Ĉ.r, ∀ i, Ĉ.z (e i) = C.z i) ∧
      (∃ ι : Fin C.c ↪ Fin Ĉ.c, ∀ j, Ĉ.y (ι j) = C.y j) := by
  have hPC : ∀ i, P.coeff i ∈ Ca.ring := fun i => by rw [hring]; exact hP i
  have hθ₀C : θ₀ ∈ Ca.ring := by rw [hring]; exact hθ₀
  have h1 : ∀ x ∈ Ca.ring, absVal x ≤ 1 := fun x hx => hCa.model.absVal_le_one hx
  have hθ₀1 := h1 θ₀ hθ₀C
  have hθ1 : absVal θ ≤ 1 := by
    rw [show θ = (θ - θ₀) + θ₀ by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hθθ₀.le hθ₀1)
  -- `P` lifts to a polynomial `P₀` over `R₀`.
  let T : Subring Ω := Ca.ring.toSubring
  obtain ⟨P₀, hP₀⟩ : P ∈ Polynomial.lifts T.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, hPC n⟩, rfl⟩
  have hP₀' : P₀.map T.subtype = P := hP₀
  have hP'C : ∀ i, P.derivative.coeff i ∈ Ca.ring := fun i => by
    rw [← hP₀', derivative_map, coeff_map]
    exact (P₀.derivative.coeff i).2
  -- The unit Hensel datum `H(X) = P(X + θ₀)` with root `Z = θ - θ₀`.
  set Z := θ - θ₀ with hZ
  set H := P.comp (X + Polynomial.C θ₀) with hHdef
  have hH : H = (P₀.comp (X + Polynomial.C ⟨θ₀, hθ₀C⟩)).map T.subtype := by
    rw [Polynomial.map_comp, hP₀', Polynomial.map_add, map_X, map_C]
    rfl
  have hH0 : H.eval 0 = P.eval θ₀ := by
    rw [hHdef, eval_comp, eval_add, eval_X, eval_C, zero_add]
  have hH'0 : H.derivative.eval 0 = P.derivative.eval θ₀ := by
    rw [hHdef, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
      eval_comp, eval_add, eval_X, eval_C, zero_add]
  have hPθ₀ : absVal (P.eval θ₀) < 1 := by
    have h := absVal_eval_sub_eval_lt (fun i => h1 _ (hPC i)) hθ1 hθ₀1 hθθ₀
    rwa [hPθ, zero_sub, Valuation.map_neg] at h
  have hP'θ₀ : absVal (P.derivative.eval θ₀) = 1 := by
    have h := absVal_eval_sub_eval_lt (fun i => h1 _ (hP'C i)) hθ₀1 hθ1
      (by rwa [Valuation.map_sub_swap])
    rw [← hP'] at h ⊢
    exact Valuation.map_eq_of_sub_lt _ h
  have hdatum : IsUnitHenselDatumRoot Ca.ring H Z := by
    refine ⟨⟨fun i => ?_, by rw [hH0]; exact hPθ₀, by rw [hH'0]; exact hP'θ₀⟩, ?_, hθθ₀⟩
    · rw [hH, coeff_map]
      exact (_ : T).2
    · rw [hHdef, eval_comp, eval_add, eval_X, eval_C, hZ, sub_add_cancel, hPθ]
  obtain ⟨hĈ, -⟩ := isMonomialChart_rootChart hCa hdatum
  -- The field `L(a)(Z)` is `L(a, θ)`.
  have hθ₀K : θ₀ ∈ adjoinTuple L a := hCa.model.localRing_subset hθ₀C
  have hfield : adjoinOne (adjoinTuple L a) Z =
      adjoinTuple L (Fin.snoc (α := fun _ => HahnSeries ℝ κ) a θ) := by
    rw [adjoinTuple_snoc]
    refine le_antisymm (adjoinOne_le (le_adjoinOne _ _) ?_) (adjoinOne_le (le_adjoinOne _ _) ?_)
    · exact sub_mem mem_adjoinOne_self (le_adjoinOne _ _ hθ₀K)
    · rw [show θ = Z + θ₀ by rw [hZ, sub_add_cancel]]
      exact add_mem mem_adjoinOne_self (le_adjoinOne _ _ hθ₀K)
  -- The ring of `Ĉ` contains `R₀` and `θ`.
  have hCaĈ : Ca.ring ≤ (rootChart Ca Z).ring :=
    localRing_mono fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hZĈ : Z ∈ (rootChart Ca Z).ring :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hR₀Ĉ : localRing (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a)) ≤
      (rootChart Ca Z).ring := by
    rw [← hring]
    exact hCaĈ
  -- The model of `Ĉ` lies in `Hens(R₀)`.
  set R₀ := localRing (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a)) with hR₀
  have hHc := isHenselClosed_hensClosure R₀.toSubring
  have hθH : θ ∈ hensClosure R₀.toSubring :=
    hHc.2 P hPm (fun i => le_hensClosure _ (hP i)) θ hPθ hP'
      ⟨θ₀, le_hensClosure _ hθ₀, hθθ₀⟩
  have hmodel : ((rootChart Ca Z).model : Set Ω) ⊆ hensClosure R₀.toSubring := by
    intro x hx
    have hx' : x ∈ (Algebra.adjoin k (insert Z (Ca.model : Set Ω))).toSubring := hx
    rw [Algebra.adjoin_eq_ring_closure] at hx'
    refine (Subring.closure_le.2 (Set.union_subset ?_ ?_)) hx'
    · rintro _ ⟨c, rfl⟩
      exact le_hensClosure _ (R₀.algebraMap_mem c)
    · intro y hy
      rcases Set.mem_insert_iff.1 hy with hy | hy
      · rw [hy]
        exact sub_mem hθH (le_hensClosure _ hθ₀)
      · have : y ∈ Ca.ring := mem_localRing_of_mem hy
        rw [hring] at this
        exact le_hensClosure _ this
  refine ⟨rootChart Ca Z, hfield ▸ hĈ, ?_, ?_, hz, hy⟩
  · refine localRing_le_localRing (Algebra.adjoin_le ?_)
    intro x hx
    rcases hx with (hx | ⟨i, rfl⟩) | hx
    · exact hR₀Ĉ (mem_localRing_of_mem (Algebra.subset_adjoin (Or.inl hx)))
    · exact hR₀Ĉ (mem_localRing_of_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
    · rw [Set.mem_singleton_iff.1 hx, show θ = Z + θ₀ by rw [hZ, sub_add_cancel]]
      exact add_mem hZĈ (hR₀Ĉ hθ₀)
  · rw [chartHensel_eq_hensClosure_localRing, chartHensel_eq_hensClosure_localRing,
      Set.range_eq_empty, Set.union_empty, Algebra.adjoin_eq]
    rw [hensClosure_eq_of_le (D := R₀.toSubring) (fun x hx => hR₀Ĉ hx)
      ((isHenselClosed_hensClosure _).localRing_subset hmodel)]

end Singularity.Charts
