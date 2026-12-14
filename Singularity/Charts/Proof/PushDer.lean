/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DerivationClosure
import Singularity.Charts.Proof.GaussDer
import Singularity.Charts.Proof.HenselRootLift
import Singularity.Charts.Proof.LogJacPoint
import Singularity.Charts.Proof.PushJacobian
import Singularity.Charts.Proof.SeriesSum
import Singularity.Monomialization.Main.ClosureExtension

/-!
# Derivations for a pushed embedding

Let `Q : K(u) → Ω` have the series shape `Charts.IsPushSeries` over `F = K(w)`, with the tuple
`(u, σ)` Gauss over `F`. On the closure `E` of `F(u, σ)` the log-dual derivations of a monomial
chart of `K` extend, killing `w`, `u` and `σ`, with the bound `|D x| λ ≤ |x|`, `λ = logJacInf`.

## Main results

* `Charts.IsPushSeries.mem_limitClosure`: the values of `P₀` lie in the closure of `F`, and the
  values of `Q` on `K` in the closure of `F(u, σ)`.
* `Charts.IsPushSeries.fieldRange_le`: `Q(K(u))` lies in the closure of `F(u, σ)`.
* `Charts.IsPushSeries.exists_derivation`: a bounded derivation of `F` extends to the closure of
  `F(u, σ)` with prescribed values on `(u, σ)`.
* `Charts.IsPushSeries.exists_logDual_extension`: the extension of a log-dual derivation of `K`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Push

variable {K F : IntermediateField k (HahnSeries ℝ κ)} {C₁ C₃ : Chart k κ} {u : HahnSeries ℝ κ}
  {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ} {e : ℕ} {σ : Fin e → HahnSeries ℝ κ}
  {r t θ : ℝ≥0} {P₀ : K →ₐ[k] HahnSeries ℝ κ}

/-- On `K`, the values of `P₀` lie in the closure of `F` and those of `Q` in the closure of
`F(u, σ)`: each `f ∈ K` is a quotient of elements of the affine model of `C₁`, on which the
series of `Charts.IsPushSeries` sums. -/
theorem IsPushSeries.mem_limitClosure (hPS : IsPushSeries K F C₃ u Q σ r t θ P₀)
    (hC₁ : IsRegularLocalChart K C₁) (hC₁₃ : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring) (f : K) :
    P₀ f ∈ limitClosure F ∧
      Q (toAdjoinParam K u f) ∈ limitClosure (adjoinTuple F (Fin.cons u σ)) := by
  have hFE := limitClosure_mono (le_adjoinTuple F (Fin.cons u σ : Fin (e + 1) → _))
  have key : ∀ x (hx : x ∈ C₁.model), P₀ ⟨x, hC₁.model.2.1 hx⟩ ∈ limitClosure F ∧
      Q (toAdjoinParam K u ⟨x, hC₁.model.2.1 hx⟩) ∈
        limitClosure (adjoinTuple F (Fin.cons u σ)) := fun x hx => by
    obtain ⟨c, hc, -, -, hc0, hQ⟩ :=
      hPS.series ⟨x, hC₁.model.2.1 hx⟩ (hC₁₃ (mem_localRing_of_mem hx))
    refine ⟨hc0 ▸ hc 0, IsSeriesSum.mem_limitClosure (σ := σ) hQ (fun n => hFE (hc n))
      fun i => le_limitClosure _ ?_⟩
    simpa using mem_adjoinTuple F (Fin.cons u σ : Fin (e + 1) → _) i.succ
  obtain ⟨a, ha, b, hb, -, hf⟩ := hC₁.model.2.2.1 f f.2
  have hf' : f = ⟨a, hC₁.model.2.1 ha⟩ / ⟨b, hC₁.model.2.1 hb⟩ := Subtype.ext (by simp [hf])
  have hQf : toAdjoinParam K u f =
      toAdjoinParam K u ⟨a, hC₁.model.2.1 ha⟩ / toAdjoinParam K u ⟨b, hC₁.model.2.1 hb⟩ :=
    Subtype.ext (by simp [toAdjoinParam, hf])
  rw [hQf, map_div₀, hf', map_div₀]
  exact ⟨div_mem (key a ha).1 (key b hb).1, div_mem (key a ha).2 (key b hb).2⟩

/-- `Q(K(u))` lies in the closure of `F(u, σ)`. -/
theorem IsPushSeries.fieldRange_le (hPS : IsPushSeries K F C₃ u Q σ r t θ P₀)
    (hC₁ : IsRegularLocalChart K C₁) (hC₁₃ : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (hQu : Q (adjoinParam K u) = u) :
    Q.fieldRange ≤ limitClosure (adjoinTuple F (Fin.cons u σ)) := by
  refine fieldRange_le_of_forall_mem (S := (K : Set (HahnSeries ℝ κ)) ∪ Set.range ![u]) Q
    fun a ha => ?_
  rcases ha with ha | ⟨i, hi⟩
  · exact (hPS.mem_limitClosure hC₁ hC₁₃ ⟨a, ha⟩).2
  · have : a = adjoinParam K u := Subtype.ext (by simpa [adjoinParam] using hi.symm)
    rw [this]
    convert le_limitClosure _ (by simpa using mem_adjoinTuple F (Fin.cons u σ : Fin (e + 1) → _) 0)
      using 1

/-- A derivation `D` of `F` with `|D g| c ≤ |g|`, `c > 0`, extends to the closure of `F(u, σ)`
with the same bound and with the values `(u, σ)_i s_i` on `(u, σ)`, for `|s_i| c ≤ 1`. If `D` maps
`F` into `F`, the extension maps the closure of `F` into itself. -/
theorem IsPushSeries.exists_derivation (hPS : IsPushSeries K F C₃ u Q σ r t θ P₀)
    (D : Derivation k F (HahnSeries ℝ κ)) {c : ℝ≥0} (hc : 0 < c)
    (hD : ∀ g : F, absVal (D g) * c ≤ absVal (g : HahnSeries ℝ κ))
    (s : Fin (e + 1) → HahnSeries ℝ κ) (hs : ∀ i, absVal (s i) * c ≤ 1) :
    ∃ D' : Derivation k (limitClosure (adjoinTuple F (Fin.cons u σ))) (HahnSeries ℝ κ),
      (∀ (g : limitClosure (adjoinTuple F (Fin.cons u σ))) (f : F), (g : HahnSeries ℝ κ) = f →
        D' g = D f) ∧
      (∀ (g : limitClosure (adjoinTuple F (Fin.cons u σ))) i,
        (g : HahnSeries ℝ κ) = (Fin.cons u σ : Fin (e + 1) → HahnSeries ℝ κ) i →
          D' g = (Fin.cons u σ : Fin (e + 1) → HahnSeries ℝ κ) i * s i) ∧
      (∀ g, absVal (D' g) * c ≤ absVal (g : HahnSeries ℝ κ)) ∧
      ((∀ f : F, D f ∈ F) → ∀ g : limitClosure (adjoinTuple F (Fin.cons u σ)),
        (g : HahnSeries ℝ κ) ∈ limitClosure F → D' g ∈ limitClosure F) := by
  have hpos : ∀ i, 0 < (Fin.cons r fun _ => t : Fin (e + 1) → ℝ≥0) i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hPS.r_pos, hPS.t_pos]
  obtain ⟨D₁, hD₁F, hD₁a, hD₁⟩ := exists_derivation_adjoinTuple hPS.gauss hpos D hD s hs
  obtain ⟨D', hD'₁, hD'⟩ := Monomialization.exists_derivation_extension_of_approx
    (le_limitClosure _) (limitClosure_dense _) (B := c⁻¹) fun g => by
      rw [le_inv_mul_iff₀ hc, mul_comm]; exact hD₁ g
  have hb : ∀ g : limitClosure (adjoinTuple F (Fin.cons u σ)),
      absVal (D' g) * c ≤ absVal (g : HahnSeries ℝ κ) := fun g => by
    rw [mul_comm, ← le_inv_mul_iff₀ hc]; exact hD' g
  have hF : ∀ (g : limitClosure (adjoinTuple F (Fin.cons u σ))) (f : F),
      (g : HahnSeries ℝ κ) = f → D' g = D f := fun g f h => by
    rw [show g = IntermediateField.inclusion (le_limitClosure _) (inclAdjoinTuple F _ f) from
      Subtype.ext h, hD'₁, hD₁F]
  refine ⟨D', hF, fun g i h => ?_, hb, fun hDF g hg => Charts.mem_limitClosure.2 fun ε hε => ?_⟩
  · rw [show g = IntermediateField.inclusion (le_limitClosure _) (genAdjoinTuple F _ i) from
      Subtype.ext h, hD'₁, hD₁a]
  · obtain ⟨f, hf, hgf⟩ := Charts.mem_limitClosure.1 hg (ε * c) (mul_pos hε hc)
    have hfE := le_limitClosure _ (le_adjoinTuple F (Fin.cons u σ : Fin (e + 1) → _) hf)
    refine ⟨D ⟨f, hf⟩, hDF _, ?_⟩
    rw [← hF ⟨f, hfE⟩ ⟨f, hf⟩ rfl, ← map_sub]
    exact lt_of_mul_lt_mul_right ((hb _).trans_lt hgf) zero_le

/-- The log-dual derivation `d_a` of a monomial chart `C` of `K` with `θ < λ = logJacInf K C`
extends to the closure of `F(u, σ)`, `F = K(w)`, killing `u` and `σ`, with `|D x| λ ≤ |x|` and
mapping the closure of `F` into itself. -/
theorem IsPushSeries.exists_logDual_extension {N : ℕ} {w : Fin N → HahnSeries ℝ κ}
    {ρ : Fin N → ℝ≥0} (hPS : IsPushSeries K (adjoinTuple K w) C₃ u Q σ r t θ P₀)
    (hLM : HasLM K) (hw : IsGaussTuple K w ρ) (hρ : ∀ i, 0 < ρ i) {C : Chart k κ}
    (hC : IsMonomialChart K C) (hθ : θ < Bridge.logJacInf K C) (a : C.Idx) :
    ∃ D : Derivation k (limitClosure (adjoinTuple (adjoinTuple K w) (Fin.cons u σ)))
        (HahnSeries ℝ κ),
      (∀ (g : limitClosure (adjoinTuple (adjoinTuple K w) (Fin.cons u σ))) (f : K),
        (g : HahnSeries ℝ κ) = f → D g = logDual hC.toIsRegularLocalChart a f) ∧
      (∀ (g : limitClosure (adjoinTuple (adjoinTuple K w) (Fin.cons u σ))) i,
        (g : HahnSeries ℝ κ) = (Fin.cons u σ : Fin (e + 1) → HahnSeries ℝ κ) i → D g = 0) ∧
      (∀ g, absVal (D g) * Bridge.logJacInf K C ≤ absVal (g : HahnSeries ℝ κ)) ∧
      ∀ g : limitClosure (adjoinTuple (adjoinTuple K w) (Fin.cons u σ)),
        (g : HahnSeries ℝ κ) ∈ limitClosure (adjoinTuple K w) →
          D g ∈ limitClosure (adjoinTuple K w) := by
  set D₀ : Derivation k K (HahnSeries ℝ κ) :=
    (Algebra.linearMap K (HahnSeries ℝ κ)).compDer (logDual hC.toIsRegularLocalChart a)
  obtain ⟨D₁, hD₁K, hD₁w, hD₁⟩ := exists_derivation_adjoinTuple hw hρ D₀
    (hC.toIsRegularLocalChart.absVal_logDual_mul_logJacInf_le hLM a) 0 (by simp)
  obtain ⟨D, hDF, hDa, hD, hDG⟩ :=
    hPS.exists_derivation D₁ (zero_le.trans_lt hθ) hD₁ 0 (by simp)
  refine ⟨D, fun g f h =>
    (hDF g (inclAdjoinTuple K w f) h).trans (hD₁K f), fun g i h => ?_, hD, hDG fun f => ?_⟩
  · rw [hDa g i h, Pi.zero_apply, mul_zero]
  refine derivation_adjoinTuple_mem D₁ (le_adjoinTuple K w) (mem_adjoinTuple K w) (fun g => ?_)
    (fun i => ?_) f
  · rw [hD₁K]; exact le_adjoinTuple K w (logDual hC.toIsRegularLocalChart a g).2
  · rw [hD₁w, Pi.zero_apply, mul_zero]; exact zero_mem _

end Push

end Singularity.Charts
