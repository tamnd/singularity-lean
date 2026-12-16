/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DerivationClosure
import Singularity.Charts.Proof.GaussDer
import Singularity.Charts.Proof.HenselRootLift
import Singularity.Charts.Proof.LogJacPoint
import Singularity.Charts.Proof.PushDerDet
import Singularity.Charts.Proof.PushJacobian
import Singularity.Charts.Proof.SeriesSum
import Singularity.Charts.Tower.LogJacInf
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
* `Charts.absVal_le_one_of_mem_ring`: `|Q f| ≤ 1` on the ring of a regular local chart.
* `Charts.exists_pushDer`: the derivations at a pushed embedding, with the determinant bound.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-- An element `f` of `K(u)` in the ring of `C₁` has `|Q f| ≤ 1`. If `|f| = 1`, then `f` is a unit
of the local ring of `C₁`, so a monomial of `C₁` and of `C₃`, and `|Q f| = |f|` by `hQabs`. If
`|f| < 1`, then `|1 + f| = 1`, so `1 + f` is such a unit monomial and `|Q (1 + f)| = 1` by `hQabs`;
as `Q` is a ring map, `Q (1 + f) = 1 + Q f`, and `|Q f| ≤ max (|Q (1 + f)|, 1) = 1`. -/
theorem absVal_le_one_of_mem_ring (hC₁ : IsRegularLocalChart K C₁)
    (hC₁₃ : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (hmono : ∀ f, IsMonomial C₁ f → IsMonomial C₃ f)
    (hQabs : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → IsMonomial C₃ f →
      absVal (Q f) = absVal (f : HahnSeries ℝ κ))
    {f : adjoinTuple K ![u]} (hf : (f : HahnSeries ℝ κ) ∈ C₁.ring) : absVal (Q f) ≤ 1 := by
  have key : ∀ g : adjoinTuple K ![u], (g : HahnSeries ℝ κ) ∈ C₁.ring →
      absVal (g : HahnSeries ℝ κ) = 1 → absVal (Q g) = 1 := fun g hg h1 =>
    (hQabs g (hC₁₃ hg) (hmono _ (isMonomial_of_isUnitIn
      ((isUnitIn_localRing_iff fun a ha => hC₁.model.2.2.2 a ha).2 ⟨hg, h1⟩)))).trans h1
  rcases (hC₁.model.absVal_le_one hf).lt_or_eq with hlt | h1
  · have hg : ((1 + f : adjoinTuple K ![u]) : HahnSeries ℝ κ) = 1 + (f : HahnSeries ℝ κ) := by
      push_cast; rfl
    have h1 := key (1 + f) (hg ▸ add_mem (one_mem _) hf) (hg ▸ Valuation.map_one_add_of_lt _ hlt)
    rw [show Q f = Q (1 + f) - 1 by rw [map_add, map_one]; ring]
    exact (absVal.map_sub _ _).trans (max_le h1.le (map_one _).le)
  · exact (key f hf h1).le

/-- **Derivations for a pushed embedding.** For a monomial chart `C''` of `K` dominating `C₁` with
`θ < λ = logJacInf K C''`, on the closure `E` of `F(u, σ)`, `F = K(w)`: the corestriction `P` of
`P₀` is `θ`-near, the log-dual derivations `Dr_a` of `C''` extend to `E` killing `u` with
`|Dr_a x| λ ≤ |x|`, a derivation `Du` of `Q(K(u))` has `Du u = u` with the same bound, and the
matrix of `Dr` at `P` of the coordinates of `C₁` over their normalizers has determinant at most that
at the pushed chart `Cu`. -/
theorem exists_pushDer {N : ℕ} {w : Fin N → HahnSeries ℝ κ} {ρ : Fin N → ℝ≥0}
    (hLM : HasLM K) (hC₁ : IsMonomialChart K C₁)
    (hC₁₃ : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (hmono : ∀ f, IsMonomial C₁ f → IsMonomial C₃ f)
    (hQu : Q (adjoinParam K u) = u)
    (hQabs : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → IsMonomial C₃ f →
      absVal (Q f) = absVal (f : HahnSeries ℝ κ))
    (hw : IsGaussTuple K w ρ) (hρ : ∀ i, 0 < ρ i)
    (hPS : IsPushSeries K (adjoinTuple K w) C₃ u Q σ r t θ P₀)
    (R₁ Cu : Chart k κ) (eP : Option C₁.Idx ≃ Cu.Idx)
    (hcoord : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.coord l →
      Cu.coord (eP (some l)) = Q f)
    (hnorm : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.normalizer l →
      Cu.normalizer (eP (some l)) = Q f) :
    ∀ C'' : Chart k κ, IsMonomialChart K C'' → C''.Dominates C₁ →
      θ < Bridge.logJacInf K C'' →
      ∃ (E : IntermediateField k (HahnSeries ℝ κ)) (hKE : K ≤ E) (hQE : Q.fieldRange ≤ E)
        (P : K →ₐ[k] E) (Dr : C''.Idx → Derivation k E (HahnSeries ℝ κ)),
        (∀ f : K, absVal (((P f : E) : HahnSeries ℝ κ) - (f : HahnSeries ℝ κ)) ≤
          θ * absVal (f : HahnSeries ℝ κ)) ∧
        (∀ a b, Dr a (IntermediateField.inclusion hKE (ofAmbient K (C''.coord b))) =
          if a = b then C''.normalizer b else 0) ∧
        (∀ a b, absVal (Dr a (P (ofAmbient K (C''.coord b)) -
            IntermediateField.inclusion hKE (ofAmbient K (C''.coord b)))) *
              Bridge.logJacInf K C'' ≤
          absVal (((P (ofAmbient K (C''.coord b)) : E) : HahnSeries ℝ κ) - C''.coord b)) ∧
        (∀ a m, absVal (Dr a (IntermediateField.inclusion hQE
            (ofAmbient Q.fieldRange (R₁.coord m)))) * Bridge.logJacInf K C'' ≤
          absVal (R₁.coord m)) ∧
        (∀ a (g : E), (g : HahnSeries ℝ κ) = u → Dr a g = 0) ∧
        (∃ Du : Derivation k Q.fieldRange (HahnSeries ℝ κ),
          (∀ g : Q.fieldRange, (g : HahnSeries ℝ κ) = u → Du g = u) ∧
          ∀ m, absVal (Du (ofAmbient Q.fieldRange (R₁.coord m))) * Bridge.logJacInf K C'' ≤
            absVal (R₁.coord m)) ∧
        ∀ eC : C₁.Idx ≃ C''.Idx,
          absVal (Matrix.of fun a l => Dr (eC a) (P (ofAmbient K (C₁.coord l))) /
              ((P (ofAmbient K (C₁.normalizer l)) : E) : HahnSeries ℝ κ)).det ≤
            absVal (Matrix.of fun a l => Dr (eC a)
              (IntermediateField.inclusion hQE (ofAmbient Q.fieldRange (Cu.coord (eP (some l)))))
                / Cu.normalizer (eP (some l))).det := by
  classical
  intro C'' hC'' _ hθ
  have hC₁' := hC₁.toIsRegularLocalChart
  have hGE := limitClosure_mono (le_adjoinTuple (adjoinTuple K w) (Fin.cons u σ : Fin (e + 1) → _))
  have hKE := (hPS.le.trans (le_adjoinTuple _ _)).trans (le_limitClosure
    (adjoinTuple (adjoinTuple K w) (Fin.cons u σ : Fin (e + 1) → _)))
  have hL : 0 < Bridge.logJacInf K C'' := zero_le.trans_lt hθ
  have hL1 : Bridge.logJacInf K C'' ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) (Bridge.one_mem_logJacInf_set hC'')
  have hamb : ∀ (L : IntermediateField k (HahnSeries ℝ κ)) x,
      absVal ((ofAmbient L x : L) : HahnSeries ℝ κ) ≤ absVal x := fun L x => by
    unfold ofAmbient; split_ifs <;> simp
  obtain ⟨P, hP⟩ : ∃ P : K →ₐ[k] limitClosure (adjoinTuple (adjoinTuple K w)
      (Fin.cons u σ : Fin (e + 1) → _)), ∀ f, (P f : HahnSeries ℝ κ) = P₀ f :=
    ⟨P₀.codRestrict _ fun f => hGE (hPS.mem_limitClosure hC₁' hC₁₃ f).1, fun _ => rfl⟩
  choose Dr hDK hDk hDb hDG using hPS.exists_logDual_extension hLM hw hρ hC'' hθ
  obtain ⟨Du, -, hDuk, hDub, -⟩ := hPS.exists_derivation 0 hL (fun g => by simp)
    (Fin.cons 1 0 : Fin (e + 1) → HahnSeries ℝ κ) fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hL1]
  have hQE := hPS.fieldRange_le hC₁' hC₁₃ hQu
  refine ⟨_, hKE, hQE, P, Dr, fun f => ?_, fun a b => ?_, fun a b => (hDb a _).trans_eq ?_,
    fun a m => (hDb a _).trans (hamb Q.fieldRange (R₁.coord m)),
    fun a g hg => hDk a g 0 (by simpa using hg),
    ⟨restrictDerivation hQE Du, fun g hg => ?_, fun m =>
      (hDub _).trans (hamb Q.fieldRange (R₁.coord m))⟩,
    fun eC => ?_⟩
  · rw [hP]; exact hPS.near f
  · rw [hDK a _ (ofAmbient K (C''.coord b)) rfl, ofAmbient_coord hC''.toIsRegularLocalChart b,
      logDual_coord]
    by_cases h : a = b
    · subst h; simp [coe_normalizerIn]
    · simp [h, Ne.symm h]
  · rw [AddSubgroupClass.coe_sub, ofAmbient_coord hC''.toIsRegularLocalChart b]; rfl
  · show Du (IntermediateField.inclusion hQE g) = u
    rw [hDuk _ 0 (by simpa using hg)]; simp
  -- the series of `Q` at the coordinates of `C₁`, and the bound `|Q ξ_l| ≤ 1`
  have hfl : ∀ l, ((ofAmbient K (C₁.coord l) : K) : HahnSeries ℝ κ) = C₁.coord l := fun l => by
    rw [ofAmbient_coord hC₁' l]; rfl
  have hcR := fun l => Monomialization.IsRegularLocalChart.coord_mem hC₁' l
  choose c hcG _ _ hc0 hcs using fun l => hPS.series (ofAmbient K (C₁.coord l))
    ((hfl l).symm ▸ hC₁₃ (hcR l))
  have hxQ : ∀ l, ((IntermediateField.inclusion hQE (ofAmbient Q.fieldRange
      (Cu.coord (eP (some l))))) : HahnSeries ℝ κ) =
        Q (toAdjoinParam K u (ofAmbient K (C₁.coord l))) := fun l => by
    rw [hcoord l (toAdjoinParam K u (ofAmbient K (C₁.coord l))) (hfl l),
      ofAmbient_of_mem (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)]; rfl
  have hσE : ∀ i, σ i ∈ limitClosure (adjoinTuple (adjoinTuple K w)
      (Fin.cons u σ : Fin (e + 1) → _)) := fun i =>
    le_limitClosure _ <| by
      simpa using mem_adjoinTuple (adjoinTuple K w) (Fin.cons u σ : Fin (e + 1) → _) i.succ
  have hσG : IsGaussTuple (limitClosure (adjoinTuple K w)) σ fun _ => t := by
    simpa [Function.comp_def] using (hPS.gauss.comp (Fin.succ_injective e)).of_limit
      fun f hf => Charts.mem_limitClosure.1 hf
  have hdet := absVal_det_derivation_const_le hσG hGE hσE (fun a => Dr (eC a)) hL
    (fun a => hDb (eC a)) (fun a i => hDk (eC a) _ i.succ (by simp)) (fun a g => hDG (eC a) _ g.2)
    _ (fun l => (hxQ l).symm ▸ absVal_le_one_of_mem_ring hC₁' hC₁₃ hmono hQabs
      ((hfl l).symm ▸ hcR l)) (fun l m => ⟨c l m, hcG l m⟩) fun l => (hxQ l).symm ▸ hcs l
  have hc0' : ∀ l, IntermediateField.inclusion hGE ⟨c l 0, hcG l 0⟩ =
      P (ofAmbient K (C₁.coord l)) := fun l => Subtype.ext ((hc0 l).trans (hP _).symm)
  simp only [hc0'] at hdet
  -- dividing the columns by the normalizers, which `P` and `Q` keep in absolute value
  have hcol : ∀ (X : C₁.Idx → C₁.Idx → HahnSeries ℝ κ) (v : C₁.Idx → HahnSeries ℝ κ),
      absVal (Matrix.of fun a l => X a l / v l).det =
        (∏ l, absVal (v l))⁻¹ * absVal (Matrix.of X).det := fun X v => by
    rw [show (Matrix.of fun a l => X a l / v l) = Matrix.of fun a l => (v l)⁻¹ * Matrix.of X a l
      from Matrix.ext fun a l => by simp [div_eq_inv_mul], Matrix.det_mul_row, map_mul, map_prod]
    simp [Finset.prod_inv_distrib]
  have hn : ∀ l, absVal ((P (ofAmbient K (C₁.normalizer l)) : _) : HahnSeries ℝ κ) =
      absVal (Cu.normalizer (eP (some l))) := fun l => by
    have hnl : ((ofAmbient K (C₁.normalizer l) : K) : HahnSeries ℝ κ) = C₁.normalizer l := by
      rw [ofAmbient_normalizer hC₁' l]; rfl
    have hnl' : ((toAdjoinParam K u (ofAmbient K (C₁.normalizer l)) : adjoinTuple K ![u]) :
        HahnSeries ℝ κ) = C₁.normalizer l := hnl
    have hm : IsMonomial C₁ (C₁.normalizer l) := by
      rcases l with i | l
      exacts [isMonomial_z i, Monomialization.isMonomial_one]
    have h := hPS.near (ofAmbient K (C₁.normalizer l))
    change absVal (P₀ _ - _) ≤ θ * absVal (_ : HahnSeries ℝ κ) at h
    rw [hP, hnorm l _ hnl', hQabs _ ?_ ?_]
    · refine Valuation.map_eq_of_sub_lt _ (h.trans_lt (mul_lt_of_lt_one_left ?_ hPS.θ_lt))
      exact (Charts.IsRegularLocalChart.absVal_normalizer_pos hC₁' l).trans_eq
        (congrArg absVal hnl.symm)
    · rw [hnl']; exact hC₁₃ (normalizer_mem_ring hC₁' l)
    · rw [hnl']; exact hmono _ hm
  rw [hcol, hcol, Finset.prod_congr rfl fun l _ => hn l]
  exact mul_le_mul_of_nonneg_left hdet zero_le

end Push

end Singularity.Charts
