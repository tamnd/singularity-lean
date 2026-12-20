/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTower
import Singularity.Charts.Rescaled
import Singularity.Charts.Letter.TwistMonic
import Singularity.Charts.Tower.ChartTower
import Singularity.Charts.Tower.PushMoves
import Singularity.Charts.Tower.RestrictPt

/-!
# Tools for the closeness clauses of a chart tower

The clauses `close_add` and `close_A` of a chart tower compare two moves of one centred point.
This file gives three tools for them.

* A family moves a point by a tuple in which one entry of `a` is replaced by a Gauss element
  over `K(a)(s₀)`, both at the inclusion of `K` and at its action by `s₀`.
* Two points of the product chart that differ by little on generators and coordinates and agree
  on `a` are close.
* A free word in finitely many parameters, small at one Gauss tuple, is small at every centred
  point of the product chart of a deep enough chart. The word is read as a word of the trivial
  twist system, whose polynomials are the pivots, so the bound of the twist words applies.

## Main results

* `Charts.IsGaussTuple.update`: replacing one entry of a Gauss tuple by a Gauss element over a
  larger field gives a Gauss tuple.
* `Charts.Bridge.IsometricFamily.exists_moves_of_gauss`: a family moves a point by every tuple
  that is Gauss over it.
* `Charts.Tower.PushAxioms.exists_moves_update`: the moves by the updated tuple exist.
* `Charts.Tower.ChartTower.close_of_absVal_sub_le`: closeness from bounds on generators and
  coordinates.
* `Charts.Tower.absVal_freeWord_le_of_productChart`: the bound of a free word at a centred point.

This is part of the R1 route for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### Moves by an updated tuple -/

/-- Replacing the entry `j` of a Gauss tuple `a` of radius `1` over `F` by a Gauss element `c₀`
of radius `1` over a field `E ⊇ F(a)` gives a Gauss tuple of radius `1` over `F`. -/
theorem IsGaussTuple.update {F E : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple F a 1) (hFE : adjoinTuple F a ≤ E) {c₀ : Ω}
    (hc₀ : IsGaussTuple E ![c₀] 1) (j : Fin N) :
    IsGaussTuple F (Function.update a j c₀) 1 := by
  classical
  have hu : IsGaussTuple F (fun i : {i // i ≠ j} => a i) 1 := ha.comp Subtype.val_injective
  have hsub : adjoinTuple F (fun i : {i // i ≠ j} => a i) ≤ adjoinTuple F a :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (le_adjoinTuple F a)
      (by rintro _ ⟨i, rfl⟩; exact mem_adjoinTuple F a i.1))
  let e : Fin N → {i // i ≠ j} ⊕ Fin 1 := fun i => if h : i = j then .inr 0 else .inl ⟨i, h⟩
  have he : Function.Injective e := by
    intro i i' h
    by_cases hi : i = j <;> by_cases hi' : i' = j <;> simp_all [e]
  have h := (hu.sumElim (hc₀.mono (hsub.trans hFE))).comp he
  convert h using 1 <;> funext i <;> by_cases hi : i = j
  · subst hi
    simp [e]
  · simp [e, hi]
  · simp [e, hi]
  · simp [e]

namespace Bridge.IsometricFamily

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  (Φ : IsometricFamily K a)

/-- In a large model, with `trdeg_k K ≤ ℵ₀` and a Gauss tuple `a` of radius `1` over `K`, an
isometric family moves a point by every tuple `a'` that is Gauss of radius `1` over it. -/
theorem exists_moves_of_gauss (hκ : IsLarge k κ) (hK : Algebra.trdeg k K ≤ Cardinal.aleph0)
    (ha : IsGaussTuple K a 1) (b : Bool) {a' : Fin N → Ω} {P : K →ₐ[k] Ω} (hP : Letter.IsPt P)
    (hPa : ∀ R : MvPolynomial (Fin N) K,
      absVal (eval₂ (P : K →+* Ω) a' R) = gaussNorm R 1) :
    ∃ Q, Φ.Moves b a' P Q := by
  obtain ⟨Q, j, hj, hjP, hja, hQ⟩ :=
    exists_letterMovesBy hκ hK (Φ.isIsometric_flow b) ha ⟨(P : K →+* Ω), hP⟩ hPa
  have hfix : ∀ r : k, Φ.flow b (algebraMap k Ω r) = algebraMap k Ω r := by
    intro r
    cases b
    · exact Φ.g.symm_apply_eq.2 (Φ.fixesGround r).symm
    · exact Φ.fixesGround r
  refine ⟨{ (Q.1 : K →+* Ω) with commutes' := fun r => ?_ }, j, hj, hjP, hja, hQ⟩
  have hm := K.algebraMap_mem r
  calc Q.1 (algebraMap k K r) = pointFun K Q.1 (algebraMap k Ω r) :=
        (congrArg Q.1 (Subtype.ext rfl)).trans (pointFun_of_mem Q.1 hm).symm
    _ = j (algebraMap k Ω r) := by rw [hQ _ hm, hfix]
    _ = algebraMap k Ω r := by
        rw [hjP _ hm, pointFun_of_mem _ hm]
        exact (congrArg P (Subtype.ext rfl)).trans (P.commutes r)

end Bridge.IsometricFamily

namespace Tower

open Letter HenselFun
variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a}

/-- **Moves by a tuple with one entry replaced.** In a large model, let `a` be a Gauss tuple of
radius `1` over `K`, `s₀` a Gauss tuple of radius `1` over `K(a)` and `c₀` a Gauss element of
radius `1` over `K(a)(s₀)`. Then `FF t` moves the inclusion of `K`, and its action by `s₀`, by
the tuple `a` with the entry `j` replaced by `c₀`. -/
theorem PushAxioms.exists_moves_update (hκ : IsLarge k κ)
    (hK : Algebra.trdeg k K ≤ Cardinal.aleph0) (ha : IsGaussTuple K a 1)
    (P : PushAxioms p K a FF) {s₀ : Fin P.e → Ω} (hs₀ : IsGaussTuple (adjoinTuple K a) s₀ 1)
    {c₀ : Ω} (hc₀ : IsGaussTuple (adjoinTuple (adjoinTuple K a) s₀) ![c₀] 1) (t : Fin n)
    (j : Fin N) :
    (∃ Q₁, (FF t).Moves true (Function.update a j c₀) (IntermediateField.val K) Q₁) ∧
      ∃ Q₂, (FF t).Moves true (Function.update a j c₀)
        (P.Θ.act (IntermediateField.val K) s₀) Q₂ := by
  have hpt : IsPt (IntermediateField.val K) := fun _ => rfl
  have hu := ha.update (le_adjoinTuple _ s₀) hc₀ j
  have hKu : ∀ R : MvPolynomial (Fin N) K,
      absVal (eval₂ ((IntermediateField.val K : K →ₐ[k] Ω) : K →+* Ω)
        (Function.update a j c₀) R) = gaussNorm R 1 := fun R => hu R
  have hs : ∀ i, absVal (s₀ i) ≤ 1 := fun i => (hs₀.absVal_eq i).le
  exact ⟨(FF t).exists_moves_of_gauss hκ hK ha true hpt hKu,
    (FF t).exists_moves_of_gauss hκ hK ha true (P.Θ.isPt_act hpt hs)
      (absVal_eval₂_eq_gaussNorm_of_hasSameLeadingTerms hpt (P.gr.1 _ s₀ hpt hs) hKu)⟩

/-! ### Closeness from bounds -/

/-- **Closeness from bounds.** Let `t` generate the model of `C₁` inside its closed unit ball.
Two points of the product chart that keep the closed unit ball, differ by at most `ϖ < 1` on
`t`, by at most `ϖ |n_l|` on the coordinates, with `ϖ ≤ θ`, and agree on `a`, are close. -/
theorem ChartTower.close_of_absVal_sub_le {P : PushAxioms p K a FF} {C₁ : Chart k κ}
    (X : ChartTower p K a FF P C₁) {t : Set Ω} (ht : Algebra.adjoin k t = C₁.model)
    (ht1 : ∀ x ∈ t, absVal x ≤ 1) (ha1 : ∀ j, absVal (a j) ≤ 1) {π π' : ChartPt C₁ a}
    (h₁ : ∀ f : (Monomialization.productChart C₁ a).ring, absVal (f : Ω) ≤ 1 → absVal (π f) ≤ 1)
    (h₂ : ∀ f : (Monomialization.productChart C₁ a).ring, absVal (f : Ω) ≤ 1 →
      absVal (π' f) ≤ 1)
    {ϖ : ℝ≥0} (hϖ : ϖ < 1) (hϖθ : ϖ ≤ X.θ)
    (hτ : ∀ x : (Monomialization.productChart C₁ a).ring, (x : Ω) ∈ t →
      absVal (π x - π' x) ≤ ϖ)
    (hco : ∀ l, absVal (π (coordPt X.mono.1.toIsRegularLocalChart a l) -
      π' (coordPt X.mono.1.toIsRegularLocalChart a l)) ≤ ϖ * absVal (C₁.normalizer l))
    (haeq : ∀ j, π (aPt C₁ a j) = π' (aPt C₁ a j)) : X.Close π π' :=
  (X.close_def π π').2 ⟨absVal_sub_lt_one_of_adjoin ht ht1 ha1 h₁ h₂
      (fun x hx => (hτ x hx).trans_lt hϖ)
      (fun j => by rw [haeq j, sub_self, map_zero]; exact zero_lt_one),
    fun l => (hco l).trans (mul_le_mul_left hϖθ _), haeq⟩

/-! ### Free words at a centred point -/

/-- The trivial twist system in `m` parameters over `R`: the `i`-th polynomial is the pivot
`Y_i`, with parameter block `0` and pivot block the identity. -/
def trivTwist (R : Type u) [CommRing R] (m : ℕ) : Fin m → Fin m ⊕ Fin m → Fin (0 + 1) → R :=
  fun i j _ => Sum.elim (fun _ => 0) (fun j => if i = j then 1 else 0) j

/-- Every tuple with zero pivots is a zero of the trivial twist system. -/
theorem eval_twistPoly_trivTwist {R : Type u} [CommRing R] {m : ℕ} (φ : R →+* Ω)
    (z : Fin m → Ω) (i : Fin m) :
    eval (Sum.elim z 0) (twistPoly 2 (fun b j d => φ (trivTwist R m b j d)) i) = 0 := by
  simp [twistPoly, trivTwist, Fintype.sum_sum_type]

/-- A word in the parameters read on the twist quotient: the pivots play no part. -/
theorem twistQuotWord_comp_inl {R₀ R : Type u} [CommRing R₀] [CommRing R] {e D : ℕ}
    (f : R₀ →+* R) (w : (R₀ →+* Ω) → (Fin e → Ω) → Ω)
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R) (ν : R) (χ : TwistQuot 2 c ν →+* Ω) :
    twistQuotWord 2 f (fun b z => w b (z ∘ Sum.inl)) c ν χ =
      w (((χ.comp (algebraMap (MvPolynomial (Fin e) R) _)).comp C).comp f) fun l =>
        χ.comp (algebraMap (MvPolynomial (Fin e) R) _) (X l) /
          χ.comp (algebraMap (MvPolynomial (Fin e) R) _) (C ν) :=
  rfl

section ProductChart

variable {m : ℕ}

set_option hygiene false in
local notation "𝕃" => adjoinTuple K a

set_option hygiene false in
local notation "𝒪𝕃" => Valuation.integer (Valuation.comap (algebraMap 𝕃 Ω) absVal)

set_option hygiene false in
local notation "ℛ" => chartSub (adjoinTuple K a) (Monomialization.productChart C' a)

/-- **A free word is small at a centred point.** Let `wd i` be finitely many functions of a base
point `R₀ → Ω` and a parameter tuple `z : Fin m → Ω`, Henselian on `R₀[X]` and at most `ϑ |x i|`
at the Gauss tuple `s₀`, with `ϑ < |ϖ|`. There is `ρb < 1` such that for each `ν` with
`ρb < |ν|` there is a finite set `S` with this property. Over the product chart of a monomial
chart `C'` whose ring contains `R₀`, `ν` and `S`, with `ϖ` and `ν` adapted, take Henselian `g i`
on `ℛ[X]` equal to the word read at `X / ν` wherever `ν` does not vanish. Then at each centred
point and each `z` with `|z_l| ≤ 1 / |ν|`, the word is at most `|ϖ| |x i|` read at the point. -/
theorem absVal_freeWord_le_of_productChart (hF1 : FiniteFreeCharpoly κ)
    (hO3 : OverconvergentEvaluation κ) [IsAlgClosed Ω] (ha : IsGaussTuple K a fun _ => 1)
    {R₀ : Subring 𝕃} (hR₀ : R₀ ≤ 𝒪𝕃) {ι : Type*} [Fintype ι]
    (wd : ι → (R₀ →+* Ω) → (Fin m → Ω) → Ω)
    (hg₀ : ∀ i, ∃ b, IsHenselFun (ballCIdeal R₀ m) (fun χ => wd i (χ.comp C) fun l => χ (X l)) b)
    (x : ι → R₀) (hx : ∀ i, x i ≠ 0) (ϖ : R₀) {ϑ : ℝ≥0} (hϑ : ϑ < absVal ((ϖ : 𝕃) : Ω))
    (hL : ∃ r : 𝕃, r ≠ 0 ∧ absVal (r : Ω) < 1) {s₀ : Fin m → Ω} (hs₀ : IsGaussTuple 𝕃 s₀ 1)
    (hfib : ∀ i, absVal (wd i ((algebraMap 𝕃 Ω).comp R₀.subtype) s₀) ≤
      ϑ * absVal ((x i : 𝕃) : Ω)) :
    ∃ ρb : ℝ≥0, ρb < 1 ∧ ∀ ν : 𝒪𝕃, ρb < absVal ((ν : 𝕃) : Ω) → ∃ S : Finset 𝕃,
      (∀ y ∈ S, absVal (y : Ω) ≤ 1) ∧
      ∀ (C' : Chart k κ) (hC' : IsMonomialChart K C') (h₀ : R₀ ≤ ℛ) (hν : (ν : 𝕃) ∈ ℛ),
        (↑S : Set 𝕃) ⊆ ℛ → IsAdapted C' ((ϖ : 𝕃) : Ω) → IsAdapted C' ((ν : 𝕃) : Ω) →
        ∀ g : ι → (MvPolynomial (Fin m) ℛ →+* Ω) → Ω,
        (∀ i, ∃ b, IsHenselFun (ballCIdeal ℛ m) (g i) b) →
        (∀ i χ, χ (C ⟨ν, hν⟩) ≠ 0 →
          g i χ = wd i ((χ.comp C).comp (Subring.inclusion h₀)) fun l =>
            χ (X l) / χ (C ⟨ν, hν⟩)) →
        ∀ π : ChartPt C' a, IsCentredPt (ptTuple hC'.toIsRegularLocalChart a) π →
        ∀ φ : ℛ →+* Ω, (∀ r : ℛ, φ r = π ⟨((r : 𝕃) : Ω), mem_chartSub.mp r.2⟩) →
        ∀ z : Fin m → Ω, (∀ l, absVal (z l) ≤ 1 / absVal ((ν : 𝕃) : Ω)) →
          ∀ i, absVal (wd i (φ.comp (Subring.inclusion h₀)) z) ≤
            absVal ((ϖ : 𝕃) : Ω) * absVal (φ (Subring.inclusion h₀ (x i))) := by
  have hg₀' : ∀ i, ∃ b, IsHenselFun ((ballCIdeal R₀ m).map (algebraMap (MvPolynomial (Fin m) _)
      (TwistQuot 2 (trivTwist R₀ m) 1)))
      (twistQuotWord 2 (RingHom.id R₀) (fun b w => wd i b (w ∘ Sum.inl)) (trivTwist R₀ m) 1)
      b := fun i => by
    obtain ⟨b, hb⟩ := hg₀ i
    refine ⟨algebraMap (MvPolynomial (Fin m) R₀) (TwistQuot 2 (trivTwist R₀ m) 1) b, ?_⟩
    convert hb.comp_ringHom (A := TwistQuot 2 (trivTwist R₀ m) 1)
      (algebraMap (MvPolynomial (Fin m) R₀) _) Ideal.le_comap_map using 1
    funext χ
    rw [twistQuotWord_comp_inl, RingHom.comp_id, C_1, map_one]
    simp only [div_one]
  have hfib' : ∀ (i : ι) (χ : TwistQuot 2 (trivTwist R₀ m) 1 →+* Ω),
      χ.comp (algebraMap (MvPolynomial (Fin m) _) _) =
          evalPt ((algebraMap 𝕃 Ω).comp R₀.subtype) s₀ →
        absVal (twistQuotWord 2 (RingHom.id R₀) (fun b w => wd i b (w ∘ Sum.inl))
          (trivTwist R₀ m) 1 χ) ≤ ϑ * absVal ((x i : 𝕃) : Ω) := fun i χ hχ => by
    have e1 : ((evalPt ((algebraMap 𝕃 Ω).comp R₀.subtype) s₀).comp C).comp (RingHom.id R₀) =
        (algebraMap 𝕃 Ω).comp R₀.subtype := RingHom.ext fun r => by simp [evalPt]
    have e2 : (fun l => evalPt ((algebraMap 𝕃 Ω).comp R₀.subtype) s₀ (X l) /
        evalPt ((algebraMap 𝕃 Ω).comp R₀.subtype) s₀ (C 1)) = s₀ := funext fun l => by
      simp [evalPt]
    rw [twistQuotWord_comp_inl, hχ, e1, e2]
    exact hfib i
  obtain ⟨ρb, hρb, hmain⟩ := Letter.absVal_twistWord_le_of_productChart (p := 2) hF1 hO3 ha hR₀
    (by norm_num) (trivTwist R₀ m) (fun _ _ => rfl) (fun i b w => wd i b (w ∘ Sum.inl)) hg₀' x
    hx ϖ hϑ hL hs₀ hfib'
  refine ⟨ρb, hρb, fun ν hν' => ?_⟩
  obtain ⟨S, hS, hSR⟩ := hmain ν hν'
  refine ⟨S, hS, fun C' hC' h₀ hν hSC hϖ hνa g hg hgw π hπ φ hφπ z hzl i => ?_⟩
  exact hSR C' hC' h₀ hν hSC hϖ hνa
    (fun i χ => g i (χ.comp (algebraMap (MvPolynomial (Fin m) ℛ) _)))
    (fun i => (hg i).elim fun b hb => ⟨_, hb.comp_ringHom _ Ideal.le_comap_map⟩)
    (fun i χ hχ => by rw [twistQuotWord_comp_inl]; exact hgw i _ hχ) π hπ φ hφπ (Sum.elim z 0)
    (fun i => eval_twistPoly_trivTwist (φ.comp (Subring.inclusion h₀)) z i) (fun l => hzl l) i

end ProductChart

end Tower

end Singularity.Charts
