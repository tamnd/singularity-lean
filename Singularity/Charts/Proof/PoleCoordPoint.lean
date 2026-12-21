/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.NearLiftPoint
import Singularity.Charts.Proof.HenselExtend
import Singularity.Charts.GaussFlow

/-!
# Points of a chart ring at nearby coordinate tuples

This file is the first step of the pole divisibility of scaled series (`Charts.IsPoleDivisible`). Let `C` be a regular local chart with ring `R`, and `Q₀` a point of `R` that moves every element of `R` by at most `η < 1`. For every tuple `ξ₁` in the closed unit ball within `δ ≤ η` of the values of `Q₀` at the coordinates, `R` has a point `Q₁` that sends the coordinates to `ξ₁`, moves every element of `R` by at most `η`, differs from `Q₀` by at most `δ` on `R`, and takes its values in a subfield of countable transcendence degree over `k`.

## Main results

* `Charts.IsRegularLocalChart.exists_coordPoint_near`: the point `Q₁` near a given point `Q₀`.

## The proofs

By `Charts.IsRegularLocalChart.exists_presentation`, `R` is the local ring of `k[ξ, θ]`, where every polynomial over `k` vanishing at `(ξ, θ)` is a multiple of one polynomial `G(ξ, Y)` with `|∂_Y G(ξ, θ)| = 1`. If `x` is a zero of `G` in the closed unit polydisc with `|∂_Y G(x)| = 1` and `ξ'` moves the coordinates of `x` other than `Y` by at most `δ' < 1`, then the polynomial `G(ξ', Y)` over `𝒪` takes a value of absolute value at most `δ'` at `x_Y` and has a unit derivative there, since polynomials over `k` are `1`-Lipschitz on `𝒪`. The lemma of Hensel gives a root `t` with `|t - x_Y| ≤ δ'`.

Since `Q₀` is a `k`-algebra map, `x₀ = Q₀(ξ, θ)` is a zero of `G`, within `η` of `(ξ, θ)`, so `|∂_Y G(x₀)| = 1`. The step above from `x₀` to `ξ₁` gives a zero `x₁ = (ξ₁, t₁)` within `δ` of `x₀`, hence within `η` of `(ξ, θ)`, and `Charts.exists_algHom_of_root` gives the point `Q₁` with `Q₁(P(ξ, θ)) = P(x₁)`. An element of `R` is `f = a / s` with `a, s ∈ k[ξ, θ]` and `|s| = 1`, so `|Q₀ s| = 1` and `(Q₀ f - Q₁ f) Q₀ s = (Q₀ a - Q₁ a) + Q₁ f (Q₁ s - Q₀ s)`, of absolute value at most `δ` by the Lipschitz bound. Finally `Q₁ f = P(x₁) / S(x₁)` lies in the field `k(x₁)`, which has countable transcendence degree.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization MvPolynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

section NearRoot

variable {σ : Type*}

/-- A Hensel step for `G` in the variables `(ξ, Y)`. Let `x` be a zero of `G` in the closed unit
polydisc with `|∂_Y G(x)| = 1`, and let `ξ'` be within `δ' < 1` of the coordinates of `x` other than
`Y`. Then `G(ξ', Y)` has a root `t` with `|t| ≤ 1`, `|t - x_Y| ≤ δ'` and `|∂_Y G(ξ', t)| = 1`. -/
private theorem exists_root_near (G : MvPolynomial (Option σ) k) {x : Option σ → Ω}
    (hx : ∀ o, absVal (x o) ≤ 1) (hG : aeval x G = 0)
    (hG' : absVal (aeval x (pderiv none G)) = 1) {ξ' : σ → Ω} (hξ' : ∀ l, absVal (ξ' l) ≤ 1)
    {δ' : ℝ≥0} (hδ' : δ' < 1) (hd : ∀ l, absVal (ξ' l - x (some l)) ≤ δ') :
    ∃ t : Ω, absVal t ≤ 1 ∧ absVal (t - x none) ≤ δ' ∧
      aeval (fun o : Option σ => o.elim t ξ') G = 0 ∧
      absVal (aeval (fun o : Option σ => o.elim t ξ') (pderiv none G)) = 1 := by
  set O := (absVal : Valuation Ω ℝ≥0).integer
  set H : Polynomial Ω := (optionEquivLeft k σ G).map (aeval ξ').toRingHom with hH
  have hHe : ∀ t, H.eval t = aeval (fun o : Option σ => o.elim t ξ') G := fun t => by
    conv_rhs => rw [← polyOption_optionEquivLeft G]
    rw [aeval_polyOption]
    rfl
  have hHd : ∀ t, H.derivative.eval t =
      aeval (fun o : Option σ => o.elim t ξ') (pderiv none G) := fun t => by
    conv_rhs => rw [← polyOption_optionEquivLeft G]
    rw [pderiv_none_polyOption, aeval_polyOption, hH, Polynomial.derivative_map]
    rfl
  have hsub : (H.coeffs : Set Ω) ⊆ O := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    rw [hH, Polynomial.coeff_map]
    exact absVal_aeval_le_one_of_le hξ' _
  set P : Polynomial O := H.toSubring O hsub
  have hPH : P.map O.subtype = H := Polynomial.map_toSubring (p := H) (T := O) (hp := hsub)
  have hPe : ∀ t : O, ((P.eval t : O) : Ω) = H.eval (t : Ω) := fun t => by
    rw [← hPH, Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (p := P) O.subtype t).symm
  have hPd : ∀ t : O, ((P.derivative.eval t : O) : Ω) = H.derivative.eval (t : Ω) := fun t => by
    rw [← hPH, Polynomial.derivative_map, Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (p := P.derivative) O.subtype t).symm
  set y : Option σ → Ω := fun o => o.elim (x none) ξ' with hy
  have hy1 : ∀ o, absVal (y o) ≤ 1 := by
    rintro (_ | l); exacts [hx none, hξ' l]
  have hyx : ∀ o, absVal (y o - x o) ≤ δ' := by
    rintro (_ | l)
    · simp [hy]
    · exact hd l
  set a₀ : O := ⟨x none, hx none⟩
  have hHa : absVal (H.eval (x none)) ≤ δ' := by
    have h := absVal_aeval_sub_le_of_forall hy1 hx hyx G
    rw [hG, sub_zero] at h
    rw [hHe]
    exact h
  have h1 : absVal ((P.eval a₀ : O) : Ω) < 1 := by
    rw [hPe]
    exact hHa.trans_lt hδ'
  have h2 : absVal ((P.derivative.eval a₀ : O) : Ω) = 1 := by
    rw [hPd, ← hG']
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [hG', show H.derivative.eval (a₀ : Ω) = aeval y (pderiv none G) from hHd _]
    exact (absVal_aeval_sub_le_of_forall hy1 hx hyx _).trans_lt hδ'
  obtain ⟨t, ht0, htx⟩ := exists_root_of_absVal_lt P a₀ h1 h2
  rw [hPe] at htx
  set z : Option σ → Ω := fun o => o.elim (t : Ω) ξ' with hz
  have hz1 : ∀ o, absVal (z o) ≤ 1 := by
    rintro (_ | l); exacts [t.2, hξ' l]
  have hzx : ∀ o, absVal (z o - x o) ≤ δ' := by
    rintro (_ | l); exacts [htx.trans hHa, hd l]
  refine ⟨t, t.2, htx.trans hHa, ?_, ?_⟩
  · refine (hHe _).symm.trans ?_
    rw [← hPe, ht0, ZeroMemClass.coe_zero]
  · rw [← hG']
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [hG']
    exact (absVal_aeval_sub_le_of_forall hz1 hx hzx _).trans_lt hδ'

end NearRoot

section TwoPoint

variable {T : Subalgebra k (HahnSeries ℝ κ)}

/-- An element `f` of `R_T` satisfies `f s = a` for some `a, s ∈ T` with `|s| = 1`. -/
private theorem exists_mul_eq (f : localRing T) :
    ∃ a s : T, absVal (s : Ω) = 1 ∧ f * (⟨s, mem_localRing_of_mem s.2⟩ : localRing T) =
      (⟨a, mem_localRing_of_mem a.2⟩ : localRing T) := by
  obtain ⟨p, hp1, hf⟩ := exists_localRing_rep f
  refine ⟨p.1, p.2, hp1, Subtype.ext ?_⟩
  have hp0 : (p.2 : Ω) ≠ 0 := fun h0 => by simp [h0] at hp1
  change (f : Ω) * p.2 = p.1
  rw [hf, div_mul_cancel₀ _ hp0]

/-- A point of `R_T` within `η < 1` of the identity keeps the elements of absolute value `1`. -/
private theorem absVal_map_eq_one {Q : localRing T →ₐ[k] Ω} {η : ℝ≥0} (hη : η < 1)
    (hQ : ∀ f, absVal (Q f - (f : Ω)) ≤ η) {f : localRing T} (hf : absVal (f : Ω) = 1) :
    absVal (Q f) = 1 := by
  rw [← hf]
  exact Valuation.map_eq_of_sub_lt _ ((hQ f).trans_lt (by rwa [hf]))

/-- Two points of `R_T` within `η < 1` of the identity that are within `δ` of each other on `T`
are within `δ` of each other on `R_T`. -/
private theorem absVal_map_sub_map_le (hT : ∀ a ∈ T, absVal a ≤ 1) {Q Q' : localRing T →ₐ[k] Ω}
    {η δ : ℝ≥0} (hη : η < 1) (hQ : ∀ f, absVal (Q f - (f : Ω)) ≤ η)
    (hQ' : ∀ f, absVal (Q' f - (f : Ω)) ≤ η)
    (hd : ∀ a : T,
      absVal (Q ⟨a, mem_localRing_of_mem a.2⟩ - Q' ⟨a, mem_localRing_of_mem a.2⟩) ≤ δ)
    (f : localRing T) : absVal (Q f - Q' f) ≤ δ := by
  obtain ⟨a, s, hs1, hfs⟩ := exists_mul_eq f
  set a' : localRing T := ⟨a, mem_localRing_of_mem a.2⟩
  set s' : localRing T := ⟨s, mem_localRing_of_mem s.2⟩
  have e : Q f * Q s' = Q a' := by rw [← map_mul, hfs]
  have e' : Q' f * Q' s' = Q' a' := by rw [← map_mul, hfs]
  have hQ'f : absVal (Q' f) ≤ 1 := by
    rw [← sub_add_cancel (Q' f) (f : Ω)]
    exact Valuation.map_add_le _ ((hQ' f).trans hη.le) (absVal_le_one_of_mem_localRing hT f.2)
  have h : absVal ((Q f - Q' f) * Q s') ≤ δ := by
    rw [show (Q f - Q' f) * Q s' = (Q a' - Q' a') + Q' f * (Q' s' - Q s') by
      linear_combination e - e']
    refine Valuation.map_add_le _ (hd a) ?_
    rw [map_mul, Valuation.map_sub_swap]
    exact (mul_le_mul' hQ'f (hd s)).trans_eq (one_mul δ)
  rwa [map_mul, absVal_map_eq_one hη hQ hs1, mul_one] at h

end TwoPoint

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **A point near a given point of a chart ring.** Let `C` be a regular local chart with ring
`R`, `Q₀` a point of `R` within `η < 1` of the identity, and `ξ₁` a tuple in the closed unit ball
within `δ ≤ η` of the values of `Q₀` at the coordinates. Then there is a point `Q₁` of `R` with
`Q₁(coord) = ξ₁`, within `η` of the identity and within `δ` of `Q₀`, with values in a subfield of
countable transcendence degree. -/
theorem exists_coordPoint_near (hC : IsRegularLocalChart L C) (Q₀ : C.ring →ₐ[k] HahnSeries ℝ κ)
    {η δ : ℝ≥0} (hη : η < 1) (hδη : δ ≤ η)
    (hQ₀ : ∀ f : C.ring, absVal (Q₀ f - (f : HahnSeries ℝ κ)) ≤ η)
    {ξ₁ : C.Idx → HahnSeries ℝ κ} (hξ₁ : ∀ l, absVal (ξ₁ l) ≤ 1)
    (h₁₀ : ∀ l (hl : C.coord l ∈ C.ring), absVal (ξ₁ l - Q₀ ⟨C.coord l, hl⟩) ≤ δ) :
    ∃ Q₁ : C.ring →ₐ[k] HahnSeries ℝ κ,
      (∀ l (hl : C.coord l ∈ C.ring), Q₁ ⟨C.coord l, hl⟩ = ξ₁ l) ∧
      (∀ f : C.ring, absVal (Q₁ f - (f : HahnSeries ℝ κ)) ≤ η) ∧
      (∀ f : C.ring, absVal (Q₀ f - Q₁ f) ≤ δ) ∧
      ∃ M : IntermediateField k (HahnSeries ℝ κ), Algebra.trdeg k M ≤ Cardinal.aleph0 ∧
        ∀ f : C.ring, Q₁ f ∈ M := by
  classical
  obtain ⟨θ, hθR, G, hReq, hG, hG', hker⟩ := hC.exists_presentation
  set T := (aeval (R := k) (etalePoint C θ)).range
  have hmem : ∀ o, etalePoint C θ o ∈ C.ring := by
    rintro (_ | i | j | l); exacts [hθR, hC.z_mem i, hC.y_mem j, hC.w_mem l]
  have hpt : ∀ o, absVal (etalePoint C θ o) ≤ 1 := fun o => hC.absVal_le_one_of_mem_ring (hmem o)
  -- the zero `x₀ = Q₀(ξ, θ)` of `G`
  set g : Option C.Idx → C.ring := fun o => ⟨etalePoint C θ o, hmem o⟩
  set x₀ : Option C.Idx → Ω := fun o => Q₀ (g o) with hx₀
  have hcomp : ∀ (φ : C.ring →ₐ[k] Ω) (P : MvPolynomial (Option C.Idx) k),
      φ (aeval g P) = aeval (fun o => φ (g o)) P := fun φ P => DFunLike.congr_fun
    (show φ.comp (aeval g) = aeval fun o => φ (g o) from
      MvPolynomial.algHom_ext fun o => by simp) P
  have hx₀P : ∀ (P : MvPolynomial (Option C.Idx) k) (h : aeval (etalePoint C θ) P ∈ C.ring),
      Q₀ ⟨aeval (etalePoint C θ) P, h⟩ = aeval x₀ P := fun P h =>
    (congrArg Q₀ (Subtype.ext (hcomp C.ring.val P).symm)).trans (hcomp Q₀ P)
  have hx₀η : ∀ o, absVal (x₀ o - etalePoint C θ o) ≤ η := fun o => hQ₀ (g o)
  have hx₀1 : ∀ o, absVal (x₀ o) ≤ 1 := fun o => by
    rw [← sub_add_cancel (x₀ o) (etalePoint C θ o)]
    exact Valuation.map_add_le _ ((hx₀η o).trans hη.le) (hpt o)
  have hG₀ : aeval x₀ G = 0 := by
    have h0 : aeval (etalePoint C θ) G ∈ C.ring := hG ▸ C.ring.zero_mem
    rw [← hx₀P G h0, show (⟨_, h0⟩ : C.ring) = 0 from Subtype.ext hG, map_zero]
  have hG₀' : absVal (aeval x₀ (pderiv none G)) = 1 := by
    rw [← hG']
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [hG']
    exact (absVal_aeval_sub_le_of_forall hx₀1 hpt hx₀η _).trans_lt hη
  -- the zero `x₁ = (ξ₁, t₁)` of `G` near `x₀`
  obtain ⟨t₁, ht₁1, ht₁, hG₁, -⟩ := exists_root_near G hx₀1 hG₀ hG₀' hξ₁
    (hδη.trans_lt hη) fun l => h₁₀ l (hmem (some l))
  set x₁ : Option C.Idx → Ω := fun o => o.elim t₁ ξ₁ with hx₁
  have hx₁1 : ∀ o, absVal (x₁ o) ≤ 1 := by
    rintro (_ | l); exacts [ht₁1, hξ₁ l]
  have hx₀₁ : ∀ o, absVal (x₀ o - x₁ o) ≤ δ := by
    rintro (_ | l) <;> rw [Valuation.map_sub_swap]; exacts [ht₁, h₁₀ l (hmem (some l))]
  have hx₁η : ∀ o, absVal (x₁ o - etalePoint C θ o) ≤ η := fun o => by
    have h := Valuation.map_add_le absVal
      (((absVal.map_sub_swap (x₁ o) (x₀ o)).trans_le (hx₀₁ o)).trans hδη) (hx₀η o)
    rwa [sub_add_sub_cancel] at h
  obtain ⟨P₁, hP₁, hP₁b⟩ := exists_algHom_of_root hpt hker hx₁1 hG₁ hη hx₁η
  set e := Subalgebra.inclusion hReq.le
  set Q₀' := Q₀.comp (Subalgebra.inclusion hReq.ge)
  have hc : ∀ l (hl : C.coord l ∈ C.ring), P₁.comp e ⟨C.coord l, hl⟩ = ξ₁ l := by
    intro l hl
    have hm : aeval (etalePoint C θ) (X (some l) : MvPolynomial (Option C.Idx) k) ∈
        localRing T := by
      rw [aeval_X]; exact hReq.le hl
    calc P₁.comp e ⟨C.coord l, hl⟩
        = P₁ ⟨aeval (etalePoint C θ) (X (some l) : MvPolynomial (Option C.Idx) k), hm⟩ :=
          congrArg P₁ (Subtype.ext (aeval_X (R := k) (etalePoint C θ) (some l)).symm)
      _ = ξ₁ l := by rw [hP₁, aeval_X]; rfl
  have hT : ∀ a ∈ T, absVal a ≤ 1 := by
    rintro _ ⟨P, rfl⟩; exact absVal_aeval_le_one_of_le hpt P
  have hd : ∀ a : T, absVal (Q₀' ⟨a, mem_localRing_of_mem a.2⟩ -
      P₁ ⟨a, mem_localRing_of_mem a.2⟩) ≤ δ := by
    rintro ⟨_, P, rfl⟩
    have h := absVal_aeval_sub_le_of_forall hx₀1 hx₁1 hx₀₁ P
    rw [← hx₀P P (hReq.ge (mem_localRing_of_mem (AlgHom.mem_range_self _ P))),
      ← hP₁ P (mem_localRing_of_mem (AlgHom.mem_range_self (aeval (etalePoint C θ)) P))] at h
    exact h
  have hval : ∀ a : T, P₁ ⟨a, mem_localRing_of_mem a.2⟩ ∈ adjoinTuple (k := k) ⊥ x₁ := by
    rintro ⟨_, P, rfl⟩
    change P₁ ⟨aeval (etalePoint C θ) P, _⟩ ∈ _
    rw [hP₁]
    refine Algebra.adjoin_le (S := (adjoinTuple (k := k) ⊥ x₁).toSubalgebra) (Set.range_subset_iff.2
      fun o => IntermediateField.subset_adjoin k _ (Or.inr ⟨o, rfl⟩)) ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact AlgHom.mem_range_self _ P
  have hbot : Algebra.trdeg k (⊥ : IntermediateField k Ω) ≤ Cardinal.aleph0 := by
    rw [trdeg_eq_zero]
    exact zero_le
  have htwo : ∀ f, absVal (Q₀ f - P₁.comp e f) ≤ δ :=
    fun f => absVal_map_sub_map_le hT hη (fun f => hQ₀ _) hP₁b hd (e f)
  -- `|Q₁ f - f| ≤ max(|Q₁ f - Q₀ f|, |Q₀ f - f|) ≤ max(δ, η) = η`
  have hQ₁b : ∀ f : C.ring, absVal (P₁.comp e f - (f : Ω)) ≤ η := fun f => by
    rw [← sub_add_sub_cancel (P₁.comp e f) (Q₀ f) (f : Ω)]
    refine Valuation.map_add_le _ ?_ (hQ₀ f)
    rw [Valuation.map_sub_swap]
    exact (htwo f).trans hδη
  refine ⟨P₁.comp e, hc, hQ₁b, htwo, adjoinTuple (k := k) ⊥ x₁, trdeg_adjoinTuple_le_aleph0 hbot x₁,
    fun f => ?_⟩
  obtain ⟨a, s, hs1, hfs⟩ := exists_mul_eq (e f)
  have h := congrArg P₁ hfs
  rw [map_mul] at h
  have hs0 : P₁ ⟨s, mem_localRing_of_mem s.2⟩ ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_map_eq_one hη hP₁b (f := ⟨s, mem_localRing_of_mem s.2⟩) hs1]; exact one_ne_zero)
  change P₁ (e f) ∈ adjoinTuple (k := k) ⊥ x₁
  rw [eq_div_of_mul_eq hs0 h]
  exact div_mem (hval a) (hval s)

end IsRegularLocalChart

end Singularity.Charts
