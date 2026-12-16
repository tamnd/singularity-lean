/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Bridges
import Singularity.Charts.Proof.HenselSystemValues
import Singularity.Charts.Proof.PatchSpec
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# One Hensel root for finitely many elements of `H(C, a)`

Item L5-4b of the descent `Θ5` in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Let `C` be a monomial chart of `L` with affine model `A`, and let `a` be a Gauss tuple over `L` with radii `1`. Write `R₀` for the local ring of `k[A ∪ a]` at its centre. Finitely many elements of `H(C, a)` all lie in the local ring of `k[A ∪ a ∪ {θ}]` at its centre, for a single Hensel root `θ` over `R₀`: a root of a monic `P` over `R₀` with `|P'(θ)| = 1` and `|θ - θ₀| < 1` for some `θ₀ ∈ R₀`.

## Main results

* `Charts.exists_henselRoot_of_finset_chartHensel`: one Hensel root over `R₀` carries a finite subset of `H(C, a)`.

## The proof

The model elements and the `a_i` have absolute value at most `1`, so `R₀` lies in the closed unit ball, and it contains the inverses of its elements of absolute value `1`. By `chartHensel_eq_hensClosure_localRing`, `H(C, a) = Hens(R₀)`, and over the local ring `R₀` the Hensel closure is made of presentable elements (`hensClosure_le_presentableSubring`). A finite family of presentable elements has a common presented system, whose solution gives a ring hom `χ` from an étale `R₀`-algebra `E` into the closed unit ball with every element of the family in its image. The étale structure theorem (`exists_henselRoot_of_etale`) gives a monic `P` over `R₀`, a `g` and a root `θ` with `|P'(θ)| = 1`, `|g(θ)| = 1`, and `χ(e) g(θ)^n = p(θ)` for every `e ∈ E` and some `p` over `R₀`. So every element of the family is `p(θ) / g(θ)^n`, which lies in the local ring of `k[A ∪ a ∪ {θ}]`. Modulo the open unit ball, `χ` factors through the reduction `E → R₀ / I`, so its values are within `< 1` of `R₀ ⊆ Hens(R₀)`, and the étale criterion `IsHenselClosed.map_mem_of_etale` puts them in `Hens(R₀)`. Since `θ = χ(e₀) / χ(u)` with `|χ(u)| = 1`, also `θ ∈ Hens(R₀)`, and `exists_sub_lt_of_mem_hensClosure` gives `θ₀ ∈ R₀` with `|θ - θ₀| < 1`.

## The choices

The chart and the Gauss tuple enter only through the bound `|b| ≤ 1` on the generators of `k[A ∪ a]`: the model of a regular local chart lies in the closed unit ball, and a Gauss tuple with radii `1` lies on the unit sphere.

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

/-- **One Hensel root for a finite subset of `H(C, a)`** (item L5-4b). Let `C` be a monomial chart of `L` with affine model `A` and `a` a Gauss tuple over `L` with radii `1`, and write `R₀` for the local ring of `k[A ∪ a]` at its centre. For every finite subset `s` of `H(C, a)` there are a monic `P` over `R₀`, a root `θ` of `P` with `|P'(θ)| = 1` and a `θ₀ ∈ R₀` with `|θ - θ₀| < 1`, such that `s` lies in the local ring of `k[A ∪ a ∪ {θ}]` at its centre. -/
theorem exists_henselRoot_of_finset_chartHensel (hC : IsMonomialChart L C)
    (ha : IsGaussTuple L a fun _ => 1) (s : Finset (HahnSeries ℝ κ))
    (hs : ∀ x ∈ s, x ∈ chartHensel C a) :
    ∃ (P : Polynomial (HahnSeries ℝ κ)) (θ θ₀ : HahnSeries ℝ κ), P.Monic ∧
      (∀ i, P.coeff i ∈
        localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a))) ∧
      P.eval θ = 0 ∧ absVal (P.derivative.eval θ) = 1 ∧
      θ₀ ∈ localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) ∧
      absVal (θ - θ₀) < 1 ∧
      ∀ x ∈ s, x ∈ localRing (Algebra.adjoin k
        ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a ∪ {θ})) := by
  classical
  -- The local ring `R₀` of `k[A ∪ a]` lies in the closed unit ball and is local.
  have ha1 : ∀ i, absVal (a i) = 1 := ha.absVal_eq
  have hA₀ : ∀ x ∈ Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a), absVal x ≤ 1 :=
    fun x hx => absVal_le_one_of_mem_adjoin (by
      rintro y (hy | ⟨i, rfl⟩)
      exacts [hC.model.2.2.2 y hy, (ha1 i).le]) hx
  let R₀ : Subring Ω := (localRing (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a))).toSubring
  have hB : R₀ ≤ Valuation.integer (absVal (κ := κ)) := fun x hx =>
    absVal_le_one_of_mem_localRing hA₀ hx
  have hloc : ∀ x ∈ R₀, absVal x = 1 → x⁻¹ ∈ R₀ := fun x hx h1 => inv_mem_localRing hx h1
  -- The elements of `s` lie in `Hens(R₀)`, so they are presented by one system over `R₀`.
  have hsH : ∀ x ∈ s, x ∈ hensClosure R₀ := fun x hx => by
    have h := hs x hx
    rw [chartHensel_eq_hensClosure_localRing] at h
    exact h
  let x : Fin s.card → Ω := fun i => (s.equivFin.symm i : Ω)
  obtain ⟨S, hS⟩ := exists_presents_fin x fun i => mem_presentableSubring.1
    (hensClosure_le_presentableSubring hB hloc (hsH _ (s.equivFin.symm i).2))
  obtain ⟨χ, πb, h1, h2, h3⟩ :=
    S.sys.exists_ringHom_of_isSolution (isAdmissiblePoint_subtype hB) S.hY
  let χ' := (Valuation.integer (absVal (κ := κ))).subtype.comp χ
  -- The values of `χ` lie in `Hens(R₀)`.
  have hH := isHenselClosed_hensClosure R₀
  have hπH : ∀ r : R₀, R₀.subtype r ∈ hensClosure R₀ := fun r => le_hensClosure R₀ r.2
  have hres : ∀ e, ∃ c ∈ hensClosure R₀, absVal (χ' e - c) < 1 := by
    intro e
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (S.sys.reduction e)
    refine ⟨R₀.subtype r, hπH r, ?_⟩
    have hred : S.sys.reduction (algebraMap R₀ (SystemEtale S.sys.G) r) =
        Ideal.Quotient.mk _ r := by
      rw [← (SystemEtale.ofPoly S.sys.G).commutes, HenselSystem.reduction_ofPoly,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply]
    have h0 : Ideal.Quotient.mk openUnitBall
        (χ (e - algebraMap R₀ (SystemEtale S.sys.G) r)) = 0 := by
      rw [h3, map_sub, hred, hr, sub_self, map_zero]
    have h4 := mem_openUnitBall.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    rw [map_sub] at h4
    change absVal ((χ e : Ω) - (χ (algebraMap R₀ (SystemEtale S.sys.G) r) : Ω)) < 1 at h4
    rw [h1] at h4
    exact h4
  have hχH := hH.map_mem_of_etale R₀.subtype hπH χ' (fun r => h1 r) (fun e => (χ e).2) hres
  -- The Hensel root of the étale algebra.
  obtain ⟨P, g, θ, hPm, hP0, hP', hg1, ⟨e₀, u, hu1, hθu⟩, hval⟩ :=
    exists_henselRoot_of_etale R₀.subtype χ' (fun r => h1 r) (fun e => (χ e).2)
  have hu0 : χ' u ≠ 0 := fun h => by simp [h] at hu1
  have hθH : θ ∈ hensClosure R₀ := by
    have hθ : θ = χ' e₀ * (χ' u)⁻¹ := by rw [← hθu, mul_inv_cancel_right₀ hu0]
    rw [hθ]
    exact (hensClosure R₀).mul_mem (hχH e₀) (hH.1 _ (hχH u) hu1)
  obtain ⟨θ₀, hθ₀, hθθ₀⟩ := exists_sub_lt_of_mem_hensClosure hloc hB hθH
  -- Polynomials over `R₀` evaluated at `θ` lie in the local ring of `k[A ∪ a ∪ {θ}]`.
  have hR₀₁ : localRing (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a)) ≤
      localRing (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a ∪ {θ})) :=
    localRing_mono (Algebra.adjoin_mono Set.subset_union_left)
  have hθ₁ : θ ∈ localRing (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a ∪ {θ})) :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
  have heval : ∀ p : R₀[X], (p.map R₀.subtype).eval θ ∈
      localRing (Algebra.adjoin k ((C.model : Set Ω) ∪ Set.range a ∪ {θ})) := fun p =>
    eval_mem_of_coeff_mem _ (fun i => by rw [coeff_map]; exact hR₀₁ (p.coeff i).2) hθ₁
  refine ⟨P.map R₀.subtype, θ, θ₀, hPm.map _, fun i => by rw [coeff_map]; exact (P.coeff i).2,
    hP0, hP', hθ₀, hθθ₀, fun y hy => ?_⟩
  -- Each `y ∈ s` is `χ(q(Y)) = p(θ) / g(θ)^n`.
  obtain ⟨q, hq⟩ := hS (s.equivFin ⟨y, hy⟩)
  simp only [x, Equiv.symm_apply_apply] at hq
  obtain ⟨p, n, hp⟩ := hval (SystemEtale.ofPoly S.sys.G q)
  have hχq : χ' (SystemEtale.ofPoly S.sys.G q) = y := (h2 q).trans hq
  rw [hχq] at hp
  have hgn1 : absVal ((g.map R₀.subtype).eval θ ^ n) = 1 := by rw [map_pow, hg1, one_pow]
  have hgn0 : (g.map R₀.subtype).eval θ ^ n ≠ 0 := fun h => by simp [h] at hgn1
  have hy' : y = (p.map R₀.subtype).eval θ * ((g.map R₀.subtype).eval θ ^ n)⁻¹ := by
    rw [← hp, mul_inv_cancel_right₀ hgn0]
  rw [hy']
  exact mul_mem (heval p) (inv_mem_localRing (pow_mem (heval g) n) hgn1)

end Singularity.Charts
