/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2CharZeroMaximal
import Singularity.Valuation.T2ChainExists

/-!
# The chain in residue characteristic 0

This file is part of the Lean work on Target T2 of the milestone HR2 (issue #580), for the case `p = 0`. Target T2 is the tame part of local uniformization in transcendence defect 1. The Lean statements are `Singularity.LocalUniformizationTameCorankOne p r` and `Singularity.PropertyMTameCorankOne p r` in `Singularity/Valuation/TameCorankOne.lean`, and the handbook statement is Volume 9, Theorem 5.1.1. This file proves the field `chain` of `Singularity.T2Assembly.T2Hypotheses 0 r`. The handbook statement is Proposition 5.4.10 of Volume 9.

## Main results

* `Singularity.T2CharZeroChain.henselization_eq`: in the setting of Section 5.4 with `p = 0`, let `K/k(x, t)` be separable. Then `K^h = B(t)^h`, where `B` is the union base.
* `Singularity.T2CharZeroChain.chainExists_zero`: the field `chain` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds (Proposition 5.4.10).

## The proof

Let `N = B(t)^h`. Then `N ⊆ K^h`, and `K^h ⊆ N(α)` for a primitive element `α` of `K` over `k(x, t)`, as in the proof of `Singularity.T2ChainExists.chainExists_holds`. So `K^h` is algebraic over `N`. Each value of `K^h` is the value of a monomial of `B`, and each residue is the residue of an element of `k`. So `K^h` is immediate over `N`. The field `N` is henselian of residue characteristic 0, so it is algebraically maximal (`Singularity.isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero`). So `K^h = N`. The chain of Proposition 5.4.10 then has `n₀ = 1`, `ψ = φ` and no defect step. The element `t` is a coordinate of `N` over `B`. It is transcendental over `B`, because `B` is algebraically maximal and the distance of `t` to `B` is not attained.

## What is not proved

* The result is a result of this project. It has not been checked by a reader outside the project.

## References

* The handbook, Volume 9, Proposition 5.4.10 and Lemma 5.4.1.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T2CharZeroChain

open T1DescentAssembly T2Assembly T2UnionMaximal

universe u

variable {r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k 0] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {φ : V.ValueGroupˣ →* Ωˣ}

/-- **The henselization of `K` in residue characteristic 0** (Volume 9, Proposition 5.4.10 of the handbook, for `p = 0`). In the setting of Section 5.4 with `p = 0`, let `K/k(x, t)` be separable. Then `K^h = B(t)^h`, where `B` is the union base. The field `K^h` is algebraic and immediate over the henselian field `B(t)^h`, and a henselian field of residue characteristic 0 is algebraically maximal. -/
theorem henselization_eq (hS : IsT2Setting r k K Ω V W) (hφ : IsMonomialMap k K V W g x φ)
    {t : K} (hsep : Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K) :
    henselization W.valuation (unionBase k W φ ⊔ adjoin k {algebraMap K Ω t}) =
      henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange := by
  classical
  have : CharZero k := CharP.charP_to_charZero k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set t' := algebraMap K Ω t with ht'
  set B := unionBase k W φ with hB
  set Fh := henselization W.valuation ι.fieldRange with hFh
  set K₀ := adjoin k (insert t (Set.range x)) with hK₀
  set N := henselization W.valuation (B ⊔ k⟮t'⟯) with hN
  have hNhens : IsHenselianIn W.valuation N := (isHenselizationIn_henselization _ _).isHenselianIn
  have hFhhens : IsHenselianIn W.valuation Fh :=
    (isHenselizationIn_henselization _ _).isHenselianIn
  have hBN : B ≤ N := le_sup_left.trans (isHenselizationIn_henselization _ _).le
  have ht'N : t' ∈ N := (isHenselizationIn_henselization W.valuation _).le
    ((le_sup_right : k⟮t'⟯ ≤ B ⊔ k⟮t'⟯) (mem_adjoin_simple_self k t'))
  have hφB : ∀ u, (φ u : Ω) ∈ B := fun u => mem_unionBase φ u
  have ht'Fh : t' ∈ Fh := (isHenselizationIn_henselization W.valuation _).le ⟨t, rfl⟩
  have hBFh : B ≤ Fh := unionBase_le_henselization hφ
  have hNFh : N ≤ Fh := (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hFhhens
    (sup_le hBFh (adjoin_simple_le_iff.2 ht'Fh))
  have hK₀N : ∀ a ∈ K₀, algebraMap K Ω a ∈ N := by
    have : K₀ ≤ N.comap ι := by
      rw [hK₀, adjoin_le_iff]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ht'N
      · show algebraMap K Ω (x i) ∈ N
        rw [← hφ.apply_eq i]
        exact hBN (hφB _)
    exact fun a ha => this ha
  -- The finiteness of `K` over `K₀`.
  have hfin : FiniteDimensional K₀ K := by
    obtain ⟨S, hS'⟩ := hS.data.isFunctionField
    have htop : adjoin K₀ (S : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have ha : a ∈ adjoin k (S : Set K) := hS' ▸ IntermediateField.mem_top
      exact (adjoin_le_iff.2 (subset_adjoin K₀ (S : Set K)) :
        adjoin k (S : Set K) ≤ (adjoin K₀ (S : Set K)).restrictScalars k) ha
    have : FiniteDimensional K₀ (adjoin K₀ (S : Set K)) :=
      finiteDimensional_adjoin fun a _ => (Algebra.IsSeparable.isSeparable K₀ a).isIntegral
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  -- A primitive element `α` of `K` over `K₀`.
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K₀ K
  set α' := algebraMap K Ω α with hα'
  let φ₀ : K₀ →+* N := ((algebraMap K Ω).comp (algebraMap K₀ K)).codRestrict N fun a =>
    hK₀N a a.2
  set P : N[X] := (minpoly K₀ α).map φ₀ with hP
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsSeparable.isSeparable K₀ α).isIntegral)
  have hPα : aeval α' P = 0 := by
    have hcomp : (algebraMap N Ω).comp φ₀ = (algebraMap K Ω).comp (algebraMap K₀ K) := rfl
    rw [hP, aeval_def, eval₂_map, hcomp, hα', ← hom_eval₂, ← aeval_def, minpoly.aeval,
      map_zero]
  have hαalg : IsAlgebraic N α' := ⟨P, hP0, hPα⟩
  -- The field `K^h` lies in `N(α)`.
  have hFhα : Fh ≤ N ⊔ k⟮α'⟯ := by
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
      (isHenselianIn_sup_adjoin W.valuation hNhens hαalg) ?_
    intro z hz
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have htop : K₀ ⊔ k⟮α⟯ = ⊤ := by
      rw [← restrictScalars_adjoin_eq_sup, hα, restrictScalars_top]
    have hle : K₀ ⊔ k⟮α⟯ ≤ (N ⊔ k⟮α'⟯).comap ι := by
      refine sup_le (fun b hb => (le_sup_left : N ≤ N ⊔ k⟮α'⟯) (hK₀N b hb)) ?_
      rw [adjoin_simple_le_iff]
      exact (le_sup_right : k⟮α'⟯ ≤ N ⊔ k⟮α'⟯) (mem_adjoin_simple_self k α')
    exact hle (htop ▸ IntermediateField.mem_top : a ∈ K₀ ⊔ k⟮α⟯)
  -- The field `K^h` is algebraic and immediate over `N`.
  set E : IntermediateField N Ω := extendScalars hNFh with hE
  have halg : Algebra.IsAlgebraic N E := by
    have : Algebra.IsAlgebraic N N⟮α'⟯ := isAlgebraic_adjoin_simple hαalg.isIntegral
    refine ⟨fun z => ?_⟩
    have hz : (z : Ω) ∈ N⟮α'⟯ := by
      have h := hFhα ((mem_extendScalars hNFh).1 z.2)
      rwa [← restrictScalars_adjoin_eq_sup] at h
    exact isAlgebraic_iff.2
      ((isAlgebraic_iff (x := (⟨z, hz⟩ : N⟮α'⟯))).1 (Algebra.IsAlgebraic.isAlgebraic _))
  have himm : IsImmediateIn W.valuation E := by
    refine ⟨fun y hy hy0 => ?_, fun y _ hy => ?_⟩
    · obtain ⟨u, hu⟩ := exists_valuation_monomial_eq hS hφ ((mem_extendScalars hNFh).1 hy) hy0
      exact ⟨⟨_, hBN (hφB u)⟩, hu.symm⟩
    · obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS (le_of_eq hy)
      exact ⟨algebraMap k N e, he⟩
  have hmax := isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero W hNhens
    (valuation_natCast_eq_one_of_charZero W.valuation fun _ hc =>
      valuation_algebraMap_eq_one_of_isT2Setting hS hc)
  have hEbot := hmax E halg himm
  refine le_antisymm hNFh fun z hz => ?_
  have hzE : z ∈ E := (mem_extendScalars hNFh).2 hz
  rw [hEbot, IntermediateField.mem_bot] at hzE
  obtain ⟨c, rfl⟩ := hzE
  exact c.2

/-- **The chain exists for `p = 0`** (Volume 9, Proposition 5.4.10 of the handbook). The field `chain` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds. Take `n₀ = 1`, `ψ = φ`, no defect step, and `L_0 = B(t)^h`. By `henselization_eq`, `B(t)^h = K^h`, and `K^h` contains the monomials. The element `t` is a coordinate of `B(t)^h` over `B`: the field `B(t)^h` lies in `K^h`, so it is immediate over `B`, and `t` is transcendental over `B` because `B` is algebraically maximal (`Singularity.T2CharZeroMaximal.unionBaseMaximal_zero`) and the distance of `t` to `B` is not attained. -/
theorem chainExists_zero (r : ℕ) : T2Assembly.ChainExists.{u} 0 r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ t hd hφ hind hsep hdist
  set t' := algebraMap K Ω t with ht'
  set B := unionBase k W φ with hB
  set Fh := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hFh
  set N := henselization W.valuation (B ⊔ k⟮t'⟯) with hN
  have hNFh : N = Fh := henselization_eq hS hφ hsep
  have hBN : B ≤ N := le_sup_left.trans (isHenselizationIn_henselization _ _).le
  have ht'N : t' ∈ N := (isHenselizationIn_henselization W.valuation _).le
    ((le_sup_right : k⟮t'⟯ ≤ B ⊔ k⟮t'⟯) (mem_adjoin_simple_self k t'))
  have hvalN : ∀ u ∈ N, u ≠ 0 → ∃ b ∈ B, W.valuation u = W.valuation b := by
    intro u hu hu0
    obtain ⟨w, hw⟩ := exists_valuation_monomial_eq hS hφ (hNFh.le hu) hu0
    exact ⟨φ w, mem_unionBase φ w, hw.symm⟩
  have hresN : ∀ u ∈ N, W.valuation u = 1 → ∃ b ∈ B, W.valuation (u - b) < 1 := by
    intro u _ hu
    obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS (le_of_eq hu)
    exact ⟨algebraMap k Ω e, B.algebraMap_mem e, he⟩
  obtain ⟨y, hy0, hy⟩ := hdist
  have hcoord : IsCoordinateOver W B N t' := by
    refine ⟨?_, rfl, hvalN, hresN, ⟨y, hy0, hy⟩⟩
    intro halg
    have hmaxl := T2CharZeroMaximal.unionBaseMaximal_zero r k K Ω V W hS g x φ hd hφ
    obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmaxl halg
    have hbB : (b : Ω) ∈ B := b.2
    have hu : t' - b ∈ N := sub_mem ht'N (hBN hbB)
    have hy0' : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
    have hu0 : t' - b ≠ 0 := by
      intro h
      have h' := hy b hbB
      rw [h, map_zero] at h'
      exact hy0' (le_antisymm h' zero_le)
    obtain ⟨b', hb'B, hlt⟩ := T1Perturbation.exists_sub_lt_of_immediate hBN hvalN hresN hu hu0
    have h2 := hb ⟨b + b', add_mem hbB hb'B⟩
    have h3 : t' - algebraMap B Ω ⟨b + b', add_mem hbB hb'B⟩ = t' - b - b' := by
      show t' - (b + b') = _
      ring
    rw [h3] at h2
    exact absurd (lt_of_lt_of_le hlt h2) (lt_irrefl _)
  refine ⟨1, φ, 0, fun _ => 0, fun _ => N, one_pos, Nat.coprime_one_left 0, fun u => pow_one _,
    hcoord, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
  refine le_antisymm (hNFh.le.trans le_sup_left) (sup_le hNFh.symm.le ?_)
  rw [adjoin_le_iff]
  rintro _ ⟨u, rfl⟩
  exact hBN (mem_unionBase φ u)

end T2CharZeroChain

end Singularity
