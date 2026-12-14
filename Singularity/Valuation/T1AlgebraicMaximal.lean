/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1BasePBasis
import Singularity.Valuation.T1HenselInvariance
import Singularity.Valuation.T1TowerPGroup

/-!
# Algebraic maximality of the base field of Target T1

This file is part of the Lean proof of Target T1 (milestone S10). It treats part (c) of the proof of the hypothesis H2 for the base field `K = B^h` = `Singularity.t1Base k ε`. Here `B = k(x_1, ..., x_m)`, `Ω` is the algebraic closure of the field `LF` of locally finite Hahn series, and `W` is the valuation ring of `Ω` over the valuation ring of `LF`. The goal is that `K` has no proper immediate algebraic extension inside `Ω`. This file reduces the goal to two named hypotheses on the extensions of `K` of degree prime to `p`, and proves the rest.

## Main definitions

* `Singularity.IsImmediateWithin W F E`: for subsets `F` and `E` of a field `Ω` with a valuation ring `W`, each nonzero `z ∈ E` has an element `a ∈ F` with `v(z - a) < v(z)`. For subfields `F ⊆ E` this is the usual criterion for an immediate extension: the same value group and the same residue field.
* `Singularity.IsAlgebraicallyMaximalWithin W F`: each element `α ∈ Ω` algebraic over `F` with `F(α)` immediate over `F` lies in `F`. So `F` has no proper immediate algebraic extension inside `Ω`.
* `Singularity.TameCompositumImmediate W K p`: for each finite extension `F` of `K` inside `Ω` of degree prime to `p`, and each finite immediate extension `E` of `K` inside `Ω`, the compositum `FE` is immediate over `F`. This is Step 5 of part (c) (item (c3) of the audit).
* `Singularity.TameArtinSchreierClosed W K p`: each finite extension `F` of `K` inside `Ω` of degree prime to `p` has no immediate Artin-Schreier extension inside `Ω`. This is Step 7 of part (c), with Step 4 (item (c4) of the audit).
* `Singularity.t1Char k ε`: the character `g ↦ v_W(x ^ (ε⁻¹ g))`. With this character the valuation `Singularity.t1Valuation` of `K` is the restriction of the valuation of `W` (`Singularity.t1Valuation_t1Char`).

## Main results

* `Singularity.mem_of_isImmediateIn_of_coprime`: **the trace lemma** (Step 3 of part (c), item (c2) of the audit). Let `K` be a henselian subfield of `Ω` of characteristic `p`, and let `β ∈ Ω` be separable over `K` of degree `n` prime to `p`, with `K(β)` immediate over `K`. Then `β ∈ K`.
* `Singularity.mem_of_isSeparable_of_isImmediateIn`: **the separable case** (Steps 2, 3 and 6 of part (c), item (c5) of the audit). Let `Ω` be algebraically closed of characteristic `p`, and let `K` be henselian. Under the two hypotheses above, each `β ∈ Ω` separable over `K` with `K(β)` immediate over `K` lies in `K`.
* `Singularity.immediateOver_of_isImmediateIn`: an immediate intermediate field of `Ω / K` in the sense of `Singularity.IsImmediateWithin` is a `Singularity.ImmediateOver` extension of `K` for the valuation of `W`.
* `Singularity.artinSchreier_mem_t1Base`: Theorem A of part (a) for `W`: `K` has no immediate Artin-Schreier extension inside `Ω`. So the hypothesis `Singularity.TameArtinSchreierClosed` holds for the extension `F = K` of degree `1`.
* `Singularity.isAlgebraicallyMaximalIn_t1Base`: **`K` is algebraically maximal in `Ω`**, under the hypotheses `Singularity.TameCompositumImmediate` and `Singularity.TameArtinSchreierClosed` for `K`. The field `k` is a perfect field of characteristic `p`.

## The proof

Let `α ∈ Ω` be algebraic over `K` with `K(α)` immediate over `K`.

Step 1 (the inseparable part). Some power `α ^ (p ^ n)` is separable over `K` (`Polynomial.exists_separable_of_irreducible`). Suppose that each separable element with an immediate extension lies in `K`. Then `α ^ (p ^ n) ∈ K`. Now go down: if `y ∈ K(α)` and `y ^ p ∈ K`, then `y ∈ K` by Theorem B (`Singularity.t1_mem_range_of_pow_eq`, from the graded `p`-basis of `K`). So `α ∈ K`.

Step 2 (Galois and Sylow). Let `β` be separable with `K(β)` immediate. Let `N` be the splitting field of the minimal polynomial of `β` in `Ω`. It is finite Galois over `K`. Let `S` be a Sylow `p`-subgroup of `G = Gal(N / K)`, and `F' = N^S`. Then `[F' : K]` is the index of `S`, so it is prime to `p`.

Step 3 (`β ∈ F'`). Then the degree of `β` divides `[F' : K]`, so it is prime to `p`. Let `b = Tr(β) / n`, the mean of the conjugates of `β`. The conjugates `β'` of `β` have `v(β' - a) = v(β - a)` for each `a ∈ K`, by the uniqueness of the extension of a henselian valuation (`Singularity.valuation_aeval_eq_of_isConjRoot`). So `v(n (β - b)) = v(∑ (β - β')) ≤ v(β - a)`, and `v(n) = 1` because `p` does not divide `n`. So `b` is a best approximation of `β` in `K`. If `β ≠ b`, the immediate extension `K(β)` gives `a` with `v(β - b - a) < v(β - b)`. This is false. So `β = b ∈ K`.

Step 6 (`β ∉ F'`). The extension `N / F'` is Galois and its group `S` is a `p`-group. The Artin-Schreier tower from `F'` to `F'(β)` (`Singularity.exists_artinSchreier_tower_le_of_isPGroup`) has a first step `θ ∈ F'(β)` with `θ ∉ F'` and `θ ^ p - θ ∈ F'`. By `Singularity.TameCompositumImmediate` the compositum `F' K(β)` is immediate over `F'`, so `F'(θ)` is immediate over `F'`. By `Singularity.TameArtinSchreierClosed`, `θ ∈ F'`. This is a contradiction.

## The hypotheses

Both hypotheses are about the finite extensions `F` of `K` inside `Ω` of degree prime to `p`. They are true when `k` is algebraically closed of characteristic `p`. The proof in the audit is as follows.

* `Singularity.TameArtinSchreierClosed`. The extension `F / K` is tame: the residue field is `k`, and the defect is `1` because the degree is prime to `p`. So `F` is the henselization of `k(x ^ Γ'')` for its value group `Γ'' ≅ ℤ^m`, and `F` is again a base field `t1Base k ε''`. Theorem A (`Singularity.t1_artinSchreier_mem_range`) for `t1Base k ε''` gives the claim. The identification of `F` with a base field, with its Hahn embedding, is not done in Lean.
* `Singularity.TameCompositumImmediate`. Let `Γ_F` be the value group of `F` and `Δ` the value group of `FE`. The fundamental inequality over `E` gives `[Δ : Γ] ≤ [FE : E] ≤ [F : K] = [Γ_F : Γ]`. Since `Γ_F ⊆ Δ`, the groups are equal. All residue fields are `k`. The fundamental inequality for `W` and the equality `[F : K] = [Γ_F : Γ]` are not done in Lean.

## What is not proved

* The two hypotheses above are not proved here.
* Part D2 of the audit (algebraic maximality gives best approximations, by Kaplansky's theorem) is not in this file. So the hypothesis `Singularity.T1AlgebraicBestApproximation` is not proved here.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.5 (the base field of the T1 chain).
* The audit of H2 for `K = k(x)^h`, Section 5 (part (c)).
-/

open IntermediateField Module Polynomial

namespace Singularity

section General

variable {Ω : Type*} [Field Ω]

/-- **An immediate extension inside `Ω`.** Each nonzero `z ∈ E` has an element `a ∈ F` with `v(z - a) < v(z)`, for the valuation `v` of the valuation ring `W`. For subfields `F ⊆ E` this says that `E / F` is immediate: the same value group and the same residue field. -/
def IsImmediateWithin (W : ValuationSubring Ω) (F E : Set Ω) : Prop :=
  ∀ z ∈ E, z ≠ 0 → ∃ a ∈ F, W.valuation (z - a) < W.valuation z

/-- An immediate extension stays immediate for a larger base and a smaller top. -/
theorem IsImmediateWithin.mono {W : ValuationSubring Ω} {F F' E E' : Set Ω} (h : IsImmediateWithin W F E)
    (hF : F ⊆ F') (hE : E' ⊆ E) : IsImmediateWithin W F' E' := fun z hz hz0 =>
  let ⟨a, ha, hlt⟩ := h z (hE hz) hz0
  ⟨a, hF ha, hlt⟩

/-- **An algebraically maximal subfield of `Ω`.** Each element `α ∈ Ω` algebraic over `F` with `F(α)` immediate over `F` lies in `F`. So `F` has no proper immediate algebraic extension inside `Ω`. -/
def IsAlgebraicallyMaximalWithin (W : ValuationSubring Ω) (F : Subfield Ω) : Prop :=
  ∀ α : Ω, IsAlgebraic F α → IsImmediateWithin W F (F⟮α⟯ : Set Ω) → α ∈ F

/-- **The compositum with a tame extension is immediate** (Step 5 of part (c)). For each finite extension `F` of `K` inside `Ω` of degree prime to `p`, and each finite immediate extension `E` of `K` inside `Ω`, the compositum `FE` is immediate over `F`. -/
def TameCompositumImmediate (W : ValuationSubring Ω) (K : Subfield Ω) (p : ℕ) : Prop :=
  ∀ F E : IntermediateField K Ω, FiniteDimensional K F → (finrank K F).Coprime p →
    FiniteDimensional K E → IsImmediateWithin W K E → IsImmediateWithin W F (F ⊔ E : IntermediateField K Ω)

/-- **No immediate Artin-Schreier extension of a tame extension** (Steps 4 and 7 of part (c)). Let `F` be a finite extension of `K` inside `Ω` of degree prime to `p`, and let `θ ∈ Ω` with `θ ^ p - θ ∈ F` and `F(θ)` immediate over `F`. Then `θ ∈ F`. -/
def TameArtinSchreierClosed (W : ValuationSubring Ω) (K : Subfield Ω) (p : ℕ) : Prop :=
  ∀ F : IntermediateField K Ω, FiniteDimensional K F → (finrank K F).Coprime p →
    ∀ θ : Ω, θ ^ p - θ ∈ F → IsImmediateWithin W F (F ⊔ K⟮θ⟯ : IntermediateField K Ω) → θ ∈ F

/-- The sum of a multiset of elements of value at most `g` has value at most `g`. -/
theorem valuation_multiset_sum_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation Ω Γ₀) {s : Multiset Ω} {g : Γ₀} (h : ∀ x ∈ s, v x ≤ g) : v s.sum ≤ g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact v.map_add_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

/-- In characteristic `p`, a natural number prime to `p` has value `1`. -/
theorem valuation_natCast_eq_one_of_coprime {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ}
    [hp : Fact p.Prime] [CharP Ω p] (v : Valuation Ω Γ₀) {n : ℕ} (hn : n.Coprime p) :
    v (n : Ω) = 1 := by
  have hn0 : (n : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  have hfrob : (n : Ω) ^ p = n := by
    have h := map_natCast (frobenius Ω p) n
    rwa [frobenius_def] at h
  have hv0 : 0 < v (n : Ω) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact hn0
  have hvp : v (n : Ω) ^ p = v (n : Ω) := by rw [← map_pow, hfrob]
  rcases lt_trichotomy (v (n : Ω)) 1 with h | h | h
  · exact absurd hvp (pow_lt_self_of_lt_one₀ hv0 h hp.out.one_lt).ne
  · exact h
  · exact absurd hvp (lt_self_pow₀ h hp.out.one_lt).ne'

/-- **The trace lemma** (Step 3 of part (c)). Let `K` be a subfield of `Ω` of characteristic `p` with a henselian valuation ring `W ∩ K`. Let `β ∈ Ω` be separable over `K`, with its minimal polynomial split in `Ω` and of degree prime to `p`. If `K(β)` is immediate over `K`, then `β ∈ K`.

The mean `b` of the conjugates of `β` is in `K`. Each conjugate `β'` has `v(β' - a) = v(β - a)` for `a ∈ K`, so `v(β - b) ≤ v(β - a)` for each `a ∈ K`. An immediate extension has no best approximation outside `K`. -/
theorem mem_of_isImmediateIn_of_coprime {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
    (W : ValuationSubring Ω) (K : Subfield Ω)
    [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))] {β : Ω}
    (hsep : IsSeparable K β) (hsp : ((minpoly K β).map (algebraMap K Ω)).Splits)
    (hn : (minpoly K β).natDegree.Coprime p) (hβ : IsImmediateWithin W K (K⟮β⟯ : Set Ω)) : β ∈ K := by
  have hint : IsIntegral K β := hsep.isIntegral
  set f := minpoly K β with hf
  set n := f.natDegree with hndef
  have : CharP K p := (algebraMap K Ω).charP (algebraMap K Ω).injective p
  have hmon : f.Monic := minpoly.monic hint
  have hcard : (f.map (algebraMap K Ω)).roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hsum : algebraMap K Ω f.nextCoeff = -(f.map (algebraMap K Ω)).roots.sum := by
    rw [← nextCoeff_map (algebraMap K Ω).injective]
    exact hsp.nextCoeff_eq_neg_sum_roots_of_monic (hmon.map _)
  have hnK : (n : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  set b : K := -f.nextCoeff / n with hb
  have hkey : (n : Ω) * (β - algebraMap K Ω b) =
      ((f.map (algebraMap K Ω)).roots.map fun r => β - r).sum := by
    have hnΩ : (n : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap K Ω)]
      exact (_root_.map_ne_zero _).2 hnK
    have hroots : (f.map (algebraMap K Ω)).roots.sum = -algebraMap K Ω f.nextCoeff := by
      rw [hsum, neg_neg]
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id', hroots, hb, map_div₀, map_neg, map_natCast, mul_sub]
    congr 1
    field_simp
  have hconj : ∀ r ∈ (f.map (algebraMap K Ω)).roots, ∀ a : K,
      W.valuation (r - algebraMap K Ω a) = W.valuation (β - algebraMap K Ω a) := by
    intro r hr a
    have hr' : aeval r f = 0 := by
      rw [mem_roots (hmon.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have h := valuation_aeval_eq_of_isConjRoot W.valuation hsep hsp
      (isConjRoot_of_aeval_eq_zero hint hr') (X - C a)
    simpa using h
  have hle : ∀ a : K, W.valuation (β - algebraMap K Ω b) ≤ W.valuation (β - algebraMap K Ω a) := by
    intro a
    have h1 : W.valuation ((n : Ω) * (β - algebraMap K Ω b)) = W.valuation (β - algebraMap K Ω b) := by
      rw [map_mul, valuation_natCast_eq_one_of_coprime W.valuation hn, one_mul]
    rw [← h1, hkey]
    refine valuation_multiset_sum_le W.valuation fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hsub : β - r = (β - algebraMap K Ω a) - (r - algebraMap K Ω a) := by ring
    rw [hsub]
    exact (Valuation.map_sub _ _ _).trans (by rw [hconj r hr a, max_self])
  by_contra hβK
  have hz0 : β - algebraMap K Ω b ≠ 0 := by
    intro h
    apply hβK
    rw [sub_eq_zero.1 h]
    exact b.2
  have hzmem : β - algebraMap K Ω b ∈ (K⟮β⟯ : Set Ω) :=
    sub_mem (mem_adjoin_simple_self K β) (IntermediateField.algebraMap_mem _ b)
  obtain ⟨a, ha, hlt⟩ := hβ _ hzmem hz0
  have h2 := hle (b + ⟨a, ha⟩)
  rw [map_add] at h2
  have h3 : β - (algebraMap K Ω b + algebraMap K Ω ⟨a, ha⟩) = β - algebraMap K Ω b - a := by
    rw [sub_add_eq_sub_sub]
    rfl
  rw [h3] at h2
  exact not_lt_of_ge h2 hlt

variable [IsAlgClosed Ω]

/-- **The separable case** (Steps 2, 3 and 6 of part (c)). Let `Ω` be algebraically closed of characteristic `p`, with a valuation ring `W`, and let `K` be a subfield with `W ∩ K` henselian. Suppose `Singularity.TameCompositumImmediate` and `Singularity.TameArtinSchreierClosed` for `K`. Let `β ∈ Ω` be separable over `K` with `K(β)` immediate over `K`. Then `β ∈ K`.

Let `N` be the splitting field of the minimal polynomial of `β`, `S` a Sylow `p`-subgroup of `Gal(N / K)`, and `F' = N^S`. If `β ∈ F'`, the degree of `β` is prime to `p` and the trace lemma applies. If `β ∉ F'`, the Artin-Schreier tower of `F'(β) / F'` has a first step `θ`. It lies in the compositum of `F'` and `K(β)`, which is immediate over `F'`. So `θ ∈ F'`, a contradiction. -/
theorem mem_of_isSeparable_of_isImmediateIn {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
    (W : ValuationSubring Ω) (K : Subfield Ω)
    [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))]
    (hI : TameCompositumImmediate W K p) (hA : TameArtinSchreierClosed W K p) {β : Ω}
    (hsep : IsSeparable K β) (hβ : IsImmediateWithin W K (K⟮β⟯ : Set Ω)) : β ∈ K := by
  classical
  have hint : IsIntegral K β := hsep.isIntegral
  have hsp : ((minpoly K β).map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  let N : IntermediateField K Ω := adjoin K ((minpoly K β).rootSet Ω)
  have : (minpoly K β).IsSplittingField K N := adjoin_rootSet_isSplittingField hsp
  have : FiniteDimensional K N := IsSplittingField.finiteDimensional N (minpoly K β)
  have : IsGalois K N := IsGalois.of_separable_splitting_field (p := minpoly K β) hsep
  have hβN : β ∈ N := subset_adjoin K _ (by
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hint, minpoly.aeval K β⟩)
  let β' : N := ⟨β, hβN⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p (N ≃ₐ[K] N)))
  let F' : IntermediateField K N := fixedField (S : Subgroup (N ≃ₐ[K] N))
  have hdeg : finrank K F' = (S : Subgroup (N ≃ₐ[K] N)).index := by
    have h1 := Module.finrank_mul_finrank K F' N
    have h2 : finrank F' N = Nat.card (S : Subgroup (N ≃ₐ[K] N)) :=
      finrank_fixedField_eq_card (S : Subgroup (N ≃ₐ[K] N))
    rw [h2, ← IsGalois.card_aut_eq_finrank K N, ← Subgroup.index_mul_card (S : Subgroup (N ≃ₐ[K] N))] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have hcop : (finrank K F').Coprime p := by
    rw [hdeg]
    exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (S.not_dvd_index)).symm
  by_cases hβF : β' ∈ F'
  · -- Step 3: the degree of `β` is prime to `p`.
    let c : F' := ⟨β', hβF⟩
    have hc : minpoly K β = minpoly K c := by
      have e1 : minpoly K β = minpoly K β' :=
        minpoly.algebraMap_eq (algebraMap N Ω).injective β'
      have e2 : minpoly K β' = minpoly K c :=
        minpoly.algebraMap_eq (algebraMap F' N).injective c
      rw [e1, e2]
    have hcint : IsIntegral K c := Algebra.IsIntegral.isIntegral c
    have hdvd : (minpoly K β).natDegree ∣ finrank K F' := by
      rw [hc]
      exact minpoly.degree_dvd hcint
    exact mem_of_isImmediateIn_of_coprime W K hsep hsp (Nat.Coprime.coprime_dvd_left hdvd hcop) hβ
  · -- Step 6: an Artin-Schreier step over `F'`.
    exfalso
    have : FiniteDimensional F' N := Module.Finite.right K F' N
    have : CharP N p := (algebraMap N Ω).charP (algebraMap N Ω).injective p
    have : CharP F' p := (algebraMap F' N).charP (algebraMap F' N).injective p
    have hG : IsPGroup p (N ≃ₐ[F'] N) :=
      S.isPGroup'.of_equiv ((MulEquiv.subgroupCongr
        (fixingSubgroup_fixedField (S : Subgroup (N ≃ₐ[K] N))).symm).trans (fixingSubgroupEquiv F'))
    obtain ⟨n, E, θ, h0, hn, hstep⟩ :=
      exists_artinSchreier_tower_le_of_isPGroup p hG (adjoin F' {β'})
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hβF
      have hmem : β' ∈ (⊥ : IntermediateField F' N) := by
        rw [← h0, hn]
        exact mem_adjoin_simple_self F' β'
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 hmem
      rw [← hx]
      exact x.2
    obtain ⟨hE1, hθ0, hθp, -⟩ := hstep 0 (Nat.pos_of_ne_zero hn0)
    have hmono : ∀ j, 1 ≤ j → j ≤ n → E 1 ≤ E j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih =>
        intro hjn
        rw [(hstep j (by omega)).1]
        exact (ih (by omega)).trans le_sup_left
    have hθE : θ 0 ∈ adjoin F' {β'} := by
      rw [← hn]
      refine hmono n (Nat.one_le_iff_ne_zero.2 hn0) le_rfl ?_
      rw [hE1]
      exact (le_sup_right : F'⟮θ 0⟯ ≤ E 0 ⊔ F'⟮θ 0⟯) (mem_adjoin_simple_self F' (θ 0))
    have hθF : θ 0 ∉ F' := by
      intro h
      apply hθ0
      rw [h0]
      exact IntermediateField.mem_bot.2 ⟨⟨θ 0, h⟩, rfl⟩
    have hθpF : θ 0 ^ p - θ 0 ∈ F' := by
      rw [h0] at hθp
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 hθp
      rw [← hx]
      exact x.2
    -- Transfer to `Ω`.
    let FΩ : IntermediateField K Ω := F'.map N.val
    have hFΩ : FiniteDimensional K FΩ := LinearEquiv.finiteDimensional (F'.equivMap N.val).toLinearEquiv
    have hFΩdeg : finrank K FΩ = finrank K F' := (F'.equivMap N.val).toLinearEquiv.finrank_eq.symm
    let T : IntermediateField K N := (FΩ ⊔ K⟮β⟯).comap N.val
    have hFT : F' ≤ T := fun x hx => (le_sup_left : FΩ ≤ FΩ ⊔ K⟮β⟯) ⟨x, hx, rfl⟩
    have hβT : β' ∈ T := (le_sup_right : K⟮β⟯ ≤ FΩ ⊔ K⟮β⟯) (mem_adjoin_simple_self K β)
    have hθT : θ 0 ∈ T := by
      have hle : adjoin F' {β'} ≤ extendScalars hFT := by
        rw [adjoin_simple_le_iff]
        exact hβT
      exact hle hθE
    have hθΩ : (θ 0 : Ω) ∈ FΩ ⊔ K⟮β⟯ := hθT
    have himm : IsImmediateWithin W FΩ (FΩ ⊔ K⟮β⟯ : IntermediateField K Ω) :=
      hI FΩ K⟮β⟯ hFΩ (hFΩdeg ▸ hcop) (adjoin.finiteDimensional hint) hβ
    have himm' : IsImmediateWithin W FΩ (FΩ ⊔ K⟮(θ 0 : Ω)⟯ : IntermediateField K Ω) :=
      himm.mono subset_rfl (sup_le le_sup_left (adjoin_simple_le_iff.2 hθΩ))
    have hθpΩ : (θ 0 : Ω) ^ p - θ 0 ∈ FΩ := ⟨θ 0 ^ p - θ 0, hθpF, rfl⟩
    obtain ⟨y, hy, hyθ⟩ := hA FΩ hFΩ (hFΩdeg ▸ hcop) _ hθpΩ himm'
    have : y = θ 0 := Subtype.val_injective hyθ
    exact hθF (this ▸ hy)

end General

section T1

variable {σ k Γ' : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [Fintype σ] [DecidableEq σ]

/-- The image of a Laurent monomial in Hahn series. -/
theorem hahnHenselizationEmbedding_t1Monomial (ε : (σ → ℤ) ≃+ Γ') (γ : σ → ℤ) :
    hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Monomial k ε γ) = HahnSeries.single (ε γ) 1 := by
  have h := hahnHenselizationEmbedding_t1_monomial (k := k) ε 1 γ
  rwa [map_one, one_mul] at h

variable (k) in
/-- **The character of `W` on the monomials.** The value `v_W(x ^ (ε⁻¹ g))` of the Laurent monomial with exponent `ε⁻¹ g`, in the value group of `W`. -/
noncomputable def t1Char (ε : (σ → ℤ) ≃+ Γ') : AddChar Γ' (hahnClosureValuationSubring Γ' k).ValueGroup where
  toFun g := (hahnClosureValuationSubring Γ' k).valuation (t1Monomial k ε (ε.symm g) : HahnClosure Γ' k)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [AddChar.map_add_eq_mul]

/-- The character `Singularity.t1Char k ε` reverses the order. -/
theorem le_iff_t1Char (ε : (σ → ℤ) ≃+ Γ') (g g' : Γ') : g ≤ g' ↔ t1Char k ε g' ≤ t1Char k ε g := by
  set W := hahnClosureValuationSubring Γ' k
  have hm : ∀ h : Γ', (t1Monomial k ε (ε.symm h) : HahnClosure Γ' k) ≠ 0 := fun h => by
    rw [Ne, ZeroMemClass.coe_eq_zero]
    exact (AddChar.val_isUnit _ _).ne_zero
  have hsplit : (t1Monomial k ε (ε.symm g') : HahnClosure Γ' k) =
      (t1Monomial k ε (ε.symm (g' - g)) : HahnClosure Γ' k) * (t1Monomial k ε (ε.symm g) : HahnClosure Γ' k) := by
    rw [← Subfield.coe_mul, ← AddChar.map_add_eq_mul, ← map_add, sub_add_cancel]
  have hpos : 0 < W.valuation (t1Monomial k ε (ε.symm g) : HahnClosure Γ' k) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact hm g
  show g ≤ g' ↔ W.valuation (t1Monomial k ε (ε.symm g') : HahnClosure Γ' k) ≤
    W.valuation (t1Monomial k ε (ε.symm g) : HahnClosure Γ' k)
  rw [hsplit, map_mul, mul_le_iff_le_one_left hpos, ValuationSubring.valuation_le_one_iff,
    mem_hahnClosureValuationSubring_iff_orderTop, hahnHenselizationEmbedding_t1Monomial,
    AddEquiv.apply_symm_apply, HahnSeries.orderTop_single one_ne_zero, ← WithTop.coe_zero,
    WithTop.coe_le_coe, sub_nonneg]

/-- **The valuation of `K` is the restriction of `W`.** With the character `Singularity.t1Char k ε`, the valuation `Singularity.t1Valuation` of `K` is the valuation of `W` on `K`. -/
theorem t1Valuation_t1Char (ε : (σ → ℤ) ≃+ Γ') (y : t1Base k ε) :
    t1Valuation k ε (t1Char k ε) (le_iff_t1Char ε) y =
      (hahnClosureValuationSubring Γ' k).valuation (y : HahnClosure Γ' k) := by
  set W := hahnClosureValuationSubring Γ' k
  set v := t1Valuation k ε (t1Char k ε) (le_iff_t1Char ε)
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨γ, hγ⟩ := exists_t1Valuation_eq ε (t1Char k ε) (le_iff_t1Char ε) hy
  set m := t1Monomial k ε γ
  have hm0 : m ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
  set u := y * m⁻¹ with hu
  have hvu : v u = 1 := by
    rw [hu, map_mul, map_inv₀, hγ, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hm0)]
  have hmem : ∀ z : t1Base k ε, v z = 1 → W.valuation (z : HahnClosure Γ' k) ≤ 1 := fun z hz => by
    have h : z ∈ v.valuationSubring := (Valuation.mem_valuationSubring_iff _ _).2 hz.le
    rw [valuationSubring_t1Valuation] at h
    exact (ValuationSubring.valuation_le_one_iff _ _).2 h
  have hu0 : u ≠ 0 := mul_ne_zero hy (inv_ne_zero hm0)
  have hWu : W.valuation (u : HahnClosure Γ' k) = 1 := by
    have h1 := hmem u hvu
    have h2 := hmem u⁻¹ (by rw [map_inv₀, hvu, inv_one])
    have hpos : 0 < W.valuation (u : HahnClosure Γ' k) := by
      rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, ZeroMemClass.coe_eq_zero]
      exact hu0
    rw [Subfield.coe_inv, map_inv₀, inv_le_one₀ hpos] at h2
    exact le_antisymm h1 h2
  have hy' : (y : HahnClosure Γ' k) = (u : HahnClosure Γ' k) * (m : HahnClosure Γ' k) := by
    rw [← Subfield.coe_mul, hu, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
  rw [hγ, t1Valuation_t1Monomial, hy', map_mul, hWu, one_mul]
  show W.valuation (t1Monomial k ε (ε.symm (ε γ)) : HahnClosure Γ' k) = _
  rw [AddEquiv.symm_apply_apply]

/-- **An immediate extension inside `Ω` is `ImmediateOver`.** Let `E` be an intermediate field of `Ω / K` with `Singularity.IsImmediateWithin W K E`. Then `E`, with the valuation of `W`, is an immediate extension of `K` with the valuation `Singularity.t1Valuation k ε (Singularity.t1Char k ε)`. -/
theorem immediateOver_of_isImmediateIn (ε : (σ → ℤ) ≃+ Γ')
    (E : IntermediateField (t1Base k ε) (HahnClosure Γ' k))
    (hE : IsImmediateWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) E) :
    ImmediateOver (t1Valuation k ε (t1Char k ε) (le_iff_t1Char ε))
      ((hahnClosureValuationSubring Γ' k).valuation.comap (algebraMap E (HahnClosure Γ' k))) where
  valuation_algebraMap c := (t1Valuation_t1Char ε c).symm
  exists_valuation_eq y hy := by
    have hy' : (y : HahnClosure Γ' k) ≠ 0 := by
      rw [Ne, ZeroMemClass.coe_eq_zero]
      exact hy
    obtain ⟨a, ha, hlt⟩ := hE y y.2 hy'
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [t1Valuation_t1Char]
    show (hahnClosureValuationSubring Γ' k).valuation (y : HahnClosure Γ' k) = _
    rw [Valuation.map_sub_swap] at hlt
    exact (Valuation.map_eq_of_sub_lt _ hlt).symm
  exists_valuation_sub_lt_one y hy := by
    have hy' : (y : HahnClosure Γ' k) ≠ 0 := by
      intro h
      have h0 : y = 0 := Subtype.ext h
      rw [h0, map_zero] at hy
      exact zero_ne_one hy
    obtain ⟨a, ha, hlt⟩ := hE y y.2 hy'
    refine ⟨⟨a, ha⟩, ?_⟩
    have hy1 : (hahnClosureValuationSubring Γ' k).valuation (y : HahnClosure Γ' k) = 1 := hy
    rw [← hy1]
    exact hlt

omit [Fintype σ] in
/-- The field `Ω` has characteristic `p`. -/
theorem charP_hahnClosure (ε : (σ → ℤ) ≃+ Γ') (p : ℕ) [CharP k p] : CharP (HahnClosure Γ' k) p :=
  have := charP_t1Base (k := k) ε p
  charP_of_injective_algebraMap' (t1Base k ε) p

omit [Fintype σ] in
/-- The valuation ring `W ∩ K` is henselian, in the form used by `Singularity.valuation_aeval_eq_of_isConjRoot`. -/
theorem henselianLocalRing_t1Base (ε : (σ → ℤ) ≃+ Γ') :
    HenselianLocalRing ((hahnClosureValuationSubring Γ' k).valuation.valuationSubring.comap
      (algebraMap (t1Base k ε) (HahnClosure Γ' k))) := by
  rw [ValuationSubring.valuationSubring_valuation]
  exact henselianLocalRing_hahnHenselization (rationalHahnLF k ε)

/-- **No immediate purely inseparable step inside `Ω`** (Theorem B for `W`). Let `k` be perfect of characteristic `p`, let `E` be an intermediate field of `Ω / K` immediate over `K`, and let `y ∈ E` with `y ^ p ∈ K`. Then `y ∈ K`. -/
theorem mem_t1Base_of_pow_mem (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (E : IntermediateField (t1Base k ε) (HahnClosure Γ' k))
    (hE : IsImmediateWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) E) {y : HahnClosure Γ' k}
    (hy : y ∈ E) (hyp : y ^ p ∈ t1Base k ε) : y ∈ t1Base k ε := by
  have := charP_hahnClosure (k := k) ε p
  have : CharP E p := (algebraMap E (HahnClosure Γ' k)).charP (algebraMap E (HahnClosure Γ' k)).injective p
  obtain ⟨a, ha⟩ := t1_mem_range_of_pow_eq ε (t1Char k ε) (le_iff_t1Char ε)
    (immediateOver_of_isImmediateIn ε E hE) (y := ⟨y, hy⟩) (c := ⟨y ^ p, hyp⟩) rfl
  have ha' : (a : HahnClosure Γ' k) = y := congrArg Subtype.val ha
  rw [← ha']
  exact a.2

/-- **No immediate Artin-Schreier extension inside `Ω`** (Theorem A for `W`). Let `k` be algebraically closed of characteristic `p`, and let `θ ∈ Ω` with `θ ^ p - θ ∈ K` and `K(θ)` immediate over `K`. Then `θ ∈ K`. So `Singularity.TameArtinSchreierClosed` holds for the extension `F = K` of degree `1`. -/
theorem artinSchreier_mem_t1Base (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    {θ : HahnClosure Γ' k} (hθ : θ ^ p - θ ∈ t1Base k ε)
    (hE : IsImmediateWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) ((t1Base k ε)⟮θ⟯ : Set _)) :
    θ ∈ t1Base k ε := by
  obtain ⟨c, hc⟩ := t1_artinSchreier_mem_range ε (t1Char k ε) (le_iff_t1Char ε)
    (immediateOver_of_isImmediateIn ε _ hE) (ϑ := ⟨θ, mem_adjoin_simple_self _ θ⟩)
    (a := ⟨θ ^ p - θ, hθ⟩) rfl
  have hc' : (c : HahnClosure Γ' k) = θ := congrArg Subtype.val hc
  rw [← hc']
  exact c.2

/-- **Algebraic maximality of `K = B^h` in `Ω`.** Let `k` be a perfect field of characteristic `p`. Suppose `Singularity.TameCompositumImmediate` and `Singularity.TameArtinSchreierClosed` for `K` in `Ω` with the valuation ring `W`. Then `K` has no proper immediate algebraic extension inside `Ω`: each `α ∈ Ω` algebraic over `K` with `K(α)` immediate over `K` lies in `K`.

Some power `α ^ (p ^ n)` is separable over `K`, so it lies in `K` by `Singularity.mem_of_isSeparable_of_isImmediateIn`. Then `α ∈ K` by Theorem B, applied `n` times. -/
theorem isAlgebraicallyMaximalIn_t1Base (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    [PerfectRing k p]
    (hI : TameCompositumImmediate (hahnClosureValuationSubring Γ' k) (t1Base k ε) p)
    (hA : TameArtinSchreierClosed (hahnClosureValuationSubring Γ' k) (t1Base k ε) p) :
    IsAlgebraicallyMaximalWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) := by
  intro α hα hE
  have := charP_hahnClosure (k := k) ε p
  have := charP_t1Base (k := k) ε p
  have := henselianLocalRing_t1Base (k := k) ε
  have hint : IsIntegral (t1Base k ε) α := hα.isIntegral
  obtain ⟨n, g, hgs, hge⟩ :=
    exists_separable_of_irreducible p (minpoly.irreducible hint) hp.out.ne_zero
  have hsep : IsSeparable (t1Base k ε) (α ^ p ^ n) := by
    refine hgs.of_dvd (minpoly.dvd _ _ ?_)
    rw [← expand_aeval, hge, minpoly.aeval]
  have hpow : α ^ p ^ n ∈ t1Base k ε :=
    mem_of_isSeparable_of_isImmediateIn _ _ hI hA hsep
      (hE.mono subset_rfl (fun x hx => (adjoin_simple_le_iff.2
        (pow_mem (mem_adjoin_simple_self (t1Base k ε) α) _)) hx))
  have hdown : ∀ m : ℕ, ∀ y ∈ (t1Base k ε)⟮α⟯, y ^ p ^ m ∈ t1Base k ε → y ∈ t1Base k ε := by
    intro m
    induction m with
    | zero => intro y _ h; simpa using h
    | succ m ih =>
      intro y hy h
      have hyp : y ^ p ∈ t1Base k ε := ih (y ^ p) (pow_mem hy p) (by rwa [← pow_mul, ← pow_succ'])
      exact mem_t1Base_of_pow_mem ε _ hE hy hyp
  exact hdown n α (mem_adjoin_simple_self _ α) hpow

end T1

end Singularity
