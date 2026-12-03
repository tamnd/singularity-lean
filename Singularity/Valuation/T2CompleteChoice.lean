/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1CompleteCase
import Singularity.Valuation.T2RationalSubfield
import Singularity.Valuation.T2SupportSequence
import Singularity.Valuation.T2UnionMaximal
import Singularity.Valuation.T2UnionPerturbation

/-!
# The complete case of Target T2

This file is part of the work on Target T2 of the milestone HR2 (the tame part of the transcendence defect 1, issue #580). It reduces the hypothesis `Singularity.T2Assembly.CompleteChoice` (item B3 of issue #580) of `Singularity.Valuation.T2Assembly` to one named hypothesis, `SupportChoice`. The handbook statements are Proposition 3.55.16, Lemma 3.55.18 and Proposition 3.55.19 of Volume 9, Section 3.55 (the complete case and the reduction), with Theorem 5.8.3, part 1, of Section 5.8 (the case of infinite distance). Target T2 is open, and this file does not prove it.

## The setting

The setting is that of Section 5.4 of the handbook, in the form of `Singularity.Valuation.T2Assembly`. The field `k` is algebraically closed of characteristic `p`, the values `g_i` of `x_1, ..., x_r ∈ K` are independent modulo `p`, `φ` is the homomorphism of Lemma 3.55.11 with `x^u = φ(u)`, and `B = h(k(x^G))` is the union base. We identify `K` with its image in `Ω`. An element `z` of `Ω` is a limit of elements of `B` if `z ∈ limits w B` (`Singularity.T1CompleteCase.limits`): for each `γ ≠ 0` there is `b ∈ B` with `w(z - b) < γ`, in multiplicative notation. In the handbook these limits form the closure `C` of `B`.

## Main results

* `mem_of_isAlgebraicallyMaximalIn`: the Krasner argument of Lemma 3.55.2 for a general algebraically maximal base. Let `B ⊆ N ⊆ H` inside `Ω`, let `N` be henselian, let `B` be dense in `N`, let `H/B` have no new values and no new residues, and let `B` be algebraically maximal. Then each `α ∈ H` that is separable over `N` lies in `N`.
* `le_henselization_of_le_limits`: the same argument in the setting of Target T2, with the union base as `B` and `H = K^h`. Let `K/E` be separable, let `E ⊆ F`, let each element of `F` be a limit of elements of `B`, and let `B ⊆ h(F)`. Then `K ⊆ h(F)`.
* `mem_limits_of_completeCase` (Proposition 3.55.16): let `t` be a limit of elements of `B` with `K/k(x, t)` separable. Then each element of `K` is a limit of elements of `B`, that is, `K ⊆ C`.
* `le_henselization_of_closure_eq_top` (Proposition 3.55.19, item B3.2 of issue #580): let `t'` be a limit of elements of `B` with `K/k(x, t')` separable, and let the support of `t'` generate the value group with the values of `x`. Then `K ⊆ h(k(x, t'))`.
* `completeChoice_of_supportChoice`: the named hypotheses `Singularity.T2Perturbation.UnionBaseMaximal p r` and `SupportChoice p r` give `CompleteChoice p r`, for each `p`.

## The proof

1. **The base.** The union base `B` is algebraically maximal (`Singularity.T2UnionMaximal.isAlgebraicallyMaximalIn_unionBase`, kernel K1). Each value of `K^h` is the value of a monomial `x^u ∈ B` (`Singularity.T2UnionMaximal.exists_valuation_monomial_eq`), and each residue is the residue of an element of `k ⊆ B`. So each intermediate field of `K^h/B` is immediate over `B`.
2. **The Krasner argument.** Let `N` be henselian with `B ⊆ N ⊆ K^h`, and let `B` be dense in `N`. Let `α ∈ K` be separable over `N`, with minimal polynomial `f` over `N`. Approximate the coefficients of `f` by elements of `B`. This gives a monic polynomial `g` over `B` with a root `β` near `α` (Lemma 3.55.1). By Krasner's lemma `α ∈ N(β)`, and the degrees give `N(β) = N(α) ⊆ K^h`. So `B(β)/B` is algebraic and immediate, and `β ∈ B` by step 1. So `α ∈ N`. This is the proof of `Singularity.T1CompleteCase.le_henselization_of_isAlgebraicallyMaximalIn` with the union base in place of `k(x)^h`.
3. **Proposition 3.55.16.** Take `F = B(x, t)`. Each element of `F` is a limit of elements of `B`, because `x_i = x^{g_i} ∈ B` and `t` is a limit. The density of `F` in `h(F)` (Lemma 4.5.1) gives the same for `h(F)`. Step 2 gives `K ⊆ h(F)`, so each element of `K` is a limit of elements of `B`.
4. **Proposition 3.55.19.** Take `F = k(x, t')`. The field `h(F)` contains the monomials of the support of `t'` (`Singularity.T2RationalSubfield.monomial_mem_of_isSupport`, Lemma 3.55.17, part 1), so it contains each monomial (`Singularity.T2RationalSubfield.monomial_mem_of_closure_eq_top`), and it contains `B`. Step 2 gives `K ⊆ h(F)`.
5. **The reduction.** Step 3 gives `K ⊆ C`. The hypothesis `SupportChoice` gives `t' ∈ K` with `x, t'` algebraically independent, `K/k(x, t')` separable, and with each support of `t'` generating the value group with the values of `x`. The element `t'` is a limit of elements of `B`, because `K ⊆ C`. It has a support by Lemma 3.55.15, part 4 (`Singularity.T2SupportSequence.completeSupport_holds`), and step 4 gives `K ⊆ h(k(x, t'))`.

## The choices

* The handbook works in a completion `F̂` of `F = K` and in the field of Hahn `H_F`. This file uses no completion and no field of Hahn. The closure `C` of `K_∞ = B` is replaced by the limits of elements of `B` inside `Ω`. The handbook proves Proposition 3.55.16 with Lemma 3.55.2 for `M = F^h`. Step 2 above is Lemma 3.55.2 for `M = K^h` inside `Ω`.
* The handbook states Lemma 3.55.18 for a `p`-basis `(x, t)`. The hypotheses of `CompleteChoice` give instead that `x, t` are algebraically independent and that `K/k(x, t)` is separable. These are the two consequences of Lemma 3.55.5, part 2, that the proofs use. So `SupportChoice` uses them in the same way.

## What is not proved

* The hypothesis `SupportChoice` (Lemma 3.55.18, item B3.1 of issue #580) is not proved in this file. `Singularity.T2SupportChoice.supportChoice_holds` in `Singularity.Valuation.T2SupportChoice` proves it for a prime `p`, and `Singularity.T2SupportChoice.completeChoice_holds` there proves `CompleteChoice` for a prime `p`.
* The other hypotheses of `Singularity.T2Assembly.T2Hypotheses` that are not proved elsewhere are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Section 3.55: Lemmas 3.55.1, 3.55.2, 3.55.5, 3.55.15, 3.55.17 and 3.55.18, Propositions 3.55.16 and 3.55.19.
* The handbook, Volume 9, Lemma 4.5.1, Section 5.4 (the setting), Theorem 5.8.3 and Theorem 5.11.3, part 1.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T2CompleteChoice

universe u

open T2Assembly T1DescentAssembly T1CompleteCase T2UnionMaximal

/-! ### The Krasner argument over an algebraically maximal base -/

section Krasner

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **The Krasner argument** (Volume 9, Lemma 3.55.2 of the handbook, inside `Ω`). Let `B ⊆ N ⊆ H` be intermediate fields of `Ω/k`. Let `N` be henselian, and let each element of `N` be a limit of elements of `B`. Let each nonzero element of `H` have the value of an element of `B`, and let each element of value `1` of `H` have the residue of an element of `B`. Let `B` be algebraically maximal. Then each `α ∈ H` that is separable over `N` lies in `N`. The proof approximates the minimal polynomial of `α` over `N` by a polynomial over `B` with a root `β` near `α` (Lemma 3.55.1). Krasner's lemma gives `α ∈ N(β)`, and the degrees give `N(β) = N(α) ⊆ H`. So `B(β)/B` is algebraic and immediate, and `β ∈ B`. This is the proof of `Singularity.T1CompleteCase.le_henselization_of_isAlgebraicallyMaximalIn` for a general base. -/
theorem mem_of_isAlgebraicallyMaximalIn {B N H : IntermediateField k Ω}
    (hN : IsHenselianIn W.valuation N) (hBN : B ≤ N) (hNH : N ≤ H)
    (hdense : ∀ z ∈ N, ∀ s : Ω, s ≠ 0 → ∃ b ∈ B, W.valuation (z - b) < W.valuation s)
    (hval : ∀ u ∈ H, u ≠ 0 → ∃ b ∈ B, W.valuation u = W.valuation b)
    (hres : ∀ u ∈ H, W.valuation u = 1 → ∃ b ∈ B, W.valuation (u - b) < 1)
    (hAM : IsAlgebraicallyMaximalIn B W.valuation) {α : Ω} (hαH : α ∈ H)
    (hαsep : IsSeparable N α) : α ∈ N := by
  classical
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap N Ω)) := hN
  have hBH : B ≤ H := hBN.trans hNH
  have hint : IsIntegral N α := hαsep.isIntegral
  set f := minpoly N α with hf
  set d := f.natDegree with hd
  -- A bound for the distances to the other conjugates.
  obtain ⟨y₀, hy₀, hconjle⟩ := exists_ne_zero_valuation_le W.valuation α
    ((f.aroots Ω).toFinset.erase α) (Finset.notMem_erase α _)
  obtain ⟨m, hm0, hm1, hmα⟩ : ∃ m : Ω, m ≠ 0 ∧ 1 ≤ W.valuation m ∧
      W.valuation α ≤ W.valuation m := by
    by_cases h : 1 ≤ W.valuation α
    · refine ⟨α, fun h0 => ?_, h, le_rfl⟩
      rw [h0, map_zero] at h
      exact absurd h (not_le.2 zero_lt_one)
    · exact ⟨1, one_ne_zero, by rw [map_one], by rw [map_one]; exact (not_le.1 h).le⟩
  set s : Ω := y₀ ^ d / m ^ d with hs
  have hs0 : s ≠ 0 := div_ne_zero (pow_ne_zero _ hy₀) (pow_ne_zero _ hm0)
  -- The approximations `b_i ∈ B` of the coefficients of `f`.
  have happ : ∀ i : Fin d, ∃ b ∈ B, W.valuation (algebraMap N Ω (f.coeff i) - b) < W.valuation s :=
    fun i => hdense _ (f.coeff i).2 s hs0
  choose b hbB hb using happ
  let bB : Fin d → B := fun i => ⟨b i, hbB i⟩
  let gB : B[X] := X ^ d + ∑ i : Fin d, C (bB i) * X ^ (i : ℕ)
  have hgBm : gB.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hgBd : gB.natDegree = d := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
      natDegree_X_pow]
  -- The root `β` of `g` near `α`.
  have hfm : (f.map (algebraMap N Ω)).Monic := (minpoly.monic hint).map _
  obtain ⟨β, hβ0, hβα⟩ := exists_root_valuation_sub_lt W.valuation hfm (natDegree_map _)
    (by rw [eval_map, ← aeval_def, minpoly.aeval]) ((Valuation.ne_zero_iff _).2 hy₀) b
    (fun i => by
      rw [coeff_map, map_mul, Valuation.map_sub_swap]
      calc W.valuation (algebraMap N Ω (f.coeff i) - b i) * W.valuation (α ^ (i : ℕ))
          ≤ W.valuation (algebraMap N Ω (f.coeff i) - b i) * W.valuation (m ^ d) := by
            gcongr
            rw [map_pow, map_pow]
            exact (pow_le_pow_left' hmα _).trans (pow_le_pow_right' hm1 i.2.le)
        _ < W.valuation s * W.valuation (m ^ d) := by
            have : 0 < W.valuation (m ^ d) :=
              zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hm0))
            gcongr
            exact hb i
        _ = W.valuation y₀ ^ d := by
            rw [← map_mul, hs, div_mul_cancel₀ _ (pow_ne_zero _ hm0), map_pow])
  have hβB : aeval β gB = 0 := by
    rw [← hβ0]
    simp [gB, bB, aeval_def, eval₂_finsetSum, eval_finsetSum]
    rfl
  -- Krasner's lemma: `α ∈ N(β)`.
  obtain ⟨hβN, hβNd⟩ := isIntegral_of_le hBN hgBm hβB
  have hαβ : α ∈ N⟮β⟯ := by
    refine mem_adjoin_of_valuation_sub_lt W.valuation hαsep hβN.isAlgebraic fun α' h1 h2 => ?_
    have hmem : α' ∈ (f.aroots Ω).toFinset.erase α :=
      Finset.mem_erase.2 ⟨Ne.symm h2, Multiset.mem_toFinset.2
        ((isConjRoot_iff_mem_minpoly_aroots hint).1 h1)⟩
    exact hβα.trans_le (hconjle α' hmem)
  -- The degrees: `N(β) = N(α)`, so `β ∈ H`.
  have hβH : β ∈ H := by
    have : FiniteDimensional N N⟮β⟯ := adjoin.finiteDimensional hβN
    have heq : N⟮α⟯ = N⟮β⟯ := IntermediateField.eq_of_le_of_finrank_le
      (adjoin_simple_le_iff.2 hαβ) (by
        rw [adjoin.finrank hβN, adjoin.finrank hint]
        exact hβNd.trans hgBd.le)
    have hle : N⟮α⟯ ≤ IntermediateField.extendScalars hNH := adjoin_simple_le_iff.2 hαH
    exact hle (heq ▸ mem_adjoin_simple_self N β)
  -- The algebraic maximality gives `β ∈ B`.
  have hβmem : β ∈ B := by
    obtain ⟨hβBi, -⟩ := isIntegral_of_le le_rfl hgBm hβB
    have : FiniteDimensional B B⟮β⟯ := adjoin.finiteDimensional hβBi
    have hsub : ∀ u ∈ B⟮β⟯, u ∈ H := fun u hu =>
      (adjoin_simple_le_iff.2 hβH : B⟮β⟯ ≤ IntermediateField.extendScalars hBH) hu
    have hbot := hAM B⟮β⟯ inferInstance ⟨fun u hu hu0 => ?_, fun u hu hu1 => ?_⟩
    · have hmem := mem_adjoin_simple_self B β
      rw [hbot] at hmem
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
      rw [← hc]
      exact c.2
    · obtain ⟨b', hb', hv⟩ := hval u (hsub u hu) hu0
      exact ⟨⟨b', hb'⟩, hv⟩
    · obtain ⟨b', hb', hv⟩ := hres u (hsub u hu) hu1
      exact ⟨⟨b', hb'⟩, hv⟩
  -- So `N(β) = N` and `α ∈ N`.
  have hbot : N⟮β⟯ = ⊥ :=
    adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨⟨β, hBN hβmem⟩, rfl⟩)
  rw [hbot] at hαβ
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hαβ
  rw [← hc]
  exact c.2

end Krasner

/-! ### Limits of elements of the union base -/

section Limits

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- An element `z` is a limit of elements of `F` if for each `y ≠ 0` there is `b ∈ F` with `w(z - b) < w(y)`. -/
theorem mem_limits_iff_forall {F : IntermediateField k Ω} {z : Ω} :
    z ∈ limits W.valuation F ↔
      ∀ y : Ω, y ≠ 0 → ∃ b ∈ F, W.valuation (z - b) < W.valuation y := by
  rw [mem_limits_iff]
  constructor
  · intro h y hy
    exact h _ ((Valuation.ne_zero_iff _).2 hy)
  · intro h γ hγ
    obtain ⟨y, rfl⟩ := W.valuation_surjective γ
    exact h y fun hy => hγ (by rw [hy, map_zero])

end Limits

/-! ### The setting of Target T2 -/

section Setting

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {φ : V.ValueGroupˣ →* Ωˣ}

omit [IsAlgClosed k] [CharP k p] [IsScalarTower k K Ω] [IsScalarTower k V K] in
/-- Let `F` be an intermediate field of `Ω/k` whose elements are limits of elements of `B`. Then the elements of `h(F)` are limits of elements of `B`. This is the density of `F` in `h(F)` (Lemma 4.5.1, `Singularity.T2Assembly.exists_valuation_sub_lt`). -/
theorem henselization_le_limits (hS : IsT2Setting r k K Ω V W) {B F : IntermediateField k Ω}
    (hF : F ≤ limits W.valuation B) : henselization W.valuation F ≤ limits W.valuation B := by
  intro z hz
  rw [mem_limits_iff_forall]
  intro y hy
  obtain ⟨c, hc, h1⟩ := exists_valuation_sub_lt hS F hz hy
  obtain ⟨b, hb, h2⟩ := (mem_limits_iff_forall.1 (hF hc)) y hy
  refine ⟨b, hb, ?_⟩
  have e : z - b = (z - c) + (c - b) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic K Ω] [Algebra k V]
  [IsScalarTower k V K] in
/-- Let `t` be a limit of elements of the union base `B`. Then each element of `k(x, t)` is a limit of elements of `B`. The elements `x_i = x^{g_i}` lie in `B`, and the limits form a field (`Singularity.T1CompleteCase.limits`). -/
theorem map_adjoin_le_limits (hφ : IsMonomialMap k K V W g x φ) {t : K}
    (hlim : ∀ y : Ω, y ≠ 0 →
      ∃ b ∈ unionBase k W φ, W.valuation (algebraMap K Ω t - b) < W.valuation y) :
    (adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω) ≤
      limits W.valuation (unionBase k W φ) := by
  rw [IntermediateField.adjoin_map, adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with rfl | ⟨i, rfl⟩
  · exact mem_limits_iff_forall.2 hlim
  · refine le_limits _ _ ?_
    have h := mem_unionBase (k := k) (W := W) φ (Additive.toMul (g i))
    rwa [hφ.apply_eq] at h

omit [IsAlgClosed k] [CharP k p] [IsScalarTower k V K] in
/-- **The values of `K^h` lie in the union base.** Each nonzero `u ∈ K^h` has the value of a monomial `x^v ∈ B` (`Singularity.T2UnionMaximal.exists_valuation_monomial_eq`). -/
theorem exists_mem_unionBase_valuation_eq (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (hu0 : u ≠ 0) :
    ∃ b ∈ unionBase k W φ, W.valuation u = W.valuation b := by
  obtain ⟨v, hv⟩ := exists_valuation_monomial_eq hS hφ hu hu0
  exact ⟨_, mem_unionBase φ v, hv.symm⟩

omit [CharP k p] [IsAlgClosed Ω] in
/-- **The residues of `Ω` lie in the union base.** Each `u ∈ Ω` of value `1` has the residue of an element of `k ⊆ B` (`Singularity.T2UnionMaximal.exists_valuation_sub_lt_one_of_isT2Setting`). -/
theorem exists_mem_unionBase_valuation_sub_lt_one (hS : IsT2Setting r k K Ω V W) {u : Ω}
    (hu : W.valuation u = 1) : ∃ b ∈ unionBase k W φ, W.valuation (u - b) < 1 := by
  obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS hu.le
  exact ⟨_, IntermediateField.algebraMap_mem _ e, he⟩

/-- **The Krasner argument over the union base** (Volume 9, Lemma 3.55.2 of the handbook, for `B` the union base and `M = K^h`). In the setting of Section 5.4, let the union base `B` be algebraically maximal, let `K/E` be separable, let `E ⊆ F ⊆ K^h`, let each element of `F` be a limit of elements of the union base `B`, and let `B ⊆ h(F)`. Then `K ⊆ h(F)`. The union base is algebraically maximal (kernel K1), and `mem_of_isAlgebraicallyMaximalIn` applies with `N = h(F)` and `H = K^h`. -/
theorem le_henselization_of_le_limits (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ)
    (hAM : IsAlgebraicallyMaximalIn (unionBase k W φ) W.valuation)
    {E : IntermediateField k K} (hsep : Algebra.IsSeparable E K) {F : IntermediateField k Ω}
    (hEF : E.map (IsScalarTower.toAlgHom k K Ω) ≤ F)
    (hFH : F ≤ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hFB : F ≤ limits W.valuation (unionBase k W φ))
    (hBF : unionBase k W φ ≤ henselization W.valuation F) :
    (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation F := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set N := henselization W.valuation F with hN_def
  set H := henselization W.valuation ι.fieldRange with hH_def
  have hN := isHenselizationIn_henselization W.valuation F
  have hH := isHenselizationIn_henselization W.valuation ι.fieldRange
  have hNH : N ≤ H := hN.le_of_isHenselianIn H hH.isHenselianIn hFH
  have hEN : E.map ι ≤ N := hEF.trans hN.le
  intro α hαK
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hαK
  -- The element `ι a` is separable over `N`, because `K/E` is separable.
  have hαsep : IsSeparable N (ι a) := by
    have ha : IsSeparable E a := Algebra.IsSeparable.isSeparable E a
    let ψ : E →+* N := ((inclusion hEN).comp (E.equivMap ι).toAlgHom).toRingHom
    refine Polynomial.Separable.of_dvd (Polynomial.Separable.map (p := minpoly E a) ha (f := ψ))
      (minpoly.dvd N _ ?_)
    rw [aeval_def, eval₂_map]
    have e : (algebraMap N Ω).comp ψ = (algebraMap K Ω).comp (algebraMap E K) := rfl
    have eα : ι a = algebraMap K Ω a := rfl
    rw [e, eα, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  refine mem_of_isAlgebraicallyMaximalIn hN.isHenselianIn hBF hNH (fun z hz s hs => ?_)
    (fun u hu hu0 => exists_mem_unionBase_valuation_eq hS hφ hu hu0)
    (fun u _ hu1 => exists_mem_unionBase_valuation_sub_lt_one hS hu1)
    hAM (hH.le hαK) hαsep
  exact mem_limits_iff_forall.1 (henselization_le_limits hS hFB hz) s hs

/-- **The complete case over the union base** (Volume 9, Proposition 3.55.16 of the handbook). In the setting of Section 5.4, let the union base `B` be algebraically maximal, let `t ∈ K` be a limit of elements of the union base `B`, and let `K/k(x, t)` be separable. Then each element of `K` is a limit of elements of `B`. So `K ⊆ C` in the notation of the handbook. The proof takes `F = B(x, t)` in `le_henselization_of_le_limits`. Then `K ⊆ h(F)`, and each element of `h(F)` is a limit of elements of `B` (`henselization_le_limits`). The algebraic independence of `x, t` is not used. -/
theorem mem_limits_of_completeCase (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ)
    (hAM : IsAlgebraicallyMaximalIn (unionBase k W φ) W.valuation) {t : K}
    (hsep : Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K)
    (hlim : ∀ y : Ω, y ≠ 0 →
      ∃ b ∈ unionBase k W φ, W.valuation (algebraMap K Ω t - b) < W.valuation y) (z : K) :
    algebraMap K Ω z ∈ limits W.valuation (unionBase k W φ) := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set E := adjoin k (insert t (Set.range x)) with hE_def
  set F := unionBase k W φ ⊔ E.map ι with hF_def
  have hEK : E.map ι ≤ henselization W.valuation ι.fieldRange := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact (isHenselizationIn_henselization W.valuation _).le (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)
  have hFB : F ≤ limits W.valuation (unionBase k W φ) :=
    sup_le (le_limits _ _) (map_adjoin_le_limits hφ hlim)
  have hle := le_henselization_of_le_limits hS hφ hAM hsep (F := F) le_sup_right
    (sup_le (unionBase_le_henselization hφ) hEK) hFB
    (le_sup_left.trans (isHenselizationIn_henselization W.valuation F).le)
  exact henselization_le_limits hS hFB (hle (AlgHom.mem_fieldRange.2 ⟨z, rfl⟩))

/-- **The tame complete case** (Volume 9, Proposition 3.55.19 of the handbook, item B3.2 of issue #580). In the setting of Section 5.4, let the union base `B` be algebraically maximal, let `t' ∈ K` be a limit of elements of the union base `B`, let `K/k(x, t')` be separable, and let `t'` have a support `(a, c)` that generates the value group with the values of `x`. Then `K ⊆ h(k(x, t'))`. The field `E = h(k(x, t'))` contains the monomials `x^{a_n}` of the support (`Singularity.T2RationalSubfield.monomial_mem_of_isSupport`, Lemma 3.55.17, part 1), so it contains each monomial (`Singularity.T2RationalSubfield.monomial_mem_of_closure_eq_top`). Since `E` is henselian, it contains `B`. Then `le_henselization_of_le_limits` applies with `F = k(x, t')`. -/
theorem le_henselization_of_closure_eq_top (hS : IsT2Setting r k K Ω V W)
    (hM : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ)
    (hAM : IsAlgebraicallyMaximalIn (unionBase k W φ) W.valuation) {t' : K}
    (hsep : Algebra.IsSeparable (adjoin k (insert t' (Set.range x))) K)
    (hlim : ∀ y : Ω, y ≠ 0 →
      ∃ b ∈ unionBase k W φ, W.valuation (algebraMap K Ω t' - b) < W.valuation y)
    {a : ℕ → V.ValueGroupˣ} {c : ℕ → k} (hs : IsSupport k W φ (algebraMap K Ω t') a c)
    (htop : Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) = ⊤) :
    (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((adjoin k (insert t' (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set F := (adjoin k (insert t' (Set.range x))).map ι with hF_def
  have hE := isHenselizationIn_henselization W.valuation F
  have hmem : ∀ y ∈ insert t' (Set.range x), algebraMap K Ω y ∈ henselization W.valuation F :=
    fun y hy => hE.le ((IntermediateField.mem_map _).2 ⟨y, subset_adjoin k _ hy, rfl⟩)
  have hxE : ∀ i, algebraMap K Ω (x i) ∈ henselization W.valuation F :=
    fun i => hmem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have htE : algebraMap K Ω t' ∈ henselization W.valuation F := hmem _ (Set.mem_insert t' _)
  have hφE := T2RationalSubfield.monomial_mem_of_closure_eq_top hφ hxE
    (T2RationalSubfield.monomial_mem_of_isSupport hS hM hφ hE.isHenselianIn hxE htE hs) htop
  have hBF : unionBase k W φ ≤ henselization W.valuation F :=
    (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _ hE.isHenselianIn
      (adjoin_le_iff.2 (by
        rintro _ ⟨u, rfl⟩
        exact hφE u))
  have hFH : F ≤ henselization W.valuation ι.fieldRange := by
    intro y hy
    obtain ⟨b, -, rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact (isHenselizationIn_henselization W.valuation _).le (AlgHom.mem_fieldRange.2 ⟨b, rfl⟩)
  exact le_henselization_of_le_limits hS hφ hAM hsep le_rfl hFH (map_adjoin_le_limits hφ hlim)
    hBF

end Setting

/-! ### The named hypothesis and the reduction -/

section Hypothesis

/-- **The choice of `t'`** (Volume 9, Lemma 3.55.18 of the handbook, item B3.1 of issue #580). In the setting of Section 5.4, let `x, t` be algebraically independent over `k`, let `K/k(x, t)` be separable, and let each element of `K` be a limit of elements of the union base `B` (`K ⊆ C`, Proposition 3.55.16, proved here as `mem_limits_of_completeCase`). Then there is `t' ∈ K` such that `x, t'` are algebraically independent over `k`, `K/k(x, t')` is separable, and each support of `t'` generates the value group with the values of `x` (`G(t') = Γ_F`).

The paper argument. By Lemma 3.55.17, part 2, and the fundamental inequality, the group `G(t)` generated by the values of `x` and the support of `t` has finite index in the value group. If `G(t)` is not the value group, take `z ∈ K` whose value `δ` is not in `G(t)`, and put `t_ε = t + ε^p z^p` for `ε ∈ k^×`. Then `K/k(x, t_ε)` is separable, the support of `t_ε` lies in the union of the supports of `t` and `z^p`, and the degree `[K : k(x, t_ε)]` is bounded independently of `ε`. A count of the subgroups of small prime index (Lemma 3.55.6, part 3) shows that `G(t_ε)` is larger than `G(t)` for all but a finite number of values `ε^p`. Since `k` is infinite, a good `ε` exists, and the finite index drops. -/
def SupportChoice (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (t : K), IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) →
      Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K →
      (∀ z : K, algebraMap K Ω z ∈ limits W.valuation (unionBase k W φ)) →
        ∃ t' : K, AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t' x) ∧
          Algebra.IsSeparable (adjoin k (insert t' (Set.range x))) K ∧
          ∀ (a : ℕ → V.ValueGroupˣ) (c : ℕ → k), IsSupport k W φ (algebraMap K Ω t') a c →
            Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) = ⊤

/-- **The complete case from the choice of `t'`** (Volume 9, Lemma 3.55.18 and the first part of the proof of Proposition 3.55.19 of the handbook, with Theorem 5.8.3, part 1). Let the union base be algebraically maximal (`Singularity.T2Perturbation.UnionBaseMaximal p r`). Then the named hypothesis `SupportChoice p r` gives the hypothesis `Singularity.T2Assembly.CompleteChoice p r`. Proposition 3.55.16 (`mem_limits_of_completeCase`) gives `K ⊆ C`, so the element `t'` of `SupportChoice` is a limit of elements of `B`. It has a support (`Singularity.T2SupportSequence.completeSupport_holds`), and `le_henselization_of_closure_eq_top` (Proposition 3.55.19) gives `K ⊆ h(k(x, t'))`. -/
theorem completeChoice_of_supportChoice {p r : ℕ} (hU : T2Perturbation.UnionBaseMaximal.{u} p r)
    (h : SupportChoice.{u} p r) : CompleteChoice.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ t hM hφ hind hsep hlim
  have hAM := hU k K Ω V W hS g x φ hM hφ
  have hC := mem_limits_of_completeCase hS hφ hAM hsep hlim
  obtain ⟨t', hind', hsep', htop⟩ := h k K Ω V W hS g x φ t hM hφ hind hsep hC
  have hlim' := mem_limits_iff_forall.1 (hC t')
  obtain ⟨a, c, hs⟩ :=
    T2SupportSequence.completeSupport_holds p r k K Ω V W hS g x φ t' hM hφ hind' hlim'
  exact ⟨t', hind', le_henselization_of_closure_eq_top hS hM hφ hAM hsep' hlim' hs
    (htop a c hs), hlim', htop⟩

end Hypothesis

end T2CompleteChoice

end Singularity
