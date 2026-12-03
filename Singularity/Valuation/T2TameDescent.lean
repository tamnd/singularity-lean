/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2SupportSequence
import Singularity.Valuation.T1HenselExtension
import Singularity.Valuation.ValueCosets
import Singularity.Valuation.T1TameComponent
import Singularity.Valuation.T2Perturbation
import Singularity.Valuation.T2DefectStep

/-!
# The tame descent over the union base for Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580). The file `Singularity/Valuation/T2Assembly.lean` states the named hypotheses of Target T2. This file reduces one of them, `Singularity.T2Assembly.TameDescent` (hypothesis B7, Volume 9, Proposition 5.4.12 of the handbook, with Lemma 5.4.11), to three smaller named hypotheses: `PowerBaseMaximal`, `ConjugateApproximation` and `SwapCoordinate`. For a prime `p`, `PowerBaseMaximal` is proved (`powerBaseMaximal_of_prime`), so two named hypotheses stay open: `ConjugateApproximation` and `SwapCoordinate`.

## The statement

Let `n₀ ≥ 1` be prime to `p`, let `φ` be the monomials of the value group `G`, and let `ψ` be the monomials of `G' = n₀⁻¹ G`, so `ψ(u) ^ n₀ = φ(u)`. Let `θ` be a coordinate of `M = K^h(x^{G'})` over `K' = h(k(x^{G'}))`. Then there is a coordinate of `K^h` over the union base `B = h(k(x^G))` (Proposition 5.4.12).

## Main results

* `Singularity.T2TameDescent.tameDescent_of_prime`: for a prime `p`, `ConjugateApproximation p r` and `SwapCoordinate p r` give `Singularity.T2Assembly.TameDescent p r`.
* `Singularity.T2TameDescent.powerBaseMaximal_of_prime`: for a prime `p`, `PowerBaseMaximal p r` holds. This is `Singularity.T2DefectStep.rootBaseMaximal_holds`.
* `Singularity.T2TameDescent.tameDescent_of_powerBaseMaximal`: `PowerBaseMaximal p r`, `ConjugateApproximation p r` and `SwapCoordinate p r` give `Singularity.T2Assembly.TameDescent p r`.
* `Singularity.T2TameDescent.tameComponent_of_powerBaseMaximal`: the three hypotheses give `TameComponent p r` (Steps 1 to 3 of Proposition 4.6.2 over the union base `K'`).
* `Singularity.T2TameDescent.tameDescent_of_tameComponent`: `TameComponent p r` gives `Singularity.T2Assembly.TameDescent p r`.
* `Singularity.T2TameDescent.isCoordinateOver_of_component`: Steps 4 and 5 of Proposition 4.6.2 and Proposition 4.6.4, parts 1 and 2, over the union base. Let `s ∈ K^h`, and let `x^a s` be a coordinate of `M` over `K'`. Then `s` is a coordinate of `K^h` over `B`.
* `Singularity.T2TameDescent.le_of_le_sup_of_cosets`: the descent of the field (Step 4 of Proposition 4.6.2) with the infinite family of monomials `x^u`, `u ∈ G'`.
* `Singularity.T2TameDescent.isCoordinateOver_apply`: an automorphism of `Ω` over `K^h` maps a coordinate of `M` over `K'` to a coordinate with the same distance (Lemma 4.6.1 over `K'`).

## The hypotheses

* `PowerBaseMaximal`: the union base `K'` of the monomials of `G'` is algebraically maximal (Lemma 5.4.1, part 3, for `G'`). For a prime `p` this is proved: it is `Singularity.T2DefectStep.RootBaseMaximal`, which `Singularity.T2DefectStep.rootBaseMaximal_holds` proves.
* `ConjugateApproximation`: Lemmas 4.5.8 and 4.5.11 over an algebraically maximal base. This is `Singularity.T1TameComponent.ConjugateApproximation` with a general base.
* `SwapCoordinate`: Lemma 4.5.10 over an algebraically maximal base. This is `Singularity.T1TameComponent.SwapCoordinate` with a general base.

The perturbation (Lemma 4.5.18) is proved: it is `Singularity.T2Perturbation.IsCoordinateOver.of_perturbation`.

## The proof

The graded component (`tameComponent_of_powerBaseMaximal`) is the proof of `Singularity.T1TameComponent.tameComponent_holds` over the base `K'`. The coordinate `θ` lies in `K^h(ψ(T))` for a finite set `T` of monomials, and this field is a finite Galois extension of `K^h`. The average of the conjugates of `θ` with the characters `σ ↦ m_a / σ(m_a)` gives the component `T_a = m_a s` with `s ∈ K^h`.

The descent (`isCoordinateOver_of_component`) is the proof of `Singularity.T1ChainTameDescent.isCoordinate_of_component` with the union bases in place of `k(x)^h` and `k(y)^h`.

1. The base. The monomials `x^u = φ(u)` are `ψ(u) ^ n₀`, so `B ⊆ K'`. They lie in `K^h`, so `B ⊆ K^h`.
2. The henselization. Let `B_s = B(s)^h`. Then `B_s ⊆ K^h`, since `K^h` is henselian. The field `B_s(x^{G'})` is algebraic over `B_s`, so it is henselian. It contains `K'` and `x^a s`, so it contains `M = K'(x^a s)^h` and `K^h`. Choose a representative `u_q` for each class `q` of `G'` modulo `n₀ G'`. Each `ψ(u)` is `ψ(u_q) φ(t)` with `φ(t) ∈ B_s`, so each element of `K^h` is a sum `∑_q c_q ψ(u_q)` with `c_q ∈ B_s`. The values of `K^h` are the values of the `φ(t)`, so the values of the `ψ(u_q)` lie in distinct cosets of the values of `K^h`. So the `ψ(u_q)` are linearly independent over `K^h`, and the element is `c_1 ψ(u_1) ∈ B_s`. So `K^h = B_s`.
3. The values and the residues of `K^h` are values and residues of `B` (Lemma 5.5.1, `Singularity.T2SupportSequence.exists_valuation_eq_monomial`).
4. The distance. For `c ∈ B` we have `x^a c ∈ K'`, so `v(y₀) ≤ v(x^a) v(s - c)` if `y₀` bounds the distance of `x^a s` to `K'`.
5. The transcendence. If `s` is algebraic over `B`, then `x^a s` is algebraic over `K'`.

## What is not proved

* `ConjugateApproximation` and `SwapCoordinate` are not proved here. The file `Singularity/Valuation/T2ConjugateSwap.lean` proves them for each `p` (`Singularity.T2ConjugateSwap.conjugateApproximation_holds` and `Singularity.T2ConjugateSwap.swapCoordinate_holds`), and `Singularity.T2ConjugateSwap.tameDescent_holds` gives `Singularity.T2Assembly.TameDescent p r` for each prime `p`. `PowerBaseMaximal` is proved only for a prime `p`.
* The other hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Section 5.4 (Lemma 5.4.11 and Proposition 5.4.12), Section 5.5 (Lemma 5.5.1), and Section 4.6 (Propositions 4.6.2 and 4.6.4).
-/

open Polynomial IntermediateField

namespace Singularity

namespace T2TameDescent

universe u

open T2Assembly T2SupportSequence

/-! ### The classes of monomials modulo `n₀`-th powers -/

section Cosets

variable {Ω : Type*} [Field Ω] {G : Type*} [CommGroup G]

/-- The subgroup of the `n₀`-th powers of `G`. -/
abbrev powers (G : Type*) [CommGroup G] (n₀ : ℕ) : Subgroup G :=
  (powMonoidHom n₀ : G →* G).range

/-- Each monomial `ψ(u)` is the monomial of the representative of the class of `u` modulo `n₀`-th powers, times a monomial `φ(t) = ψ(t) ^ n₀`. -/
theorem exists_eq_out_mul {n₀ : ℕ} {φ ψ : G →* Ωˣ} (hψ : ∀ u, ψ u ^ n₀ = φ u) (u : G) :
    ∃ t : G, (ψ u : Ω) = (ψ (QuotientGroup.mk (s := powers G n₀) u).out : Ω) * (φ t : Ω) := by
  obtain ⟨⟨h, hh⟩, he⟩ := QuotientGroup.mk_out_eq_mul (powers G n₀) u
  obtain ⟨t, rfl⟩ := hh
  refine ⟨t⁻¹, ?_⟩
  rw [← Units.val_mul, he, ← hψ, ← map_pow, ← map_mul]
  congr 2
  simp only [powMonoidHom_apply]
  group

variable {k : Type*} [Field k] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **The cosets** (Volume 9, Proposition 4.6.2, Step 4 of the handbook). Let each value of `F` be the value of a monomial `φ(t)`, and let distinct monomials have distinct values. Then the representatives `ψ(u_q)` of distinct classes modulo `n₀`-th powers have values in distinct cosets of the values of `F`. -/
theorem valuation_out_ne_mul {F : IntermediateField k Ω} {n₀ : ℕ} {φ ψ : G →* Ωˣ}
    (hψ : ∀ u, ψ u ^ n₀ = φ u)
    (hval : ∀ c ∈ F, c ≠ 0 → ∃ t, W.valuation c = W.valuation (φ t : Ω))
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) (q q' : G ⧸ powers G n₀)
    (hne : q ≠ q') (c : F) (hc : c ≠ 0) :
    W.valuation (ψ q.out : Ω) ≠ W.valuation (algebraMap F Ω c) * W.valuation (ψ q'.out : Ω) := by
  intro heq
  obtain ⟨t, ht⟩ := hval c c.2 (by simpa using hc)
  have hpow : ∀ u, W.valuation (ψ u : Ω) ^ n₀ = W.valuation (φ u : Ω) := fun u => by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hψ]
  have h1 : W.valuation (φ q.out : Ω) = W.valuation (φ (t ^ n₀ * q'.out) : Ω) := by
    rw [← hpow, heq, mul_pow, hpow, IntermediateField.algebraMap_apply, ht, map_mul,
      Units.val_mul, map_mul, map_pow, Units.val_pow_eq_pow_val, map_pow]
  have h2 := hinj h1
  apply hne
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
  rw [h2, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff (t ^ n₀)).2 (MonoidHom.mem_range.2 ⟨t, rfl⟩), one_mul]

/-- **The descent of the field** (Volume 9, Proposition 4.6.2, Step 4 of the handbook, over the union base). Let `B ≤ F`, let `ψ(u) ^ n₀ = φ(u) ∈ B` for each `u`, and let `F ≤ B(ψ(G))`. Let each value of `F` be the value of some `φ(t)`, and let distinct monomials `φ(u)` have distinct values. Then `F ≤ B`.

Proof. Each element `f ∈ F` lies in the `B`-span of the representatives `ψ(u_q)`. These are linearly independent over `F` (`Singularity.eq_zero_of_sum_smul_eq_zero`), and `f` is an `F`-multiple of the representative of the trivial class. So `f` is the coefficient of this representative, which lies in `B`. -/
theorem le_of_le_sup_of_cosets {B F : IntermediateField k Ω} (hBF : B ≤ F) {n₀ : ℕ}
    (hn₀ : 0 < n₀) {φ ψ : G →* Ωˣ} (hψ : ∀ u, ψ u ^ n₀ = φ u) (hφB : ∀ u, (φ u : Ω) ∈ B)
    (hFY : F ≤ B ⊔ adjoin k (Set.range fun u => (ψ u : Ω)))
    (hval : ∀ c ∈ F, c ≠ 0 → ∃ t, W.valuation c = W.valuation (φ t : Ω))
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) : F ≤ B := by
  classical
  intro f hf
  set e : G ⧸ powers G n₀ → Ω := fun q => (ψ q.out : Ω) with he
  have hpowB : ∀ u, (ψ u : Ω) ^ n₀ ∈ B := fun u => by
    rw [← Units.val_pow_eq_pow_val, hψ]
    exact hφB u
  have hfC := hFY hf
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hfC
  have halg : ∀ z ∈ Set.range fun u => (ψ u : Ω), IsAlgebraic B z := by
    rintro _ ⟨u, rfl⟩
    refine ⟨X ^ n₀ - C ⟨_, hpowB u⟩, X_pow_sub_C_ne_zero hn₀ _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    at hfC
  have h1 : f ∈ Subalgebra.toSubmodule (Algebra.adjoin B (Set.range fun u => (ψ u : Ω))) := hfC
  rw [Algebra.adjoin_eq_span] at h1
  have h2 : Submonoid.closure (Set.range fun u => (ψ u : Ω)) =
      MonoidHom.mrange ((Units.coeHom Ω).comp ψ) := by
    rw [← Submonoid.closure_eq (MonoidHom.mrange ((Units.coeHom Ω).comp ψ)),
      MonoidHom.coe_mrange]
    rfl
  rw [h2, MonoidHom.coe_mrange] at h1
  have hspan : Submodule.span B (Set.range ((Units.coeHom Ω).comp ψ)) ≤
      Submodule.span B (Set.range e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := exists_eq_out_mul hψ u
    have h3 : ((Units.coeHom Ω).comp ψ) u = (⟨_, hφB t⟩ : B) • e (QuotientGroup.mk u) := by
      rw [IntermediateField.smul_def, he]
      simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply]
      rw [ht, mul_comm]
      rfl
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan h1)
  -- The representative of the trivial class lies in `B`.
  obtain ⟨t₁, ht₁⟩ := exists_eq_out_mul hψ (1 : G)
  rw [map_one, Units.val_one, QuotientGroup.mk_one] at ht₁
  have he1 : e 1 = (φ t₁⁻¹ : Ω) := by
    rw [he, map_inv, Units.val_inv_eq_inv_val]
    exact (eq_inv_of_mul_eq_one_left ht₁.symm)
  have he1B : e 1 ∈ B := by
    rw [he1]
    exact hφB _
  have he0 : ∀ q, e q ≠ 0 := fun q => Units.ne_zero _
  have hfe : f / e 1 ∈ F := div_mem hf (hBF he1B)
  set a : G ⧸ powers G n₀ → F := fun q =>
    ⟨c q, hBF (c q).2⟩ - if q = 1 then ⟨f / e 1, hfe⟩ else 0 with ha
  have hsum : ∑ q ∈ insert 1 c.support, a q • e q = 0 := by
    have h4 : ∀ q, a q • e q = (c q : Ω) * e q - if q = 1 then f else 0 := by
      intro q
      by_cases hq : q = 1
      · subst hq
        simp only [ha, ite_true, IntermediateField.smul_def, AddSubgroupClass.coe_sub]
        rw [smul_eq_mul, sub_mul, div_mul_cancel₀ f (he0 1)]
      · simp [ha, hq, IntermediateField.smul_def]
    rw [Finset.sum_congr rfl fun q _ => h4 q, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' (insert 1 c.support) 1, if_pos (Finset.mem_insert_self _ _)]
    rw [← Finset.sum_subset (Finset.subset_insert 1 c.support) fun q _ hq => by
      rw [Finsupp.notMem_support_iff.1 hq]
      simp]
    rw [← hc, Finsupp.sum]
    simp [IntermediateField.smul_def]
  have hcos := valuation_out_ne_mul (W := W) (F := F) hψ hval hinj
  have ha1 := eq_zero_of_sum_smul_eq_zero (v := W.valuation) he0 hcos hsum
    (Finset.mem_insert_self 1 c.support)
  have h5 : (c 1 : Ω) = f / e 1 := by
    have h6 := congrArg (fun z : F => (z : Ω)) ha1
    simp only [ha, ite_true, AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero] at h6
    exact sub_eq_zero.1 h6
  have h7 : f = (c 1 : Ω) * e 1 := by
    rw [h5, div_mul_cancel₀ f (he0 1)]
  rw [h7]
  exact mul_mem (c 1).2 he1B

end Cosets

/-! ### Two field lemmas -/

section Fields

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Let `B ≤ B'` and `m ∈ B'`. If `m s` is transcendental over `B'`, then `s` is transcendental over `B`. -/
theorem transcendental_of_mul {B B' : IntermediateField k Ω} (hBB' : B ≤ B') {m s : Ω}
    (hm : m ∈ B') (h : Transcendental B' (m * s)) : Transcendental B s := by
  intro halg
  apply h
  have h1 : IsAlgebraic B' s := by
    let : Algebra B B' := (IntermediateField.inclusion hBB').toRingHom.toAlgebra
    have : IsScalarTower B B' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact halg.tower_top _
  exact (isAlgebraic_algebraMap (⟨m, hm⟩ : B')).mul h1

/-- Let `N` be henselian, and let `ψ(u) ^ n₀ ∈ N` for each `u` with `n₀ ≥ 1`. Then `N ⊔ k(ψ(G))` is henselian, since it is algebraic over `N`. -/
theorem isHenselianIn_sup_monomial [IsAlgClosed Ω] {W : ValuationSubring Ω}
    {N : IntermediateField k Ω} (hN : IsHenselianIn W.valuation N) {G : Type*} [Monoid G]
    {n₀ : ℕ} (hn₀ : 0 < n₀) {ψ : G →* Ωˣ} (hpow : ∀ u, (ψ u : Ω) ^ n₀ ∈ N) :
    IsHenselianIn W.valuation (N ⊔ adjoin k (Set.range fun u => (ψ u : Ω))) := by
  rw [← restrictScalars_adjoin_eq_sup]
  have : Algebra.IsAlgebraic N (adjoin N (Set.range fun u => (ψ u : Ω))) := by
    refine isAlgebraic_adjoin fun z hz => ?_
    obtain ⟨u, rfl⟩ := hz
    refine IsAlgebraic.isIntegral ⟨X ^ n₀ - C ⟨_, hpow u⟩, X_pow_sub_C_ne_zero hn₀ _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  exact isHenselianIn_restrictScalars_of_isAlgebraic W.valuation hN _

end Fields

/-! ### From the graded component to a coordinate -/

section Component

variable {r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- The union base of `φ` lies in the union base of `ψ` if `ψ(u) ^ n₀ = φ(u)` for each `u`. -/
theorem unionBase_le_of_pow {G : Type*} [Monoid G] {φ ψ : G →* Ωˣ} {n₀ : ℕ}
    (hψ : ∀ u, ψ u ^ n₀ = φ u) : unionBase k W φ ≤ unionBase k W ψ := by
  refine IsHenselizationIn.mono (adjoin_le_iff.2 ?_) (isHenselizationIn_henselization _ _)
    (isHenselizationIn_henselization _ _)
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [← hψ u, Units.val_pow_eq_pow_val]
  exact pow_mem (subset_adjoin k (Set.range fun u => (ψ u : Ω)) ⟨u, rfl⟩) _

omit [IsScalarTower k V K] in
/-- **The descent of the field** (Volume 9, Proposition 4.6.2, Step 4 of the handbook, over the union base). In the setting of `isCoordinateOver_of_component`, the field `K^h` is `B(s)^h`. -/
theorem henselization_eq_of_component (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ ψ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) {n₀ : ℕ} (hn₀ : 0 < n₀) (hψ : ∀ u, ψ u ^ n₀ = φ u)
    {a : V.ValueGroupˣ} {s : Ω}
    (hs : s ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hT : IsCoordinateOver W (unionBase k W ψ)
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
        adjoin k (Set.range fun u => (ψ u : Ω))) ((ψ a : Ω) * s)) :
    henselization W.valuation (unionBase k W φ ⊔ adjoin k {s}) =
      henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange := by
  classical
  set Fh := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hFh
  set Y := adjoin k (Set.range fun u => (ψ u : Ω)) with hY
  have hFhens : IsHenselianIn W.valuation Fh := (isHenselizationIn_henselization _ _).isHenselianIn
  have hBF : unionBase k W φ ≤ Fh :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn Fh hFhens
      (adjoin_le_iff.2 (by rintro _ ⟨u, rfl⟩; exact hφ.mem u))
  set Bs := henselization W.valuation (unionBase k W φ ⊔ adjoin k {s}) with hBs
  have hBsh : IsHenselianIn W.valuation Bs := (isHenselizationIn_henselization _ _).isHenselianIn
  have hBBs : unionBase k W φ ≤ Bs := le_sup_left.trans (isHenselizationIn_henselization _ _).le
  have hsBs : s ∈ Bs := (isHenselizationIn_henselization _ _).le
    ((le_sup_right : adjoin k {s} ≤ _) (mem_adjoin_simple_self k s))
  have hBsF : Bs ≤ Fh := (isHenselizationIn_henselization _ _).le_of_isHenselianIn Fh hFhens
    (sup_le hBF (adjoin_simple_le_iff.2 hs))
  have hφBs : ∀ u, (φ u : Ω) ∈ Bs := fun u => hBBs (mem_unionBase φ u)
  -- The field `B_s(x^{G'})` is henselian.
  have hC : IsHenselianIn W.valuation (Bs ⊔ Y) :=
    isHenselianIn_sup_monomial hBsh hn₀ fun u => by
      rw [← Units.val_pow_eq_pow_val, hψ]
      exact hφBs u
  -- The field `M` lies in `B_s(x^{G'})`.
  have hMC : Fh ⊔ Y ≤ Bs ⊔ Y := by
    rw [← hT.henselization_eq]
    refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hC (sup_le ?_ ?_)
    · exact (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hC le_sup_right
    · refine adjoin_simple_le_iff.2 (mul_mem ?_ ?_)
      · exact (le_sup_right : Y ≤ Bs ⊔ Y) (subset_adjoin k _ ⟨a, rfl⟩)
      · exact (le_sup_left : Bs ≤ Bs ⊔ Y) hsBs
  have hBsEq : Bs = Fh := le_antisymm hBsF
    (le_of_le_sup_of_cosets (W := W) hBsF hn₀ hψ hφBs (le_sup_left.trans hMC)
      (fun c hc hc0 => exists_valuation_eq_monomial hS hφ hc hc0)
      (injective_valuation_monomial hS hφ))
  exact hBsEq

/-- **The descent of the coordinate** (Volume 9, Proposition 4.6.2, Steps 4 and 5, and Proposition 4.6.4, parts 1 and 2 of the handbook, over the union base, as used in Proposition 5.4.12). In the setting of Section 5.4, let `ψ(u) ^ n₀ = φ(u)` with `n₀ ≥ 1`, let `s ∈ K^h`, and let `x^a s = ψ(a) s` be a coordinate of `M = K^h(x^{G'})` over `K' = h(k(x^{G'}))`. Then `s` is a coordinate of `K^h` over the union base `B = h(k(x^G))`. -/
theorem isCoordinateOver_of_component (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ ψ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) {n₀ : ℕ} (hn₀ : 0 < n₀) (hψ : ∀ u, ψ u ^ n₀ = φ u)
    {a : V.ValueGroupˣ} {s : Ω}
    (hs : s ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hT : IsCoordinateOver W (unionBase k W ψ)
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
        adjoin k (Set.range fun u => (ψ u : Ω))) ((ψ a : Ω) * s)) :
    IsCoordinateOver W (unionBase k W φ)
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) s := by
  have hBB' : unionBase k W φ ≤ unionBase k W ψ := unionBase_le_of_pow hψ
  refine ⟨transcendental_of_mul hBB' (mem_unionBase ψ a) hT.transcendental,
    henselization_eq_of_component hS hφ hn₀ hψ hs hT,
    fun u hu hu0 => ?_, fun u hu h1 => ?_, ?_⟩
  · -- The values.
    obtain ⟨t, ht⟩ := exists_valuation_eq_monomial hS hφ hu hu0
    exact ⟨_, mem_unionBase φ t, ht⟩
  · -- The residues.
    obtain ⟨e, he⟩ := exists_valuation_sub_algebraMap_lt_one hS hu h1
    exact ⟨_, IntermediateField.algebraMap_mem _ e, he⟩
  · -- The distance.
    obtain ⟨y₀, hy₀, hd⟩ := hT.distance
    have hm0 : (ψ a : Ω) ≠ 0 := Units.ne_zero _
    refine ⟨y₀ / (ψ a : Ω), div_ne_zero hy₀ hm0, fun b hb => ?_⟩
    have h1 := hd _ (mul_mem (mem_unionBase ψ a) (hBB' hb))
    rw [← mul_sub, map_mul] at h1
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hm0)), mul_comm]
    exact h1

end Component

/-! ### The action of the automorphisms over `K^h` -/

section Action

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {F : IntermediateField k Ω} {G : Type*} [Group G]

/-- Let `τ` and its inverse map `B` into `B`. Then `τ` maps the elements that are transcendental over `B` to elements that are transcendental over `B`. -/
theorem transcendental_apply {B : IntermediateField k Ω} (τ : Ω ≃ₐ[k] Ω)
    (hB : ∀ b ∈ B, τ.symm b ∈ B) {θ : Ω} (hθ : Transcendental B θ) : Transcendental B (τ θ) := by
  rintro ⟨P, hP0, hP⟩
  apply hθ
  set g : Ω →+* Ω := (τ.symm : Ω →ₐ[k] Ω).toRingHom with hg
  set ρ : B →+* B := (g.comp (algebraMap B Ω)).codRestrict B fun b => hB b b.2 with hρ
  refine ⟨P.map ρ, (Polynomial.map_ne_zero_iff ρ.injective).2 hP0, ?_⟩
  have h1 : g (τ θ) = θ := τ.symm_apply_apply θ
  calc aeval θ (P.map ρ) = eval₂ ((algebraMap B Ω).comp ρ) θ P := by rw [aeval_def, eval₂_map]
    _ = eval₂ (g.comp (algebraMap B Ω)) (g (τ θ)) P := by rw [h1]; rfl
    _ = g (eval₂ (algebraMap B Ω) (τ θ) P) := (hom_eval₂ _ _ _ _).symm
    _ = 0 := by rw [← aeval_def, hP, map_zero]

variable [IsAlgClosed k]

/-- **The automorphisms keep `k(x^{G'})`** (Lemma 4.6.1). Let `ψ(u) ^ n₀ ∈ F` for each `u`. Then an automorphism of `Ω` over `F` maps `k(ψ(G))` into `k(ψ(G))`. -/
theorem apply_mem_adjoin_monomial (τ : Ω ≃ₐ[F] Ω) {n₀ : ℕ} (hn₀ : 0 < n₀) {ψ : G →* Ωˣ}
    (hψF : ∀ u, (ψ u : Ω) ^ n₀ ∈ F) {v : Ω}
    (hv : v ∈ adjoin k (Set.range fun u => (ψ u : Ω))) :
    τ v ∈ adjoin k (Set.range fun u => (ψ u : Ω)) := by
  refine T1TameComponent.apply_mem_adjoin ((τ : Ω →ₐ[F] Ω).restrictScalars k) ?_ hv
  rintro _ ⟨u, rfl⟩
  obtain ⟨ζ, hζ⟩ := T1TameComponent.exists_apply_eq_mul τ hn₀ (Units.ne_zero (ψ u)) (hψF u)
  show τ (ψ u : Ω) ∈ _
  rw [hζ]
  exact mul_mem (IntermediateField.algebraMap_mem _ ζ) (subset_adjoin k _ ⟨u, rfl⟩)

/-- **The automorphisms keep `K'`** (Lemma 4.6.1). Let `F` be henselian, let `Ω` be algebraic over `F`, and let `ψ(u) ^ n₀ ∈ F` for each `u`. Then an automorphism of `Ω` over `F` maps the union base `K' = h(k(ψ(G)))` into `K'`. -/
theorem apply_mem_unionBase [IsAlgClosed Ω] (hF : IsHenselianIn W.valuation F)
    [Algebra.IsAlgebraic F Ω] (τ : Ω ≃ₐ[F] Ω) {n₀ : ℕ} (hn₀ : 0 < n₀) {ψ : G →* Ωˣ}
    (hψF : ∀ u, (ψ u : Ω) ^ n₀ ∈ F) {b : Ω} (hb : b ∈ unionBase k W ψ) :
    τ b ∈ unionBase k W ψ :=
  T1TameComponent.apply_mem_henselization (τ.restrictScalars k)
    (fun u => T1TameComponent.valuation_apply_eq hF τ u)
    (fun _ hu => apply_mem_adjoin_monomial τ hn₀ hψF hu) hb

/-- **The automorphisms keep `M`** (Lemma 4.6.1). An automorphism of `Ω` over `F` maps `F ⊔ k(ψ(G))` into `F ⊔ k(ψ(G))` if `ψ(u) ^ n₀ ∈ F` for each `u`. -/
theorem apply_mem_sup_monomial (τ : Ω ≃ₐ[F] Ω) {n₀ : ℕ} (hn₀ : 0 < n₀) {ψ : G →* Ωˣ}
    (hψF : ∀ u, (ψ u : Ω) ^ n₀ ∈ F) {v : Ω}
    (hv : v ∈ F ⊔ adjoin k (Set.range fun u => (ψ u : Ω))) :
    τ v ∈ F ⊔ adjoin k (Set.range fun u => (ψ u : Ω)) := by
  have hM : F ⊔ adjoin k (Set.range fun u => (ψ u : Ω)) =
      adjoin k ((F : Set Ω) ∪ Set.range fun u => (ψ u : Ω)) := by
    rw [adjoin_union, adjoin_self]
  rw [hM] at hv ⊢
  refine T1TameComponent.apply_mem_adjoin ((τ : Ω →ₐ[F] Ω).restrictScalars k) ?_ hv
  rintro w (hw | ⟨u, rfl⟩)
  · show τ w ∈ _
    rw [T1TameComponent.apply_of_mem τ hw]
    exact subset_adjoin k _ (Or.inl hw)
  · obtain ⟨ζ, hζ⟩ := T1TameComponent.exists_apply_eq_mul τ hn₀ (Units.ne_zero (ψ u)) (hψF u)
    show τ (ψ u : Ω) ∈ _
    rw [hζ]
    exact mul_mem (IntermediateField.algebraMap_mem _ ζ) (subset_adjoin k _ (Or.inr ⟨u, rfl⟩))

/-- **The conjugate coordinates** (Volume 9, Proposition 4.6.2, Step 1, first part, over the union base `K'`). Let `F` be henselian, let `Ω` be algebraic over `F`, let `ψ(u) ^ n₀ ∈ F` for each `u`, let `θ` be a coordinate of `M = F ⊔ k(ψ(G))` over `K' = h(k(ψ(G)))`, and let `τ` be an automorphism of `Ω` over `F`. Then `τ θ` is a coordinate of `M` over `K'`, and `τ θ` and `θ` have the same distance to `K'`.

Proof. The automorphism `τ` keeps `w`, `K'` and `M`, and `w(τ θ - b) = w(θ - τ⁻¹ b)`. The field `K'(τ θ)^h` is in `M`, because `M` is henselian. The field `τ⁻¹(K'(τ θ)^h)` is henselian and contains `K'` and `θ`, so it contains `M`. Since `τ⁻¹ M ⊆ M`, this gives `M ⊆ K'(τ θ)^h`. -/
theorem isCoordinateOver_apply [IsAlgClosed Ω] (hF : IsHenselianIn W.valuation F)
    [Algebra.IsAlgebraic F Ω] (τ : Ω ≃ₐ[F] Ω) {n₀ : ℕ} (hn₀ : 0 < n₀) {ψ : G →* Ωˣ}
    (hψF : ∀ u, (ψ u : Ω) ^ n₀ ∈ F) {θ : Ω}
    (hθ : IsCoordinateOver W (unionBase k W ψ) (F ⊔ adjoin k (Set.range fun u => (ψ u : Ω))) θ) :
    IsCoordinateOver W (unionBase k W ψ) (F ⊔ adjoin k (Set.range fun u => (ψ u : Ω))) (τ θ) ∧
      ∀ c : Ω, (∀ b ∈ unionBase k W ψ, W.valuation c ≤ W.valuation (θ - b)) ↔
        ∀ b ∈ unionBase k W ψ, W.valuation c ≤ W.valuation (τ θ - b) := by
  set M := F ⊔ adjoin k (Set.range fun u => (ψ u : Ω)) with hM
  set B := unionBase k W ψ with hB
  have hτB : ∀ (σ : Ω ≃ₐ[F] Ω), ∀ b ∈ B, σ b ∈ B := fun σ b hb =>
    apply_mem_unionBase hF σ hn₀ hψF hb
  have hdist : ∀ c : Ω, (∀ b ∈ B, W.valuation c ≤ W.valuation (θ - b)) ↔
      ∀ b ∈ B, W.valuation c ≤ W.valuation (τ θ - b) := by
    intro c
    constructor
    · intro h b hb
      have h1 := h _ (hτB τ.symm b hb)
      have h2 : W.valuation (θ - τ.symm b) = W.valuation (τ θ - b) := by
        rw [← T1TameComponent.valuation_apply_eq hF τ (θ - τ.symm b), _root_.map_sub,
          τ.apply_symm_apply]
      rwa [h2] at h1
    · intro h b hb
      have h1 := h _ (hτB τ b hb)
      rwa [← _root_.map_sub, T1TameComponent.valuation_apply_eq hF τ] at h1
  have hMh : IsHenselianIn W.valuation M := by
    rw [← hθ.henselization_eq]
    exact (isHenselizationIn_henselization _ _).isHenselianIn
  have hBM : B ≤ M := by
    rw [← hθ.henselization_eq]
    exact le_sup_left.trans (isHenselizationIn_henselization _ _).le
  have hτθ : τ θ ∈ M := apply_mem_sup_monomial τ hn₀ hψF hθ.mem
  refine ⟨⟨transcendental_apply (τ.restrictScalars k) (fun b hb => hτB τ.symm b hb)
    hθ.transcendental, ?_, hθ.value, hθ.residue, ?_⟩, hdist⟩
  · apply le_antisymm
    · exact (isHenselizationIn_henselization _ _).le_of_isHenselianIn M hMh
        (sup_le hBM (adjoin_simple_le_iff.2 hτθ))
    · have hle : M ≤ (henselization W.valuation (B ⊔ adjoin k {τ θ})).map
          (τ.symm.restrictScalars k : Ω →ₐ[k] Ω) := by
        rw [← hθ.henselization_eq]
        refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
          (T1TameComponent.isHenselianIn_map (τ.symm.restrictScalars k)
            (fun u => T1TameComponent.valuation_apply_eq hF τ.symm u)
            (isHenselizationIn_henselization _ _).isHenselianIn) (sup_le ?_ ?_)
        · intro b hb
          exact ⟨τ b, (isHenselizationIn_henselization _ _).le
            ((le_sup_left : B ≤ B ⊔ adjoin k {τ θ}) (hτB τ b hb)), τ.symm_apply_apply b⟩
        · refine adjoin_simple_le_iff.2 ⟨τ θ, (isHenselizationIn_henselization _ _).le
            ((le_sup_right : adjoin k {τ θ} ≤ B ⊔ adjoin k {τ θ})
              (mem_adjoin_simple_self k _)), τ.symm_apply_apply θ⟩
      intro v hv
      obtain ⟨w, hw, hwv⟩ := hle (apply_mem_sup_monomial τ.symm hn₀ hψF hv)
      have hwv1 : τ.symm w = τ.symm v := hwv
      have hwv' : w = v := τ.symm.injective hwv1
      rwa [← hwv']
  · obtain ⟨y₀, hy₀, hd⟩ := hθ.distance
    exact ⟨y₀, hy₀, (hdist y₀).1 hd⟩

end Action

/-! ### The hypotheses -/

section Hypotheses

/-- **The base of `G'` is algebraically maximal** (Volume 9, Lemma 5.4.1, part 3 of the handbook, for the group `G' = n₀⁻¹ G`, as used in Proposition 5.4.12). In the setting of Section 5.4, let `n₀ ≥ 1` be prime to `p`, and let `ψ(u) ^ n₀ = φ(u)` for each `u`. Then the union base `K' = h(k(x^{G'}))` of the monomials `ψ` is algebraically maximal in `Ω`.

This is the kernel K1 for the monomials of `G'`. It is `Singularity.T2DefectStep.RootBaseMaximal` without the hypothesis that `p` is prime. For a prime `p` it holds (`powerBaseMaximal_of_prime`). -/
def PowerBaseMaximal (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ),
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ → n₀.Coprime p →
      (∀ u, ψ u ^ n₀ = φ u) → IsAlgebraicallyMaximalIn (unionBase k W ψ) W.valuation

/-- **The approximation of a conjugate over an algebraically maximal base** (Volume 9, Lemmas 4.5.8 and 4.5.11 of the handbook, as used in Step 1 of Proposition 4.6.2). In the setting of Section 5.4, let `B` be algebraically maximal, and let `θ` and `θ'` be coordinates of the same field `L` over `B` with the same distance `λ'`. Then there is `P ∈ B[X]` such that, in additive notation, `v(θ' - P(θ)) > λ'`, `β_1(P) = 0`, and `β_i(P) + (i - 1) v(θ - b) > 0` for each `i ≥ 2` and one `b ∈ B`.

This is `Singularity.T1TameComponent.ConjugateApproximation` with a general algebraically maximal base `B` in place of the monomial base `k(z)^h`. The merged proof for `k(z)^h` (`Singularity.T1ConjugateSwap.conjugateApproximation_holds`) uses the algebraic maximality of the base and the density of each intermediate field in its henselization. -/
def ConjugateApproximation (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (B L : IntermediateField k Ω) (θ θ' : Ω),
      IsAlgebraicallyMaximalIn B W.valuation → IsCoordinateOver W B L θ →
      IsCoordinateOver W B L θ' →
      (∀ c : Ω, (∀ b ∈ B, W.valuation c ≤ W.valuation (θ - b)) ↔
        ∀ b ∈ B, W.valuation c ≤ W.valuation (θ' - b)) →
        ∃ (P : Polynomial Ω) (y₀ b : Ω),
          (∀ n, P.coeff n ∈ B) ∧ y₀ ≠ 0 ∧ (∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ - b)) ∧
          W.valuation (θ' - P.eval θ) < W.valuation y₀ ∧
          W.valuation ((hasseDeriv 1 P).eval θ) = 1 ∧ b ∈ B ∧
          ∀ i, 2 ≤ i → W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1

/-- **The swap over an algebraically maximal base** (Volume 9, Lemma 4.5.10 of the handbook, for `β_1 = 0`). In the setting of Section 5.4, let `B` be algebraically maximal, let `θ` be a coordinate of `L` over `B`, and let `P ∈ B[X]` with `β_1(P) = 0` and `β_i(P) + (i - 1) v(θ - b) > 0` for each `i ≥ 2` and one `b ∈ B`, in additive notation. Then `P(θ)` is a coordinate of `L` over `B`, and each bound of the distance of `θ` is a bound of the distance of `P(θ)`.

This is `Singularity.T1TameComponent.SwapCoordinate` with a general algebraically maximal base `B` in place of the monomial base `k(z)^h`. The merged proof for `k(z)^h` is `Singularity.T1ConjugateSwap.swapCoordinate_holds`. -/
def SwapCoordinate (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (B L : IntermediateField k Ω) (θ : Ω) (P : Polynomial Ω) (b : Ω),
      IsAlgebraicallyMaximalIn B W.valuation → IsCoordinateOver W B L θ →
      (∀ n, P.coeff n ∈ B) → W.valuation ((hasseDeriv 1 P).eval θ) = 1 → b ∈ B →
      (∀ i, 2 ≤ i → W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1) →
        IsCoordinateOver W B L (P.eval θ) ∧
          ∀ c : Ω, (∀ b ∈ B, W.valuation c ≤ W.valuation (θ - b)) →
            ∀ b ∈ B, W.valuation c ≤ W.valuation (P.eval θ - b)

/-- **The graded component over the union base** (Volume 9, Proposition 4.6.2, Steps 1 to 3 of the handbook, with Lemma 4.6.1, as used in Proposition 5.4.12). In the setting of `Singularity.T2Assembly.TameDescent`, let `θ` be a coordinate of `M = K^h(x^{G'})` over `K' = h(k(x^{G'}))`. Then there are `a ∈ G'` and `s ∈ K^h` such that `x^a s = ψ(a) s` is a coordinate of `M` over `K'`. In the handbook `x^a s` is the graded component `T_a` of `T = θ`. `tameComponent_of_powerBaseMaximal` proves it from `PowerBaseMaximal`, `ConjugateApproximation` and `SwapCoordinate`. -/
def TameComponent (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (θ : Ω),
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ → n₀.Coprime p →
      (∀ u, ψ u ^ n₀ = φ u) →
      IsCoordinateOver W (unionBase k W ψ)
        (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
          adjoin k (Set.range fun u => (ψ u : Ω))) θ →
        ∃ (a : V.ValueGroupˣ) (s : Ω),
          s ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ∧
          IsCoordinateOver W (unionBase k W ψ)
            (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
              adjoin k (Set.range fun u => (ψ u : Ω))) ((ψ a : Ω) * s)

end Hypotheses

/-! ### The reductions -/

section Main

variable {p r : ℕ}

/-- **The graded component** (Volume 9, Proposition 4.6.2, Steps 1 to 3 of the handbook, with Lemma 4.6.1, over the union base). The hypotheses `PowerBaseMaximal` (Lemma 5.4.1, part 3, for `G'`), `ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11) and `SwapCoordinate` (Lemma 4.5.10) give `TameComponent`. The perturbation (Lemma 4.5.18) is `Singularity.T2Perturbation.IsCoordinateOver.of_perturbation`.

Proof. The coordinate `θ` lies in `F^h(ψ(T))` for a finite set `T` of monomials. Let `M' = F^h(ψ(T))` and `Γ = Gal(M' / F^h)`. The extension is finite and Galois, since the conjugates of `ψ(u)` are `ζ ψ(u)` with `ζ ∈ k` and `n₀ ≠ 0` in `k`. Lift each `σ ∈ Γ` to an automorphism `σ'` of `Ω` over `F^h`. Then `σ' θ` is a coordinate of `M` over `K'` with the distance of `θ` (`isCoordinateOver_apply`), and `ConjugateApproximation` gives `P_σ`. For `a : T → Fin n₀` let `m_a = ∏_t t ^ (a_t)`, `χ_a(σ) = m_a / σ'(m_a)`, `P_(a) = ∑_σ χ_a(σ) P_σ` and `T_a = ∑_σ χ_a(σ) σ' θ`. The orthogonality of the characters gives one `a` with `β_1(P_(a)) = 0`. Then `P_(a)(θ)` is a coordinate (`SwapCoordinate`), and `T_a` is a coordinate by the perturbation. Last, `T_a = m_a s` with `s` the trace of `θ / m_a`, so `s ∈ F^h`, and `m_a = ψ(∏_t u_t ^ (a_t))`. This is the proof of `Singularity.T1TameComponent.tameComponent_holds` over the base `K'`. -/
theorem tameComponent_of_powerBaseMaximal (hM : PowerBaseMaximal.{u} p r)
    (hA : ConjugateApproximation.{u} p r) (hW : SwapCoordinate.{u} p r) :
    TameComponent.{u} p r := by
  classical
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ θ hd hφ hn₀ hcop hψ hθ
  set Fh := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hFh
  set M := Fh ⊔ adjoin k (Set.range fun u => (ψ u : Ω)) with hM'
  set B := unionBase k W ψ with hB
  have hBmax : IsAlgebraicallyMaximalIn B W.valuation :=
    hM k K Ω V W hS g x φ n₀ ψ hd hφ hn₀ hcop hψ
  have hψF : ∀ u, (ψ u : Ω) ^ n₀ ∈ Fh := fun u => by
    rw [← Units.val_pow_eq_pow_val, hψ]
    exact hφ.mem u
  have : Algebra.IsAlgebraic Fh Ω := T1TameComponent.isAlgebraic_henselization
  have hFhens : IsHenselianIn W.valuation Fh :=
    (isHenselizationIn_henselization _ _).isHenselianIn
  have : IsAlgClosure Fh Ω := ⟨inferInstance, inferInstance⟩
  -- The values of `n₀`.
  have hn0k : (n₀ : k) ≠ 0 := T1TameComponent.natCast_ne_zero_of_coprime hcop
  have hn0Ω : (n₀ : Ω) ≠ 0 := by
    rw [← map_natCast (algebraMap k Ω)]
    exact (_root_.map_ne_zero _).2 hn0k
  have hn0F : (n₀ : Fh) ≠ 0 := fun h =>
    hn0Ω (by rw [← map_natCast (algebraMap Fh Ω), h, map_zero])
  have hn0w : W.valuation (n₀ : Ω) = 1 := by
    rw [← map_natCast (algebraMap k Ω)]
    exact valuation_algebraMap_eq_one hS hn0k
  -- A finite set `T` of monomials with `θ ∈ F^h(T)`.
  have hθM : θ ∈ IntermediateField.adjoin Fh (Set.range fun u => (ψ u : Ω)) := by
    have h := hθ.mem
    rw [hM', ← restrictScalars_adjoin_eq_sup] at h
    exact h
  obtain ⟨T, hTsub, hθT⟩ := IntermediateField.exists_finset_of_mem_adjoin hθM
  have hpre : ∀ t : T, ∃ u, (ψ u : Ω) = t := fun t => hTsub t.2
  choose w hw using hpre
  set y : T → Ω := fun t => (ψ (w t) : Ω) with hy
  have hyT : Set.range y = (T : Set Ω) := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      rw [hy]
      dsimp only
      rw [hw t]
      exact t.2
    · intro hv
      exact ⟨⟨v, hv⟩, hw _⟩
  have hy0 : ∀ t, y t ≠ 0 := fun t => Units.ne_zero _
  have hyF : ∀ t, y t ^ n₀ ∈ Fh := fun t => hψF (w t)
  -- The Galois extension `M' = F^h(y)` of `F^h`.
  set M' := IntermediateField.adjoin Fh (Set.range y) with hM'def
  have hθM' : θ ∈ M' := by
    rw [hM'def, hyT]
    exact hθT
  have hyM' : ∀ t, y t ∈ M' := fun t => subset_adjoin Fh _ ⟨t, rfl⟩
  have : FiniteDimensional Fh M' :=
    finiteDimensional_adjoin fun v _ => (Algebra.IsAlgebraic.isAlgebraic v).isIntegral
  have : Normal Fh M' := by
    refine normal_iff_forall_map_le'.2 fun τ => ?_
    rw [adjoin_map]
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨ζ, hζ⟩ := T1TameComponent.exists_apply_eq_mul τ hn₀ (hy0 t) (hyF t)
    have h : τ (y t) ∈ M' := by
      rw [hζ, IsScalarTower.algebraMap_apply k Fh Ω]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (hyM' t)
    exact h
  have : Algebra.IsSeparable Fh M' := by
    refine (isSeparable_adjoin_iff_isSeparable Fh Ω).2 ?_
    rintro _ ⟨t, rfl⟩
    have hsep : (X ^ n₀ - C (⟨y t ^ n₀, hyF t⟩ : Fh)).Separable :=
      separable_X_pow_sub_C _ hn0F fun h => pow_ne_zero n₀ (hy0 t) (congrArg Subtype.val h)
    refine hsep.of_dvd (minpoly.dvd Fh (y t) ?_)
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have : IsGalois Fh M' := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  have hlift : ∀ (σ : M' ≃ₐ[Fh] M') (v : M'), σ.liftNormal Ω (v : Ω) = (σ v : Ω) :=
    fun σ v => σ.liftNormal_commutes Ω v
  -- Step 1: the conjugates and their approximations.
  have hconj := fun σ : M' ≃ₐ[Fh] M' =>
    isCoordinateOver_apply hFhens (σ.liftNormal Ω) hn₀ hψF hθ
  have hA' := fun σ : M' ≃ₐ[Fh] M' =>
    hA k K Ω V W hS B M θ (σ.liftNormal Ω θ) hBmax hθ (hconj σ).1 (hconj σ).2
  choose P y₀ b hPc hy₀ hy₀d happ hD1 hb hDi using hA'
  obtain ⟨σb, -, hσb⟩ := Finset.exists_min_image Finset.univ
    (fun σ => W.valuation (θ - b σ)) Finset.univ_nonempty
  obtain ⟨σy, -, hσy⟩ := Finset.exists_max_image Finset.univ
    (fun σ => W.valuation (y₀ σ)) Finset.univ_nonempty
  -- The monomials `m_a` and the roots of unity `χ_a(σ)`.
  obtain ⟨m, hm⟩ : ∃ m : (T → Fin n₀) → Ω, m = fun a => ∏ t, y t ^ (a t : ℕ) := ⟨_, rfl⟩
  have hm0 : ∀ a, m a ≠ 0 := fun a => by
    rw [hm]
    exact Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (hy0 t)
  have hmF : ∀ a, m a ^ n₀ ∈ Fh := fun a => by
    rw [hm, ← Finset.prod_pow]
    refine prod_mem fun t _ => ?_
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_mem (hyF t) _
  have hmM' : ∀ a, m a ∈ M' := fun a => by
    rw [hm]
    exact prod_mem fun t _ => pow_mem (hyM' t) _
  obtain ⟨χ, hχ⟩ : ∃ χ : (T → Fin n₀) → (M' ≃ₐ[Fh] M') → Ω,
      χ = fun a σ => m a / σ.liftNormal Ω (m a) := ⟨_, rfl⟩
  have hχk : ∀ a σ, ∃ ζ : k, algebraMap k Ω ζ = χ a σ := fun a σ => by
    rw [hχ]
    exact T1TameComponent.exists_algebraMap_eq_of_pow_eq_one hn₀
      (T1TameComponent.div_apply_pow_eq_one _ (hm0 a) (hmF a))
  have hχB : ∀ a σ, χ a σ ∈ B := fun a σ => by
    obtain ⟨ζ, hζ⟩ := hχk a σ
    rw [← hζ]
    exact IntermediateField.algebraMap_mem _ ζ
  have hχM : ∀ a σ, χ a σ ∈ M := fun a σ => by
    obtain ⟨ζ, hζ⟩ := hχk a σ
    rw [← hζ]
    exact IntermediateField.algebraMap_mem _ ζ
  have hχw : ∀ a σ, W.valuation (χ a σ) = 1 := fun a σ => by
    rw [hχ]
    dsimp only
    rw [map_div₀, T1TameComponent.valuation_apply_eq hFhens,
      div_self ((Valuation.ne_zero_iff _).2 (hm0 a))]
  -- The orthogonality of the characters.
  have hfix : ∀ σ : M' ≃ₐ[Fh] M', (∀ t, y t / σ.liftNormal Ω (y t) = 1) ↔ σ = 1 := by
    intro σ
    constructor
    · intro h
      have hσy : ∀ t, σ ⟨y t, hyM' t⟩ = ⟨y t, hyM' t⟩ := fun t => by
        have h1 := h t
        rw [div_eq_one_iff_eq ((_root_.map_ne_zero _).2 (hy0 t))] at h1
        exact Subtype.ext ((hlift σ ⟨y t, hyM' t⟩).symm.trans h1.symm)
      have hext : (σ : M' →ₐ[Fh] M') = AlgHom.id Fh M' := by
        refine adjoin_algHom_ext Fh fun v hv => ?_
        obtain ⟨t, rfl⟩ := hv
        exact hσy t
      exact AlgEquiv.ext fun v => DFunLike.congr_fun hext v
    · rintro rfl t
      rw [hlift 1 ⟨y t, hyM' t⟩]
      exact div_self (hy0 t)
  have hsumχ : ∀ σ : M' ≃ₐ[Fh] M', ∑ a, χ a σ =
      if σ = 1 then (n₀ : Ω) ^ Fintype.card T else 0 := by
    intro σ
    have hχprod : ∀ a, χ a σ = ∏ t, (y t / σ.liftNormal Ω (y t)) ^ (a t : ℕ) := fun a => by
      rw [hχ, hm]
      dsimp only
      rw [map_prod]
      simp only [map_pow]
      rw [← Finset.prod_div_distrib]
      simp only [div_pow]
    simp only [hχprod]
    rw [T1TameComponent.sum_prod_pow_eq_ite fun t =>
      T1TameComponent.div_apply_pow_eq_one _ (hy0 t) (hyF t)]
    simp only [hfix σ]
  -- Step 2: the averaged polynomials.
  obtain ⟨Pa, hPa⟩ : ∃ Pa : (T → Fin n₀) → Polynomial Ω, Pa = fun a => ∑ σ, χ a σ • P σ :=
    ⟨_, rfl⟩
  have hDa : ∀ a i, (hasseDeriv i (Pa a)).eval θ =
      ∑ σ, χ a σ * (hasseDeriv i (P σ)).eval θ := fun a i => by
    rw [hPa]
    simp only [map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul]
  have hPaeval : ∀ a, (Pa a).eval θ = ∑ σ, χ a σ * (P σ).eval θ := fun a => by
    rw [hPa]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul]
  have hPaB : ∀ a n, (Pa a).coeff n ∈ B := fun a n => by
    rw [hPa]
    simp only [finsetSum_coeff, coeff_smul, smul_eq_mul]
    exact sum_mem fun σ _ => mul_mem (hχB a σ) (hPc σ n)
  have hD1le : ∀ a, W.valuation ((hasseDeriv 1 (Pa a)).eval θ) ≤ 1 := fun a => by
    rw [hDa]
    exact W.valuation.map_sum_le fun σ _ => by rw [map_mul, hχw, hD1, one_mul]
  have hsumD : ∑ a, (hasseDeriv 1 (Pa a)).eval θ =
      (n₀ : Ω) ^ Fintype.card T * (hasseDeriv 1 (P 1)).eval θ := by
    simp only [hDa]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hsumχ]
    simp [ite_mul]
  obtain ⟨a, ha⟩ : ∃ a, W.valuation ((hasseDeriv 1 (Pa a)).eval θ) = 1 := by
    by_contra hne
    simp only [not_exists] at hne
    have hlt : W.valuation (∑ a, (hasseDeriv 1 (Pa a)).eval θ) < 1 :=
      W.valuation.map_sum_lt one_ne_zero fun a _ => lt_of_le_of_ne (hD1le a) (hne a)
    rw [hsumD, map_mul, map_pow, hn0w, one_pow, one_mul, hD1] at hlt
    exact lt_irrefl _ hlt
  have hDia : ∀ i, 2 ≤ i → W.valuation ((hasseDeriv i (Pa a)).eval θ) *
      W.valuation (θ - b σb) ^ (i - 1) < 1 := by
    intro i hi
    rw [hDa, ← map_pow, ← map_mul, Finset.sum_mul]
    refine W.valuation.map_sum_lt one_ne_zero fun σ _ => ?_
    rw [map_mul, map_mul, hχw, one_mul, map_pow]
    calc W.valuation ((hasseDeriv i (P σ)).eval θ) * W.valuation (θ - b σb) ^ (i - 1)
        ≤ W.valuation ((hasseDeriv i (P σ)).eval θ) * W.valuation (θ - b σ) ^ (i - 1) :=
          mul_le_mul_right (pow_le_pow_left' (hσb σ (Finset.mem_univ _)) _) _
      _ < 1 := hDi σ i hi
  -- The swap: `P_(a)(θ)` is a coordinate.
  obtain ⟨hcoordP, hdistP⟩ := hW k K Ω V W hS B M θ (Pa a) (b σb) hBmax hθ (hPaB a) ha
    (hb σb) hDia
  -- Step 3: the component `T_a` and the perturbation.
  obtain ⟨Ta, hTa⟩ : ∃ Ta : Ω, Ta = ∑ σ, χ a σ * σ.liftNormal Ω θ := ⟨_, rfl⟩
  have hTaM : Ta ∈ M := by
    rw [hTa]
    exact sum_mem fun σ _ => mul_mem (hχM a σ) (apply_mem_sup_monomial _ hn₀ hψF hθ.mem)
  have hTalt : W.valuation (Ta - (Pa a).eval θ) < W.valuation (y₀ σy) := by
    rw [hTa, hPaeval, ← Finset.sum_sub_distrib]
    refine W.valuation.map_sum_lt ((Valuation.ne_zero_iff _).2 (hy₀ σy)) fun σ _ => ?_
    rw [← mul_sub, map_mul, hχw, one_mul]
    exact (happ σ).trans_le (hσy σ (Finset.mem_univ _))
  have hTac := T2Perturbation.IsCoordinateOver.of_perturbation p hBmax
    (fun F _ _ hz hy => T2Assembly.exists_valuation_sub_lt hS F hz hy) hcoordP hTaM (hy₀ σy)
    (hdistP _ (hy₀d σy)) hTalt
  -- The element `s = m_a⁻¹ T_a` is the trace of `θ / m_a`, so it lies in `F^h`.
  set s : Ω := ∑ σ : M' ≃ₐ[Fh] M', σ.liftNormal Ω (θ * (m a)⁻¹) with hs
  have hsF : s ∈ Fh := by
    set v : M' := ⟨θ * (m a)⁻¹, mul_mem hθM' (inv_mem (hmM' a))⟩
    have h1 : s = ((∑ σ : M' ≃ₐ[Fh] M', σ v : M') : Ω) := by
      rw [coe_sum]
      exact Finset.sum_congr rfl fun σ _ => hlift σ v
    rw [h1, ← trace_eq_sum_automorphisms]
    exact (Algebra.trace Fh M' v).2
  have hTs : m a * s = Ta := by
    rw [hTa, hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hχ]
    rw [map_mul, map_inv₀]
    ring
  have hma : (ψ (∏ t, w t ^ (a t : ℕ)) : Ω) = m a := by
    rw [hm, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_pow, Units.val_pow_eq_pow_val]
  refine ⟨∏ t, w t ^ (a t : ℕ), s, hsF, ?_⟩
  rw [hma, hTs]
  exact hTac

/-- **The tame descent over the union base** (Volume 9, Proposition 5.4.12 of the handbook, with Lemma 5.4.11). The graded component `TameComponent` gives `Singularity.T2Assembly.TameDescent`, the hypothesis B7 of Target T2. -/
theorem tameDescent_of_tameComponent (hC : TameComponent.{u} p r) :
    T2Assembly.TameDescent.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ θ hd hφ hn₀ hcop hψ hθ
  obtain ⟨a, s, hs, hT⟩ := hC k K Ω V W hS g x φ n₀ ψ θ hd hφ hn₀ hcop hψ hθ
  exact ⟨s, isCoordinateOver_of_component hS hφ hn₀ hψ hs hT⟩

/-- **The tame descent over the union base** (hypothesis B7 of Target T2, Volume 9, Proposition 5.4.12 of the handbook). The algebraic maximality of the base of `G'` (`PowerBaseMaximal`), the approximation of a conjugate (`ConjugateApproximation`) and the swap (`SwapCoordinate`) give `Singularity.T2Assembly.TameDescent`. -/
theorem tameDescent_of_powerBaseMaximal (hM : PowerBaseMaximal.{u} p r)
    (hA : ConjugateApproximation.{u} p r) (hW : SwapCoordinate.{u} p r) :
    T2Assembly.TameDescent.{u} p r :=
  tameDescent_of_tameComponent (tameComponent_of_powerBaseMaximal hM hA hW)

/-- **`PowerBaseMaximal` holds for a prime `p`** (Volume 9, Lemma 5.4.1, part 3 of the handbook, for `G' = n₀⁻¹ G`). This is `Singularity.T2DefectStep.rootBaseMaximal_holds`. -/
theorem powerBaseMaximal_of_prime (hp : p.Prime) : PowerBaseMaximal.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ hd hφ hn₀ hcop hψ
  exact T2DefectStep.rootBaseMaximal_holds p r k K Ω V W hp hS g x φ n₀ ψ hd hφ hn₀ hcop hψ

/-- **The tame descent over the union base for a prime `p`** (hypothesis B7 of Target T2, Volume 9, Proposition 5.4.12 of the handbook). For a prime `p`, the approximation of a conjugate (`ConjugateApproximation`) and the swap (`SwapCoordinate`) give `Singularity.T2Assembly.TameDescent`. -/
theorem tameDescent_of_prime (hp : p.Prime) (hA : ConjugateApproximation.{u} p r)
    (hW : SwapCoordinate.{u} p r) : T2Assembly.TameDescent.{u} p r :=
  tameDescent_of_powerBaseMaximal (powerBaseMaximal_of_prime hp) hA hW

end Main

end T2TameDescent

end Singularity
