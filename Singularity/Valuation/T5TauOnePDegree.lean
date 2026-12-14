/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ContinuousBiClosed
import Singularity.Valuation.T3CompletionRegime
import Singularity.Valuation.T3DAtMostMCriterion
import Singularity.Valuation.T3RationalExchange

/-!
# No field with `τ = 1` has full `p`-degree, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It proves the named statement `Singularity.T5ContinuousBiClosed.FullPDegreeTauOneEmpty`: no field of the data of T5-R has `τ(F) = 1` and full `p`-degree. This is the negative answer to the third part of Question 9.11.21 (Volume 9, Remark 9.73.3, item 2, of the handbook). With Theorem 9.73.11, it gives (CT), (CT`_h`), (CT`_{bi}`), the statement that (O1-bi, cont) is empty, and (N2-cont).

## The proof

Let `F` be a field of the data of T5-R with `τ(F) = 1`, and assume that `F` has full `p`-degree, that is `¬ IsDiscontinuous k p V x t₁ t₂`. Then `t₁` has a finite distance from `E₁ = k(x, t₁^p, t₂)`, and `t₂` has a finite distance from `E₂ = k(x, t₁, t₂^p)`. Let `F̂` be the completion of `F` for a valuation with values in `ℝ≥0` and the order of `V`.

1. **The upper bound.** Let `F ⊆ cl(k(x, t))` for `t = t₁` or `t = t₂`. Then `F` lies in the closure of the algebraic closure of `k(t, x)` in the completion of `Ω`. The closure of `F` there is `F̂`, so `[F̂ : F̂^p] ≤ p^(m+1)` (Corollary 7.2.13, from Theorem 7.2.12, of the handbook).
2. **The lower bound.** The values of `x` are independent modulo `p`, so the `p`-monomials in `x` are linearly independent over `F̂^p` (Lemma 7.2.3). The closure `Dᵢ` of `Eᵢ` in `F̂` contains `F̂^p`, because `F^p ⊆ Eᵢ` and `F` is dense in `F̂`. The finite distance gives `tᵢ ∉ Dᵢ`. Thus `t₂ ∉ F̂^p(x)` and `t₁ ∉ F̂^p(x, t₂)`, and `[F̂ : F̂^p] ≥ p^(m+2)`.

The two bounds contradict each other. This is the route of Chapter 7.2 of the handbook (Theorem 7.2.12, Proposition 7.2.14 and Theorem 7.2.15) with Lemma 9.8.5 and Theorem 9.8.4.

## Main results

* `pow_le_pDegree_completion`: the lower bound `p^(m+2) ≤ [F̂ : F̂^p]`.
* `pDegree_completion_le_of_isInClosure`: the upper bound `[F̂ : F̂^p] ≤ p^(m+1)` for `F ⊆ cl(k(x, t))`.
* `fullPDegreeTauOneEmpty_holds`: the statement `FullPDegreeTauOneEmpty` holds.
* `continuousTemkin_holds`, `continuousTemkinHenselian_holds` and `continuousTemkinBiClosed_holds`: (CT), (CT`_h`) and (CT`_{bi}`) hold.
* `classOTauOneFullEmpty_holds` and `classOOneBiContEmpty_holds`: (O) has no field with `τ = 1` and full `p`-degree, and (O1-bi, cont) is empty.
* `classONTwoCont_holds` and `classONTwo_iff_classONTwoDisc`: (N2-cont) holds, and (N2) is equivalent to (N2-disc).

## References

* The handbook, Volume 9, Section 9.73 (Remark 9.73.3, Theorem 9.73.11), Section 9.62, Section 9.11 (Lemma 9.11.11, Question 9.11.21), Section 9.8 (Theorem 9.8.4, Lemma 9.8.5) and Section 7.2 (Lemma 7.2.3, Theorem 7.2.12, Corollary 7.2.13, Proposition 7.2.14, Theorem 7.2.15).
-/

open IntermediateField Module
open scoped NNReal

namespace Singularity

namespace T5TauOnePDegree

open T5Assembly T5ClassO T5HenselDescent T5ContinuousBiClosed T1DescentAssembly T3HRSmall
  T3CompletionDegree T3ClosurePDegree T3AxSenTate T3DAtMostMCriterion T3PDegreeAtMostM
  T3RationalComplete Singularity.Algebra

universe u

/-! ### Values in `F` -/

section Values

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Let `k(S) = F`, and let a subfield `E` contain `k` and the `p`-th powers of the elements of `S`. Then `E` contains `F^p`. -/
theorem pow_mem_of_adjoin_eq_top {p : ℕ} [Fact p.Prime] [CharP F p] {S : Set F}
    (hS : adjoin k S = ⊤) (E : Subfield F) (hk : ∀ c : k, algebraMap k F c ∈ E)
    (hSE : ∀ s ∈ S, s ^ p ∈ E) (y : F) : y ^ p ∈ E := by
  have hle : (adjoin k S).toSubfield ≤ E.comap (frobenius F p) := by
    rw [adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      change frobenius F p (algebraMap k F c) ∈ E
      rw [frobenius_def, ← map_pow]
      exact hk _
    · intro s hs
      change frobenius F p s ∈ E
      rw [frobenius_def]
      exact hSE s hs
  have hy : y ∈ (adjoin k S).toSubfield := by
    change y ∈ adjoin k S
    rw [hS]
    exact IntermediateField.mem_top
  have h := hle hy
  rwa [Subfield.mem_comap, frobenius_def] at h

/-- The elements of `k` other than `0` have the value `1`. -/
theorem valuation_algebraMap_eq_one {V : ValuationSubring F}
    (hk : ∀ a : k, algebraMap k F a ∈ V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k F c) = 1 := by
  have hu : IsUnit (⟨algebraMap k F c, hk c⟩ : V) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap k F c⁻¹, hk _⟩, Subtype.ext ?_⟩
    change algebraMap k F c * algebraMap k F c⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  exact (ValuationSubring.valuation_eq_one_iff V _).mp hu

/-- Let the values of `x` be independent. Then each element `c ≠ 0` of `k(x)` has the value of a Laurent monomial in `x`. -/
theorem exists_valuation_eq_laurentMonomial {V : ValuationSubring F}
    (hk : ∀ a : k, algebraMap k F a ∈ V) {m : ℕ} {x : Fin m → F} (hx : IsValueIndependent V x)
    {c : F} (hc : c ∈ adjoin k (Set.range x)) (hc0 : c ≠ 0) :
    ∃ a : Fin m → ℤ, V.valuation c = V.valuation (laurentMonomial x a) := by
  have hk1 : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k F c) = 1 := fun c hc =>
    valuation_algebraMap_eq_one hk hc
  have hpoly : ∀ r ∈ Algebra.adjoin k (Set.range x), r ≠ 0 →
      ∃ a : Fin m → ℤ, V.valuation r = V.valuation (laurentMonomial x a) := by
    intro r hr hr0
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hr
    have hf : f ≠ 0 := by
      rintro rfl
      exact hr0 (map_zero _)
    obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant V hx.1 hk1 hx.2 hf
    exact ⟨_, hd⟩
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.mp hc
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hc0 (zero_div s)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hc0 (div_zero r)
  obtain ⟨a, ha⟩ := hpoly r hr hr0
  obtain ⟨b, hb⟩ := hpoly s hs hs0
  exact ⟨a - b, by rw [map_div₀, ha, hb, laurentMonomial_sub hx.1, map_div₀]⟩

/-- The Laurent monomial of `n • a` is the `n`-th power of the Laurent monomial of `a`. -/
theorem laurentMonomial_nsmul {m : ℕ} (x : Fin m → F) (n : ℕ) (a : Fin m → ℤ) :
    laurentMonomial x (n • a) = laurentMonomial x a ^ n := by
  simp only [laurentMonomial, ← Finset.prod_pow, Pi.smul_apply, nsmul_eq_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul, zpow_natCast]

/-- **The values of `x` are independent modulo `p` in the value group of `F`.** Let `F` be a field of the data of T5-R. If the value of a Laurent monomial `x^c` is the `p`-th power of a value, then `p` divides each `c i`. The field `F` is immediate over `k(x)`, so each value is the value of a Laurent monomial `x^a`, and then `c = p a`. -/
theorem dvd_of_valuation_eq_pow {V : ValuationSubring F} (hk : ∀ a : k, algebraMap k F a ∈ V)
    {p m : ℕ} {x : Fin m → F} {t₁ t₂ : F} (hR : IsRationalSecondLevel k V x t₁ t₂)
    (c : Fin m → ℤ) {f : F} (hf : f ≠ 0)
    (h : V.valuation (laurentMonomial x c) = V.valuation f ^ p) (i : Fin m) : (p : ℤ) ∣ c i := by
  obtain ⟨f₁, hf₁, h₁⟩ := hR.2.2.2.1.1 f IntermediateField.mem_top
  obtain ⟨f₂, hf₂, h₂⟩ := hR.2.1.1 f₁ hf₁
  have hv0 : V.valuation f₂ ≠ 0 := by
    rw [← h₂, ← h₁]
    exact (Valuation.ne_zero_iff _).2 hf
  obtain ⟨a, ha⟩ := exists_valuation_eq_laurentMonomial hk hR.1 hf₂ ((Valuation.ne_zero_iff _).1 hv0)
  have h1 : V.valuation (laurentMonomial x (c - p • a)) = 1 := by
    rw [laurentMonomial_sub hR.1.1, map_div₀, laurentMonomial_nsmul, map_pow, ← ha, ← h₂, ← h₁, h,
      div_self (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hf))]
  have h0 := congrFun (hR.1.2 _ h1) i
  simp only [Pi.sub_apply, Pi.zero_apply, nsmul_eq_mul, sub_eq_zero] at h0
  exact ⟨a i, h0⟩

end Values

/-! ### The lower bound in the completion -/

section Lower

variable {F : Type*} [Field F] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]

local notation "F̂" => UniformSpace.Completion F

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] in
/-- The completion keeps the values. -/
theorem valuation_coeRingHom (y : F) :
    Valued.v (UniformSpace.Completion.coeRingHom y : F̂) = Valued.v y :=
  Valued.valuedCompletion_apply y

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] in
/-- Let `F^p ⊆ E`. Then the closure of `E` in `F̂` contains `F̂^p`. -/
theorem pow_mem_closure {p : ℕ} {E : Subfield F} (hE : ∀ y : F, y ^ p ∈ E) (z : F̂) :
    z ^ p ∈ (E.map UniformSpace.Completion.coeRingHom).topologicalClosure := by
  have hz : z ∈ closure (Set.range ((↑) : F → F̂)) := UniformSpace.Completion.denseRange_coe z
  change z ^ p ∈ closure ((E.map UniformSpace.Completion.coeRingHom : Subfield F̂) : Set F̂)
  refine map_mem_closure (f := fun w : F̂ => w ^ p) (continuous_id.pow p) hz fun w hw => ?_
  obtain ⟨y, rfl⟩ := hw
  exact Subfield.mem_map.mpr ⟨y ^ p, hE y, map_pow _ y p⟩

/-- Let `t` have a finite distance from `E`. Then `t` is not in the closure of `E` in `F̂`. -/
theorem coe_not_mem_closure {E : Subfield F} {t : F} {γ : ℝ≥0} (hγ : 0 < γ)
    (hd : ∀ c ∈ E, γ ≤ Valued.v (t - c)) :
    UniformSpace.Completion.coeRingHom t ∉
      (E.map UniformSpace.Completion.coeRingHom).topologicalClosure := by
  intro ht
  have ht' : UniformSpace.Completion.coeRingHom t ∈
      closure ((E.map UniformSpace.Completion.coeRingHom : Subfield F̂) : Set F̂) := ht
  obtain ⟨y, hy, hlt⟩ := (mem_closure_iff_valuation (Ω := F̂)).1 ht' γ hγ
  obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hy
  have h2 : Valued.v (UniformSpace.Completion.coeRingHom t -
      UniformSpace.Completion.coeRingHom c : F̂) = Valued.v (t - c) := by
    rw [← map_sub, valuation_coeRingHom]
  rw [h2] at hlt
  exact (hd c hc).not_gt hlt

variable {p : ℕ}

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] in
/-- **The values of `x` are independent modulo `p` in the value group of `F̂`.** The value group of `F̂` is the value group of `F`. -/
theorem isIndependentModP_completion {m : ℕ} {x : Fin m → F} (hx : ∀ i, x i ≠ 0)
    (hind : ∀ (c : Fin m → ℤ) (f : F), f ≠ 0 →
      Valued.v (laurentMonomial x c) = Valued.v f ^ p → ∀ i, (p : ℤ) ∣ c i) :
    IsIndependentModP p (fun i => Additive.ofMul (valuationUnits F̂
      (Units.mk0 (UniformSpace.Completion.coeRingHom (x i) : F̂) ((map_ne_zero _).2 (hx i))))) := by
  intro c h hc i
  set U : Fin m → F̂ˣ := fun j =>
    Units.mk0 (UniformSpace.Completion.coeRingHom (x j) : F̂) ((map_ne_zero _).2 (hx j)) with hU
  obtain ⟨u, hu⟩ := valuationUnits_surjective (K := F̂) (Additive.toMul h)
  have h1 : valuationUnits F̂ (∏ j, U j ^ c j) = valuationUnits F̂ (u ^ p) := by
    apply Additive.ofMul.injective
    rw [map_prod]
    simp only [map_zpow, ofMul_prod, ofMul_zpow, map_pow, ofMul_pow, hu, ofMul_toMul]
    exact hc
  have h2 : Valued.v ((∏ j, U j ^ c j : F̂ˣ) : F̂) = Valued.v ((u ^ p : F̂ˣ) : F̂) := by
    rw [← valuationUnits_apply, ← valuationUnits_apply, h1]
  rw [Units.coe_prod, Units.val_pow_eq_pow_val, map_pow, map_prod] at h2
  simp only [hU, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, valuation_coeRingHom] at h2
  obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v (u : F̂)
  have hr' : Valued.v (u : F̂) = Valued.v r := hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr'
    exact (Valuation.ne_zero_iff _).2 u.ne_zero hr'
  refine hind c r hr0 ?_ i
  rw [← hr', ← h2, laurentMonomial, map_prod]
  simp only [map_zpow₀]

variable [hp : Fact p.Prime] [CharP F p]

omit hp [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [CharP F p] in
/-- Let `F^p ⊆ E`. Then the closure of `E` in `F̂` contains `F̂^p`, as a subring. -/
theorem mem_closure_of_mem_pSubring {E : Subfield F} (hE : ∀ y : F, y ^ p ∈ E) {a : F̂}
    (ha : a ∈ pSubring (K := F̂) (⊥ : Subfield F̂) p) :
    a ∈ (E.map UniformSpace.Completion.coeRingHom).topologicalClosure := by
  have hsub : Set.range (algebraMap (⊥ : Subfield F̂) F̂) ∪ Set.range (fun b : F̂ => b ^ p) ⊆
      ((E.map UniformSpace.Completion.coeRingHom).topologicalClosure.toSubring : Set F̂) := by
    rintro _ (⟨b, rfl⟩ | ⟨z, rfl⟩)
    · exact (bot_le : (⊥ : Subfield F̂) ≤
        (E.map UniformSpace.Completion.coeRingHom).topologicalClosure) b.2
    · exact pow_mem_closure hE z
  exact Subring.closure_le.2 hsub ha

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [CharP F p] in
/-- Let a subfield `D` of `F̂` contain `F̂^p` and a set `S`. Then `D` contains `F̂^p(S)`. -/
theorem mem_of_mem_adjoin {D : Subfield F̂} {S : Set F̂}
    (hL : ∀ a ∈ pSubring (K := F̂) (⊥ : Subfield F̂) p, a ∈ D) (hS : S ⊆ D) {z : F̂}
    (hz : z ∈ IntermediateField.adjoin (pSubring (K := F̂) (⊥ : Subfield F̂) p) S) : z ∈ D := by
  have hz' : z ∈ (IntermediateField.adjoin (pSubring (K := F̂) (⊥ : Subfield F̂) p) S).toSubfield :=
    hz
  rw [IntermediateField.adjoin_toSubfield] at hz'
  refine (Subfield.closure_le.2 ?_) hz'
  rintro _ (⟨b, rfl⟩ | hb)
  · exact hL b b.2
  · exact hS hb

/-- **The lower bound `p^(m+2) ≤ [F̂ : F̂^p]`.** Let the values of `x` be independent modulo `p`. Let `E₁` and `E₂` be subfields of `F` that contain `F^p` and `x`, let `t₂ ∈ E₁`, and let `tᵢ` have a finite distance from `Eᵢ`. If `[F̂ : F̂^p]` is finite, then it is at least `p^(m+2)`. -/
theorem pow_le_pDegree_completion {m : ℕ} {x : Fin m → F} (hx : ∀ i, x i ≠ 0)
    (hind : ∀ (c : Fin m → ℤ) (f : F), f ≠ 0 →
      Valued.v (laurentMonomial x c) = Valued.v f ^ p → ∀ i, (p : ℤ) ∣ c i)
    {E₁ E₂ : Subfield F} (hE₁ : ∀ y : F, y ^ p ∈ E₁) (hE₂ : ∀ y : F, y ^ p ∈ E₂)
    (hx₁ : ∀ i, x i ∈ E₁) (hx₂ : ∀ i, x i ∈ E₂) {t₁ t₂ : F} (ht₂ : t₂ ∈ E₁) {γ₁ γ₂ : ℝ≥0}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : ∀ c ∈ E₁, γ₁ ≤ Valued.v (t₁ - c))
    (hd₂ : ∀ c ∈ E₂, γ₂ ≤ Valued.v (t₂ - c)) (hpos : 0 < pDegree F̂ p) :
    p ^ (m + 2) ≤ pDegree F̂ p := by
  classical
  have : CharP F̂ p :=
    charP_of_injective_ringHom UniformSpace.Completion.coeRingHom.injective p
  have : FiniteDimensional (pSubring (K := F̂) (⊥ : Subfield F̂) p) F̂ :=
    Module.finite_of_finrank_pos (by rw [finrank_pSubring_bot]; exact hpos)
  -- The `p`-monomials in `x`.
  set X : Fin m → F̂ := fun i => UniformSpace.Completion.coeRingHom (x i) with hX
  have hX0 : ∀ i, X i ≠ 0 := fun i => (map_ne_zero _).2 (hx i)
  set S0 : Finset F̂ := Finset.univ.image X with hS0def
  have hS0 : ((S0 : Finset F̂) : Set F̂) = Set.range X := by
    rw [hS0def, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  set A0 := IntermediateField.adjoin (pSubring (K := F̂) (⊥ : Subfield F̂) p) (S0 : Set F̂)
    with hA0def
  have hli := (linearIndependent_pSubring_bot_iff _).2
    (linearIndependent_monomial_of_isIndependentModP (K := F̂) (p := p)
      (isIndependentModP_completion hx hind) (x := fun i => Units.mk0 (X i) (hX0 i))
      (fun i => rfl))
  have hmem : ∀ α : Fin m → Fin p,
      (∏ i, ((Units.mk0 (X i) (hX0 i) : F̂ˣ) : F̂) ^ (α i : ℕ)) ∈ A0 := fun α =>
    prod_mem fun i _ => pow_mem (IntermediateField.subset_adjoin _ _
      (by rw [hS0]; exact ⟨i, rfl⟩)) _
  have hli' : LinearIndependent (pSubring (K := F̂) (⊥ : Subfield F̂) p)
      (fun α : Fin m → Fin p => (⟨_, hmem α⟩ : A0)) :=
    LinearIndependent.of_comp A0.val.toLinearMap hli
  have hA0 : p ^ m ≤ finrank (pSubring (K := F̂) (⊥ : Subfield F̂) p) A0 := by
    have h := hli'.fintype_card_le_finrank
    simpa [Fintype.card_fun, Fintype.card_fin] using h
  -- The two new elements.
  have hT₂ : UniformSpace.Completion.coeRingHom t₂ ∉ A0 := fun h =>
    coe_not_mem_closure hγ₂ hd₂ (mem_of_mem_adjoin (fun _ ha => mem_closure_of_mem_pSubring hE₂ ha) (by
      rw [hS0]
      rintro _ ⟨i, rfl⟩
      exact Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨x i, hx₂ i, rfl⟩)) h)
  have hT₁ : UniformSpace.Completion.coeRingHom t₁ ∉
      IntermediateField.adjoin (pSubring (K := F̂) (⊥ : Subfield F̂) p)
        ((insert (UniformSpace.Completion.coeRingHom t₂) S0 : Finset F̂) : Set F̂) := fun h =>
    coe_not_mem_closure hγ₁ hd₁ (mem_of_mem_adjoin (fun _ ha => mem_closure_of_mem_pSubring hE₁ ha) (by
      rw [Finset.coe_insert, hS0]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨t₂, ht₂, rfl⟩)
      · exact Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨x i, hx₁ i, rfl⟩)) h)
  have h1 := finrank_adjoin_insert (k := (⊥ : Subfield F̂)) (p := p) hT₂
  have h2 := finrank_adjoin_insert (k := (⊥ : Subfield F̂)) (p := p) hT₁
  have h3 := finrank_adjoin_le_finrank (k := (⊥ : Subfield F̂)) (p := p)
    (insert (UniformSpace.Completion.coeRingHom t₁)
      (insert (UniformSpace.Completion.coeRingHom t₂) S0))
  rw [finrank_pSubring_bot] at h3
  calc p ^ (m + 2) = p * (p * p ^ m) := by ring
    _ ≤ p * (p * finrank (pSubring (K := F̂) (⊥ : Subfield F̂) p) A0) := by gcongr
    _ = finrank (pSubring (K := F̂) (⊥ : Subfield F̂) p)
        (IntermediateField.adjoin (pSubring (K := F̂) (⊥ : Subfield F̂) p)
          ((insert (UniformSpace.Completion.coeRingHom t₁)
            (insert (UniformSpace.Completion.coeRingHom t₂) S0) : Finset F̂) : Set F̂)) := by
      rw [h2, h1]
    _ ≤ pDegree F̂ p := h3

end Lower

/-! ### The upper bound from `τ(F) = 1` -/

section Upper

/-- **The upper bound `[F̂ : F̂^p] ≤ p^(m+1)`** (Volume 9, Corollary 7.2.13, from Theorem 7.2.12, of the handbook). Let the valuation of `F` be the restriction of a valuation of `Ω` with values in `ℝ≥0` and the order of `W`, and let `F ⊆ cl(k(x, t))`. Then `[F̂ : F̂^p]` is finite, positive and at most `p^(m+1)`. The field `F` lies in the closure of the algebraic closure of `k(t, x)` in the completion of `Ω`, and the closure of `F` there is `F̂`. -/
theorem pDegree_completion_le_of_isInClosure {p : ℕ} [Fact p.Prime] {k F Ω : Type*} [Field k]
    [IsAlgClosed k] [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] [CharP F p] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
    [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω]
    [UniformContinuousConstSMul F Ω] [UniformContinuousConstSMul k Ω]
    (hvF : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y) (W : ValuationSubring Ω)
    (hwΩ : ∀ a b : Ω, Valued.v a < Valued.v b ↔ W.valuation a < W.valuation b) {m : ℕ}
    (x : Fin m → F) (t : F) (hcl : IsInClosure k F W (baseIn k Ω x t)) :
    0 < pDegree (UniformSpace.Completion F) p ∧
      pDegree (UniformSpace.Completion F) p ≤ p ^ (m + 1) := by
  classical
  have : IsAlgClosed (UniformSpace.Completion Ω) := T3CompletionRegime.isAlgClosed_completion
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have : CharP (UniformSpace.Completion Ω) p :=
    charP_of_injective_ringHom UniformSpace.Completion.coeRingHom.injective p
  have hv : ∀ y : F, Valued.v (algebraMap F (UniformSpace.Completion Ω) y) = Valued.v y :=
    fun y => (Valued.valuedCompletion_apply (algebraMap F Ω y)).trans (hvF y)
  set z : Fin (m + 1) → UniformSpace.Completion Ω :=
    fun i => algebraMap F (UniformSpace.Completion Ω) ((Fin.cons t x : Fin (m + 1) → F) i) with hz
  have hkp : ∀ c : k, ∃ c' : k, c' ^ p = c :=
    fun c => IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
  set G := genField (algebraMap k (UniformSpace.Completion Ω)).fieldRange z with hG
  -- The image of `k(t, x)` lies in `G`.
  have hsub : (adjoin k (insert t (Set.range x))).toSubfield ≤
      G.comap (algebraMap F (UniformSpace.Completion Ω)) := by
    rw [adjoin_toSubfield]
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      change algebraMap F (UniformSpace.Completion Ω) (algebraMap k F c) ∈ G
      rw [← IsScalarTower.algebraMap_apply]
      exact Subfield.subset_closure (Or.inl (RingHom.mem_fieldRange.2 ⟨c, rfl⟩))
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨0, by simp [hz]⟩)
      · exact Subfield.subset_closure (Or.inr ⟨i.succ, by simp [hz]⟩)
  have hBG : ∀ b : baseIn k Ω x t, UniformSpace.Completion.coeRingHom (b : Ω) ∈ G := by
    intro b
    obtain ⟨c, hc, hcb⟩ := (IntermediateField.mem_map _).1 b.2
    rw [← hcb]
    exact hsub hc
  have hFC : ((algebraMap F (UniformSpace.Completion Ω)).fieldRange :
      Set (UniformSpace.Completion Ω)) ⊆ closure (algClosure G : Set (UniformSpace.Completion Ω)) := by
    intro w hw
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hw
    rw [mem_closure_iff_valuation]
    intro ε hε
    obtain ⟨e, he0, heε⟩ := exists_ne_zero_valuation_lt (K := Ω) hε
    have hnd := hcl y
    simp only [HasFiniteAlgebraicDistance, not_exists, not_and, not_forall, not_le,
      exists_prop] at hnd
    obtain ⟨a, ha, hlt⟩ := hnd e he0
    refine ⟨UniformSpace.Completion.coeRingHom a, ?_, ?_⟩
    · change UniformSpace.Completion.coeRingHom a ∈ algebraicClosure G (UniformSpace.Completion Ω)
      rw [mem_algebraicClosure_iff']
      exact IsIntegral.map_of_comp_eq
        ((UniformSpace.Completion.coeRingHom.comp (algebraMap (baseIn k Ω x t) Ω)).codRestrict
          G hBG) UniformSpace.Completion.coeRingHom (RingHom.ext fun _ => rfl) ha.isIntegral
    · have h2 : Valued.v (algebraMap F (UniformSpace.Completion Ω) y -
          UniformSpace.Completion.coeRingHom a) = Valued.v (algebraMap F Ω y - a) := by
        change Valued.v (UniformSpace.Completion.coeRingHom (algebraMap F Ω y) -
          UniformSpace.Completion.coeRingHom a) = _
        rw [← map_sub]
        exact Valued.valuedCompletion_apply _
      rw [h2]
      exact ((hwΩ _ _).2 hlt).trans heε
  obtain ⟨hfin, hle⟩ := finiteDimensional_and_pDegree_closure_le_of_subset (p := p)
    (exists_pow_eq_of_mem_fieldRange hkp) z fieldRange_le_fieldRange
    (fun i => RingHom.mem_fieldRange.2 ⟨_, rfl⟩) (exists_mem_fieldRange hv) hFC
  rw [← pDegree_completion_eq hv] at hle
  refine ⟨?_, hle⟩
  rw [pDegree_completion_eq hv]
  change 0 < Module.finrank _ _
  exact Module.finrank_pos

end Upper

/-! ### The main theorem -/

section Main

variable {p : ℕ}

/-- **No field with `τ = 1` has full `p`-degree** (Volume 9, Remark 9.73.3, item 2, and Question 9.11.21, part 3, of the handbook). The named statement `FullPDegreeTauOneEmpty` holds. The proof is in the module docstring. -/
theorem fullPDegreeTauOneEmpty_holds : FullPDegreeTauOneEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hR hτ
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  by_contra hcont
  simp only [IsDiscontinuous, not_or, not_not] at hcont
  obtain ⟨⟨y₁, hy₁, hy₁d⟩, ⟨y₂, hy₂, hy₂d⟩⟩ := hcont
  -- A valuation with values in `ℝ≥0`.
  have : MulArchimedean W.ValueGroup := T3HRSmall.mulArchimedean_of_comap_eq hW hV
  have : W.valuation.IsNontrivial := T3HRSmall.isNontrivial_of_comap_eq hW hV
  obtain ⟨wΩ, hwΩ⟩ := exists_valuation_nnreal W.valuation
  set wF : Valuation F ℝ≥0 := wΩ.comap (algebraMap F Ω) with hwF
  have hwFV : ∀ a b : F, wF a < wF b ↔ V.valuation a < V.valuation b := fun a b => by
    rw [Valuation.comap_apply, Valuation.comap_apply, hwΩ,
      valuation_lt_iff_of_comap_eq hW]
  let : Valued F ℝ≥0 := Valued.mk' wF
  let : Valued Ω ℝ≥0 := Valued.mk' wΩ
  obtain ⟨a₀, ha₀, ha₀1⟩ := T3RationalDense.exists_valuation_lt_one hV
  have hwa₀ : wF a₀ < 1 := by
    have h := (hwFV a₀ 1).2 (by rwa [map_one])
    rwa [map_one] at h
  have : (Valued.v : Valuation F ℝ≥0).IsNontrivial := ⟨⟨a₀, (map_ne_zero wF).2 ha₀, hwa₀.ne⟩⟩
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial :=
    ⟨⟨algebraMap F Ω a₀, (map_ne_zero wF).2 ha₀, hwa₀.ne⟩⟩
  have : UniformContinuousConstSMul F Ω := ⟨fun c => by
    have h : (fun y : Ω => c • y) = fun y : Ω => algebraMap F Ω c • y :=
      funext fun y => (Algebra.smul_def c y).trans (smul_eq_mul _ _).symm
    rw [h]
    exact uniformContinuous_const_smul _⟩
  have : UniformContinuousConstSMul k Ω := ⟨fun c => by
    have h : (fun y : Ω => c • y) = fun y : Ω => algebraMap k Ω c • y :=
      funext fun y => (Algebra.smul_def c y).trans (smul_eq_mul _ _).symm
    rw [h]
    exact uniformContinuous_const_smul _⟩
  -- The upper bound.
  have hup : 0 < pDegree (UniformSpace.Completion F) p ∧
      pDegree (UniformSpace.Completion F) p ≤ p ^ (m + 1) := by
    rcases hτ with h | h
    · exact pDegree_completion_le_of_isInClosure (fun _ => rfl) W hwΩ x t₁ h
    · exact pDegree_completion_le_of_isInClosure (fun _ => rfl) W hwΩ x t₂ h
  -- The lower bound.
  have hx₁ : ∀ i, x i ∈ (adjoin k (insert t₂ (insert (t₁ ^ p) (Set.range x)))).toSubfield :=
    fun i => subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hx₂ : ∀ i, x i ∈ (adjoin k (insert (t₂ ^ p) (insert t₁ (Set.range x)))).toSubfield :=
    fun i => subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hpE₁ : ∀ y : F, y ^ p ∈ (adjoin k (insert t₂ (insert (t₁ ^ p) (Set.range x)))).toSubfield :=
    pow_mem_of_adjoin_eq_top hR.2.2.2.2.2.2 _ (fun c => algebraMap_mem _ c) (by
      rintro s (rfl | rfl | ⟨i, rfl⟩)
      · exact pow_mem (subset_adjoin _ _ (Set.mem_insert _ _)) _
      · exact subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact pow_mem (hx₁ i) _)
  have hpE₂ : ∀ y : F, y ^ p ∈ (adjoin k (insert (t₂ ^ p) (insert t₁ (Set.range x)))).toSubfield :=
    pow_mem_of_adjoin_eq_top hR.2.2.2.2.2.2 _ (fun c => algebraMap_mem _ c) (by
      rintro s (rfl | rfl | ⟨i, rfl⟩)
      · exact subset_adjoin _ _ (Set.mem_insert _ _)
      · exact pow_mem (subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) _
      · exact pow_mem (hx₂ i) _)
  have hind : ∀ (c : Fin m → ℤ) (f : F), f ≠ 0 →
      Valued.v (laurentMonomial x c) = Valued.v f ^ p → ∀ i, (p : ℤ) ∣ c i := by
    intro c f hf h i
    refine dvd_of_valuation_eq_pow hk hR c hf ?_ i
    rw [← map_pow]
    exact (eq_iff_of_lt_iff hwFV _ _).1 (by rw [map_pow]; exact h)
  have ht₂ : t₂ ∈ (adjoin k (insert t₂ (insert (t₁ ^ p) (Set.range x)))).toSubfield :=
    subset_adjoin _ _ (Set.mem_insert _ _)
  have hlow := pow_le_pDegree_completion (p := p) hR.1.1 hind hpE₁ hpE₂ hx₁ hx₂ ht₂
    (pos_iff_ne_zero.2 ((map_ne_zero wF).2 hy₁)) (pos_iff_ne_zero.2 ((map_ne_zero wF).2 hy₂))
    (fun c hc => (le_iff_of_lt_iff hwFV _ _).2 (hy₁d c hc))
    (fun c hc => (le_iff_of_lt_iff hwFV _ _).2 (hy₂d c hc)) hup.1
  have h := (Nat.pow_le_pow_iff_right hp.one_lt).1 (hlow.trans hup.2)
  omega

end Main

/-! ### Theorem 9.73.11 without hypotheses -/

section Corollaries

variable {p : ℕ}

/-- **(CT) holds** (Volume 9, Definition 9.73.1, part 2, and Theorem 9.73.11, part 3, of the handbook). No CT field exists. -/
theorem continuousTemkin_holds : ContinuousTemkin.{u} p :=
  continuousTemkin_of_fullPDegreeTauOneEmpty fullPDegreeTauOneEmpty_holds

/-- **(O1-bi, cont) is empty** (Volume 9, Theorem 9.73.11, part 3, of the handbook). -/
theorem classOOneBiContEmpty_holds : ClassOOneBiContEmpty.{u} p :=
  classOOneBiContEmpty_of_fullPDegreeTauOneEmpty fullPDegreeTauOneEmpty_holds

/-- **(O) has no field with `τ = 1` and full `p`-degree** (Volume 9, Theorem 9.73.11, part 5, of the handbook). A field of (O) is a field of the data of T5-R. -/
theorem classOTauOneFullEmpty_holds : ClassOTauOneFullEmpty.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ =>
    fullPDegreeTauOneEmpty_holds hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 hτ

/-- **(CT`_h`) holds** (Volume 9, Definition 9.73.1, part 3, of the handbook). It has no instance, because (O) has no field with `τ = 1` and full `p`-degree. -/
theorem continuousTemkinHenselian_holds : ContinuousTemkinHenselian.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ hc _ _ _ =>
    absurd (classOTauOneFullEmpty_holds hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ) hc

/-- **(CT`_{bi}`) holds** (Volume 9, Definition 9.73.1, part 4, of the handbook). -/
theorem continuousTemkinBiClosed_holds : ContinuousTemkinBiClosed.{u} p :=
  continuousTemkinBiClosed_of_continuousTemkinHenselian continuousTemkinHenselian_holds

/-- **(N2-cont) holds** (Volume 9, Section 9.62 of the handbook). It has no instance, because (O1-bi, cont) is empty. -/
theorem classONTwoCont_holds : ClassONTwoCont.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO =>
    absurd hO (classOOneBiContEmpty_holds hp k F Ω V W hW hk hV m x t₁ t₂)

/-- **(N2) is (N2-disc)** (Volume 9, Theorem 9.62.12, part 1, of the handbook). Since (N2-cont) holds, (N2) holds if and only if (N2-disc) holds. -/
theorem classONTwo_iff_classONTwoDisc : ClassONTwo.{u} p ↔ ClassONTwoDisc.{u} p :=
  classONTwo_iff.trans ⟨fun h => h.1, fun h => ⟨h, classONTwoCont_holds⟩⟩

end Corollaries

end T5TauOnePDegree

end Singularity
