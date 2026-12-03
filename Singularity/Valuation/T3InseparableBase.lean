/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionPBasis
import Singularity.Valuation.T1DescentAssembly

/-!
# The inseparable base change: every step of degree `p` is a link

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. Box B8 is the purely inseparable base change of Volume 9, Section 6.9 of the handbook, which Section 7.4 restates with full proofs (Lemma 7.4.12 to Proposition 7.4.25). This file proves Proposition 7.4.23 (Proposition 6.9.13): each purely inseparable step of degree `p` of a field in the Setting is the top link of a tower, and each field in the Setting has an admissible family.

Let `K` be a field of characteristic `p` with `[K : K^p] = p ^ (m + 1)`, and let `V` be a valuation subring of `K` of rational rank `m`. In the handbook `K` is the field `F'` of Proposition 7.4.23. A family `z_1, ..., z_m` is admissible with `t` if the `z_i` are not zero, their values are linearly independent, and `(z, t)` is a `p`-basis of `K`.

## Main definitions

* `Singularity.T3InseparableBase.IsAdmissibleWith V p z t`: the family `z` is admissible for `K` with `t` (Section 7.4, before Lemma 7.4.21).
* `Singularity.T3InseparableBase.addValue V`: the value of a unit of `K` in the value group of `V`, in additive notation.

## Main results

* `Singularity.T3InseparableBase.hasFreeValues_iff`: the values of nonzero elements `z_1, ..., z_n` are free (`Singularity.T1DescentAssembly.HasFreeValues`) if and only if they are linearly independent over `ℤ` in the additive value group.
* `Singularity.T3InseparableBase.rank_le_of_forall_smul_mem`: if each element of an abelian group `G` has a nonzero multiple in the span of `n` elements, then the rank of `G` over `ℤ` is at most `n`.
* `Singularity.T3InseparableBase.exists_hasFreeValues_snoc`: the step that changes the values in the proof of Proposition 7.4.23, part 1. If `n < m` values are free and `c ≠ 0`, then some `w ≠ 0` makes the values of `z_1, ..., z_n, c w ^ p` free.
* `Singularity.T3InseparableBase.exists_admissible_of_finrank_eq`: Proposition 7.4.23, part 1 (Proposition 6.9.13). Let `K^p ⊆ F ⊆ K` with `[K : F] = p`. Then there is `z ∈ F ^ m` with free values such that `F = K^p(z)`, and `z` is admissible with each `t ∈ K ∖ F`.
* `Singularity.T3InseparableBase.closure_algebraMap_union_eq`: the same field is `k(z).K^p` for a perfect field `k` of constants.
* `Singularity.T3InseparableBase.exists_isAdmissibleWith`: Proposition 7.4.23, part 2. Each field with `[K : K^p] = p ^ (m + 1)` and a valuation of rational rank `m` has an admissible family.

## The proof

Put `L = K^p`. The tower `L ⊆ F ⊆ K` gives `[F : L] = p ^ m`. We choose `z_1, ..., z_m ∈ F` one at a time, with `z_{n+1} ∉ L(z_1, ..., z_n)`. Then each step has the degree `p` (`Singularity.Algebra.finrank_adjoin_insert`), so `[L(z) : L] = p ^ m` and `L(z) = F`. When we choose `z_{n+1}`, we first take any `c ∈ F ∖ L(z_1, ..., z_n)`, and then put `z_{n+1} = c w ^ p` with `w ≠ 0`. This does not change the field `L(z_1, ..., z_{n+1})`, because `w ^ p` is a nonzero element of `L`.

The choice of `w` uses the values. Let `N` be the span over `ℤ` of the values of `z_1, ..., z_n` in the additive value group `G`. If no `w` works, then for each `w ≠ 0` some `a ≠ 0` has `a (ν(c) + p ν(w)) ∈ N`. With `w = 1` this gives `a₀ ν(c) ∈ N` for some `a₀ ≠ 0`, and then `a₀ a p ν(w) ∈ N`. So each element of `G` has a nonzero multiple in `N`. Then `G / N` is a torsion group, and the rank of `G` is at most `n < m`. This contradicts the rational rank `m`.

For `t ∉ F` the degree `[L(z, t) : L]` is `p ^ (m + 1) = [K : L]`. So `(z, t)` is `p`-independent and generates `K` over `L`, that is, it is a `p`-basis. For part 2, take a `p`-basis `C` of `K` and one `ζ ∈ C`, and put `F = L(C ∖ {ζ})`. Then `[K : F] = p`, and part 1 applies.

## The scope

* The handbook states Proposition 7.4.23 for a field `F'` in the Setting (Definition 7.1.1). Here the hypotheses are only the two facts that the proof uses: `[K : K^p] = p ^ (m + 1)`, which is fact (F3) in the Setting, and the rational rank `m` of the valuation. The function field, the residue field and the rank one do not enter.
* The fields `E_j` of the tower are not defined in this file. In the notation of Section 7.4, the field `F = K^p(z)` is the field `E_1` of the tower of `K` for `z`, and `K` is `E_0`.
* The other results of Section 7.4 on the base change (Lemma 7.4.12 to Proposition 7.4.22, Example 7.4.24 and Proposition 7.4.25) are not proved in this file.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: the definition of an admissible family before Lemma 7.4.21, Proposition 7.4.23 (Proposition 6.9.13), and the facts (R1) and (F3).
* The handbook, Volume 9, Section 6.9: Proposition 6.9.13.
* The handbook, Volume 9, Lemma 7.2.2, part 3, and Volume 1, Lemma 6.2.2 (the `p`-bases).
-/

open Module Singularity.Algebra IntermediateField

namespace Singularity

namespace T3InseparableBase

open T1DescentAssembly T3CompletionDegree

/-! ### The values in additive notation -/

section Values

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- **The additive value of a unit.** The value `V.valuation u` of a unit `u` of `K`, as an element of the value group `V.ValueGroupˣ` in additive notation. -/
noncomputable def addValue (u : Kˣ) : Additive V.ValueGroupˣ :=
  Additive.ofMul (Units.map V.valuation.toMonoidWithZeroHom.toMonoidHom u)

variable {V}

/-- The additive value of a product is the sum of the additive values. -/
theorem addValue_mul (u w : Kˣ) : addValue V (u * w) = addValue V u + addValue V w := by
  simp [addValue]

/-- The additive value of `1` is `0`. -/
theorem addValue_one : addValue V 1 = 0 := by
  simp [addValue]

/-- The additive value of a power is a multiple of the additive value. -/
theorem addValue_pow (u : Kˣ) (n : ℕ) : addValue V (u ^ n) = n • addValue V u := by
  simp [addValue]

/-- The additive value of an integer power is a multiple of the additive value. -/
theorem addValue_zpow (u : Kˣ) (n : ℤ) : addValue V (u ^ n) = n • addValue V u := by
  simp [addValue]

/-- **Each element of the value group is a value.** -/
theorem addValue_surjective : Function.Surjective (addValue V) := by
  intro g
  obtain ⟨x, hx⟩ := V.valuation_surjective ((Additive.toMul g : V.ValueGroupˣ) : V.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact (Additive.toMul g).ne_zero hx.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  simpa [addValue] using hx

/-- **The values are free if and only if they are linearly independent.** For units `u_1, ..., u_n` of `K`, the condition `HasFreeValues V u` holds if and only if the additive values of the `u_i` are linearly independent over `ℤ`. -/
theorem hasFreeValues_iff {n : ℕ} (u : Fin n → Kˣ) :
    HasFreeValues V (fun i => (u i : K)) ↔ LinearIndependent ℤ (fun i => addValue V (u i)) := by
  have hx : ∀ i, ((u i : Kˣ) : K) ≠ 0 := fun i => (u i).ne_zero
  have key : ∀ a : Fin n → ℤ, (∑ i, a i • addValue V (u i) = 0) ↔
      V.valuation (laurentMonomial (fun i => (u i : K)) a) = 1 := by
    intro a
    rw [laurentMonomial_eq_units hx]
    simp only [Units.mk0_val]
    have h1 : ∑ i, a i • addValue V (u i) = addValue V (∏ i, u i ^ a i) := by
      simp [addValue, map_prod, ofMul_prod]
    rw [h1, addValue]
    constructor
    · intro h
      have h2 := congrArg (fun g => ((Additive.toMul g : V.ValueGroupˣ) : V.ValueGroup)) h
      simpa using h2
    · intro h
      apply Additive.toMul.injective
      apply Units.ext
      simpa using h
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hfree a ha
    exact congrFun (hfree a ((key a).mp ha))
  · intro hlin a ha
    exact funext (hlin a ((key a).mpr ha))

/-- The values of nonzero elements `z_1, ..., z_n` are free if and only if their additive values are linearly independent over `ℤ`. -/
theorem hasFreeValues_iff' {n : ℕ} {z : Fin n → K} (hz0 : ∀ i, z i ≠ 0) :
    HasFreeValues V z ↔ LinearIndependent ℤ (fun i => addValue V (Units.mk0 (z i) (hz0 i))) :=
  hasFreeValues_iff (fun i => Units.mk0 (z i) (hz0 i))

/-- **Free values are pairwise different.** If the values of nonzero elements `z_1, ..., z_n` are free, then the `z_i` are pairwise different. -/
theorem HasFreeValues.injective {n : ℕ} {z : Fin n → K} (hz0 : ∀ i, z i ≠ 0)
    (hz : HasFreeValues V z) : Function.Injective z := by
  intro i j hij
  apply ((hasFreeValues_iff' hz0).mp hz).injective
  simp only
  congr 1
  exact Units.ext hij

end Values

/-! ### The rank of a group with a torsion quotient -/

/-- **A bound for the rank.** Let `s_1, ..., s_n` be elements of an abelian group `G`. If each element of `G` has a nonzero multiple in the span of the `s_i`, then the rank of `G` over `ℤ` is at most `n`. The quotient by the span is a torsion group, so it has the rank `0`. -/
theorem rank_le_of_forall_smul_mem {G : Type*} [AddCommGroup G] {n : ℕ} (s : Fin n → G)
    (h : ∀ g : G, ∃ a : ℤ, a ≠ 0 ∧ a • g ∈ Submodule.span ℤ (Set.range s)) :
    Module.rank ℤ G ≤ n := by
  set N := Submodule.span ℤ (Set.range s)
  have h1 : Module.rank ℤ (G ⧸ N) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective N x
    obtain ⟨a, ha, hmem⟩ := h g
    exact ⟨a, ha, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hmem⟩
  have h2 : Module.rank ℤ N ≤ n := by
    have hN : N = LinearMap.range (Fintype.linearCombination ℤ s) :=
      (Fintype.range_linearCombination ℤ s).symm
    rw [hN]
    have h3 := lift_rank_range_le (Fintype.linearCombination ℤ s)
    rw [rank_fin_fun, Cardinal.lift_natCast] at h3
    exact Cardinal.lift_le_nat_iff.mp h3
  rw [← rank_quotient_add_rank_of_isDomain N, h1, zero_add]
  exact h2

/-! ### The choice of the values -/

section Choice

variable {K : Type*} [Field K] {V : ValuationSubring K}

/-- **The change of the values** (Volume 9, Proposition 7.4.23, part 1, of the handbook, the second step of the proof). Let `V` have the rational rank `m`, let `n < m`, and let the values of the nonzero elements `z_1, ..., z_n` be free. Let `c ≠ 0` and `q ≠ 0`. Then there is `w ≠ 0` such that the values of `z_1, ..., z_n, c w ^ q` are free. -/
theorem exists_hasFreeValues_snoc {m n : ℕ} (hr : rationalRank V = m) (hn : n < m)
    {z : Fin n → K} (hz0 : ∀ i, z i ≠ 0) (hz : HasFreeValues V z) {c : K} (hc : c ≠ 0) {q : ℕ} (hq : q ≠ 0) :
    ∃ w : K, w ≠ 0 ∧ HasFreeValues V (Fin.snoc z (c * w ^ q) : Fin (n + 1) → K) := by
  by_contra hcon
  push Not at hcon
  set zu : Fin n → Kˣ := fun i => Units.mk0 (z i) (hz0 i)
  set cu : Kˣ := Units.mk0 c hc
  set s : Fin n → Additive V.ValueGroupˣ := fun i => addValue V (zu i)
  have hs : LinearIndependent ℤ s := (hasFreeValues_iff' hz0).mp hz
  set N := Submodule.span ℤ (Set.range s)
  -- For each unit `w`, a nonzero multiple of `ν(c) + q ν(w)` lies in `N`.
  have step : ∀ w : Kˣ, ∃ a : ℤ, a ≠ 0 ∧
      a • (addValue V cu + (q : ℤ) • addValue V w) ∈ N := by
    intro w
    set yu : Fin (n + 1) → Kˣ := Fin.snoc zu (cu * w ^ q)
    have hy : (fun i => (yu i : K)) = (Fin.snoc z (c * (w : K) ^ q) : Fin (n + 1) → K) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [yu, cu]
      · simp [yu, zu]
    have hnot := hcon (w : K) w.ne_zero
    rw [← hy, hasFreeValues_iff, Fintype.not_linearIndependent_iff] at hnot
    obtain ⟨g, hg, i, hi⟩ := hnot
    rw [Fin.sum_univ_castSucc] at hg
    simp only [yu, Fin.snoc_castSucc, Fin.snoc_last, addValue_mul, addValue_pow] at hg
    have hval : g (Fin.last n) • (addValue V cu + (q : ℤ) • addValue V w) =
        -∑ j : Fin n, g (Fin.castSucc j) • s j := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [s, natCast_zsmul] using hg
    refine ⟨g (Fin.last n), fun h0 => hi ?_, ?_⟩
    · rw [h0, zero_smul, add_zero] at hg
      have hcs : ∀ j, g (Fin.castSucc j) = 0 :=
        Fintype.linearIndependent_iff.mp hs (fun j => g (Fin.castSucc j)) hg
      refine Fin.lastCases h0 (fun j => hcs j) i
    · rw [hval]
      exact N.neg_mem (N.sum_mem fun j _ => N.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨a₀, ha₀, h₀⟩ := step 1
  rw [addValue_one, smul_zero, add_zero] at h₀
  have hall : ∀ g : Additive V.ValueGroupˣ, ∃ a : ℤ, a ≠ 0 ∧ a • g ∈ N := by
    intro g
    obtain ⟨w, rfl⟩ := addValue_surjective (V := V) g
    obtain ⟨a, ha, h⟩ := step w
    refine ⟨a₀ * a * q, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero ha₀ ha) (by exact_mod_cast hq)
    · have e : (a₀ * a * q) • addValue V w =
          a₀ • (a • (addValue V cu + (q : ℤ) • addValue V w)) - a • (a₀ • addValue V cu) := by
        simp only [smul_add, smul_smul, mul_comm a a₀, mul_assoc]
        abel
      rw [e]
      exact N.sub_mem (N.smul_mem _ h) (N.smul_mem _ h₀)
  have hle := rank_le_of_forall_smul_mem s hall
  rw [← rationalRank_eq_rank_int, hr, Nat.cast_le] at hle
  omega

end Choice

/-! ### Admissible families -/

section Admissible

variable {K : Type*} [Field K] (V : ValuationSubring K) (p : ℕ)

open scoped Classical in
/-- **An admissible family** (Volume 9, Section 7.4 of the handbook, before Lemma 7.4.21). The family `z_1, ..., z_m` is admissible for `K` with `t`: the `z_i` are not zero, their values are free, the `m + 1` elements `t, z_1, ..., z_m` are pairwise different, and they form a `p`-basis of `K`. The handbook writes the `p`-basis as `(x, t)`. Here `t` comes first, as in `Fin.cons t z`. -/
def IsAdmissibleWith {m : ℕ} (z : Fin m → K) (t : K) : Prop :=
  (∀ i, z i ≠ 0) ∧ HasFreeValues V z ∧ Function.Injective (Fin.cons t z : Fin (m + 1) → K) ∧
    IsPBasis (⊥ : Subfield K) p (insert t (Finset.univ.image z))

end Admissible

/-! ### Every step of degree `p` is a link -/

section Link

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {V : ValuationSubring K}

/-- The range of `Fin.snoc z c` is the range of `z` with `c` added. -/
theorem range_snoc_eq {α : Type*} {n : ℕ} (z : Fin n → α) (c : α) :
    Set.range (Fin.snoc z c : Fin (n + 1) → α) = insert c (Set.range z) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

/-- The elements of the ring `k K^p` for the prime field `k` are the elements of `K^p`. -/
theorem mem_pSubring_bot_iff (x : K) :
    x ∈ pSubring (K := K) (⊥ : Subfield K) p ↔ x ∈ pthPowers K p := by
  rw [pSubring_bot_eq]
  rfl

/-- The image of `k K^p` in `K` is `K^p`. -/
theorem range_algebraMap_pSubring :
    Set.range (algebraMap (pSubring (K := K) (⊥ : Subfield K) p) K) = (pthPowers K p : Set K) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (mem_pSubring_bot_iff _).mp y.2
  · intro hx
    exact ⟨⟨x, (mem_pSubring_bot_iff x).mpr hx⟩, rfl⟩

omit [CharP K p] in
/-- Each field between `K^p` and `K` contains the `p`-th powers. -/
theorem pow_mem_of_pSubring (E : IntermediateField (pSubring (K := K) (⊥ : Subfield K) p) K)
    (w : K) : w ^ p ∈ E :=
  E.algebraMap_mem (⟨w ^ p, pow_mem_pSubring w⟩ : pSubring (K := K) (⊥ : Subfield K) p)

omit [CharP K p] in
/-- The degree over `K^p` is monotone on the fields between `K^p` and `K`. -/
theorem finrank_le_of_le_pSubring
    [FiniteDimensional (pSubring (K := K) (⊥ : Subfield K) p) K]
    {E E' : IntermediateField (pSubring (K := K) (⊥ : Subfield K) p) K} (h : E ≤ E') :
    finrank (pSubring (K := K) (⊥ : Subfield K) p) E ≤
      finrank (pSubring (K := K) (⊥ : Subfield K) p) E' := by
  rw [← IntermediateField.finrank_eq_finrank_subalgebra,
    ← IntermediateField.finrank_eq_finrank_subalgebra, ← Subalgebra.finrank_toSubmodule,
    ← Subalgebra.finrank_toSubmodule]
  exact Submodule.finrank_mono h

/-- **The choice of `z_1, ..., z_n`** (Volume 9, Proposition 7.4.23, part 1, of the handbook, the two steps of the choice). Let `K^p ⊆ F ⊆ K` with `[F : K^p] = p ^ m`, and let `V` have the rational rank `m`. For each `n ≤ m` there are `z_1, ..., z_n ∈ F`, not zero, with free values, such that `[K^p(z_1, ..., z_n) : K^p] = p ^ n`. -/
theorem exists_family_aux [FiniteDimensional (pSubring (K := K) (⊥ : Subfield K) p) K] {m : ℕ}
    (hr : rationalRank V = m) (F : IntermediateField (pSubring (K := K) (⊥ : Subfield K) p) K)
    (hF : finrank (pSubring (K := K) (⊥ : Subfield K) p) F = p ^ m) :
    ∀ n ≤ m, ∃ z : Fin n → K, (∀ i, z i ∈ F) ∧ (∀ i, z i ≠ 0) ∧ HasFreeValues V z ∧
      finrank (pSubring (K := K) (⊥ : Subfield K) p)
        (adjoin (pSubring (K := K) (⊥ : Subfield K) p) (Set.range z)) = p ^ n := by
  classical
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun a _ => funext fun i => i.elim0, ?_⟩
    simp
  | succ n ih =>
    intro hn
    obtain ⟨z, hzF, hz0, hz, hdeg⟩ := ih (by omega)
    have hex : ∃ c ∈ F, c ∉ adjoin (pSubring (K := K) (⊥ : Subfield K) p) (Set.range z) := by
      by_contra hcon
      push Not at hcon
      have h1 := finrank_le_of_le_pSubring (p := p) (fun c hc => hcon c hc)
      rw [hF, hdeg] at h1
      exact absurd h1 (not_le.mpr (Nat.pow_lt_pow_right hp.out.one_lt (by omega)))
    obtain ⟨c, hcF, hc⟩ := hex
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hc (zero_mem _)
    obtain ⟨w, hw0, hfree⟩ := exists_hasFreeValues_snoc hr (by omega) hz0 hz hc0 hp.out.ne_zero
    have hx : c * w ^ p ∉ adjoin (pSubring (K := K) (⊥ : Subfield K) p) (Set.range z) := by
      intro h
      apply hc
      have h2 := mul_mem h (inv_mem (pow_mem_of_pSubring _ w))
      rwa [mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hw0), mul_one] at h2
    refine ⟨Fin.snoc z (c * w ^ p), ?_, ?_, hfree, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using mul_mem hcF (pow_mem_of_pSubring F w)
      · simpa using hzF j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using mul_ne_zero hc0 (pow_ne_zero p hw0)
      · simpa using hz0 j
    · have hS : ((Finset.univ.image z : Finset K) : Set K) = Set.range z := by simp
      have hS' : ((insert (c * w ^ p) (Finset.univ.image z) : Finset K) : Set K) =
          Set.range (Fin.snoc z (c * w ^ p) : Fin (n + 1) → K) := by
        rw [Finset.coe_insert, hS, range_snoc_eq]
      rw [← hS', finrank_adjoin_insert (by rwa [hS]), hS, hdeg, pow_succ']

/-- **Every step of degree `p` is a link, in the form over `k K^p`.** Let `[K : K^p] = p ^ (m + 1)`, let `V` have the rational rank `m`, and let `K^p ⊆ F ⊆ K` with `[F : K^p] = p ^ m`. Then there are `z_1, ..., z_m ∈ F`, not zero, with free values, such that `F = K^p(z)`, and `z` is admissible with each `t ∉ F`. -/
theorem exists_admissible_aux [FiniteDimensional (pSubring (K := K) (⊥ : Subfield K) p) K]
    {m : ℕ} (hK : finrank (pSubring (K := K) (⊥ : Subfield K) p) K = p ^ (m + 1))
    (hr : rationalRank V = m) (F : IntermediateField (pSubring (K := K) (⊥ : Subfield K) p) K)
    (hF : finrank (pSubring (K := K) (⊥ : Subfield K) p) F = p ^ m) :
    ∃ z : Fin m → K, (∀ i, z i ∈ F) ∧ (∀ i, z i ≠ 0) ∧ HasFreeValues V z ∧
      adjoin (pSubring (K := K) (⊥ : Subfield K) p) (Set.range z) = F ∧
      ∀ t ∉ F, IsAdmissibleWith V p z t := by
  classical
  obtain ⟨z, hzF, hz0, hz, hdeg⟩ := exists_family_aux hr F hF m le_rfl
  have hle : adjoin (pSubring (K := K) (⊥ : Subfield K) p) (Set.range z) ≤ F :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr hzF)
  have heq : adjoin (pSubring (K := K) (⊥ : Subfield K) p) (Set.range z) = F :=
    IntermediateField.eq_of_le_of_finrank_eq hle (hdeg.trans hF.symm)
  have hinj := HasFreeValues.injective hz0 hz
  refine ⟨z, hzF, hz0, hz, heq, fun t ht => ⟨hz0, hz, ?_, ?_⟩⟩
  · rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨i, hi⟩ => ht (hi ▸ hzF i), hinj⟩
  · have hS : ((Finset.univ.image z : Finset K) : Set K) = Set.range z := by simp
    have ht' : t ∉ adjoin (pSubring (K := K) (⊥ : Subfield K) p)
        ((Finset.univ.image z : Finset K) : Set K) := by
      rwa [hS, heq]
    have hcard : (insert t (Finset.univ.image z)).card = m + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fin]
      exact fun h => ht' (subset_adjoin _ _ h)
    have hdeg' : finrank (pSubring (K := K) (⊥ : Subfield K) p)
        (adjoin (pSubring (K := K) (⊥ : Subfield K) p)
          ((insert t (Finset.univ.image z) : Finset K) : Set K)) = p ^ (m + 1) := by
      rw [finrank_adjoin_insert ht', hS, hdeg, pow_succ']
    have hind : IsPIndependent (⊥ : Subfield K) p (insert t (Finset.univ.image z)) := by
      rw [isPIndependent_iff_finrank, hcard]
      exact hdeg'
    have htop : adjoin (pSubring (K := K) (⊥ : Subfield K) p)
        ((insert t (Finset.univ.image z) : Finset K) : Set K) = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_eq le_top
        (by rw [hdeg', IntermediateField.finrank_top', hK])
    refine ⟨hind, ?_⟩
    rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, htop]
    simp

/-- **Every step of degree `p` is a link** (Volume 9, Proposition 7.4.23, part 1, of the handbook, which is Proposition 6.9.13). Let `K` be a field of characteristic `p` with `[K : K^p] = p ^ (m + 1)`, and let `V` be a valuation subring of `K` of rational rank `m`. Let `F` be a subfield with `K^p ⊆ F ⊆ K` and `[K : F] = p`. Then there is `z ∈ F ^ m` with free values, that is values that are linearly independent over `ℚ`, such that `F = K^p(z)`. For each `t ∈ K ∖ F` the family `z` is admissible with `t`, so `(z, t)` is a `p`-basis of `K`. So `F` and `K` are the fields `E_1` and `E_0` of the tower of `K` for `z`. -/
theorem exists_admissible_of_finrank_eq {m : ℕ} (hK : pDegree K p = p ^ (m + 1))
    (hr : rationalRank V = m) (F : Subfield K) (hF : pthPowers K p ≤ F)
    (hFK : finrank F K = p) :
    ∃ z : Fin m → K, (∀ i, z i ∈ F) ∧ HasFreeValues V z ∧
      F = Subfield.closure ((pthPowers K p : Set K) ∪ Set.range z) ∧
      ∀ t ∉ F, IsAdmissibleWith V p z t := by
  have hK' : finrank (pSubring (K := K) (⊥ : Subfield K) p) K = p ^ (m + 1) :=
    finrank_pSubring_bot.trans hK
  have : FiniteDimensional (pSubring (K := K) (⊥ : Subfield K) p) K :=
    Module.finite_of_finrank_pos (by rw [hK']; exact pow_pos hp.out.pos _)
  set FL : IntermediateField (pSubring (K := K) (⊥ : Subfield K) p) K :=
    F.toIntermediateField (fun x => hF ((mem_pSubring_bot_iff _).mp x.2)) with hFL_def
  have hFLK : finrank FL K = p := hFK
  have hFL : finrank (pSubring (K := K) (⊥ : Subfield K) p) FL = p ^ m := by
    have h := Module.finrank_mul_finrank (pSubring (K := K) (⊥ : Subfield K) p) FL K
    rw [hFLK, hK', pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos h
  obtain ⟨z, hzF, -, hz, heq, hadm⟩ := exists_admissible_aux hK' hr FL hFL
  refine ⟨z, hzF, hz, ?_, hadm⟩
  have h := congrArg IntermediateField.toSubfield heq
  rw [adjoin_toSubfield, range_algebraMap_pSubring] at h
  exact h.symm

omit hp [CharP K p] in
/-- **The field `k(z).K^p`** (Volume 9, Proposition 7.4.23, part 1, of the handbook, the last equality of the first claim). Let `k` be a field of constants of `K` in which each element is a `p`-th power, as for a perfect field. If `F = K^p(z)`, then `F` is also the field `k(z).K^p` that `k`, `K^p` and `z` generate. -/
theorem closure_algebraMap_union_eq {k : Type*} [Field k] [Algebra k K]
    (hk : ∀ c : k, ∃ d : k, d ^ p = c) {F : Subfield K} {m : ℕ} {z : Fin m → K}
    (hFz : F = Subfield.closure ((pthPowers K p : Set K) ∪ Set.range z)) :
    Subfield.closure (Set.range (algebraMap k K) ∪ (pthPowers K p : Set K) ∪ Set.range z) = F := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) ?_
  · rintro x ((⟨c, rfl⟩ | hx) | hx)
    · obtain ⟨d, rfl⟩ := hk c
      rw [hFz, map_pow]
      exact Subfield.subset_closure (Or.inl (pow_mem_pthPowers p _))
    · rw [hFz]
      exact Subfield.subset_closure (Or.inl hx)
    · rw [hFz]
      exact Subfield.subset_closure (Or.inr hx)
  · rw [hFz]
    exact Subfield.closure_mono (Set.union_subset_union_left _ Set.subset_union_right)

/-- **Each field has an admissible family** (Volume 9, Proposition 7.4.23, part 2, of the handbook). Let `K` be a field of characteristic `p` with `[K : K^p] = p ^ (m + 1)`, and let `V` be a valuation subring of `K` of rational rank `m`. Then there are `z ∈ K ^ m` and `t ∈ K` such that `z` is admissible with `t`. The proof takes a `p`-basis `C` of `K`, one element `ζ ∈ C` and the field `F = K^p(C ∖ {ζ})`, and applies part 1. -/
theorem exists_isAdmissibleWith {m : ℕ} (hK : pDegree K p = p ^ (m + 1))
    (hr : rationalRank V = m) : ∃ (z : Fin m → K) (t : K), IsAdmissibleWith V p z t := by
  classical
  have hK' : finrank (pSubring (K := K) (⊥ : Subfield K) p) K = p ^ (m + 1) :=
    finrank_pSubring_bot.trans hK
  have : FiniteDimensional (pSubring (K := K) (⊥ : Subfield K) p) K :=
    Module.finite_of_finrank_pos (by rw [hK']; exact pow_pos hp.out.pos _)
  have : FiniteDimensional (pthPowers K p) K :=
    Module.finite_of_finrank_pos (show 0 < pDegree K p by rw [hK]; exact pow_pos hp.out.pos _)
  obtain ⟨B, hB⟩ := exists_isPBasis_bot (p := p) (K := K)
  have hcard : B.card = m + 1 :=
    Nat.pow_right_injective hp.out.two_le ((pDegree_eq_of_isPBasis hB).symm.trans hK)
  obtain ⟨ζ, hζ⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hind : IsPIndependent (⊥ : Subfield K) p (B.erase ζ) := by
    rw [isPIndependent_iff]
    intro b hb hmem
    have hb' := (isPIndependent_iff B).mp hB.1 b (Finset.mem_of_mem_erase hb)
    exact hb' (adjoin.mono _ _ _ (Finset.coe_subset.mpr
      (Finset.erase_subset_erase b (Finset.erase_subset ζ B))) hmem)
  set FL := adjoin (pSubring (K := K) (⊥ : Subfield K) p) ((B.erase ζ : Finset K) : Set K)
  have hFL : finrank (pSubring (K := K) (⊥ : Subfield K) p) FL = p ^ m := by
    rw [(isPIndependent_iff_finrank _).mp hind, Finset.card_erase_of_mem hζ, hcard]
    rfl
  obtain ⟨z, -, -, -, -, hadm⟩ := exists_admissible_aux hK' hr FL hFL
  obtain ⟨t, ht⟩ : ∃ t, t ∉ FL := by
    by_contra hcon
    push Not at hcon
    have htop : FL = ⊤ := eq_top_iff.mpr fun x _ => hcon x
    rw [htop, IntermediateField.finrank_top', hK'] at hFL
    have := Nat.pow_right_injective hp.out.two_le hFL
    omega
  exact ⟨z, t, hadm t ht⟩

end Link

end T3InseparableBase

end Singularity
