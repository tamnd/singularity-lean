/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionPBasis
import Singularity.Valuation.T1DescentAssembly

/-!
# The inseparable base change: the links of the tower

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. Box B8 is the purely inseparable base change of Volume 9, Section 6.9 of the handbook, which Section 7.4 restates with full proofs (Lemma 7.4.12 to Proposition 7.4.25). This file proves Proposition 7.4.23 (Proposition 6.9.13): each purely inseparable step of degree `p` of a field in the Setting is the top link of a tower, and each field in the Setting has an admissible family. It also proves Lemma 7.4.21 (Lemma 6.9.11) for an admissible family: the degrees and the generators of each link of the tower.

Let `K` be a field of characteristic `p` with `[K : K^p] = p ^ (m + 1)`, and let `V` be a valuation subring of `K` of rational rank `m`. In the handbook `K` is the field `F'` of Proposition 7.4.23. A family `z_1, ..., z_m` is admissible with `t` if the `z_i` are not zero, their values are linearly independent, and `(z, t)` is a `p`-basis of `K`.

## Main definitions

* `Singularity.T3InseparableBase.IsAdmissibleWith V p z t`: the family `z` is admissible for `K` with `t` (Section 7.4, before Lemma 7.4.21).
* `Singularity.T3InseparableBase.addValue V`: the value of a unit of `K` in the value group of `V`, in additive notation.
* `Singularity.T3InseparableBase.powField p n`: the field `K^{p^n}` of the `p ^ n`-th powers.
* `Singularity.T3InseparableBase.towerField p x n`: the field `E_n = K^{p^n}(x)` of the tower of `K` for `x`.

## Main results

* `Singularity.T3InseparableBase.hasFreeValues_iff`: the values of nonzero elements `z_1, ..., z_n` are free (`Singularity.T1DescentAssembly.HasFreeValues`) if and only if they are linearly independent over `ℤ` in the additive value group.
* `Singularity.T3InseparableBase.rank_le_of_forall_smul_mem`: if each element of an abelian group `G` has a nonzero multiple in the span of `n` elements, then the rank of `G` over `ℤ` is at most `n`.
* `Singularity.T3InseparableBase.exists_hasFreeValues_snoc`: the step that changes the values in the proof of Proposition 7.4.23, part 1. If `n < m` values are free and `c ≠ 0`, then some `w ≠ 0` makes the values of `z_1, ..., z_n, c w ^ p` free.
* `Singularity.T3InseparableBase.exists_admissible_of_finrank_eq`: Proposition 7.4.23, part 1 (Proposition 6.9.13). Let `K^p ⊆ F ⊆ K` with `[K : F] = p`. Then there is `z ∈ F ^ m` with free values such that `F = K^p(z)`, and `z` is admissible with each `t ∈ K ∖ F`.
* `Singularity.T3InseparableBase.closure_algebraMap_union_eq`: the same field is `k(z).K^p` for a perfect field `k` of constants.
* `Singularity.T3InseparableBase.exists_isAdmissibleWith`: Proposition 7.4.23, part 2. Each field with `[K : K^p] = p ^ (m + 1)` and a valuation of rational rank `m` has an admissible family.
* `Singularity.T3InseparableBase.closure_map_frobenius_union_eq`: Lemma 7.4.21, part 1, the equality `E_n^p(x) = E_{n+1}`.
* `Singularity.T3InseparableBase.relfinrank_towerField`: Lemma 7.4.21, the degrees `[E_{n+1} : E_n^p] = p ^ m` and `[E_n : E_{n+1}] = p`, for `K = K^p(x, t)` with `[K : K^p] = p ^ (m + 1)`.
* `Singularity.T3InseparableBase.towerField_link_of_closure_eq_top`: Lemma 7.4.21 (Lemma 6.9.11) for each `p`-basis `(z, t)` of `K`, with no condition on the values.
* `Singularity.T3InseparableBase.towerField_link`: Lemma 7.4.21 (Lemma 6.9.11) for an admissible family `z` with `t`. The degrees of the link, `t ^ p ^ n ∉ E_{n+1}`, `E_n = E_{n+1}(t ^ p ^ n)` and `E_n = E_n^p(z, t ^ p ^ n)`.

## The proof

Put `L = K^p`. The tower `L ⊆ F ⊆ K` gives `[F : L] = p ^ m`. We choose `z_1, ..., z_m ∈ F` one at a time, with `z_{n+1} ∉ L(z_1, ..., z_n)`. Then each step has the degree `p` (`Singularity.Algebra.finrank_adjoin_insert`), so `[L(z) : L] = p ^ m` and `L(z) = F`. When we choose `z_{n+1}`, we first take any `c ∈ F ∖ L(z_1, ..., z_n)`, and then put `z_{n+1} = c w ^ p` with `w ≠ 0`. This does not change the field `L(z_1, ..., z_{n+1})`, because `w ^ p` is a nonzero element of `L`.

The choice of `w` uses the values. Let `N` be the span over `ℤ` of the values of `z_1, ..., z_n` in the additive value group `G`. If no `w` works, then for each `w ≠ 0` some `a ≠ 0` has `a (ν(c) + p ν(w)) ∈ N`. With `w = 1` this gives `a₀ ν(c) ∈ N` for some `a₀ ≠ 0`, and then `a₀ a p ν(w) ∈ N`. So each element of `G` has a nonzero multiple in `N`. Then `G / N` is a torsion group, and the rank of `G` is at most `n < m`. This contradicts the rational rank `m`.

For `t ∉ F` the degree `[L(z, t) : L]` is `p ^ (m + 1) = [K : L]`. So `(z, t)` is `p`-independent and generates `K` over `L`, that is, it is a `p`-basis. For part 2, take a `p`-basis `C` of `K` and one `ζ ∈ C`, and put `F = L(C ∖ {ζ})`. Then `[K : F] = p`, and part 1 applies.

For Lemma 7.4.21, let `K = K^p(x, t)` and `[K : K^p] = p ^ (m + 1)`. The map `a ↦ a ^ p ^ n` carries `K^p` onto `K^{p^{n+1}}`, so `[K^{p^n} : K^{p^{n+1}}] = [K : K^p]` and `[K : K^{p^{n+1}}] = p ^ ((m + 1) (n + 1))`. Put `P = E_n^p`. The chain `K^{p^{n+1}} ⊆ P ⊆ E_{n+1} ⊆ E_n ⊆ K` has steps that adjoin `m` elements with `p ^ n`-th power in the field below, `m` elements with `p`-th power in it, the element `t ^ p ^ n`, and the element `t`. So the degrees are at most `p ^ (n m)`, `p ^ m`, `p` and `p ^ n`. Their product is the full degree, so each bound is an equality.

## The scope

* The handbook states Proposition 7.4.23 for a field `F'` in the Setting (Definition 7.1.1). Here the hypotheses are only the two facts that the proof uses: `[K : K^p] = p ^ (m + 1)`, which is fact (F3) in the Setting, and the rational rank `m` of the valuation. The function field, the residue field and the rank one do not enter.
* In the notation of Section 7.4, the field `F = K^p(z)` of Proposition 7.4.23 is the field `E_1` of the tower of `K` for `z`, and `K` is `E_0`. The handbook index `j` of Lemma 7.4.21 is `n + 1` here.
* Lemma 7.4.21 is proved for an admissible family, that is for `K = K^p(x, t)`, as in part 2. The handbook proves part 1 for each separable extension `F | K` through fact (F3) and Lemma 7.4.12, part 5. The file `Singularity/Valuation/T3SeparableTower.lean` proves this form. The `p`-basis claim of part 2 is stated by its two halves, the degree `[E_n : E_n^p] = p ^ (m + 1)` and the generators `E_n = E_n^p(x, t ^ p ^ n)` (Lemma 7.2.2, part 3).
* The other results of Section 7.4 on the base change (Lemma 7.4.12 to Proposition 7.4.20, Proposition 7.4.22, Example 7.4.24 and Proposition 7.4.25) are not proved in this file. The file `Singularity/Valuation/T3SeparableTower.lean` proves part 5 of Lemma 7.4.12.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: the fields `E_n` before Lemma 7.4.12, the definition of an admissible family before Lemma 7.4.21, Lemma 7.4.21 (Lemma 6.9.11), Proposition 7.4.23 (Proposition 6.9.13), and the facts (R1) and (F3).
* The handbook, Volume 9, Section 6.9: Lemma 6.9.11 and Proposition 6.9.13.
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

/-! ### The tower of `K` for `x` -/

section Tower

open Polynomial

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

variable (p) in
/-- **The field `K^{p^n}`.** The field of the `p ^ n`-th powers of the elements of `K`. It is the image of the map `a ↦ a ^ p ^ n`. -/
def powField (n : ℕ) : Subfield K :=
  (iterateFrobenius K p n).fieldRange

/-- The elements of `K^{p^n}` are the `p ^ n`-th powers. -/
theorem mem_powField {n : ℕ} {a : K} : a ∈ powField p n ↔ ∃ b : K, b ^ p ^ n = a :=
  RingHom.mem_fieldRange

/-- Each `p ^ n`-th power lies in `K^{p^n}`. -/
theorem pow_mem_powField (n : ℕ) (b : K) : b ^ p ^ n ∈ powField p n :=
  mem_powField.2 ⟨b, rfl⟩

/-- The field `K^{p^0}` is `K`. -/
theorem powField_zero : powField (K := K) p 0 = ⊤ :=
  eq_top_iff.2 fun a _ => mem_powField.2 ⟨a, by rw [pow_zero, pow_one]⟩

/-- The fields `K^{p^n}` decrease. -/
theorem powField_succ_le (n : ℕ) : powField (K := K) p (n + 1) ≤ powField p n := by
  intro a ha
  obtain ⟨b, rfl⟩ := mem_powField.1 ha
  exact mem_powField.2 ⟨b ^ p, by rw [← pow_mul, ← pow_succ']⟩

/-- The elements of `K^p` are the `p`-th powers. -/
theorem mem_pthPowers_iff {a : K} : a ∈ pthPowers K p ↔ ∃ b : K, b ^ p = a := by
  rw [← SetLike.mem_coe, coe_pthPowers_eq_range]
  exact Set.mem_range

/-- The `p ^ n`-th power of an element of `K^p` lies in `K^{p^{n+1}}`. -/
theorem pow_mem_powField_of_mem_pthPowers (n : ℕ) {c : K} (hc : c ∈ pthPowers K p) :
    c ^ p ^ n ∈ powField p (n + 1) := by
  obtain ⟨d, rfl⟩ := mem_pthPowers_iff.1 hc
  exact mem_powField.2 ⟨d, by rw [← pow_mul, ← pow_succ']⟩

/-- The map `a ↦ a ^ p ^ n` carries `K^p` onto `K^{p^{n+1}}`. -/
theorem map_pthPowers (n : ℕ) :
    (pthPowers K p).map (iterateFrobenius K p n) = powField p (n + 1) := by
  ext a
  rw [Subfield.mem_map, mem_powField]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, rfl⟩ := mem_pthPowers_iff.1 hc
    exact ⟨d, by rw [iterateFrobenius_def, ← pow_mul, ← pow_succ']⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d ^ p, pow_mem_pthPowers p d, by rw [iterateFrobenius_def, ← pow_mul, ← pow_succ']⟩

/-- **The degree of one step of the powers.** The degree `[K^{p^n} : K^{p^{n+1}}]` is the `p`-degree `[K : K^p]`. The map `a ↦ a ^ p ^ n` is an isomorphism from `K` onto `K^{p^n}` that carries `K^p` onto `K^{p^{n+1}}`. -/
theorem relfinrank_powField_succ (n : ℕ) :
    (powField (K := K) p (n + 1)).relfinrank (powField p n) = pDegree K p := by
  rw [← map_pthPowers, powField, RingHom.fieldRange_eq_map, Subfield.relfinrank_map_map,
    Subfield.relfinrank_top_right]
  rfl

/-- **The degree `[K : K^{p^n}]`.** It is `[K : K^p] ^ n`. -/
theorem relfinrank_powField_top (n : ℕ) :
    (powField (K := K) p n).relfinrank ⊤ = pDegree K p ^ n := by
  induction n with
  | zero => rw [powField_zero, Subfield.relfinrank_self, pow_zero]
  | succ n ih =>
    rw [← Subfield.relfinrank_mul_relfinrank (powField_succ_le n) le_top, relfinrank_powField_succ,
      ih, pow_succ']

/-- **A field that contains `K^{p^{n+1}}` contains `K^{p^n}`.** Let `K = K^p(S)`. If a subfield `T` contains `K^{p^{n+1}}` and the `p ^ n`-th powers of the elements of `S`, then `T` contains `K^{p^n}`. The map `a ↦ a ^ p ^ n` carries `K = K^p(S)` onto `K^{p^n}`. -/
theorem powField_le_of_closure_eq_top {S : Set K}
    (hS : Subfield.closure ((pthPowers K p : Set K) ∪ S) = ⊤) (n : ℕ) {T : Subfield K}
    (hT : powField p (n + 1) ≤ T) (hST : ∀ s ∈ S, s ^ p ^ n ∈ T) : powField p n ≤ T := by
  intro a ha
  obtain ⟨b, rfl⟩ := mem_powField.1 ha
  have hb : b ∈ Subfield.closure ((pthPowers K p : Set K) ∪ S) := hS ▸ Subfield.mem_top b
  have h1 : iterateFrobenius K p n b ∈
      (Subfield.closure ((pthPowers K p : Set K) ∪ S)).map (iterateFrobenius K p n) :=
    Subfield.mem_map.2 ⟨b, hb, rfl⟩
  rw [RingHom.map_field_closure] at h1
  refine Subfield.closure_le.2 ?_ h1
  rintro _ ⟨c, hc | hc, rfl⟩
  · exact hT (pow_mem_powField_of_mem_pthPowers n hc)
  · exact hST c hc

/-- **The generators stay generators over `K^{p^n}`.** If `K = K^p(S)`, then `K = K^{p^n}(S)` for each `n`. -/
theorem closure_powField_union_eq_top {S : Set K}
    (hS : Subfield.closure ((pthPowers K p : Set K) ∪ S) = ⊤) (n : ℕ) :
    Subfield.closure (((powField p n : Subfield K) : Set K) ∪ S) = ⊤ := by
  induction n with
  | zero =>
    rw [powField_zero]
    exact eq_top_iff.2 fun a _ => Subfield.subset_closure (Or.inl (Subfield.mem_top a))
  | succ n ih =>
    rw [eq_top_iff, ← ih]
    refine Subfield.closure_le.2 (Set.union_subset ?_ (Set.subset_union_right.trans Subfield.subset_closure))
    exact powField_le_of_closure_eq_top hS n
      (T := Subfield.closure (((powField p (n + 1) : Subfield K) : Set K) ∪ S))
      (fun a ha => Subfield.subset_closure (Or.inl ha)) fun s hs =>
        pow_mem (show s ∈ Subfield.closure (((powField p (n + 1) : Subfield K) : Set K) ∪ S) from
          Subfield.subset_closure (Or.inr hs)) _

/-! ### Degrees of simple steps -/

/-- **A root of an element has a small degree.** Let `A` be a subfield of `K`, let `q > 0`, and let `s ^ q ∈ A`. Then `[A(s) : A] ≤ q`. -/
theorem relfinrank_closure_insert_le {A : Subfield K} {s : K} {q : ℕ} (hq : 0 < q)
    (hs : s ^ q ∈ A) : A.relfinrank (Subfield.closure (insert s (A : Set K))) ≤ q := by
  have hle : A ≤ Subfield.closure (insert s (A : Set K)) :=
    fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  rw [Subfield.relfinrank_eq_finrank_of_le hle]
  have hr : Set.range (algebraMap A K) = (A : Set K) := by
    ext a
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  have heq : Subfield.extendScalars hle = IntermediateField.adjoin A {s} := by
    apply IntermediateField.toSubfield_injective
    rw [Subfield.extendScalars_toSubfield, IntermediateField.adjoin_toSubfield, hr,
      Set.union_singleton]
  rw [heq]
  have hP : aeval s (X ^ q - C (⟨s ^ q, hs⟩ : A)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl
  have hint : IsIntegral A s := ⟨X ^ q - C ⟨s ^ q, hs⟩, monic_X_pow_sub_C _ hq.ne', by
    rw [← aeval_def]; exact hP⟩
  rw [IntermediateField.adjoin.finrank hint]
  calc (minpoly A s).natDegree ≤ (X ^ q - C (⟨s ^ q, hs⟩ : A)).natDegree :=
        natDegree_le_of_dvd (minpoly.dvd A s hP) (X_pow_sub_C_ne_zero hq _)
    _ = q := natDegree_X_pow_sub_C

/-- **Roots of elements give a small degree.** Let `A` be a subfield of `K`, let `q > 0`, and let `S` be a finite set with `s ^ q ∈ A` for each `s ∈ S`. Then `[A(S) : A] ≤ q ^ |S|`. -/
theorem relfinrank_closure_union_le {A : Subfield K} {q : ℕ} (hq : 0 < q) (S : Finset K)
    (hS : ∀ s ∈ S, s ^ q ∈ A) :
    A.relfinrank (Subfield.closure ((A : Set K) ∪ S)) ≤ q ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.union_empty, Subfield.closure_eq, Subfield.relfinrank_self,
      Finset.card_empty, pow_zero]
  | insert s S hsS ih =>
    set B := Subfield.closure ((A : Set K) ∪ S) with hB
    have hAB : A ≤ B := fun a ha => Subfield.subset_closure (Or.inl ha)
    have hBC : Subfield.closure ((A : Set K) ∪ ((insert s S : Finset K) : Set K)) =
        Subfield.closure (insert s (B : Set K)) := by
      rw [Finset.coe_insert]
      refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)
      · rintro a (ha | rfl | ha)
        · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (hAB ha))
        · exact Subfield.subset_closure (Set.mem_insert _ _)
        · exact Subfield.subset_closure
            (Set.mem_insert_of_mem _ (Subfield.subset_closure (Or.inr ha)))
      · rintro a (rfl | ha)
        · exact Subfield.subset_closure (Or.inr (Set.mem_insert _ _))
        · exact Subfield.closure_mono
            (Set.union_subset_union_right _ (Set.subset_insert _ _)) ha
    have hle : B ≤ Subfield.closure (insert s (B : Set K)) :=
      fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
    rw [hBC, ← Subfield.relfinrank_mul_relfinrank hAB hle, Finset.card_insert_of_notMem hsS,
      pow_succ]
    exact Nat.mul_le_mul (ih fun s' h => hS s' (Finset.mem_insert_of_mem h))
      (relfinrank_closure_insert_le hq (hAB (hS s (Finset.mem_insert_self s S))))

/-- If `a ≤ A`, `b ≤ B` and `a b = A B > 0`, then `a = A` and `b = B`. -/
theorem eq_and_eq_of_mul_eq {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) (h : a * b = A * B)
    (hpos : 0 < A * B) : a = A ∧ b = B := by
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at h; omega
    · exact h0
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  constructor
  · by_contra hne
    have hlt : a < A := lt_of_le_of_ne ha hne
    nlinarith
  · by_contra hne
    have hlt : b < B := lt_of_le_of_ne hb hne
    nlinarith

/-! ### The links of the tower -/

variable (p) in
/-- **The field `E_n` of the tower** (Volume 9, Section 7.4 of the handbook, before Lemma 7.4.12). For `x ∈ K ^ m` and `n ≥ 0`, the field `E_n = K^{p^n}(x)` that `K^{p^n}` and `x` generate. Here `E_0 = K`, and the fields decrease. -/
def towerField {m : ℕ} (x : Fin m → K) (n : ℕ) : Subfield K :=
  Subfield.closure (((powField p n : Subfield K) : Set K) ∪ Set.range x)

variable {m : ℕ} {x : Fin m → K}

/-- The field `E_0` is `K`. -/
theorem towerField_zero : towerField p x 0 = ⊤ := by
  rw [towerField, powField_zero]
  exact eq_top_iff.2 fun a _ => Subfield.subset_closure (Or.inl (Subfield.mem_top a))

/-- The field `K^{p^n}` lies in `E_n`. -/
theorem powField_le_towerField (n : ℕ) : powField p n ≤ towerField p x n :=
  fun _ ha => Subfield.subset_closure (Or.inl ha)

/-- The elements `x_i` lie in `E_n`. -/
theorem mem_towerField (n : ℕ) (i : Fin m) : x i ∈ towerField p x n :=
  Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

/-- The fields `E_n` decrease: `E_{n+1} ⊆ E_n`. -/
theorem towerField_succ_le (n : ℕ) : towerField p x (n + 1) ≤ towerField p x n :=
  Subfield.closure_mono (Set.union_subset_union_left _ (powField_succ_le n))

/-- **`E_n^p(x) = E_{n+1}`** (Volume 9, Lemma 7.4.21, part 1, of the handbook, the first equality). The field that the `p`-th powers of `E_n` and `x` generate is `E_{n+1}`. Here `E_n^p` is the image of `E_n` under the Frobenius map. -/
theorem closure_map_frobenius_union_eq (n : ℕ) :
    Subfield.closure (((towerField p x n).map (frobenius K p) : Set K) ∪ Set.range x) =
      towerField p x (n + 1) := by
  have hmap : (towerField p x n).map (frobenius K p) ≤ towerField p x (n + 1) := by
    rw [towerField, RingHom.map_field_closure]
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, ha | ⟨i, rfl⟩, rfl⟩
    · obtain ⟨b, rfl⟩ := mem_powField.1 ha
      rw [frobenius_def, ← pow_mul, ← pow_succ]
      exact powField_le_towerField _ (pow_mem_powField _ b)
    · rw [frobenius_def]
      exact pow_mem (mem_towerField _ i) _
  refine le_antisymm (Subfield.closure_le.2 (Set.union_subset hmap ?_)) (Subfield.closure_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact mem_towerField _ i
  · rintro a (ha | ha)
    · obtain ⟨b, rfl⟩ := mem_powField.1 ha
      refine Subfield.subset_closure (Or.inl (Subfield.mem_map.2 ⟨b ^ p ^ n,
        powField_le_towerField _ (pow_mem_powField n b), ?_⟩))
      rw [frobenius_def, ← pow_mul, ← pow_succ]
    · exact Subfield.subset_closure (Or.inr ha)

variable {t : K}

/-- **`E_n = E_{n+1}(t^{p^n})`** (Volume 9, Lemma 7.4.21, part 2, of the handbook, the generators). Let `K = K^p(x, t)`. Then `E_n` is the field that `E_{n+1}` and `t ^ p ^ n` generate. -/
theorem towerField_eq_closure_insert
    (hgen : Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range x)) = ⊤) (n : ℕ) :
    towerField p x n = Subfield.closure (insert (t ^ p ^ n) (towerField p x (n + 1) : Set K)) := by
  refine le_antisymm (Subfield.closure_le.2 (Set.union_subset ?_ ?_)) (Subfield.closure_le.2 ?_)
  · refine powField_le_of_closure_eq_top hgen n
      (fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ (powField_le_towerField _ ha)))
      ?_
    rintro s (rfl | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Set.mem_insert _ _)
    · exact pow_mem (Subfield.subset_closure (Set.mem_insert_of_mem _ (mem_towerField _ i))) _
  · rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure (Set.mem_insert_of_mem _ (mem_towerField _ i))
  · rintro a (rfl | ha)
    · exact powField_le_towerField _ (pow_mem_powField n t)
    · exact towerField_succ_le n ha

/-- **The degrees of one link** (Volume 9, Lemma 7.4.21 of the handbook, the degrees). Let `K = K^p(x, t)` with `[K : K^p] = p ^ (m + 1)`, and let `n ≥ 0`. Put `P = E_n^p`, the image of `E_n` under the Frobenius map. Then `[E_{n+1} : P] = p ^ m` and `[E_n : E_{n+1}] = p`. -/
theorem relfinrank_towerField
    (hgen : Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range x)) = ⊤)
    (hK : pDegree K p = p ^ (m + 1)) (n : ℕ) :
    ((towerField p x n).map (frobenius K p)).relfinrank (towerField p x (n + 1)) = p ^ m ∧
      (towerField p x (n + 1)).relfinrank (towerField p x n) = p := by
  classical
  set L := powField (K := K) p (n + 1) with hL
  set P := (towerField p x n).map (frobenius K p) with hP
  set E1 := towerField p x (n + 1) with hE1
  set E0 := towerField p x n with hE0
  have hp0 : 0 < p := hp.out.pos
  -- The field `P` is `L(x^p)`.
  set S1 : Finset K := Finset.univ.image fun i => x i ^ p
  set S2 : Finset K := Finset.univ.image x
  have hLP : L ≤ P := by
    intro a ha
    obtain ⟨b, rfl⟩ := mem_powField.1 ha
    refine Subfield.mem_map.2 ⟨b ^ p ^ n, powField_le_towerField _ (pow_mem_powField n b), ?_⟩
    rw [frobenius_def, ← pow_mul, ← pow_succ]
  have hP_eq : P = Subfield.closure ((L : Set K) ∪ S1) := by
    refine le_antisymm ?_ (Subfield.closure_le.2 (Set.union_subset hLP ?_))
    · rw [hP, hE0, towerField, RingHom.map_field_closure]
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨a, ha | ⟨i, rfl⟩, rfl⟩
      · obtain ⟨b, rfl⟩ := mem_powField.1 ha
        refine Subfield.subset_closure (Or.inl ?_)
        rw [frobenius_def, ← pow_mul, ← pow_succ]
        exact pow_mem_powField _ b
      · refine Subfield.subset_closure (Or.inr ?_)
        rw [frobenius_def]
        simp [S1]
    · intro a ha
      simp only [S1, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha
      obtain ⟨i, rfl⟩ := ha
      exact Subfield.mem_map.2 ⟨x i, mem_towerField _ i, frobenius_def _ _⟩
  have hPE1 : P ≤ E1 := by
    rw [hP_eq]
    refine Subfield.closure_le.2 (Set.union_subset (powField_le_towerField _) ?_)
    intro a ha
    simp only [S1, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha
    obtain ⟨i, rfl⟩ := ha
    exact pow_mem (mem_towerField _ i) _
  have hE1_eq : E1 = Subfield.closure ((P : Set K) ∪ S2) := by
    refine le_antisymm (Subfield.closure_le.2 (Set.union_subset ?_ ?_))
      (Subfield.closure_le.2 (Set.union_subset hPE1 ?_))
    · exact fun a ha => Subfield.subset_closure (Or.inl (hLP ha))
    · rintro _ ⟨i, rfl⟩
      exact Subfield.subset_closure (Or.inr (by simp [S2]))
    · intro a ha
      simp only [S2, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha
      obtain ⟨i, rfl⟩ := ha
      exact mem_towerField _ i
  have hE1E0 : E1 ≤ E0 := towerField_succ_le n
  have hE0_eq : E0 = Subfield.closure (insert (t ^ p ^ n) (E1 : Set K)) :=
    towerField_eq_closure_insert hgen n
  have htop : (⊤ : Subfield K) = Subfield.closure (insert t (E0 : Set K)) := by
    rw [eq_comm, eq_top_iff, ← closure_powField_union_eq_top hgen n]
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · exact fun a ha => Subfield.subset_closure (Set.mem_insert_of_mem _ (powField_le_towerField _ ha))
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (mem_towerField _ i))
  -- The four bounds.
  have h1 : L.relfinrank P ≤ (p ^ n) ^ m := by
    rw [hP_eq]
    refine (relfinrank_closure_union_le (pow_pos hp0 n) S1 ?_).trans
      (Nat.pow_le_pow_right (pow_pos hp0 n) ((Finset.card_image_le).trans (by simp)))
    intro s hs
    simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨i, rfl⟩ := hs
    rw [← pow_mul, ← pow_succ']
    exact pow_mem_powField _ _
  have h2 : P.relfinrank E1 ≤ p ^ m := by
    rw [hE1_eq]
    refine (relfinrank_closure_union_le hp0 S2 ?_).trans
      (Nat.pow_le_pow_right hp0 ((Finset.card_image_le).trans (by simp)))
    intro s hs
    simp only [S2, Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨i, rfl⟩ := hs
    rw [hP_eq]
    exact Subfield.subset_closure (Or.inr (by simp [S1]))
  have h3 : E1.relfinrank E0 ≤ p := by
    rw [hE0_eq]
    refine relfinrank_closure_insert_le hp0 ?_
    rw [← pow_mul, ← pow_succ]
    exact powField_le_towerField _ (pow_mem_powField _ t)
  have h4 : E0.relfinrank ⊤ ≤ p ^ n := by
    rw [htop]
    exact relfinrank_closure_insert_le (pow_pos hp0 n) (powField_le_towerField _ (pow_mem_powField n t))
  have htot : L.relfinrank P * P.relfinrank E1 * E1.relfinrank E0 * E0.relfinrank ⊤ =
      (p ^ n) ^ m * p ^ m * p * p ^ n := by
    rw [Subfield.relfinrank_mul_relfinrank hLP hPE1, Subfield.relfinrank_mul_relfinrank
      (hLP.trans hPE1) hE1E0, Subfield.relfinrank_mul_relfinrank ((hLP.trans hPE1).trans hE1E0)
      le_top, hL, relfinrank_powField_top, hK]
    ring
  have hpos : 0 < (p ^ n) ^ m * p ^ m * p * p ^ n := by positivity
  obtain ⟨h123, -⟩ := eq_and_eq_of_mul_eq (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4 htot hpos
  obtain ⟨h12, h3'⟩ := eq_and_eq_of_mul_eq (Nat.mul_le_mul h1 h2) h3 h123
    (by positivity)
  obtain ⟨-, h2'⟩ := eq_and_eq_of_mul_eq h1 h2 h12 (by positivity)
  exact ⟨h2', h3'⟩

/-- **The generators of a `p`-basis.** If `insert t z` is a `p`-basis of `K`, then `K = K^p(z, t)`. -/
theorem closure_pthPowers_union_eq_top_of_isPBasis [DecidableEq K] {z : Fin m → K}
    (hB : IsPBasis (⊥ : Subfield K) p (insert t (Finset.univ.image z))) :
    Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range z)) = ⊤ := by
  classical
  have h2 := hB.2
  rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring] at h2
  have htop : adjoin (pSubring (K := K) (⊥ : Subfield K) p)
      ((insert t (Finset.univ.image z) : Finset K) : Set K) = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra]
    exact eq_top_iff.2 fun a _ => h2 Submodule.mem_top
  have h3 := congrArg IntermediateField.toSubfield htop
  rw [adjoin_toSubfield, range_algebraMap_pSubring, IntermediateField.top_toSubfield] at h3
  simpa only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ] using h3

/-- **The generators of an admissible family** (Volume 9, Section 7.4 of the handbook, after Lemma 7.4.21). If `z` is admissible with `t`, then `K = K^p(z, t)`. -/
theorem closure_pthPowers_union_eq_top {V : ValuationSubring K} {z : Fin m → K}
    (h : IsAdmissibleWith V p z t) :
    Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range z)) = ⊤ := by
  classical
  exact closure_pthPowers_union_eq_top_of_isPBasis h.2.2.2

/-- **The `p`-degree of a field with an admissible family.** If `z ∈ K ^ m` is admissible with `t`, then `[K : K^p] = p ^ (m + 1)`. -/
theorem pDegree_eq_of_isAdmissibleWith {V : ValuationSubring K} {z : Fin m → K}
    (h : IsAdmissibleWith V p z t) : pDegree K p = p ^ (m + 1) := by
  classical
  have hinj := h.2.2.1
  have ht : t ∉ Finset.univ.image z := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h0 : (Fin.cons t z : Fin (m + 1) → K) 0 = (Fin.cons t z : Fin (m + 1) → K) i.succ := by
      rw [Fin.cons_zero, Fin.cons_succ, hi]
    exact Fin.succ_ne_zero i (hinj h0).symm
  have hz : Function.Injective z := fun a b hab =>
    Fin.succ_injective _ (hinj (by simpa using hab))
  rw [pDegree_eq_of_isPBasis h.2.2.2, Finset.card_insert_of_notMem ht,
    Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]

/-- **The links of the tower for a `p`-basis** (Volume 9, Lemma 7.4.21 of the handbook [Lemma 6.9.11]). Let `K = K^p(z, t)` with `[K : K^p] = p ^ (m + 1)`, that is, `(z, t)` is a `p`-basis of `K`. Let `n ≥ 0`, and let `P = E_n^p` be the image of `E_n` under the Frobenius map. Then:

* `[E_{n+1} : P] = p ^ m`, `[E_n : E_{n+1}] = p` and `[E_n : P] = p ^ (m + 1)`;
* `t ^ p ^ n ∉ E_{n+1}` and `E_n = E_{n+1}(t ^ p ^ n)`;
* `E_n = P(z, t ^ p ^ n)`.

The values of `z` do not enter. Here the handbook index `j` is `n + 1`. -/
theorem towerField_link_of_closure_eq_top {z : Fin m → K}
    (hgen : Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range z)) = ⊤)
    (hK : pDegree K p = p ^ (m + 1)) (n : ℕ) :
    ((towerField p z n).map (frobenius K p)).relfinrank (towerField p z (n + 1)) = p ^ m ∧
      (towerField p z (n + 1)).relfinrank (towerField p z n) = p ∧
      ((towerField p z n).map (frobenius K p)).relfinrank (towerField p z n) = p ^ (m + 1) ∧
      t ^ p ^ n ∉ towerField p z (n + 1) ∧
      towerField p z n =
        Subfield.closure (insert (t ^ p ^ n) (towerField p z (n + 1) : Set K)) ∧
      towerField p z n = Subfield.closure
        (((towerField p z n).map (frobenius K p) : Set K) ∪ insert (t ^ p ^ n) (Set.range z)) := by
  obtain ⟨h1, h2⟩ := relfinrank_towerField hgen hK n
  have hE0 := towerField_eq_closure_insert hgen n
  have hE1 := (closure_map_frobenius_union_eq (p := p) (x := z) n).symm
  have hPE1 : (towerField p z n).map (frobenius K p) ≤ towerField p z (n + 1) := by
    rw [hE1]
    exact fun a ha => Subfield.subset_closure (Or.inl ha)
  refine ⟨h1, h2, ?_, ?_, hE0, ?_⟩
  · rw [← Subfield.relfinrank_mul_relfinrank hPE1 (towerField_succ_le n), h1, h2, pow_succ]
  · intro hmem
    have heq : towerField p z n = towerField p z (n + 1) := by
      rw [hE0, Set.insert_eq_of_mem hmem, Subfield.closure_eq]
    rw [heq, Subfield.relfinrank_self] at h2
    exact hp.out.one_lt.ne h2
  · refine le_antisymm ?_ (Subfield.closure_le.2 (Set.union_subset
      (hPE1.trans (towerField_succ_le n)) ?_))
    · conv_lhs => rw [hE0]
      refine Subfield.closure_le.2 (Set.insert_subset ?_ ?_)
      · exact Subfield.subset_closure (Or.inr (Set.mem_insert _ _))
      · rw [hE1]
        exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact powField_le_towerField _ (pow_mem_powField n t)
      · exact mem_towerField _ i

/-- **The links of the tower** (Volume 9, Lemma 7.4.21 of the handbook, the degrees of part 1 and part 2 [Lemma 6.9.11]). Let `z ∈ K ^ m` be admissible with `t`, let `n ≥ 0`, and let `P = E_n^p` be the image of `E_n` under the Frobenius map. Then:

* `[E_{n+1} : P] = p ^ m`, `[E_n : E_{n+1}] = p` and `[E_n : P] = p ^ (m + 1)`;
* `t ^ p ^ n ∉ E_{n+1}` and `E_n = E_{n+1}(t ^ p ^ n)`;
* `E_n = P(z, t ^ p ^ n)`.

The last two claims and `[E_n : P] = p ^ (m + 1)` together say that `(z, t ^ p ^ n)` is a `p`-basis of `E_n` (Volume 9, Lemma 7.2.2, part 3, of the handbook). Here the handbook index `j` is `n + 1`. -/
theorem towerField_link {V : ValuationSubring K} {z : Fin m → K}
    (h : IsAdmissibleWith V p z t) (n : ℕ) :
    ((towerField p z n).map (frobenius K p)).relfinrank (towerField p z (n + 1)) = p ^ m ∧
      (towerField p z (n + 1)).relfinrank (towerField p z n) = p ∧
      ((towerField p z n).map (frobenius K p)).relfinrank (towerField p z n) = p ^ (m + 1) ∧
      t ^ p ^ n ∉ towerField p z (n + 1) ∧
      towerField p z n =
        Subfield.closure (insert (t ^ p ^ n) (towerField p z (n + 1) : Set K)) ∧
      towerField p z n = Subfield.closure
        (((towerField p z n).map (frobenius K p) : Set K) ∪ insert (t ^ p ^ n) (Set.range z)) :=
  towerField_link_of_closure_eq_top (closure_pthPowers_union_eq_top h)
    (pDegree_eq_of_isAdmissibleWith h) n

end Tower

end T3InseparableBase

end Singularity
