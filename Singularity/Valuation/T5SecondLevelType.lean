/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TameSecondLevel
import Singularity.Valuation.T5HRPolynomial
import Singularity.Valuation.T2DistanceKernel

/-!
# The transcendental type at the second level and the statement HRAB_t

This file is part of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR. It formalizes results of the research note on Question 9.6.11 of Part 9 of the handbook, in the form that the referee report of the note asks for. The values are in multiplicative notation: a smaller value means that the element is nearer to `0`.

Let `(x, t₁, t₂)` be the data of Part T5-R (`Singularity.IsRationalSecondLevel`). Let `Ω` be an algebraically closed field that is algebraic over `F`, with a valuation ring `W` over `V` of rank one. Let `N₁ = h(k(x, t₁))` and `N₂ = h(F)` be the henselizations in `Ω`, and let `T` be the image of `t₂` in `Ω`.

## Main results

* **Proposition Q.1, the type over algebraic extensions.** Let `c` be a pseudo Cauchy sequence in a field `K` of transcendental type with the limit `t`. For each `α` algebraic over `K`, the values `v(c n - α)` are constant from some index on (`eventually_valuation_sub_eq_of_isAlgebraic`). So for intermediate fields `N ⊆ B` of `Ω` with `B/N` algebraic, the same sequence in `B` is of transcendental type (`isTranscendentalPseudoLimit_inclusion`). At the second level, `T` is the limit of a sequence of transcendental type in each field `B` with `N₁ ⊆ B` and `B/N₁` algebraic (`exists_isTranscendentalPseudoLimit_of_isAlgebraic`), in particular in `N₁(y)` (`exists_isTranscendentalPseudoLimit_sup`). The algebraic point form is `exists_valuation_sub_lt_of_isAlgebraic` and `exists_valuation_sub_lt_sup`.
* **Proposition Q.12, part 3, and the move to `N₁(y)`.** Let `0 < deg f < p`. Then the index `1` is the only index where the weight of the Hasse derivatives has its least value: `M(f) = {1}` (`isLeast_one_of_natDegree_lt` for any field, `isLeast_one_of_natDegree_lt_henselOne` over `N₁`). Parts 1 and 2 are `Singularity.T5HRPolynomial.endpointWeight_lt` and `Singularity.T5HRPolynomial.exists_eq_pow_of_isMin` over `N₁`. Over each field `B` algebraic over `N₁`, in particular over `N₁(y)`, part 2 is `exists_eq_pow_of_isMin_of_isAlgebraic` and part 3 is `isLeast_one_of_natDegree_lt_of_isAlgebraic`.
* **Lemma Q.15 and Corollary Q.15'.** Let `℘(θ) = θ ^ p - θ = g` and `q = p ^ e`. Then `θ ^ q = θ + ∑_{i < e} g ^ (p ^ i)` (`pow_pow_eq_add_sum`), `(θ - c) ^ q = θ - c''` with `c'' = c ^ q - ∑_{i < e} g ^ (p ^ i)` (`sub_pow_pow_eq`), and `g - ℘(c'') = ℘(θ - c) ^ q` (`sub_artinSchreier_eq_pow`). With `g ∈ B` and `c ^ q ∈ B` the element `c''` is in `B` (`exists_mem_sub_artinSchreier_eq_pow`, Lemma Q.15). Let `B` be henselian, let `b ^ q ∈ B`, and let `v(℘(θ - c) - b) < 1`. Then `g - ℘(c'') = b ^ q` for some `c'' ∈ B` (`exists_mem_sub_artinSchreier_eq_pow_of_lt_one`, Corollary Q.15'). At the second level, with `B = N₂` and `b ^ q ∈ N₁`, the class of `g` has the constant representative `b ^ q ∈ N₁` (`exists_mem_henselTwo_sub_artinSchreier_eq_pow`).
* **The statement HRAB_t.** `IsTypeCoordinateOver W B L T` is a coordinate `T` of `L` over `B` in the sense of `Singularity.T2Assembly.IsCoordinateOver`, together with the algebraic point condition: for each `a` algebraic over `B` there is `b ∈ B` with `v(T - b) < v(T - a)`. `HenselianRationalAfterBaseChangeType` is the statement HRAB_t with the repairs (R1) to (R3) of the referee. The implications are:
  * `isHenselizationIn_of_isCoordinateOver` and `henselianRationalAfterBaseChange_of_type`: HRAB_t implies `Singularity.T5TameSecondLevel.HenselianRationalAfterBaseChange`, with `s₁ = t₁'` and `s₂ = T`;
  * `tameDescentSecondLevel_of_henselianRationalSecondLevel`: box A4 (`Singularity.T5Assembly.HenselianRationalSecondLevel`) implies `Singularity.T5TameSecondLevel.TameDescentSecondLevel`;
  * `henselianRationalSecondLevel_of_type`: HRAB_t and the tame descent together give box A4.
  * `sup_adjoin_eq_henselization`: `h(k(x, s))(y) = h(k(y, s))` for each `s`, the analogue of `Singularity.T5TameSecondLevel.sup_adjoin_eq_henselization_one`. So the base `B(y)` of HRAB_t is henselian.

## The choices

* The type is stated with a sequence, `Singularity.IsTranscendentalPseudoLimit W c T` with `c` in the base, as the referee asks (point 1.1 (a)). The predicate `Singularity.IsAlgebraicApproximationType` is defined only for subfields of `F`, and `N₁(y)` is not a subfield of `F`.
* The distance half of Proposition Q.1, part 3, is `Singularity.T5TameSecondLevel.isGLB_second` and `Singularity.T5TameSecondLevel.hasFiniteDistance_second`. This file proves the type half.
* Corollary Q.15' is in the self contained form of the referee (point 1.3). It does not use Definition 9.6.16, it does not use the field `N₂^{1/q}`, and it has no hypothesis "r good". Hensel's lemma is applied in `B` to `u ^ q` with `u = ℘(θ - c) - b`.
* In HRAB_t the conditions `N₁ ⊆ B` and "`B` has the value group `Γ` and the residue field `k`" are dropped, because `t₁' ∈ L` implies them (repair R1). The condition `λ₁ < ∞` is dropped (repair R2). The t-coordinate is `IsTypeCoordinateOver` (repair R3).

## What is not proved

* Target T5 is not proved. Box H2 (`Singularity.T5TameSecondLevel.TameDescentSecondLevel`) and box A4 stay open.
* Proposition Q.20 (HRAB_t implies A4 without the tame descent) is not proved. Its proof is Theorem Q.7 of the note, a transfer of the whole first level descent (Proposition 4.6.2) to the base `h(k(x, t₁'))(y)`, with the type condition in the place of `Singularity.T1Perturbation.MonomialBaseMaximal` (point R4 of the referee).
* HRAB_t is open. It is A4 together with a type condition, and it can fail where A4 holds if the base `B(y)` has a pseudo Cauchy sequence of algebraic type without a limit.

## References

* The handbook, Volume 9, Section 9.6 (Proposition 9.6.7, part 3, Lemma 9.6.1, Question 9.6.11), Lemma 3.53.2, Lemma 4.2.19 and Lemma 4.2.27.
* The research note on Question 9.6.11, Propositions Q.1 and Q.12, Lemma Q.15, Corollary Q.15' and Section 5, and its referee report, points 1.1 to 1.4.
* The plan of Target T5 (issue #678).
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5SecondLevelType

universe u

open T1ChainTameDescent T2Assembly T5Assembly T5TameSecondLevel T5HRPolynomial

/-! ### Proposition Q.1: the type over algebraic extensions -/

section TypeGeneric

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω} {c : ℕ → K}
  {t : Ω}

/-- **The algebraic elements are not limits** (Volume 9, Lemma 9.6.1, part 3, of the handbook, in the form of sequences). Let `t` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, and let `α` be algebraic over `K`. Then the values `v(c n - α)` are constant from some index on. By the dichotomy of Kaplansky, otherwise `α` is a limit of `c`, and then `α` is transcendental over `K`. -/
theorem eventually_valuation_sub_eq_of_isAlgebraic (h : IsTranscendentalPseudoLimit W c t)
    {α : Ω} (hα : IsAlgebraic K α) :
    ∃ N, ∀ n, N ≤ n → W.valuation (algebraMap K Ω (c n) - α) =
      W.valuation (algebraMap K Ω (c N) - α) := by
  rcases eventually_const_or_isLimit W.valuation h.pseudoCauchy α with h' | h'
  · exact h'
  · exact absurd hα
      (IsTranscendentalPseudoLimit.transcendental ⟨h.pseudoCauchy, h', h.transcendentalType⟩)

end TypeGeneric

section TypeIntermediate

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **Algebraic over algebraic is algebraic.** Let `N` and `B` be intermediate fields of `Ω/k` such that each element of `B` is algebraic over `N`. Then each element of `Ω` that is algebraic over `B` is algebraic over `N`. -/
theorem isAlgebraic_of_isAlgebraic_of_forall {N B : IntermediateField k Ω}
    (hB : ∀ z ∈ B, IsAlgebraic N z) {α : Ω} (hα : IsAlgebraic B α) : IsAlgebraic N α := by
  set A := algebraicClosure N Ω with hA
  have hle : ∀ z ∈ B, z ∈ A := fun z hz => mem_algebraicClosure_iff.2 (hB z hz)
  let ψ : B →+* A :=
    { toFun := fun z => ⟨z, hle z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra B A := ψ.toAlgebra
  have : IsScalarTower B A Ω := .of_algebraMap_eq fun _ => rfl
  have hψ : Function.Injective (algebraMap B A) := fun z z' h =>
    Subtype.ext (congrArg (fun c : A => (c : Ω)) h)
  have hmem : α ∈ algebraicClosure A Ω := mem_algebraicClosure_iff.2 (hα.extendScalars hψ)
  rw [algebraicClosure.algebraicClosure_eq_bot, mem_bot] at hmem
  obtain ⟨z, rfl⟩ := hmem
  exact mem_algebraicClosure_iff.1 z.2

variable [IsAlgClosed Ω]

/-- **Proposition Q.1, part 3, in the form of sequences** (Volume 9, Lemma 9.6.1, part 3, and Proposition 9.6.7, part 3, of the handbook). Let `N ⊆ B` be intermediate fields of `Ω/k` with `B/N` algebraic. Let `t` be a limit of a pseudo Cauchy sequence `c` in `N` of transcendental type. Then `t` is a limit of the same sequence in `B`, and this sequence is of transcendental type over `B`. A nonzero polynomial over `B` is a product of linear factors `X - α` in `Ω`, each root `α` is algebraic over `N`, and the values `v(c n - α)` are constant from some index on. -/
theorem isTranscendentalPseudoLimit_inclusion {N B : IntermediateField k Ω} (hNB : N ≤ B)
    (hB : ∀ z ∈ B, IsAlgebraic N z) {c : ℕ → N} {t : Ω} (h : IsTranscendentalPseudoLimit W c t) :
    IsTranscendentalPseudoLimit W (fun n => IntermediateField.inclusion hNB (c n)) t := by
  refine ⟨h.pseudoCauchy, h.pseudoLimit, ?_⟩
  intro f
  set x : ℕ → Ω := fun n => algebraMap N Ω (c n) with hx
  by_cases hf : f = 0
  · exact ⟨0, fun n _ => by simp [hf]⟩
  have hprod : ∀ s : Multiset Ω, (∀ α ∈ s, IsAlgebraic N α) → ∃ M, ∀ n, M ≤ n →
      (s.map fun α => W.valuation (x n - α)).prod =
        (s.map fun α => W.valuation (x M - α)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, fun n _ => by simp⟩
    | cons α s ih =>
      intro hs
      obtain ⟨M₁, hM₁⟩ :=
        eventually_valuation_sub_eq_of_isAlgebraic h (hs α (Multiset.mem_cons_self α s))
      obtain ⟨M₂, hM₂⟩ := ih fun β hβ => hs β (Multiset.mem_cons_of_mem hβ)
      refine ⟨max M₁ M₂, fun n hn => ?_⟩
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [hM₁ n (le_of_max_le_left hn), hM₁ (max M₁ M₂) (le_max_left _ _),
        hM₂ n (le_of_max_le_right hn), hM₂ (max M₁ M₂) (le_max_right _ _)]
  have hval : ∀ n, W.valuation (algebraMap B Ω (f.eval (IntermediateField.inclusion hNB (c n)))) =
      W.valuation (f.map (algebraMap B Ω)).leadingCoeff *
        ((f.map (algebraMap B Ω)).roots.map fun α => W.valuation (x n - α)).prod := by
    intro n
    rw [← eval₂_hom, ← eval_map,
      (IsAlgClosed.splits (f.map (algebraMap B Ω))).eval_eq_prod_roots, map_mul,
      map_multiset_prod, Multiset.map_map]
    rfl
  have halg : ∀ α ∈ (f.map (algebraMap B Ω)).roots, IsAlgebraic N α := fun α hα =>
    isAlgebraic_of_isAlgebraic_of_forall hB ⟨f, hf, by
      rw [mem_roots_map_of_injective (algebraMap B Ω).injective hf] at hα
      rwa [aeval_def]⟩
  obtain ⟨M, hM⟩ := hprod _ halg
  exact ⟨M, fun n hn => by rw [hval, hval, hM n hn]⟩

end TypeIntermediate

section TypeSecondLevel

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω]
  [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} {d : ℕ}
  {y : Fin m → Ω}

/-- **Proposition Q.1, part 3, at the second level** (Volume 9, Proposition 9.6.7, part 3, of the handbook, the claim on the type). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental. Let `B` be an intermediate field of `Ω/k` with `N₁ ⊆ B` and `B/N₁` algebraic. Then the image `T` of `t₂` is a limit of a pseudo Cauchy sequence in `B` of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit_of_isAlgebraic (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    {B : IntermediateField k Ω} (hle : henselOne k Ω W x t₁ ≤ B)
    (hB : ∀ z ∈ B, IsAlgebraic (henselOne k Ω W x t₁) z) :
    ∃ c : ℕ → B, IsTranscendentalPseudoLimit W c (algebraMap F Ω t₂) := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_henselization hW hV h hnot
  exact ⟨_, isTranscendentalPseudoLimit_inclusion hle hB hc⟩

/-- **The field `N₁(y)` is algebraic over `N₁`.** Let `y_i ^ d = x_i` with `d > 0`. Then each element of `N₁(y)` is algebraic over `N₁`. -/
theorem isAlgebraic_of_mem_sup (hd0 : 0 < d) (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) :
    ∀ z ∈ (henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y) : IntermediateField k Ω),
      IsAlgebraic (henselOne k Ω W x t₁) z := by
  set N := henselOne k Ω W x t₁
  have hle : N ⊔ adjoin k (Set.range y) ≤ (algebraicClosure N Ω).restrictScalars k := by
    refine sup_le (fun z hz => ?_) ?_
    · rw [mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨z, hz⟩ : N)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_restrictScalars, mem_algebraicClosure_iff]
      refine IsAlgebraic.of_pow hd0 ?_
      rw [hy i]
      exact isAlgebraic_algebraMap (⟨_, algebraMap_mem_henselOne i⟩ : N)
  exact fun z hz => mem_algebraicClosure_iff.1 (hle hz)

/-- **Proposition Q.1, part 3, over `N₁(y)`** (Volume 9, Proposition 9.6.7, part 3, of the handbook, the last claim). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `y_i ^ d = x_i` with `d > 0`. Then the image `T` of `t₂` is a limit of a pseudo Cauchy sequence in `N₁(y)` of transcendental type. This closes the gap named in the module doc of `Singularity.Valuation.T5TameSecondLevel`. -/
theorem exists_isTranscendentalPseudoLimit_sup (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hd0 : 0 < d) (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) :
    ∃ c : ℕ → (henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y) : IntermediateField k Ω),
      IsTranscendentalPseudoLimit W c (algebraMap F Ω t₂) :=
  exists_isTranscendentalPseudoLimit_of_isAlgebraic hW hV h hnot le_sup_left
    (isAlgebraic_of_mem_sup hd0 hy)

/-- **Proposition Q.1, the algebraic point form** (Volume 9, Lemma 9.6.1, part 3, of the handbook). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental. Let `B` be an intermediate field of `Ω/k` with `N₁ ⊆ B` and `B/N₁` algebraic, and let `a ∈ Ω` be algebraic over `B`. Then some `b ∈ B` has `v(T - b) < v(T - a)`, where `T` is the image of `t₂`. In additive notation, `ν(T - a) < dist(T, B)`. -/
theorem exists_valuation_sub_lt_of_isAlgebraic (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    {B : IntermediateField k Ω} (hle : henselOne k Ω W x t₁ ≤ B)
    (hB : ∀ z ∈ B, IsAlgebraic (henselOne k Ω W x t₁) z) {a : Ω} (ha : IsAlgebraic B a) :
    ∃ b ∈ B, W.valuation (algebraMap F Ω t₂ - b) < W.valuation (algebraMap F Ω t₂ - a) := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_of_isAlgebraic hW hV h hnot hle hB
  obtain ⟨b, hb⟩ := hc.exists_valuation_sub_lt_valuation_sub_of_isAlgebraic ha
  exact ⟨b, b.2, hb⟩

/-- **Proposition Q.1, the algebraic point form over `N₁(y)`.** In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `y_i ^ d = x_i` with `d > 0`. For each `a ∈ Ω` algebraic over `N₁(y)` some `b ∈ N₁(y)` has `v(T - b) < v(T - a)`. -/
theorem exists_valuation_sub_lt_sup (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hd0 : 0 < d) (hy : ∀ i, y i ^ d = algebraMap F Ω (x i)) {a : Ω}
    (ha : IsAlgebraic (henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y) : IntermediateField k Ω) a) :
    ∃ b ∈ (henselOne k Ω W x t₁ ⊔ adjoin k (Set.range y) : IntermediateField k Ω),
      W.valuation (algebraMap F Ω t₂ - b) < W.valuation (algebraMap F Ω t₂ - a) :=
  exists_valuation_sub_lt_of_isAlgebraic hW hV h hnot le_sup_left (isAlgebraic_of_mem_sup hd0 hy)
    ha

end TypeSecondLevel

/-! ### Proposition Q.12, part 3: a degree below `p` -/

section DegreeGeneric

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω} {c : ℕ → K}
  {t : Ω}

/-- The Hasse derivative of index `deg f` of a nonzero polynomial `f` is not zero: its constant coefficient is the leading coefficient of `f`. -/
theorem hasseDeriv_natDegree_ne_zero {f : K[X]} (hf : f ≠ 0) : hasseDeriv f.natDegree f ≠ 0 := by
  intro h0
  have h1 := hasseDeriv_coeff (k := f.natDegree) (f := f) 0
  rw [h0, coeff_zero, zero_add, Nat.choose_self, Nat.cast_one, one_mul] at h1
  exact hf (leadingCoeff_eq_zero.1 h1.symm)

/-- **Proposition Q.12, part 3** (Volume 9, Lemma 3.53.2, part 3, and Lemma 4.2.27 of the handbook, the case `deg f < p`). Let `K` have characteristic `p`, and let `t` be a limit of a pseudo Cauchy sequence in `K` of transcendental type. Let `ev` be a map from the values to the real numbers that turns products into sums and reverses the order, and let `Λ` be an upper bound of the numbers `ev(v(t - a))` with `a ∈ K`. Let `0 < deg f < p`. Then `f_1 ≠ 0`, and for each index `1 < j ≤ deg f` with `f_j ≠ 0` the weight `ev(v(f_1(t))) + Λ` is smaller than the weight `ev(v(f_j(t))) + jΛ`. With `Λ` the distance, this is `M(f) = {1}`. -/
theorem isLeast_one_of_natDegree_lt (h : IsTranscendentalPseudoLimit W c t) {p : ℕ} [CharP K p]
    (hp : p.Prime) (f : K[X]) (hf0 : 0 < f.natDegree) (hfp : f.natDegree < p)
    (ev : W.ValueGroup → ℝ) (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
    (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) (Λ : ℝ)
    (hΛ : ∀ a : K, ev (W.valuation (t - algebraMap K Ω a)) ≤ Λ) :
    hasseDeriv 1 f ≠ 0 ∧ ∀ j ∈ Finset.Icc 1 f.natDegree, j ≠ 1 → hasseDeriv j f ≠ 0 →
      ev (W.valuation (aeval t (hasseDeriv 1 f))) + Λ <
        ev (W.valuation (aeval t (hasseDeriv j f))) + j * Λ := by
  classical
  have hf : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf0; exact lt_irrefl 0 hf0
  set S := (Finset.Icc 1 f.natDegree).filter fun j => hasseDeriv j f ≠ 0 with hS
  set g : ℕ → ℝ := fun j => ev (W.valuation (aeval t (hasseDeriv j f))) + j * Λ with hg
  have hSne : S.Nonempty := ⟨f.natDegree, Finset.mem_filter.2
    ⟨Finset.mem_Icc.2 ⟨hf0, le_rfl⟩, hasseDeriv_natDegree_ne_zero hf⟩⟩
  have key : ∀ n ∈ S, (∀ j ∈ S, g n ≤ g j) → n = 1 := by
    intro n hn hmin
    obtain ⟨hnI, hnf⟩ := Finset.mem_filter.1 hn
    obtain ⟨a, rfl⟩ := h.exists_eq_pow_of_isMin hp f ev hev hev' Λ hΛ hnI hnf
      (fun j hj hjf => hmin j (Finset.mem_filter.2 ⟨hj, hjf⟩))
    have ha : a = 0 := by
      by_contra ha
      have h1 : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.2 ha)
      have h2 := (Finset.mem_Icc.1 hnI).2
      rw [pow_one] at h1
      omega
    rw [ha, pow_zero]
  obtain ⟨n, hnS, hn⟩ := S.exists_min_image g hSne
  have hn1 := key n hnS hn
  subst hn1
  refine ⟨(Finset.mem_filter.1 hnS).2, fun j hj hj1 hjf => ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : g j ≤ g 1 := by
    simp only [hg, Nat.cast_one, one_mul]
    exact hlt
  exact hj1 (key j (Finset.mem_filter.2 ⟨hj, hjf⟩) fun i hi => hle.trans (hn i hi))

end DegreeGeneric

section DegreeSecondLevel

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω]
  [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
  {p : ℕ} [CharP k p]

/-- **Proposition Q.12, part 3, over `N₁`.** In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `T` be the image of `t₂`. Let `Λ` be an upper bound of the numbers `ev(v(T - a))` with `a ∈ N₁`, and let `f ∈ N₁[X]` with `0 < deg f < p`. Then `M(f) = {1}`: `f_1 ≠ 0`, and each other index `j` with `f_j ≠ 0` has a larger weight. -/
theorem isLeast_one_of_natDegree_lt_henselOne (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (f : (henselOne k Ω W x t₁)[X]) (hf0 : 0 < f.natDegree) (hfp : f.natDegree < p)
    (ev : W.ValueGroup → ℝ) (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
    (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) (Λ : ℝ)
    (hΛ : ∀ a : henselOne k Ω W x t₁, ev (W.valuation (algebraMap F Ω t₂ - a)) ≤ Λ) :
    hasseDeriv 1 f ≠ 0 ∧ ∀ j ∈ Finset.Icc 1 f.natDegree, j ≠ 1 → hasseDeriv j f ≠ 0 →
      ev (W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv 1 f))) + Λ <
        ev (W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f))) + j * Λ := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_henselization hW hV h hnot
  have : CharP (henselOne k Ω W x t₁) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  exact isLeast_one_of_natDegree_lt hc hp f hf0 hfp ev hev hev' Λ hΛ

/-- **Proposition Q.12, part 2, over an algebraic extension of `N₁`** (Volume 9, Lemma 4.2.27 of the handbook, moved to `N₁(y)`). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `T` be the image of `t₂`. Let `B` be an intermediate field of `Ω/k` with `N₁ ⊆ B` and `B/N₁` algebraic, for example `B = N₁(y)` (`isAlgebraic_of_mem_sup`). Let `Λ` be an upper bound of the numbers `ev(v(T - a))` with `a ∈ B`, and let `f ∈ B[X]`. Then each index where the weight of the Hasse derivatives has its least value is a power of `p`. -/
theorem exists_eq_pow_of_isMin_of_isAlgebraic (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    {B : IntermediateField k Ω} (hle : henselOne k Ω W x t₁ ≤ B)
    (hB : ∀ z ∈ B, IsAlgebraic (henselOne k Ω W x t₁) z) (f : B[X]) (ev : W.ValueGroup → ℝ)
    (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
    (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) (Λ : ℝ)
    (hΛ : ∀ a : B, ev (W.valuation (algebraMap F Ω t₂ - a)) ≤ Λ) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 f.natDegree) (hnf : hasseDeriv n f ≠ 0)
    (hmin : ∀ j ∈ Finset.Icc 1 f.natDegree, hasseDeriv j f ≠ 0 →
      ev (W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv n f))) + n * Λ ≤
        ev (W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f))) + j * Λ) :
    ∃ a, n = p ^ a := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_of_isAlgebraic hW hV h hnot hle hB
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k _).injective p
  exact hc.exists_eq_pow_of_isMin hp f ev hev hev' Λ hΛ hn hnf hmin

/-- **Proposition Q.12, part 3, over an algebraic extension of `N₁`.** In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `T` be the image of `t₂`. Let `B` be an intermediate field of `Ω/k` with `N₁ ⊆ B` and `B/N₁` algebraic, for example `B = N₁(y)`. Let `Λ` be an upper bound of the numbers `ev(v(T - a))` with `a ∈ B`, and let `f ∈ B[X]` with `0 < deg f < p`. Then `M(f) = {1}`. -/
theorem isLeast_one_of_natDegree_lt_of_isAlgebraic (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    {B : IntermediateField k Ω} (hle : henselOne k Ω W x t₁ ≤ B)
    (hB : ∀ z ∈ B, IsAlgebraic (henselOne k Ω W x t₁) z) (f : B[X]) (hf0 : 0 < f.natDegree)
    (hfp : f.natDegree < p) (ev : W.ValueGroup → ℝ)
    (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
    (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) (Λ : ℝ)
    (hΛ : ∀ a : B, ev (W.valuation (algebraMap F Ω t₂ - a)) ≤ Λ) :
    hasseDeriv 1 f ≠ 0 ∧ ∀ j ∈ Finset.Icc 1 f.natDegree, j ≠ 1 → hasseDeriv j f ≠ 0 →
      ev (W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv 1 f))) + Λ <
        ev (W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f))) + j * Λ := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_of_isAlgebraic hW hV h hnot hle hB
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k _).injective p
  exact isLeast_one_of_natDegree_lt hc hp f hf0 hfp ev hev hev' Λ hΛ

end DegreeSecondLevel

/-! ### Lemma Q.15 and Corollary Q.15' -/

section Frobenius

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {θ g : R}

/-- **The powers of an Artin-Schreier root.** Let `θ ^ p - θ = g` in a ring of characteristic `p`. Then `θ ^ (p ^ i) = θ + ∑_{j < i} g ^ (p ^ j)`. -/
theorem pow_pow_eq_add_sum (hθ : θ ^ p - θ = g) (i : ℕ) :
    θ ^ p ^ i = θ + ∑ j ∈ Finset.range i, g ^ p ^ j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hθ' : θ ^ p = θ + g := by rw [← hθ]; ring
    have hs : ∑ j ∈ Finset.range i, (g ^ p ^ j) ^ p = ∑ j ∈ Finset.range i, g ^ p ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_succ]
    rw [pow_succ, pow_mul, ih, add_pow_char, sum_pow_char, hs, hθ', Finset.sum_range_succ',
      pow_zero, pow_one]
    ring

/-- **The Artin-Schreier map of a difference.** Let `θ ^ p - θ = g`. Then `℘(θ - d) = g - ℘(d)` for each `d`. -/
theorem artinSchreier_sub (hθ : θ ^ p - θ = g) (d : R) :
    (θ - d) ^ p - (θ - d) = g - (d ^ p - d) := by
  rw [sub_pow_char, ← hθ]
  ring

/-- **The Artin-Schreier map commutes with the Frobenius map.** `℘(u) ^ q = ℘(u ^ q)` for `q = p ^ e`. -/
theorem artinSchreier_pow (u : R) (e : ℕ) : (u ^ p - u) ^ p ^ e = (u ^ p ^ e) ^ p - u ^ p ^ e := by
  rw [sub_pow_char_pow, pow_right_comm u p (p ^ e)]

/-- **Lemma Q.15, the first identity.** Let `θ ^ p - θ = g` and `q = p ^ e`. Then `(θ - c) ^ q = θ - c''` with `c'' = c ^ q - ∑_{i < e} g ^ (p ^ i)`. -/
theorem sub_pow_pow_eq (hθ : θ ^ p - θ = g) (c : R) (e : ℕ) :
    (θ - c) ^ p ^ e = θ - (c ^ p ^ e - ∑ i ∈ Finset.range e, g ^ p ^ i) := by
  rw [sub_pow_char_pow, pow_pow_eq_add_sum hθ]
  ring

/-- **Lemma Q.15, the second identity.** Let `θ ^ p - θ = g`, `q = p ^ e` and `c'' = c ^ q - ∑_{i < e} g ^ (p ^ i)`. Then `g - ℘(c'') = ℘(θ - c) ^ q`. -/
theorem sub_artinSchreier_eq_pow (hθ : θ ^ p - θ = g) (c : R) (e : ℕ) :
    g - ((c ^ p ^ e - ∑ i ∈ Finset.range e, g ^ p ^ i) ^ p -
        (c ^ p ^ e - ∑ i ∈ Finset.range e, g ^ p ^ i)) =
      ((θ - c) ^ p - (θ - c)) ^ p ^ e := by
  rw [artinSchreier_pow, sub_pow_pow_eq hθ, artinSchreier_sub hθ]

end Frobenius

section ConstantRepresentative

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {B : IntermediateField K Ω} {θ g : Ω}

/-- **Lemma Q.15** (Frobenius lifting of representatives). Let `B` be an intermediate field of `Ω`, let `g ∈ B`, let `θ ^ p - θ = g`, let `q = p ^ e`, and let `c ^ q ∈ B`. Then there is `c'' ∈ B` with `(θ - c) ^ q = θ - c''` and `g - ℘(c'') = ℘(θ - c) ^ q`. -/
theorem exists_mem_sub_artinSchreier_eq_pow (hg : g ∈ B) (hθ : θ ^ p - θ = g) {c : Ω} (e : ℕ)
    (hc : c ^ p ^ e ∈ B) :
    ∃ c'' ∈ B, (θ - c) ^ p ^ e = θ - c'' ∧
      g - (c'' ^ p - c'') = ((θ - c) ^ p - (θ - c)) ^ p ^ e :=
  ⟨_, sub_mem hc (sum_mem fun i _ => pow_mem hg _), sub_pow_pow_eq hθ c e,
    sub_artinSchreier_eq_pow hθ c e⟩

/-- **Corollary Q.15', the self contained form** (the form of point 1.3 of the referee report). Let `B` be a henselian intermediate field of `Ω`, let `g ∈ B`, let `θ ^ p - θ = g`, and let `q = p ^ e`. Let `c ^ q ∈ B` and `b ^ q ∈ B` with `v(℘(θ - c) - b) < 1`. Then there is `c'' ∈ B` with `g - ℘(c'') = b ^ q`. So `b ^ q` is a constant representative of the class of `g`. With `u = ℘(θ - c) - b`, the element `u ^ q` is in `B` and `v(u ^ q) < 1`, Hensel's lemma (Lemma 4.2.19) gives `e' ∈ B` with `℘(e') = u ^ q`, and `c'' = c^q - ∑_{i < e} g ^ (p ^ i) + e'`. -/
theorem exists_mem_sub_artinSchreier_eq_pow_of_lt_one {W : ValuationSubring Ω}
    (hB : IsHenselianIn W.valuation B) (hg : g ∈ B) (hθ : θ ^ p - θ = g) {c b : Ω} (e : ℕ)
    (hc : c ^ p ^ e ∈ B) (hb : b ^ p ^ e ∈ B)
    (hlt : W.valuation (((θ - c) ^ p - (θ - c)) - b) < 1) :
    ∃ c'' ∈ B, g - (c'' ^ p - c'') = b ^ p ^ e := by
  obtain ⟨c₀, hc₀, -, hc₀'⟩ := exists_mem_sub_artinSchreier_eq_pow hg hθ e hc
  set u := ((θ - c) ^ p - (θ - c)) - b with hu
  have huq : u ^ p ^ e = (g - (c₀ ^ p - c₀)) - b ^ p ^ e := by
    rw [hu, sub_pow_char_pow, hc₀']
  have huB : u ^ p ^ e ∈ B := by
    rw [huq]
    exact sub_mem (sub_mem hg (sub_mem (pow_mem hc₀ p) hc₀)) hb
  have huv : W.valuation (u ^ p ^ e) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hlt (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
  have hH : HenselianLocalRing (W.comap (algebraMap B Ω)).valuation.valuationSubring := by
    have hB' := hB
    unfold IsHenselianIn at hB'
    rw [ValuationSubring.valuationSubring_valuation] at hB'
    rwa [ValuationSubring.valuationSubring_valuation]
  have : CharP B p := ((algebraMap B Ω).charP_iff_charP p).mpr inferInstance
  obtain ⟨e', he'⟩ := exists_pow_sub_self_eq_of_valuation_lt_one
    (W.comap (algebraMap B Ω)).valuation (p := p) (E := ⟨_, huB⟩)
    (T1DominanceAtValue.valuation_comap_lt_one huv)
  have he'' : (e' : Ω) ^ p - e' = u ^ p ^ e := congrArg Subtype.val he'
  refine ⟨c₀ + e', add_mem hc₀ e'.2, ?_⟩
  rw [add_pow_char]
  linear_combination -huq - he''

end ConstantRepresentative

section ConstantSecondLevel

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω]
  [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ : F} {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Corollary Q.15' at the second level** (the resolution of (O0) in the research note). Let `g` be in the henselization `N₂` of `F` in `Ω`, let `θ ^ p - θ = g`, and let `q = p ^ e`. Let `c ^ q ∈ N₂` and `b ^ q ∈ N₁` with `v(℘(θ - c) - b) < 1`. Then `g - ℘(c'') = b ^ q` for some `c'' ∈ N₂`: the class of `g` has the constant representative `b ^ q ∈ N₁`. -/
theorem exists_mem_henselTwo_sub_artinSchreier_eq_pow {g θ c b : Ω}
    (hg : g ∈ henselTwo k F Ω W) (hθ : θ ^ p - θ = g) (e : ℕ) (hc : c ^ p ^ e ∈ henselTwo k F Ω W)
    (hb : b ^ p ^ e ∈ henselOne k Ω W x t₁)
    (hlt : W.valuation (((θ - c) ^ p - (θ - c)) - b) < 1) :
    ∃ c'' ∈ henselTwo k F Ω W, g - (c'' ^ p - c'') = b ^ p ^ e := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  exact exists_mem_sub_artinSchreier_eq_pow_of_lt_one
    (isHenselizationIn_henselization W.valuation _).isHenselianIn hg hθ e hc
    (henselOne_le_henselTwo hb) hlt

end ConstantSecondLevel

/-! ### The statement HRAB_t -/

section Coordinate

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **A t-coordinate** (repair R3 of the referee report). The element `θ` is a coordinate of `L` over `B` (`Singularity.T2Assembly.IsCoordinateOver`: `θ` is transcendental over `B`, `L = B(θ)^h`, `L/B` is immediate, and the distance of `θ` to `B` is finite), and `θ` passes the algebraic point test over `B`: for each `a ∈ Ω` algebraic over `B` there is `b ∈ B` with `v(θ - b) < v(θ - a)`. In additive notation, `ν(θ - a) < dist(θ, B)`. -/
structure IsTypeCoordinateOver (W : ValuationSubring Ω) (B L : IntermediateField k Ω) (θ : Ω) :
    Prop where
  /-- The element `θ` is a coordinate of `L` over `B`. -/
  isCoordinateOver : IsCoordinateOver W B L θ
  /-- The algebraic point test: each element algebraic over `B` is farther from `θ` than some element of `B`. -/
  algebraicPoint : ∀ a : Ω, IsAlgebraic B a →
    ∃ b ∈ B, W.valuation (θ - b) < W.valuation (θ - a)

variable [IsAlgClosed Ω] {W : ValuationSubring Ω} {m n₀ : ℕ} {X y : Fin m → Ω}

/-- **The base `B(y)` is a henselization** (Volume 9, Proposition 9.6.7, part 2, of the handbook, with `t₁'` in the place of `t₁`). Let `y_i ^ n₀ = X_i` with `n₀ > 0`, and let `s ∈ Ω`. Then `h(k(X, s))(y) = h(k(y, s))`. -/
theorem sup_adjoin_eq_henselization (hn₀ : 0 < n₀) (hy : ∀ i, y i ^ n₀ = X i) (s : Ω) :
    henselization W.valuation (adjoin k (insert s (Set.range X))) ⊔ adjoin k (Set.range y) =
      henselization W.valuation (adjoin k (insert s (Set.range y))) := by
  set H := henselization W.valuation (adjoin k (insert s (Set.range y))) with hH
  have hHH : IsHenselizationIn W.valuation _ H := isHenselizationIn_henselization _ _
  have hB := isHenselizationIn_henselization W.valuation (adjoin k (insert s (Set.range X)))
  have hyH : ∀ i, y i ∈ H := fun i => hHH.le (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  refine le_antisymm (sup_le ?_ ?_) ?_
  · refine hB.le_of_isHenselianIn _ hHH.isHenselianIn ?_
    rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hHH.le (subset_adjoin k _ (Set.mem_insert _ _))
    · rw [← hy i]
      exact pow_mem (hyH i) n₀
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hyH i
  · refine hHH.le_of_isHenselianIn _ (isHenselianIn_sup hB.isHenselianIn hn₀
      (fun i => by rw [hy i]; exact hB.le (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))))
      ?_
    rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (le_sup_left : henselization W.valuation _ ≤ _)
        (hB.le (subset_adjoin k _ (Set.mem_insert _ _)))
    · exact (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)

/-- **A coordinate over `B(y)` gives generators** (the reduction of point R4 of the referee report). Let `y_i ^ n₀ = X_i`, let `s ∈ Ω`, let `B = h(k(X, s))`, and let `T` be a coordinate of `M` over `B(y)`. Then `M` is the henselization of `k(y, s, T)`. -/
theorem isHenselizationIn_of_isCoordinateOver (hy : ∀ i, y i ^ n₀ = X i) {s T : Ω}
    {M : IntermediateField k Ω}
    (hc : IsCoordinateOver W
      (henselization W.valuation (adjoin k (insert s (Set.range X))) ⊔ adjoin k (Set.range y))
      M T) :
    IsHenselizationIn W.valuation (adjoin k (insert T (insert s (Set.range y)))) M := by
  set B := henselization W.valuation (adjoin k (insert s (Set.range X))) with hBdef
  have hB := isHenselizationIn_henselization W.valuation (adjoin k (insert s (Set.range X)))
  have hM := isHenselizationIn_henselization W.valuation (B ⊔ adjoin k (Set.range y) ⊔ adjoin k {T})
  rw [hc.henselization_eq] at hM
  have hle : B ⊔ adjoin k (Set.range y) ⊔ adjoin k {T} ≤ M := hM.le
  have hBle : B ≤ M := le_trans (le_trans le_sup_left le_sup_left) hle
  have hyle : adjoin k (Set.range y) ≤ M := le_trans (le_trans le_sup_right le_sup_left) hle
  have hTle : adjoin k {T} ≤ M := le_trans le_sup_right hle
  refine ⟨?_, hM.isHenselianIn, ?_⟩
  · rw [adjoin_le_iff]
    rintro z (hz | hz | ⟨i, rfl⟩)
    · rw [hz]
      exact hTle (subset_adjoin k _ (Set.mem_singleton _))
    · rw [hz]
      exact hBle (hB.le (subset_adjoin k _ (Set.mem_insert _ _)))
    · exact hyle (subset_adjoin k _ ⟨i, rfl⟩)
  · intro E hE hAE
    have hTE : T ∈ E := hAE (subset_adjoin k _ (Set.mem_insert _ _))
    have hsE : s ∈ E := hAE (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hyE : ∀ i, y i ∈ E := fun i =>
      hAE (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    refine hM.le_of_isHenselianIn E hE (sup_le (sup_le ?_ ?_) ?_)
    · refine hB.le_of_isHenselianIn E hE ?_
      rw [adjoin_le_iff]
      rintro z (hz | ⟨i, rfl⟩)
      · rw [hz]
        exact hsE
      · rw [← hy i]
        exact pow_mem (hyE i) n₀
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hyE i
    · rw [adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hTE

end Coordinate

section Statement

/-- **The statement HRAB_t** (Section 5, item 2, of the research note on Question 9.6.11, with the repairs R1 to R3 of the referee report). In the data of Part T5-R, let `N₂ ⊆ L` with `L/N₂` finite and immediate. Then there are `n₀ > 0` prime to `p`, roots `y_i ^ n₀ = x_i`, an element `t₁' ∈ L` and an element `T` such that `T` is a t-coordinate of `L(y)` over `B(y)`, with `B = h(k(x, t₁'))` (`IsTypeCoordinateOver`).

The conditions `N₁ ⊆ B` and "`B` has the value group `Γ` and the residue field `k`" are not part of the statement, and the condition `λ₁ < ∞` is not part of it either. This is a definition of a proposition, not an axiom. It is open. -/
def HenselianRationalAfterBaseChangeType (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (L : IntermediateField k Ω) (hle : henselTwo k F Ω W ≤ L),
          FiniteDimensional (henselTwo k F Ω W) (extendScalars hle) →
          IsImmediateOver W (henselTwo k F Ω W) L →
          ∃ (n₀ : ℕ) (y : Fin m → Ω), 0 < n₀ ∧ n₀.Coprime p ∧
            (∀ i, y i ^ n₀ = algebraMap F Ω (x i)) ∧ ∃ t₁' ∈ L, ∃ T : Ω,
              IsTypeCoordinateOver W
                (henselization W.valuation
                    (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) ⊔
                  adjoin k (Set.range y))
                (L ⊔ adjoin k (Set.range y)) T

variable {p : ℕ}

/-- **HRAB_t gives HRAB** (point R4 of the referee report). `HenselianRationalAfterBaseChangeType p` implies `Singularity.T5TameSecondLevel.HenselianRationalAfterBaseChange p`, with `s₁ = t₁'` and `s₂ = T`. -/
theorem henselianRationalAfterBaseChange_of_type (h : HenselianRationalAfterBaseChangeType.{u} p) :
    HenselianRationalAfterBaseChange.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin hL
  obtain ⟨n₀, y, hn₀, hcop, hy, t₁', -, T, hT⟩ :=
    h hp k F Ω V W hW hk hV m x t₁ t₂ hd L hle hfin hL
  exact ⟨n₀, y, hn₀, hcop, hy, t₁', T,
    isHenselizationIn_of_isCoordinateOver (X := algebraMap F Ω ∘ x) hy hT.isCoordinateOver⟩

/-- **Box A4 gives the tame descent.** `Singularity.T5Assembly.HenselianRationalSecondLevel p` implies `Singularity.T5TameSecondLevel.TameDescentSecondLevel p`: the conclusion of the tame descent is the conclusion of A4, and A4 does not need the roots `y` and the generators `s₁` and `s₂`. -/
theorem tameDescentSecondLevel_of_henselianRationalSecondLevel
    (h : HenselianRationalSecondLevel.{u} p) : TameDescentSecondLevel.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin hL _ _ _ _ _ _ _ _
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hd L hle hfin hL

/-- **HRAB_t and the tame descent give box A4.** `HenselianRationalAfterBaseChangeType p` and `Singularity.T5TameSecondLevel.TameDescentSecondLevel p` give `Singularity.T5Assembly.HenselianRationalSecondLevel p`. This is not a proof of A4: the two hypotheses are open. Proposition Q.20 of the research note says that the tame descent is not needed. That claim is not proved here. -/
theorem henselianRationalSecondLevel_of_type (hD : TameDescentSecondLevel.{u} p)
    (hU : HenselianRationalAfterBaseChangeType.{u} p) : HenselianRationalSecondLevel.{u} p :=
  henselianRationalSecondLevel_of_tameDescent hD (henselianRationalAfterBaseChange_of_type hU)

end Statement

end T5SecondLevelType

end Singularity
