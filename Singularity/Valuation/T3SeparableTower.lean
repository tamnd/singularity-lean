/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3InseparableBase
import Singularity.Algebra.PBasisSeparable

/-!
# The tower of a separable extension

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Lemma 7.4.21, part 1 (Lemma 6.9.11), of Volume 9 of the handbook for each separable extension `F | K`, and the claim of Lemma 7.4.12, part 5 (Lemma 6.9.1, part 5), on the fields `E_n`. The file `Singularity/Valuation/T3InseparableBase.lean` proves Lemma 7.4.21 for an admissible family.

Let `k` be a perfect field of characteristic `p`, and let `F` be a field over `k`. In the handbook `F` is a field of the Setting, `x ∈ F ^ m` has values that are linearly independent, and `K = k(x)`. The extension `F | K` is separable if there is `t ∈ F`, transcendental over `K`, such that `F` is finite and separable over `K(t) = k(x, t)`. Here the condition is `IsSeparatingWith k x t`: the family `(x, t)` is algebraically independent over `k`, and `F` is separable algebraic over `k(x, t)`. The values of `x` do not enter.

## Main definitions

* `Singularity.T3SeparableTower.pairFamily x t`: the family `(x, t)`, indexed by `Option (Fin m)`, with `t` at `none`.
* `Singularity.T3SeparableTower.IsSeparatingWith k x t`: the family `(x, t)` is algebraically independent over `k`, and `F` is separable algebraic over `k(x, t)`. So `F | k(x)` is separable with `t`.

## Main results

* `Singularity.T3SeparableTower.isPBasis_bot_of_isPBasis`: for a perfect field `k`, a `p`-basis over `k` is a `p`-basis over the prime field.
* `Singularity.T3SeparableTower.IsSeparatingWith.isPBasis`: if `F | k(x)` is separable with `t`, then `(x, t)` is a `p`-basis of `F` (fact (F3) and Volume 1, Proposition 6.2.5, which is Lemma 6.2.2 of Volume 9).
* `Singularity.T3SeparableTower.IsSeparatingWith.pDegree_eq`: then `[F : F^p] = p ^ (m + 1)`.
* `Singularity.T3SeparableTower.IsSeparatingWith.towerField_isSeparable`: Lemma 7.4.12, part 5, for `E_n`. The family `(x, t ^ p ^ n)` is algebraically independent over `k`, the field `k(x, t ^ p ^ n)` lies in `E_n`, and each element of `E_n` is separable over it. So `E_n | K` is separable with `t ^ p ^ n`.
* `Singularity.T3SeparableTower.IsSeparatingWith.towerField_link`: Lemma 7.4.21, part 1 (Lemma 6.9.11), for each separable `F | K`, with the claims of part 2 on the generator `t ^ p ^ n`. For each `n ≥ 0`, `E_n^p(x) = E_{n+1}`, `[E_{n+1} : E_n^p] = p ^ m`, `[E_n : E_{n+1}] = p`, `[E_n : E_n^p] = p ^ (m + 1)`, `t ^ p ^ n ∉ E_{n+1}`, `E_n = E_{n+1}(t ^ p ^ n)` and `E_n = E_n^p(x, t ^ p ^ n)`.

## The proof

For the `p`-basis we use Volume 1, Proposition 6.2.5 (`Singularity.Algebra.isPBasis_of_algebraicIndependent`). It gives that `(x, t)` is a `p`-basis of `F` over `k`, that is over the ring `k F^p`. Since `k` is perfect, `k F^p = F^p`. So `(x, t)` is a `p`-basis over the prime field, and `F = F^p(x, t)` with `[F : F^p] = p ^ (m + 1)`. Then the degrees and the generators of the links are those of `Singularity.T3InseparableBase.towerField_link_of_closure_eq_top`.

For the separability, put `q = p ^ n`, `N = k(x, t)` and `M = k(x, t ^ q)`. The `q`-th power of each element of `N` lies in `M`, since the elements `c` with `c ^ q ∈ M` form a subfield that contains `k`, `x` and `t`. So `c ↦ c ^ q` is a ring homomorphism `φ` from `N` to `M`. Let `a ∈ F`, and let `f` be the minimal polynomial of `a` over `N`. It is separable. Then `φ(f)` is separable, it lies in `M[X]`, and `a ^ q` is a root of it. So `a ^ q` is separable over `M`. Each `x_i` lies in `M`. So the separable closure of `M` in `F` contains `F^{p^n}` and `x`, and it contains `E_n = F^{p^n}(x)`. The handbook proves the same claim with the Frobenius map of the field `Ω`.

## The scope

* The handbook asks that `F` is finite over `k(x, t)`. In the Setting this follows from the separability, because `F` is finitely generated over `k`. The results here do not need the finiteness.
* The handbook states Lemma 7.4.12, part 5, also for the fields `F_n = F(x^{1/p^n})` and `K_n = k(x^{1/p^n})`, which lie in the field `Ω`. These fields and parts 1 to 4 of Lemma 7.4.12 are not in this file.
* Propositions 7.4.15, 7.4.18, 7.4.22 and 7.4.25, Theorem 7.4.19 and Corollary 7.4.20 are not proved here. Proposition 7.4.15 needs the theorem of Temkin [Tem13, Theorem 3.2.6] and the standard facts (A1) to (A6) on analytic curves of Section 7.4. The library has no analytic curves.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: the fields `E_n` before Lemma 7.4.12, Lemma 7.4.12, part 5 (Lemma 6.9.1, part 5), Lemma 7.4.21 (Lemma 6.9.11), and the fact (F3).
* The handbook, Volume 9, Section 6.9: Lemmas 6.9.1 and 6.9.11.
* The handbook, Volume 1, Proposition 6.2.5 (Volume 9, Lemma 6.2.2), and Volume 9, Lemma 7.2.2, part 3 (the `p`-bases).
-/

open Module Singularity.Algebra IntermediateField

namespace Singularity

namespace T3SeparableTower

open T3CompletionDegree T3InseparableBase

section PBasis

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  [CharP k p] [PerfectRing k p]

/-- **The ring `k K^p` for a perfect field.** If `k` is perfect, then the ring `k K^p` is the ring `K^p`, which the prime field and the `p`-th powers generate. -/
theorem pSubring_eq_pSubring_bot :
    pSubring (K := K) k p = pSubring (K := K) (⊥ : Subfield K) p := by
  rw [pSubring_eq_frobenius_range, pSubring_bot_eq]
  ext a
  change a ∈ (frobenius K p).range ↔ a ∈ (pthPowers K p : Set K)
  rw [coe_pthPowers_eq_range, RingHom.mem_range, Set.mem_range]
  simp only [frobenius_def]

/-- **A `p`-basis over a perfect field.** If `k` is perfect, then a `p`-basis of `K` over `k` is a `p`-basis of `K` over the prime field. -/
theorem isPBasis_bot_of_isPBasis {B : Finset K} (hB : IsPBasis k p B) :
    IsPBasis (⊥ : Subfield K) p B := by
  have key : ∀ S T : Subring K, S = T →
      (LinearIndependent S (pMonomial (p := p) B) ∧
        ⊤ ≤ Submodule.span S (Set.range (pMonomial (p := p) B))) →
      (LinearIndependent T (pMonomial (p := p) B) ∧
        ⊤ ≤ Submodule.span T (Set.range (pMonomial (p := p) B))) := by
    rintro S T rfl h
    exact h
  exact key _ _ pSubring_eq_pSubring_bot hB

end PBasis

section Separating

variable {K : Type*} {m : ℕ}

/-- **The family `(x, t)`.** The family of the `m + 1` elements `x_1, ..., x_m, t`, indexed by `Option (Fin m)`, with `t` at `none`. -/
def pairFamily (x : Fin m → K) (t : K) : Option (Fin m) → K :=
  fun o => o.elim t x

/-- The range of `(x, t)` is the range of `x` with `t` added. -/
theorem range_pairFamily (x : Fin m → K) (t : K) :
    Set.range (pairFamily x t) = insert t (Set.range x) := by
  ext a
  simp [pairFamily, Option.exists, eq_comm]

/-- The image of `(x, t)` as a finite set. -/
theorem image_pairFamily [DecidableEq K] (x : Fin m → K) (t : K) :
    Finset.univ.image (pairFamily x t) = insert t (Finset.univ.image x) := by
  apply Finset.coe_injective
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_insert]
  exact range_pairFamily x t

variable [Field K] (k : Type*) [Field k] [Algebra k K]

/-- **A separable extension `F | k(x)`** (Volume 9, Section 7.4 of the handbook, before Lemma 7.4.12). The family `(x, t)` is algebraically independent over `k`, and `K` is separable algebraic over `k(x, t)`. In the handbook `K` is the field `F`, and `F | k(x)` is separable if such a `t` exists. The handbook also asks that `F` is finite over `k(x, t)`. For a field `F` that is finitely generated over `k`, as in the Setting, this follows. -/
structure IsSeparatingWith (x : Fin m → K) (t : K) : Prop where
  /-- The family `(x, t)` is algebraically independent over `k`. -/
  algebraicIndependent : AlgebraicIndependent k (pairFamily x t)
  /-- The field `K` is separable algebraic over `k(x, t)`. -/
  isSeparable : Algebra.IsSeparable (adjoin k (Set.range (pairFamily x t))) K

end Separating

section Tower

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  [CharP k p] [PerfectRing k p] {m : ℕ} {x : Fin m → K} {t : K}

/-- **The family `(x, t)` is a `p`-basis** (Volume 9, Section 7.4 of the handbook, the proof of Lemma 7.4.21, part 1, with fact (F3) and Lemma 6.2.2). If `K | k(x)` is separable with `t`, then `(x, t)` is a `p`-basis of `K`. -/
theorem IsSeparatingWith.isPBasis [DecidableEq K] (h : IsSeparatingWith k x t) :
    IsPBasis (⊥ : Subfield K) p (insert t (Finset.univ.image x)) := by
  have := h.isSeparable
  have hB := isPBasis_of_algebraicIndependent (p := p) h.algebraicIndependent
  rw [image_pairFamily] at hB
  exact isPBasis_bot_of_isPBasis hB

/-- **The `p`-degree of a separable extension** (fact (F3) of Section 7.4 of the handbook). If `K | k(x)` is separable with `t` and `x ∈ K ^ m`, then `[K : K^p] = p ^ (m + 1)`. -/
theorem IsSeparatingWith.pDegree_eq (h : IsSeparatingWith k x t) :
    pDegree K p = p ^ (m + 1) := by
  classical
  rw [pDegree_eq_of_isPBasis h.isPBasis, ← image_pairFamily,
    Finset.card_image_of_injective _ h.algebraicIndependent.injective, Finset.card_univ,
    Fintype.card_option, Fintype.card_fin]

/-- **The generators of a separable extension.** If `K | k(x)` is separable with `t`, then `K = K^p(x, t)`. -/
theorem IsSeparatingWith.closure_eq_top (h : IsSeparatingWith k x t) :
    Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range x)) = ⊤ := by
  classical
  exact closure_pthPowers_union_eq_top_of_isPBasis h.isPBasis

/-- **The links of the tower of a separable extension** (Volume 9, Lemma 7.4.21, part 1, of the handbook, which is Lemma 6.9.11, with the claims of part 2 on the generator). Let `K | k(x)` be separable with `t`, let `n ≥ 0`, and let `P = E_n^p` be the image of `E_n` under the Frobenius map. Then:

* `E_n^p(x) = E_{n+1}`, `[E_{n+1} : E_n^p] = p ^ m` and `[E_n : E_{n+1}] = p`. The first degree says that `x` is `p`-independent in `E_n` (Lemma 7.2.2, part 3);
* `[E_n : E_n^p] = p ^ (m + 1)`;
* `t ^ p ^ n ∉ E_{n+1}`, `E_n = E_{n+1}(t ^ p ^ n)` and `E_n = E_n^p(x, t ^ p ^ n)`.

Here the handbook index `j` is `n + 1`. The separability of `E_n | k(x)` is `IsSeparatingWith.towerField_isSeparable`. -/
theorem IsSeparatingWith.towerField_link (h : IsSeparatingWith k x t) (n : ℕ) :
    Subfield.closure (((towerField p x n).map (frobenius K p) : Set K) ∪ Set.range x) =
        towerField p x (n + 1) ∧
      ((towerField p x n).map (frobenius K p)).relfinrank (towerField p x (n + 1)) = p ^ m ∧
      (towerField p x (n + 1)).relfinrank (towerField p x n) = p ∧
      ((towerField p x n).map (frobenius K p)).relfinrank (towerField p x n) = p ^ (m + 1) ∧
      t ^ p ^ n ∉ towerField p x (n + 1) ∧
      towerField p x n =
        Subfield.closure (insert (t ^ p ^ n) (towerField p x (n + 1) : Set K)) ∧
      towerField p x n = Subfield.closure
        (((towerField p x n).map (frobenius K p) : Set K) ∪ insert (t ^ p ^ n) (Set.range x)) :=
  ⟨closure_map_frobenius_union_eq n,
    towerField_link_of_closure_eq_top h.closure_eq_top h.pDegree_eq n⟩

omit [CharP k p] [PerfectRing k p] in
/-- **The `q`-th powers of `k(x, t)` lie in `k(x, t ^ q)`.** For `q = p ^ n` and each `c ∈ k(x, t)`, the power `c ^ q` lies in `k(x, t ^ q)`. -/
theorem pow_mem_adjoin_pairFamily (n : ℕ) {c : K}
    (hc : c ∈ adjoin k (Set.range (pairFamily x t))) :
    c ^ p ^ n ∈ adjoin k (Set.range (pairFamily x (t ^ p ^ n))) := by
  set M := adjoin k (Set.range (pairFamily x (t ^ p ^ n)))
  have hle : (adjoin k (Set.range (pairFamily x t))).toSubfield ≤
      M.toSubfield.comap (iterateFrobenius K p n) := by
    rw [adjoin_toSubfield]
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨a, rfl⟩ | ⟨o, rfl⟩)
    · rw [SetLike.mem_coe, Subfield.mem_comap, iterateFrobenius_def, ← map_pow]
      exact M.algebraMap_mem _
    · rw [SetLike.mem_coe, Subfield.mem_comap, iterateFrobenius_def]
      cases o with
      | none => exact subset_adjoin k _ ⟨none, rfl⟩
      | some i =>
        have hi : x i ∈ M := subset_adjoin k _ (⟨some i, rfl⟩ : x i ∈ Set.range _)
        exact pow_mem hi _
  have := hle hc
  rwa [Subfield.mem_comap, iterateFrobenius_def] at this

omit [CharP k p] [PerfectRing k p] in
/-- **The `q`-th powers are separable over `k(x, t ^ q)`** (Volume 9, Lemma 7.4.12, part 5, of the handbook, the key step). Let `K` be separable over `k(x, t)` and let `q = p ^ n`. Then for each `a ∈ K` the power `a ^ q` is separable over `k(x, t ^ q)`. -/
theorem isSeparable_pow (h : IsSeparatingWith k x t) (n : ℕ) (a : K) :
    IsSeparable (adjoin k (Set.range (pairFamily x (t ^ p ^ n)))) (a ^ p ^ n) := by
  set N := adjoin k (Set.range (pairFamily x t))
  set M := adjoin k (Set.range (pairFamily x (t ^ p ^ n)))
  have := h.isSeparable
  let φ : N →+* M := ((iterateFrobenius K p n).comp (algebraMap N K)).codRestrict M fun c => by
    simp only [RingHom.comp_apply, iterateFrobenius_def]
    exact pow_mem_adjoin_pairFamily n c.2
  have hf : (minpoly N a).Separable := Algebra.IsSeparable.isSeparable N a
  have hcomp : (algebraMap M K).comp φ = (iterateFrobenius K p n).comp (algebraMap N K) := by
    ext c
    rfl
  have hroot : Polynomial.aeval (a ^ p ^ n) ((minpoly N a).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← iterateFrobenius_def,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact (hf.map (f := φ)).of_dvd (minpoly.dvd M _ hroot)

/-- **The field `E_n` is separable over `k(x, t ^ p ^ n)`** (Volume 9, Lemma 7.4.12, part 5, of the handbook, the claim on `E_n`, which is Lemma 6.9.1, part 5). Let `K | k(x)` be separable with `t`, and let `n ≥ 0`. Then:

* the family `(x, t ^ p ^ n)` is algebraically independent over `k`;
* the field `k(x, t ^ p ^ n)` lies in `E_n = K^{p^n}(x)`;
* each element of `E_n` is separable over `k(x, t ^ p ^ n)`.

So `E_n | k(x)` is separable with `t ^ p ^ n`. With Lemma 7.4.21 this is the first claim of Lemma 7.4.21, part 1. -/
theorem IsSeparatingWith.towerField_isSeparable (h : IsSeparatingWith k x t) (n : ℕ) :
    AlgebraicIndependent k (pairFamily x (t ^ p ^ n)) ∧
      (adjoin k (Set.range (pairFamily x (t ^ p ^ n)))).toSubfield ≤ towerField p x n ∧
      ∀ a ∈ towerField p x n,
        IsSeparable (adjoin k (Set.range (pairFamily x (t ^ p ^ n)))) a := by
  set M := adjoin k (Set.range (pairFamily x (t ^ p ^ n)))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hx, ht⟩ := AlgebraicIndependent.option_iff.1 h.algebraicIndependent
    exact AlgebraicIndependent.option_iff.2 ⟨hx, ht.pow (pow_pos hp.out.pos n)⟩
  · rw [adjoin_toSubfield]
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | ⟨o, rfl⟩)
    · obtain ⟨d, rfl⟩ := (bijective_iterateFrobenius k p n).2 c
      rw [iterateFrobenius_def, map_pow]
      exact powField_le_towerField n (pow_mem_powField n _)
    · cases o with
      | none => exact powField_le_towerField n (pow_mem_powField n t)
      | some i => exact mem_towerField n i
  · have hle : towerField p x n ≤ (separableClosure M K).toSubfield := by
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · intro b hb
        obtain ⟨c, rfl⟩ := mem_powField.1 hb
        exact mem_separableClosure_iff.2 (isSeparable_pow h n c)
      · rintro _ ⟨i, rfl⟩
        have hi : x i ∈ M := subset_adjoin k _ ⟨some i, rfl⟩
        exact mem_separableClosure_iff.2 (isSeparable_algebraMap (F := M) ⟨x i, hi⟩)
    exact fun a ha => mem_separableClosure_iff.1 (hle ha)

end Tower

end T3SeparableTower

end Singularity
