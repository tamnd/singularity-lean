/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1Perturbation

/-!
# Separability in the perturbation lemma for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). The file `Singularity/Valuation/T1Perturbation.lean` proves the hypothesis `Perturbation` of the descent (Volume 9, Lemma 4.5.18 of the handbook) from three named hypotheses. This file proves one of them, `PerturbationSeparable`, from the other two. So `Perturbation` follows from `HenselizationDense` and `MonomialBaseMaximal`.

## The setting

Let `Ω` be an algebraically closed field of characteristic `p` with a valuation subring `W`, and let `v` be the valuation of `W`. We use multiplicative notation: a smaller value means that two elements are nearer. Let `B = k(z)^h` be the henselian monomial base and let `θ` be a coordinate of `L = k(z, θ)^h` over `B`. Let `y₀ ≠ 0` with `v(y₀) ≤ v(θ - b)` for each `b ∈ B`, and let `θ' ∈ L` with `v(θ' - θ) < v(y₀)`. Put `D₀ = k(z, θ')^h`.

## Main results

* `Singularity.T1PerturbationSeparable.perturbationSeparable_holds`: `HenselizationDense p r` and `MonomialBaseMaximal p r` give `PerturbationSeparable p r`.
* `Singularity.T1PerturbationSeparable.perturbation_of_two`: `HenselizationDense p r` and `MonomialBaseMaximal p r` give `Perturbation p r`.
* `Singularity.T1PerturbationSeparable.le_valuation_sub_of_mem_sup_adjoin_pow`: the coordinate `θ` is far from `B(θ^p)`.
* `Singularity.T1PerturbationSeparable.isSeparable_of_mem_adjoin_pow`: if `x` is integral over `F` and `x ∈ F(x^p)`, then `x` is separable over `F`.
* `Singularity.T1PerturbationSeparable.isAlgebraic_adjoin_insert_of_transcendental`: the exchange property of algebraic dependence.

## The proof

The proof does not use a derivation or a completion. It uses the bound for the Taylor coefficients of `Singularity.Valuation.T1Perturbation` in place of the bound of Lemma 4.5.7.

1. The element `θ'` is transcendental over `k(z)` (as in `Singularity.T1Perturbation.perturbation_holds`), and it is algebraic over `k(z, θ)`. By the exchange property, `θ` is algebraic over `k(z, θ')`, so over `D₀`.
2. In characteristic `0` each algebraic element is separable. Let `p` be prime.
3. The distance of `θ` to `E₁ = B(θ^p)` is at least `v(y₀)`. Let `u = r(θ^p) / s(θ^p)` with `r, s ∈ B[X]`, and let `Q = X s(X^p) - r(X^p)`. Then `Q' = s(X^p)`, because the derivative of `X^p` is `0`. Each root of `Q` is algebraic over `B`, so it is at least as far from `θ` as `y₀` (the algebraic maximality of `B`). The bound for the Taylor coefficients then gives `v(Q'(θ)) v(y₀) ≤ v(Q(θ))`, that is `v(y₀) ≤ v(θ - u)`.
4. By the density of `E₁` in `M = E₁^h`, the distance of `θ` to `M` is also at least `v(y₀)`. So `θ' ∉ M`.
5. The field `M(θ)` is algebraic over the henselian field `M`, so it is henselian. It contains `k(z, θ)`, so it contains `L` and `θ'`. The extension `M(θ)/M` has degree `p`, because `θ^p ∈ M` and `θ ∉ M`. So `M(θ') = M(θ)`, and `θ ∈ M(θ')`.
6. The field `D₀(θ^p)` is henselian and contains `B(θ^p)`, so it contains `M`. It contains `θ'`. So `θ ∈ D₀(θ^p)`. Then `D₀(θ) = D₀(θ^p)`, and `θ` is separable over `D₀`: otherwise its minimal polynomial is `g(X^p)`, and `θ^p` has a smaller degree than `θ`.

This is the argument of parts (ii) and (iii) of the proof of Lemma 4.5.18 in a different form. The handbook shows `D(θ') ≠ 0` for a derivation `D` of `L` with `D(θ) = 1` and `D = 0` on `B`. Here the same bound shows directly that `θ'` is not in `M = B(θ^p)^h`, and no derivation is needed.

## What is not proved

* `HenselizationDense` and `MonomialBaseMaximal` are not proved here.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 4.5 (Lemmas 4.5.1, 4.5.6, 4.5.7 and 4.5.18). Volume 5, Corollary 4.5.6.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T1PerturbationSeparable

universe u

open T1DescentAssembly T1Perturbation

/-! ### Fields -/

section Fields

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **The exchange property.** Let `a` be transcendental over `F(s)` and algebraic over `F(s, b)`. Then `b` is algebraic over `F(s, a)`. -/
theorem isAlgebraic_adjoin_insert_of_transcendental {s : Set E} {a b : E}
    (ha : Transcendental (adjoin F s) a) (hab : IsAlgebraic (adjoin F (insert b s)) a) :
    IsAlgebraic (adjoin F (insert a s)) b := by
  have key := Matroid.mem_closure_insert (M := AlgebraicIndependent.matroid F E) (e := a) (f := b)
    (X := s) ?_ ?_
  · rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at key
    exact IntermediateField.isAlgebraic_adjoin_iff.2 key
  · rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact fun h => ha (IntermediateField.isAlgebraic_adjoin_iff.2 h)
  · rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 hab

/-- **Separability from `F(x) = F(x^p)`.** Let `F` have characteristic `p`, let `x` be integral over `F`, and let `x ∈ F(x^p)`. Then `x` is separable over `F`. If not, then the minimal polynomial of `x` is `g(X^p)`, and the degree of `x^p` is at most the degree of `g`, which is smaller. But `F(x) = F(x^p)`. -/
theorem isSeparable_of_mem_adjoin_pow (p : ℕ) [CharP F p] {x : E} (hx : IsIntegral F x)
    (hmem : x ∈ F⟮x ^ p⟯) : IsSeparable F x := by
  rcases separable_or p (minpoly.irreducible hx) with h | ⟨-, g, hg, hgf⟩
  · exact h
  exfalso
  have hg0 : aeval (x ^ p) g = 0 := by
    rw [← expand_aeval, hgf, minpoly.aeval]
  have hle : (minpoly F (x ^ p)).natDegree ≤ g.natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F _ hg0) hg.ne_zero
  have heq : F⟮x⟯ = F⟮x ^ p⟯ := le_antisymm (adjoin_simple_le_iff.2 hmem)
    (adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self F x) p))
  have h1 := adjoin.finrank hx
  have h2 := adjoin.finrank (hx.pow p)
  rw [heq, h2, ← hgf, natDegree_expand] at h1
  have hgpos : 0 < g.natDegree := hg.natDegree_pos
  have hfpos := minpoly.natDegree_pos hx
  rw [← hgf, natDegree_expand] at hfpos
  have hp1 : p ≠ 1 := CharP.char_ne_one F p
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p
    · simp at hfpos
    · exact hp1 rfl
  · nlinarith

variable {M : Type*} [Field M] [Algebra M E]

/-- **Degree `p`.** Let `E` have prime characteristic `p`, let `θ^p ∈ M`, and let `θ' ∈ M(θ)` with `θ' ∉ M`. Then `θ ∈ M(θ')`. The extension `M(θ)/M` has degree `p`, so its only subfields are `M` and `M(θ)`. -/
theorem mem_adjoin_simple_of_mem_adjoin_simple (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {θ θ' : E} (a : M) (ha : algebraMap M E a = θ ^ p) (hθ' : θ' ∈ M⟮θ⟯)
    (hθ'M : θ' ∉ (⊥ : IntermediateField M E)) : θ ∈ M⟮θ'⟯ := by
  have hθM : θ ∉ (⊥ : IntermediateField M E) := fun h => by
    rw [adjoin_simple_eq_bot_iff.2 h] at hθ'
    exact hθ'M hθ'
  have hmonic : (X ^ p - C a).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hroot : aeval θ (X ^ p - C a) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_C, ha, sub_self]
  have hint : IsIntegral M θ := ⟨X ^ p - C a, hmonic, by rwa [← aeval_def]⟩
  have hirr : Irreducible (X ^ p - C a) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hθM ?_
    have e : (algebraMap M E b - θ) ^ p = 0 := by
      rw [sub_pow_char, ← map_pow, hb, ha, sub_self]
    rw [← sub_eq_zero.1 (pow_eq_zero_iff hp.out.ne_zero |>.1 e)]
    exact IntermediateField.algebraMap_mem _ b
  have hmin : minpoly M θ = X ^ p - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  have hfin : Module.finrank M M⟮θ⟯ = p := by
    rw [adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  have : FiniteDimensional M M⟮θ⟯ := adjoin.finiteDimensional hint
  have hle : M⟮θ'⟯ ≤ M⟮θ⟯ := adjoin_simple_le_iff.2 hθ'
  have hdvd : Module.finrank M M⟮θ'⟯ ∣ p :=
    hfin ▸ Dvd.intro _ (finrank_bot_mul_relfinrank hle)
  rcases (Nat.dvd_prime hp.out).1 hdvd with h1 | hpf
  · exact absurd (adjoin_simple_eq_bot_iff.1 (finrank_eq_one_iff.1 h1)) hθ'M
  · rw [eq_of_le_of_finrank_eq hle (hpf.trans hfin.symm)]
    exact mem_adjoin_simple_self M θ

end Fields

/-! ### The distance to `B(θ^p)` -/

section Distance

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω}

/-- **The coordinate is far from `B(θ^p)`.** Let `Ω` have characteristic `p`, and let each element `α` algebraic over `B` have `v(y₀) ≤ v(θ - α)`. Then `v(y₀) ≤ v(θ - u)` for each `u ∈ B(θ^p)`. Let `u = r(θ^p) / s(θ^p)` and `Q = X s(X^p) - r(X^p)`. Then `Q' = s(X^p)`, and the bound for the Taylor coefficients gives `v(s(θ^p)) v(y₀) ≤ v(Q(θ))`. -/
theorem le_valuation_sub_of_mem_sup_adjoin_pow (p : ℕ) [CharP Ω p] {B : IntermediateField k Ω}
    {θ y₀ : Ω} (hρ : ∀ α : Ω, IsAlgebraic B α → W.valuation y₀ ≤ W.valuation (θ - α))
    {u : Ω} (hu : u ∈ B ⊔ k⟮θ ^ p⟯) : W.valuation y₀ ≤ W.valuation (θ - u) := by
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars, mem_adjoin_simple_iff] at hu
  obtain ⟨r, s, rfl⟩ := hu
  set Q : B[X] := X * expand B p s - expand B p r with hQ
  have hb := valuation_hasseDeriv_mul_pow_le_of_isAlgebraic (W := W) θ hρ Q 1
  have hQθ : (Q.map (algebraMap B Ω)).eval θ = θ * aeval (θ ^ p) s - aeval (θ ^ p) r := by
    rw [eval_map_algebraMap, hQ, map_sub, map_mul, aeval_X, expand_aeval, expand_aeval]
  have hQ'θ : (hasseDeriv 1 (Q.map (algebraMap B Ω))).eval θ = aeval (θ ^ p) s := by
    rw [hasseDeriv_one, derivative_map, eval_map_algebraMap, hQ, derivative_sub, derivative_mul,
      derivative_X, derivative_expand, derivative_expand]
    simp only [one_mul, expand_aeval, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero, sub_zero]
  rw [hQθ, hQ'θ, pow_one] at hb
  by_cases hs : aeval (θ ^ p) s = 0
  · rw [hs, div_zero, sub_zero]
    simpa using hρ 0 isAlgebraic_zero
  · have e : θ - aeval (θ ^ p) r / aeval (θ ^ p) s =
        (θ * aeval (θ ^ p) s - aeval (θ ^ p) r) / aeval (θ ^ p) s := by
      field_simp
    have hv : W.valuation (aeval (θ ^ p) s) ≠ 0 := (Valuation.ne_zero_iff _).2 hs
    rw [e, map_div₀, le_div_iff₀ (zero_lt_iff.2 hv), mul_comm]
    exact hb

omit [IsAlgClosed Ω] in
/-- **The density.** Let `v(y₀) ≤ v(θ - c)` for each `c ∈ E₁`, and let `E₁` be dense in `E₁^h`. Then `v(y₀) ≤ v(θ - u)` for each `u ∈ E₁^h`. -/
theorem le_valuation_sub_of_mem_henselization {E₁ : IntermediateField k Ω} {θ y₀ : Ω}
    (hfar : ∀ c ∈ E₁, W.valuation y₀ ≤ W.valuation (θ - c))
    (hdense : ∀ u ∈ henselization W.valuation E₁,
      ∃ c ∈ E₁, W.valuation (u - c) < W.valuation y₀)
    {u : Ω} (hu : u ∈ henselization W.valuation E₁) : W.valuation y₀ ≤ W.valuation (θ - u) := by
  obtain ⟨c, hc, hlt⟩ := hdense u hu
  by_contra h
  push Not at h
  have h1 := hfar c hc
  have e : θ - c = (θ - u) + (u - c) := by ring
  rw [e] at h1
  exact absurd ((Valuation.map_add _ _ _).trans_lt (max_lt h hlt)) (not_lt.2 h1)

end Distance

/-! ### The main results -/

section Main

variable {p r : ℕ}

/-- **Separability in the perturbation lemma** (Volume 9, Lemma 4.5.18, parts (ii) and (iii) of the handbook). The density of Lemma 4.5.1 and the algebraic maximality of the henselian monomial base give `PerturbationSeparable p r`. -/
theorem perturbationSeparable_holds (hD : HenselizationDense.{u} p r)
    (hM : MonomialBaseMaximal.{u} p r) : PerturbationSeparable.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ θ' y₀ hfree h hθ'L hy₀ hdist hclose
  classical
  set B := henselization W.valuation (adjoin k (Set.range z)) with hB
  set D := henselization W.valuation (adjoin k (insert θ' (Set.range z))) with hDdef
  have hDh := isHenselizationIn_henselization W.valuation (adjoin k (insert θ' (Set.range z)))
  have hzind : AlgebraicIndependent k z :=
    (AlgebraicIndependent.option_iff.1 h.algebraicIndependent).1
  have hBmax := hM k K Ω V W hS z hzind hfree
  -- The transcendence of `θ'` over `k(z)`.
  have htr : Transcendental (adjoin k (Set.range z)) θ' := by
    intro halg
    obtain ⟨a, ha, hle⟩ := IsCoordinate.exists_le hBmax h
      (isAlgebraic_of_le (isHenselizationIn_henselization W.valuation _).le halg)
    have h1 := hdist a ha
    have hc' : W.valuation (θ - θ') < W.valuation y₀ := by
      rw [Valuation.map_sub_swap]
      exact hclose
    exact lt_irrefl _ (h1.trans_lt (hle.trans_lt hc'))
  -- `θ'` is algebraic over `k(z, θ)`, so `θ` is algebraic over `D₀`.
  have hθ'alg : IsAlgebraic (adjoin k (insert θ (Set.range z))) θ' := by
    have hmem : θ' ∈ henselizationOver (F := adjoin k (insert θ (Set.range z)))
        W.valuation.valuationSubring := by
      have := h.henselization_eq ▸ hθ'L
      exact this
    exact (mem_separableClosure_iff.1
      (henselizationOver_le_separableClosure _ hmem)).isIntegral.isAlgebraic
  have hθalg : IsAlgebraic D θ :=
    isAlgebraic_of_le hDh.le (isAlgebraic_adjoin_insert_of_transcendental htr hθ'alg)
  have hint : IsIntegral D θ := hθalg.isIntegral
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  swap
  · -- Characteristic `0`.
    have : CharZero k := CharP.charP_to_charZero k
    have : CharZero D := charZero_of_injective_algebraMap (algebraMap k D).injective
    exact (minpoly.irreducible hint).separable
  -- Characteristic `p`.
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP D p := charP_of_injective_algebraMap (algebraMap k D).injective p
  refine isSeparable_of_mem_adjoin_pow p hint ?_
  set E₁ : IntermediateField k Ω := B ⊔ k⟮θ ^ p⟯ with hE₁
  set M := henselization W.valuation E₁ with hMdef
  have hMh := isHenselizationIn_henselization W.valuation E₁
  -- The distance of `θ` to `M` is at least `v(y₀)`.
  have hρ : ∀ α : Ω, IsAlgebraic B α → W.valuation y₀ ≤ W.valuation (θ - α) := fun α hα => by
    obtain ⟨a, ha, hle⟩ := IsCoordinate.exists_le hBmax h hα
    exact (hdist a ha).trans hle
  have hfar : ∀ u ∈ M, W.valuation y₀ ≤ W.valuation (θ - u) := fun u hu =>
    le_valuation_sub_of_mem_henselization
      (fun c hc => le_valuation_sub_of_mem_sup_adjoin_pow p hρ hc)
      (fun u hu => hD k K Ω V W hS E₁ u y₀ hu hy₀) hu
  have hθ'M : θ' ∉ M := fun hm => by
    have h1 := hfar θ' hm
    rw [Valuation.map_sub_swap] at h1
    exact absurd hclose (not_lt.2 h1)
  have hθpM : θ ^ p ∈ M :=
    hMh.le ((le_sup_right : k⟮θ ^ p⟯ ≤ E₁) (mem_adjoin_simple_self k (θ ^ p)))
  have hBM : B ≤ M := le_sup_left.trans hMh.le
  -- `M(θ)` is henselian, so it contains `L` and `θ'`.
  have hθalgM : IsAlgebraic M θ :=
    isAlgebraic_of_aeval_eq_mem (X ^ p : k[X]) (by rw [natDegree_X_pow]; exact hp.pos) hθpM
      (by rw [aeval_X_pow])
  have hH : IsHenselianIn W.valuation (M ⊔ k⟮θ⟯) :=
    isHenselianIn_sup_adjoin W.valuation hMh.isHenselianIn hθalgM
  have hLH : L ≤ M ⊔ k⟮θ⟯ := by
    rw [← h.henselization_eq]
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _ hH ?_
    rw [adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact (le_sup_right : k⟮x⟯ ≤ M ⊔ k⟮x⟯) (mem_adjoin_simple_self k x)
    · exact (le_sup_left : M ≤ M ⊔ k⟮θ⟯)
        (hBM ((isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ ⟨i, rfl⟩)))
  have hθ'Mθ : θ' ∈ M⟮θ⟯ := by
    have h1 := hLH hθ'L
    rwa [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
  -- The degree `p` gives `θ ∈ M(θ')`.
  have hθMθ' : θ ∈ M⟮θ'⟯ := by
    refine mem_adjoin_simple_of_mem_adjoin_simple p ⟨θ ^ p, hθpM⟩ rfl hθ'Mθ fun hb => hθ'M ?_
    obtain ⟨m, hm⟩ := mem_bot.1 hb
    rw [← hm]
    exact m.2
  -- `D₀(θ^p)` is henselian, so it contains `M`.
  have hH' : IsHenselianIn W.valuation (D ⊔ k⟮θ ^ p⟯) :=
    isHenselianIn_sup_adjoin W.valuation hDh.isHenselianIn (hθalg.pow p)
  have hBD : B ≤ D := (isHenselizationIn_henselization W.valuation _).mono
    (adjoin.mono k _ _ (Set.subset_insert _ _)) hDh
  have hMD : M ≤ D ⊔ k⟮θ ^ p⟯ := hMh.le_of_isHenselianIn _ hH' (sup_le_sup_right hBD _)
  have hθ'D : θ' ∈ D := hDh.le (subset_adjoin k _ (Set.mem_insert θ' _))
  have h1 : θ ∈ M ⊔ k⟮θ'⟯ := by
    rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars]
    exact hθMθ'
  have h2 : M ⊔ k⟮θ'⟯ ≤ D ⊔ k⟮θ ^ p⟯ :=
    sup_le hMD (adjoin_simple_le_iff.2 ((le_sup_left : D ≤ D ⊔ k⟮θ ^ p⟯) hθ'D))
  have h3 := h2 h1
  rwa [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h3

/-- **Perturbation** (Volume 9, Lemma 4.5.18 of the handbook). The density of Lemma 4.5.1 and the algebraic maximality of the henselian monomial base give `Perturbation p r`. -/
theorem perturbation_of_two (hD : HenselizationDense.{u} p r)
    (hM : MonomialBaseMaximal.{u} p r) : Perturbation.{u} p r :=
  perturbation_holds hD hM (perturbationSeparable_holds hD hM)

end Main

end T1PerturbationSeparable

end Singularity
