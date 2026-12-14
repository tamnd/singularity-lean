/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.T1DefectStep
import Singularity.Valuation.T1MonomialPBasis

/-!
# The dominance at a value from kernel 13

This file is part of the Lean proof of Target T1 (milestone S10). It reduces the hypothesis `Singularity.T1DefectStep.DominanceAtValue` of `Singularity.Valuation.T1DefectStep` (Volume 9, Theorem 4.4.4 of the handbook, in the form of kernel 13) to six named hypotheses. It feeds kernel 13 (`Singularity.exists_dominantIndex_one_of_descent_of_radical_of_artinSchreierRep`) and proves all the other inputs of the kernel.

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Let the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` be the value of `y₀ ∈ B`. Let `g₀ ∈ B[X]` and `s₀ ∈ L` with `g₀(θ₀) = ℘(θ) - ℘(s₀)`. Put `n = deg g₀ + 1`, choose `y_i` with `y_i ^ (p ^ n) = z_i`, and put `K_E = B(y)` and `F = L(θ, y)`. The kernel is used with `K = B`, `N = L`, `M = F`, `E = K_E`, `t = θ₀` and `z = ℘(θ)`. Its field `Ω` is `F` again.

## Main definitions

* `BaseValues p r` (H1): each nonzero element of `B` has the value of a Laurent monomial in `z`.
* `TranscendentalLimit p r` (H2): `θ₀` is a limit of a pseudo Cauchy sequence in `B` of transcendental type.
* `PolynomialRepresentative p r` (H3): there are `s ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`.
* `TieValue p r` (H4): the value of a tie is the `p`-th power of a value of `B` (Theorem 4.4.2).
* `RootFieldMaximal p r` (H5): the field `K_E = B(y)` is algebraically maximal in `Ω` (Theorem 4.2.5 for the monomials `y`).
* `ArchimedeanValues p r` (H6): the value group of `W` is archimedean.
* `radicalGrading`: the grading of `F = L(θ, y)` by the monomials `y ^ a`.

## Main results

* `exists_dominantIndex_one_of_radical_of_isGLB`: kernel 13 with the inputs `hTE`, `hℓE` and `hℓglb` replaced by the greatest lower bound over `K`.
* `isValueGrading_radicalGrading`: the radical grading is a value grading.
* `gradedPBasis_henselization`, `gradedPBasis_radical`: the graded `p`-bases of `B` and of `K_E`.
* `artinSchreier_ne_of_isAlgebraicallyMaximalIn`: Lemma 4.2.30 (1) over `K_E` from the algebraic maximality of `K_E`.
* `one_le_valuation_of_not_mem_add`: Lemma 4.2.30 (2) from Lemma 4.2.30 (1), by Hensel's lemma (Lemma 4.2.19).
* `exists_isLinearlyDominant_of_data`: the conclusion of `DominanceAtValue` for one instance, from the data of H1 to H6 for this instance.
* `dominanceAtValue_of_hypotheses`: H1 to H6 imply `DominanceAtValue p r`.

## The proof

The inputs of kernel 13 come from these sources.

* `hB`: the monomials `z ^ a` with `a ∈ {0, ..., p - 1} ^ r` are a graded `p`-basis of `B`. The field `B` is separable over `k(z)`, because the henselization lies in the separable closure. So `Singularity.existsUnique_sum_pow_mul_monomial_of_algebraicIndependent` gives the spanning. H1 and the free values give the grading (`gradedPBasis_henselization`).
* `hL`: `L/B` is immediate, from `IsCoordinate`.
* `hV`, `hV0`, `hyV`, `hθ₁0`: the radical grading of `F`. Each element of `F` has its `p ^ n`-th power in `L(θ)` (`pow_mem_of_mem_sup`). So by H1 and the defect step, each nonzero element of `F` has the value of a Laurent monomial in `y`. The values of `y` are free, so the monomials `y ^ a` with `a ∈ {0, ..., p ^ n - 1} ^ r` have values in different classes (`valuation_mul_prod_ne`).
* `hT`: H2, restricted to `F`.
* `hglb`, `hval`: the hypothesis of `DominanceAtValue`, restricted to `F`.
* `hA36N`, `hA36`: Lemma 4.2.30 (1) over `K_E` and Hensel's lemma in the henselian field `L(y)`, which is algebraic over `L` (`one_le_valuation_of_not_mem_add`). Lemma 4.2.30 (1) says that `℘(θ) ∉ K_E + ℘(L(y))`. It comes from H5 (`artinSchreier_ne_of_isAlgebraicallyMaximalIn`). If `℘(θ) = e + ℘(x)`, then `K_E(θ - x)` is an algebraic immediate extension of `K_E` inside `F`, so `θ - x ∈ K_E` and `θ ∈ L(y)`. But `θ ^ (p ^ n) ∈ L` and `θ ^ (p ^ n) - θ ∈ L`, so `θ ∈ L` (`mem_of_mem_sup_of_artinSchreier`). This is false for a defect step.
* `htie`: H4, with the comparison of the endpoint weights in `F` and in `Ω` (`endpointWeight_le_iff`).
* `hx`, `hy`, `hEK`, `hdeg`: the roots. The `p ^ n`-th power of each element of `K_E` lies in `B`.
* `hBE`: the monomials `y ^ a` with `a ∈ {0, ..., p - 1} ^ r` are a graded `p`-basis of `K_E`. Each element of `K_E` is a sum `∑ b_a y ^ a` with `b_a ∈ B`, and each `b_a` is a `p ^ n`-th power in `K_E` (`gradedPBasis_radical`).
* `hLE`: `F/K_E` is immediate. The values come from the radical grading. For the residues, let `w(e) = 1`. Then `e ^ (p ^ n) ∈ L(θ)` has the residue of some `b ∈ B`, and `b = d ^ (p ^ n)` with `d ∈ K_E`. So `w((e - d) ^ (p ^ n)) < 1`.
* `hMΩ`, `hVΩ`, `hVVΩ`: the field `Ω` of the kernel is `F`, so these are trivial.
* `hfRep`, `hdegf`, `hθ₁`: H3, with `f = g₀`, `θ₁ = θ - s₀` and `deg g₀ < n < p ^ (n + 1)`.
* `MulArchimedean`: H6, restricted to `F`.

The conclusion of the kernel is a representative `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s) = ℘(θ - s)` and strict linear dominance for the restriction of `W` to `F`. The values of `F` are the values of `W`, so this is the conclusion of `DominanceAtValue`.

## What is not proved

* H1 to H6 are hypotheses. H1 is Lemma 4.3.5 and Lemma 4.2.18 (the henselization is immediate over `k(z)`). H2 is Lemma A2 with the theorem of Kaplansky (Theorem 4.2.6). H3 is Lemma 4.2.29 with Lemma 4.2.19. H4 is Theorem 4.4.2. H5 is Theorem 4.2.5 of Kuhlmann [Kuh10] for the monomials `y`: the field `K_E = k(y)^h` is algebraically maximal. H6 holds because the valuation of `K` has rank `1` and `Ω/K` is algebraic.
* `DominanceOffValue` is not treated here.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.4, Theorem 4.4.2, Lemma 4.3.5, Lemmas 4.2.18, 4.2.19, 4.2.29 and 4.2.30, Theorems 4.2.5 and 4.2.6.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010).
-/

open Polynomial IntermediateField Finset

namespace Singularity.T1DominanceAtValue

open T1DescentAssembly T1DefectStep

universe u

/-! ### The Frobenius and the pseudo Cauchy sequence over `K_E` -/

section Frobenius

variable {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra E F] [Algebra K F]
  [IsScalarTower K E F] {W : ValuationSubring F} {c : ℕ → K} {t : F} {p n : ℕ} [Fact p.Prime]
  [CharP K p]

/-- **A power of a polynomial over `E`.** Let each `e ∈ E` have `e ^ (p ^ n) ∈ K`. Then for each `P ∈ E[X]` there is `Q ∈ K[X]` with `P(a) ^ (p ^ n) = Q(a)` for each `a ∈ K`. -/
theorem exists_eval_pow_eq (hEK : ∀ e : E, ∃ b : K, e ^ p ^ n = algebraMap K E b) (P : E[X]) :
    ∃ Q : K[X], ∀ a : K, (P.eval (algebraMap K E a)) ^ p ^ n = algebraMap K E (Q.eval a) := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  choose b hb using hEK
  refine ⟨∑ i ∈ P.support, C (b (P.coeff i)) * X ^ (i * p ^ n), fun a => ?_⟩
  rw [eval_eq_sum, sum_def, sum_pow_char_pow, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, hb, ← pow_mul]
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]

/-- **The pseudo Cauchy sequence over `K_E` (`hTE` of kernel 13).** Let `c` be a pseudo Cauchy sequence in `K` of transcendental type with the limit `t`, and let each `e ∈ E` have `e ^ (p ^ n) ∈ K`. Then `c` is of transcendental type as a sequence in `E`. The value of `P(c m)` for `P ∈ E[X]` is a root of the value of `Q(c m)` for a polynomial `Q` over `K`. -/
theorem isTranscendentalPseudoLimit_map_of_pow_eq (hT : IsTranscendentalPseudoLimit W c t)
    (hEK : ∀ e : E, ∃ b : K, e ^ p ^ n = algebraMap K E b) :
    IsTranscendentalPseudoLimit W (fun m => algebraMap K E (c m)) t := by
  have hc : (fun m => algebraMap E F (algebraMap K E (c m))) = fun m => algebraMap K F (c m) :=
    funext fun m => (IsScalarTower.algebraMap_apply K E F (c m)).symm
  refine ⟨?_, ?_, fun P => ?_⟩
  · rw [hc]
    exact hT.pseudoCauchy
  · rw [hc]
    exact hT.pseudoLimit
  · obtain ⟨Q, hQ⟩ := exists_eval_pow_eq hEK P
    obtain ⟨N, hN⟩ := hT.transcendentalType Q
    refine ⟨N, fun m hm => ?_⟩
    have hp : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
    refine (pow_left_inj₀ zero_le zero_le hp).1 ?_
    rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, hQ, hQ, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact hN m hm

end Frobenius

/-! ### Restriction to a subfield -/

section Comap

variable {K M Ω : Type*} [Field K] [Field M] [Field Ω] [Algebra K M] [Algebra M Ω] [Algebra K Ω]
  [IsScalarTower K M Ω] {W : ValuationSubring Ω}

/-- **A transcendental pseudo limit in a subfield.** If `c` has the limit `t` for `W`, then `c` has the limit `t` for the restriction of `W` to a subfield `M` that contains `t`. -/
theorem isTranscendentalPseudoLimit_comap {c : ℕ → K} {t : M}
    (hT : IsTranscendentalPseudoLimit W c (algebraMap M Ω t)) :
    IsTranscendentalPseudoLimit (W.comap (algebraMap M Ω)) c t := by
  refine ⟨fun ρ σ τ h₁ h₂ => ?_, fun ρ σ h => ?_, fun f => ?_⟩
  · rw [valuation_lt_iff_of_comap_eq rfl]
    simp only [map_sub, ← IsScalarTower.algebraMap_apply]
    exact hT.pseudoCauchy ρ σ τ h₁ h₂
  · rw [valuation_eq_iff_of_comap_eq rfl]
    simp only [map_sub, ← IsScalarTower.algebraMap_apply]
    exact hT.pseudoLimit ρ σ h
  · obtain ⟨N, hN⟩ := hT.transcendentalType f
    refine ⟨N, fun n hn => ?_⟩
    rw [valuation_eq_iff_of_comap_eq rfl]
    simp only [← IsScalarTower.algebraMap_apply]
    exact hN n hn

omit [Algebra K M] [Algebra K Ω] [IsScalarTower K M Ω] in
/-- **An archimedean value group goes down to a subfield.** -/
theorem mulArchimedean_comap [MulArchimedean W.ValueGroup] :
    MulArchimedean (W.comap (algebraMap M Ω)).ValueGroup := by
  refine ⟨fun x y hy => ?_⟩
  obtain ⟨a, rfl⟩ := (W.comap (algebraMap M Ω)).valuation_surjective x
  obtain ⟨b, rfl⟩ := (W.comap (algebraMap M Ω)).valuation_surjective y
  have hy' : 1 < W.valuation (algebraMap M Ω b) := by
    have h := (valuation_lt_iff_of_comap_eq (A := W) rfl 1 b).1 (by rwa [map_one])
    rwa [map_one, map_one] at h
  obtain ⟨n, hn⟩ := MulArchimedean.arch (W.valuation (algebraMap M Ω a)) hy'
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact (valuation_le_iff_of_comap_eq rfl a (b ^ n)).2 (by rwa [map_pow, map_pow])

end Comap

/-! ### The value grading -/

section Grading

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **The value of a graded sum.** Let the terms `f a` have the degrees `deg a`, with `deg` injective. Then the value of each term is at most the value of the sum. -/
theorem valuation_le_sum_of_grading {M G κ : Type*} [Field M] [Zero G] {w : Valuation M Γ₀}
    {V : G → AddSubmonoid M} (hV : IsValueGrading w V) {deg : κ → G}
    (hdeg : Function.Injective deg) {s : Finset κ} {f : κ → M} (hf : ∀ a ∈ s, f a ∈ V (deg a))
    {a : κ} (ha : a ∈ s) : w (f a) ≤ w (∑ b ∈ s, f b) := by
  rw [valuation_sum_eq_sup' w ⟨a, ha⟩ fun i hi j hj h h0 => ?_]
  · exact le_sup' (fun b => w (f b)) ha
  · by_contra hij
    exact hV.valuation_ne (hdeg.ne hij) (hf i hi) (hf j hj)
      (fun h' => h0 (by rw [h', map_zero])) (fun h' => h0 (by rw [h, h', map_zero])) h

variable {K N M E G σ : Type*} [Field K] [Field N] [Field M] [Field E] [Algebra K N] [Algebra N M]
  [Algebra K M] [IsScalarTower K N M] [Algebra K E] [Algebra E M] [IsScalarTower K E M] [Zero G]
  [Fintype σ] [DecidableEq σ]

/-- **The distance to `K_E` from the distance to `K` (`hℓE` of kernel 13).** Let `M` have a value grading with `N` in the degree `0` and with `y ^ a` in the degree `deg a`, where `deg` is injective. Let each `e ∈ E` be a sum `∑_a b_a y ^ a` with `b_a ∈ K`. If `ℓ ≤ w(t - a)` for each `a ∈ K`, then `ℓ ≤ w(t - e)` for each `e ∈ E`. Write `t - e = (t - b_0) - ∑_{a ≠ 0} b_a y ^ a`. The terms have different degrees, so the value of the sum is at least the value `w(t - b_0) ≥ ℓ`. -/
theorem le_valuation_sub_of_grading {w : Valuation M Γ₀} {V : G → AddSubmonoid M}
    (hV : IsValueGrading w V) (hV0 : ∀ y : N, algebraMap N M y ∈ V 0) {q : ℕ} [NeZero q]
    {y : σ → E} {deg : (σ → Fin q) → G} (hdeg : Function.Injective deg)
    (hyV : ∀ a, algebraMap E M (∏ i, y i ^ (a i : ℕ)) ∈ V (deg a))
    (hspan : ∀ e : E, ∃ b : (σ → Fin q) → K, ∑ a, algebraMap K E (b a) * ∏ i, y i ^ (a i : ℕ) = e)
    {t : N} {ℓ : Γ₀} (hℓ : ∀ a : K, ℓ ≤ w (algebraMap N M t - algebraMap K M a)) (e : E) :
    ℓ ≤ w (algebraMap N M t - algebraMap E M e) := by
  obtain ⟨b, rfl⟩ := hspan e
  have hdeg0 : deg 0 = 0 := by
    by_contra h
    have h1 := hyV 0
    simp only [Pi.zero_apply, Fin.val_zero, pow_zero, prod_const_one, map_one] at h1
    exact hV.valuation_ne h h1 hV.one_mem one_ne_zero one_ne_zero rfl
  have hK0 : ∀ c : K, algebraMap K M c ∈ V 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply K N M]
    exact hV0 _
  set T0 := algebraMap N M (t - algebraMap K N (b 0)) with hT0
  set g : (σ → Fin q) → M :=
    fun a => algebraMap E M (algebraMap K E (-b a) * ∏ i, y i ^ (a i : ℕ)) with hg
  have hsum : algebraMap N M t - algebraMap E M (∑ a, algebraMap K E (b a) * ∏ i, y i ^ (a i : ℕ)) =
      ∑ a, Function.update g 0 T0 a := by
    rw [Finset.sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase _ _ (mem_univ (0 : σ → Fin q))]
    simp only [hg, hT0, Pi.zero_apply, Fin.val_zero, pow_zero, prod_const_one, mul_one, map_add,
      map_sum, map_sub, map_neg, map_mul, neg_mul, sum_neg_distrib, ← IsScalarTower.algebraMap_apply]
    abel
  rw [hsum]
  have hle : ℓ ≤ w T0 := by
    rw [hT0, map_sub, ← IsScalarTower.algebraMap_apply]
    exact hℓ (b 0)
  refine hle.trans ?_
  have h := valuation_le_sum_of_grading hV hdeg (s := univ) (f := Function.update g 0 T0)
    (fun a _ => ?_) (mem_univ 0)
  · rwa [Function.update_self] at h
  · by_cases ha : a = 0
    · subst ha
      rw [Function.update_self, hdeg0]
      exact hV0 _
    · simp only [Function.update_of_ne ha, hg, map_mul]
      refine hV.mul_mem ?_ (hyV a)
      rw [← IsScalarTower.algebraMap_apply]
      exact hK0 _

end Grading

/-! ### Kernel 13 with the distance to `K` -/

section Kernel

variable {K N M G ι : Type*} [Field K] [Field N] [Field M] [Algebra K N] [Algebra N M]
  [Algebra K M] [IsScalarTower K N M] [Zero G] [Fintype ι] {W : ValuationSubring M}
  {v : Valuation K W.ValueGroup} {wN : Valuation N W.ValueGroup} {c : ℕ → K} {t : N}
  {ℓ : W.ValueGroup} {p : ℕ} [Fact p.Prime] [CharP K p] {x : ι → K}

/-- **Kernel 13 with the distance to `K`.** This is `Singularity.exists_dominantIndex_one_of_descent_of_radical_of_artinSchreierRep` with the hypotheses `hTE`, `hℓE` and `hℓglb` replaced by the greatest lower bound `hglb` over `K`. The pseudo Cauchy sequence goes up to `K_E` by `isTranscendentalPseudoLimit_map_of_pow_eq`. The bound over `K_E` comes from the value grading (`le_valuation_sub_of_grading`), with the box sums of the graded `p`-basis. The greatest lower bound over `K_E` is at most the one over `K`, since `K ⊆ K_E`. -/
theorem exists_dominantIndex_one_of_radical_of_isGLB {E Ω ιE σ : Type*}
    [Field E] [Field Ω] [Algebra K E] [Algebra E M] [IsScalarTower K E M] [Algebra M Ω]
    [Algebra E Ω] [IsScalarTower E M Ω] [Fintype ιE] [Fintype σ] [DecidableEq σ]
    [MulArchimedean W.ValueGroup] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v wN) (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    {V : G → AddSubmonoid M} (hV : IsValueGrading W.valuation V)
    (hV0 : ∀ y : N, algebraMap N M y ∈ V 0)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (algebraMap N M t - algebraMap K M a)) ℓ)
    {z : N} (hA36N : ∀ s : N, ∀ e : E,
      1 ≤ W.valuation (algebraMap N M (z - (s ^ p - s)) - algebraMap E M e))
    (hval : ∃ y₀ : K, v y₀ = ℓ)
    (htie : ∀ f₀ ∈ artinSchreierRep K p t z, ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN t ℓ f₀ j ≤ endpointWeight wN t ℓ f₀ 1) →
      endpointWeight wN t ℓ f₀ J = endpointWeight wN t ℓ f₀ 1 →
      ∃ y ∈ V 0, wN ((hasseDeriv J f₀).eval t) = W.valuation y ^ p)
    {nE : ℕ} {u : σ → K} (hx : ∀ i, ∃ d : σ → ℕ, x i = ∏ j, u j ^ d j) {y : σ → E}
    (hy : ∀ i, y i ^ p ^ nE = algebraMap K E (u i))
    (hEK : ∀ e : E, ∃ b : K, e ^ p ^ nE = algebraMap K E b)
    {deg : (σ → Fin (p ^ nE)) → G} (hdeg : Function.Injective deg)
    (hyV : ∀ a, algebraMap E M (∏ i, y i ^ (a i : ℕ)) ∈ V (deg a))
    {vE : Valuation E W.ValueGroup} {wΩ : Valuation Ω W.ValueGroup} {xE : ιE → E}
    (hBE : GradedPBasis vE p xE) (hLE : ImmediateOver vE wΩ)
    (hMΩ : ∀ y : M, wΩ (algebraMap M Ω y) = W.valuation y) {VΩ : G → AddSubmonoid Ω}
    (hVΩ : IsValueGrading wΩ VΩ) (hVVΩ : ∀ a, ∀ y ∈ V a, algebraMap M Ω y ∈ VΩ a)
    {f : N[X]} (hfRep : f ∈ artinSchreierRep K p t z) (hdegf : f.natDegree < p ^ (nE + 1))
    {θ₁ : Ω} (hθ₁0 : θ₁ ∈ VΩ 0)
    (hθ₁ : θ₁ ^ p - θ₁ = algebraMap M Ω (algebraMap N M (f.eval t)))
    (hA36 : ∀ P : E[X], ∀ b : E, 1 ≤ W.valuation (algebraMap N M (f.eval t) -
      (aeval (algebraMap N M t) P ^ p - aeval (algebraMap N M t) P) - algebraMap E M b)) :
    ∃ g ∈ artinSchreierRep K p t z, IsLinearlyDominant wN t ℓ g ∧
      1 ≤ endpointWeight wN t ℓ g 1 := by
  have : NeZero (p ^ nE) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hspan := exists_sum_algebraMap_mul_prod hy hEK (isBoxSum_of_gradedPBasis hB hx nE)
  have hℓE : ∀ e : E, ℓ ≤ W.valuation (algebraMap N M t - algebraMap E M e) :=
    le_valuation_sub_of_grading hV hV0 hdeg hyV hspan fun a => hglb.1 ⟨a, rfl⟩
  have hℓglb : ∀ ℓ' : W.ValueGroup,
      (∀ e : E, ℓ' ≤ W.valuation (algebraMap N M t - algebraMap E M e)) → ℓ' ≤ ℓ := by
    refine fun ℓ' h => hglb.2 ?_
    rintro _ ⟨a, rfl⟩
    have h' := h (algebraMap K E a)
    rwa [← IsScalarTower.algebraMap_apply] at h'
  exact exists_dominantIndex_one_of_descent_of_radical_of_artinSchreierRep hB hL hNM hV hV0 hT hℓ0
    (isTranscendentalPseudoLimit_map_of_pow_eq hT hEK) hℓE hℓglb hA36N hval htie hx hy hEK hdeg hyV hBE hLE hMΩ hVΩ hVVΩ
    hfRep hdegf hθ₁0 hθ₁ hA36

end Kernel

/-! ### Monomials with free values -/

section Monomial

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω} {r : ℕ} {z : Fin r → Ω}

/-- **Free values separate the Laurent monomials.** If the values of `z` are free, then two Laurent monomials in `z` with the same value have the same exponent. -/
theorem laurentMonomial_eq_of_valuation_eq (hz : HasFreeValues W z) (hz0 : ∀ i, z i ≠ 0)
    {a b : Fin r → ℤ} (h : W.valuation (laurentMonomial z a) = W.valuation (laurentMonomial z b)) :
    a = b := by
  have h1 : W.valuation (laurentMonomial z (a - b)) = 1 := by
    rw [laurentMonomial_sub hz0, map_div₀, h,
      div_self ((Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero hz0 b))]
  exact sub_eq_zero.1 (hz _ h1)

/-- **The roots have free values.** If `y_i ^ q = z_i` and the values of `z` are free, then the values of `y` are free. -/
theorem hasFreeValues_of_pow_eq_self (hz : HasFreeValues W z) {q : ℕ} {y : Fin r → Ω}
    (hy : ∀ i, y i ^ q = z i) : HasFreeValues W y := fun a ha => by
  have e := laurentMonomial_pow_eq (RingHom.id Ω) hy a
  rw [RingHom.id_apply] at e
  exact hz a (by rw [← e, map_pow, ha, one_pow])

/-- A product of powers is a Laurent monomial. -/
theorem prod_pow_eq_laurentMonomial (y : Fin r → Ω) (a : Fin r → ℕ) :
    ∏ i, y i ^ a i = laurentMonomial y fun i => (a i : ℤ) := by
  simp only [laurentMonomial, zpow_natCast]

/-- The power of a Laurent monomial is a Laurent monomial. -/
theorem laurentMonomial_pow (y : Fin r → Ω) (m : Fin r → ℤ) (q : ℕ) :
    laurentMonomial y m ^ q = laurentMonomial y fun i => q * m i := by
  rw [laurentMonomial, laurentMonomial, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

/-- The remainder modulo `q` determines an element of `Fin q`. -/
theorem fin_eq_of_mul_add_eq {q : ℕ} {a b : Fin q} {m m' : ℤ}
    (h : (q : ℤ) * m + (a : ℕ) = q * m' + (b : ℕ)) : a = b := by
  have ha := a.isLt
  have hb := b.isLt
  have h1 : (((a : ℕ) : ℤ) + q * m) % q = (((b : ℕ) : ℤ) + q * m') % q := by
    rw [add_comm ((a : ℕ) : ℤ), add_comm ((b : ℕ) : ℤ), h]
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega)
    (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
  exact Fin.ext (by omega)

/-- **The values of the radical monomials.** Let `y_i ^ q = z_i`, with free values. Let `c` and `c'` have the values of Laurent monomials in `z`. If `a ≠ b` in `{0, ..., q - 1} ^ r`, then `c y ^ a` and `c' y ^ b` have different values. The value of `c y ^ a` is the value of `y ^ (q m + a)`, and the exponents differ modulo `q`. -/
theorem valuation_mul_prod_ne (hz : HasFreeValues W z) (hz0 : ∀ i, z i ≠ 0) {q : ℕ} (hq : q ≠ 0)
    {y : Fin r → Ω} (hy : ∀ i, y i ^ q = z i) {c c' : Ω} {m m' : Fin r → ℤ}
    (hc : W.valuation c = W.valuation (laurentMonomial z m))
    (hc' : W.valuation c' = W.valuation (laurentMonomial z m')) {a b : Fin r → Fin q}
    (hab : a ≠ b) :
    W.valuation (c * ∏ i, y i ^ (a i : ℕ)) ≠ W.valuation (c' * ∏ i, y i ^ (b i : ℕ)) := by
  have hy0 : ∀ i, y i ≠ 0 := fun i h0 => hz0 i (by rw [← hy i, h0, zero_pow hq])
  have key : ∀ (d : Ω) (n : Fin r → ℤ) (e : Fin r → Fin q),
      W.valuation d = W.valuation (laurentMonomial z n) →
      W.valuation (d * ∏ i, y i ^ (e i : ℕ)) =
        W.valuation (laurentMonomial y fun i => q * n i + (e i : ℕ)) := by
    intro d n e hd
    have e1 := laurentMonomial_pow_eq (RingHom.id Ω) hy n
    rw [RingHom.id_apply] at e1
    rw [map_mul, hd, ← e1, ← map_mul, laurentMonomial_pow, prod_pow_eq_laurentMonomial,
      ← laurentMonomial_add hy0]
    rfl
  intro h
  rw [key c m a hc, key c' m' b hc'] at h
  have h' := laurentMonomial_eq_of_valuation_eq (hasFreeValues_of_pow_eq_self hz hy) hy0 h
  exact hab (funext fun i => fin_eq_of_mul_add_eq (congrFun h' i))

end Monomial

/-! ### Fields of `q`-th roots -/

section Roots

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {p n : ℕ} [ExpChar Ω p]

/-- **The `q`-th powers of `S(T)`.** Let `t ^ (p ^ n) ∈ S` for each `t ∈ T`. Then `x ^ (p ^ n) ∈ S` for each `x ∈ S(T)`. The elements whose `p ^ n`-th power lies in `S` form a field, because the `p ^ n`-th power map is a ring homomorphism. -/
theorem pow_mem_of_mem_sup {S : IntermediateField k Ω} {T : Set Ω}
    (hT : ∀ t ∈ T, t ^ p ^ n ∈ S) {x : Ω} (hx : x ∈ S ⊔ adjoin k T) : x ^ p ^ n ∈ S := by
  let P : IntermediateField k Ω :=
    (S.toSubfield.comap (iterateFrobenius Ω p n)).toIntermediateField fun c => by
      change iterateFrobenius Ω p n (algebraMap k Ω c) ∈ S
      rw [iterateFrobenius_def]
      exact pow_mem (S.algebraMap_mem c) _
  have hle : S ⊔ adjoin k T ≤ P := by
    refine sup_le (fun s hs => ?_) (adjoin_le_iff.2 fun t ht => ?_)
    · change iterateFrobenius Ω p n s ∈ S
      rw [iterateFrobenius_def]
      exact pow_mem hs _
    · change iterateFrobenius Ω p n t ∈ S
      rw [iterateFrobenius_def]
      exact hT t ht
  have h := hle hx
  change iterateFrobenius Ω p n x ∈ S at h
  rwa [iterateFrobenius_def] at h

end Roots

/-! ### The value grading of `L(θ, y)` -/

section RadicalGrading

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {r q : ℕ}

/-- **The radical grading.** For an intermediate field `S` of `F` and the roots `y`, the elements of degree `a` are the elements `c y ^ a` of `F` with `c ∈ S`. -/
def radicalGrading (S F : IntermediateField k Ω) (y : Fin r → Ω) (a : Fin r → Fin q) :
    AddSubmonoid F where
  carrier := {x | ∃ c ∈ S, (x : Ω) = c * ∏ i, y i ^ (a i : ℕ)}
  zero_mem' := ⟨0, zero_mem S, by rw [zero_mul]; rfl⟩
  add_mem' := by
    rintro x x' ⟨c, hc, hx⟩ ⟨c', hc', hx'⟩
    exact ⟨c + c', add_mem hc hc', by rw [IntermediateField.coe_add, hx, hx', add_mul]⟩

/-- **The radical grading is a value grading.** Let `y_i ^ q = z_i` with free values, and let each nonzero element of `S` have the value of a Laurent monomial in `z`. Then `radicalGrading S F y` is a value grading of `F` for the restriction of `W`. -/
theorem isValueGrading_radicalGrading [NeZero q] {z : Fin r → Ω} (hz : HasFreeValues W z)
    (hz0 : ∀ i, z i ≠ 0) {y : Fin r → Ω} (hy : ∀ i, y i ^ q = z i) {S F : IntermediateField k Ω}
    (hS : ∀ c ∈ S, c ≠ 0 → ∃ m, W.valuation c = W.valuation (laurentMonomial z m)) :
    IsValueGrading (W.comap (algebraMap F Ω)).valuation (radicalGrading (q := q) S F y) where
  one_mem := ⟨1, one_mem S, by simp⟩
  mul_mem := by
    rintro a x x' ⟨c, hc, hx⟩ ⟨c', hc', hx'⟩
    refine ⟨c * c', mul_mem hc hc', ?_⟩
    rw [IntermediateField.coe_mul, hx, hx']
    simp only [Pi.zero_apply, Fin.val_zero, pow_zero, prod_const_one, mul_one, mul_assoc]
  valuation_ne := by
    rintro a b x x' hab ⟨c, hc, hx⟩ ⟨c', hc', hx'⟩ hx0 hx'0 h
    have hc0 : c ≠ 0 := fun h0 => hx0 (Subtype.ext (by rw [hx, h0, zero_mul]; rfl))
    have hc'0 : c' ≠ 0 := fun h0 => hx'0 (Subtype.ext (by rw [hx', h0, zero_mul]; rfl))
    obtain ⟨m, hm⟩ := hS c hc hc0
    obtain ⟨m', hm'⟩ := hS c' hc' hc'0
    have h' := (valuation_eq_iff_of_comap_eq rfl x x').1 h
    change W.valuation (x : Ω) = W.valuation (x' : Ω) at h'
    rw [hx, hx'] at h'
    exact valuation_mul_prod_ne hz hz0 (NeZero.ne q) hy hm hm' hab h'

end RadicalGrading

/-! ### Restriction of values to a subfield -/

section Transport

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {W : ValuationSubring Ω}

/-- **A greatest lower bound goes down to a subfield.** -/
theorem isGLB_comap {κ : Type*} (f : κ → F) (y : F)
    (h : IsGLB (Set.range fun a => W.valuation (algebraMap F Ω (f a)))
      (W.valuation (algebraMap F Ω y))) :
    IsGLB (Set.range fun a => (W.comap (algebraMap F Ω)).valuation (f a))
      ((W.comap (algebraMap F Ω)).valuation y) := by
  refine ⟨?_, fun ℓ hℓ => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact (valuation_le_iff_of_comap_eq rfl _ _).2 (h.1 ⟨a, rfl⟩)
  · obtain ⟨x, rfl⟩ := (W.comap (algebraMap F Ω)).valuation_surjective ℓ
    refine (valuation_le_iff_of_comap_eq rfl _ _).2 (h.2 ?_)
    rintro _ ⟨a, rfl⟩
    exact (valuation_le_iff_of_comap_eq rfl _ _).1 (hℓ ⟨a, rfl⟩)

/-- A value at least `1` goes down to a subfield. -/
theorem one_le_valuation_comap {x : F} (h : 1 ≤ W.valuation (algebraMap F Ω x)) :
    1 ≤ (W.comap (algebraMap F Ω)).valuation x := by
  have h' := (valuation_le_iff_of_comap_eq (A := W) rfl 1 x).2 (by rwa [map_one, map_one])
  rwa [map_one] at h'

/-- A value less than `1` goes down to a subfield. -/
theorem valuation_comap_lt_one {x : F} (h : W.valuation (algebraMap F Ω x) < 1) :
    (W.comap (algebraMap F Ω)).valuation x < 1 := by
  have h' := (valuation_lt_iff_of_comap_eq (A := W) rfl x 1).2 (by rwa [map_one, map_one])
  rwa [map_one] at h'

variable {K N : Type*} [Field K] [Field N] [Algebra K N] [Algebra N F] [Algebra K Ω]
  [Algebra N Ω] [IsScalarTower K N Ω] [IsScalarTower N F Ω]

omit [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω] [IsScalarTower N F Ω] in
/-- The endpoint weight for the restriction of `W` to `N` is the value of one element. -/
theorem endpointWeight_comap (t : N) (y : K) (g : K[X]) (j : ℕ) :
    endpointWeight ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F)) t
        ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F) (algebraMap K N y))
        (g.map (algebraMap K N)) j =
      (W.comap (algebraMap F Ω)).valuation
        (algebraMap N F (aeval t (hasseDeriv j g) * algebraMap K N y ^ j)) := by
  simp only [endpointWeight, Valuation.comap_apply, hasseDeriv_map, eval_map_algebraMap, map_mul,
    map_pow]

/-- The endpoint weight for `W` is the value of one element. -/
theorem endpointWeight_eq_valuation (t : N) (y : K) (g : K[X]) (j : ℕ) :
    endpointWeight W.valuation (algebraMap N Ω t) (W.valuation (algebraMap K Ω y))
        (g.map (algebraMap K Ω)) j =
      W.valuation (algebraMap F Ω (algebraMap N F (aeval t (hasseDeriv j g) *
        algebraMap K N y ^ j))) := by
  rw [← IsScalarTower.algebraMap_apply, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
    ← aeval_algebraMap_apply]
  simp only [endpointWeight, hasseDeriv_map, eval_map_algebraMap, map_mul, map_pow]

/-- **The comparison of endpoint weights in a subfield.** -/
theorem endpointWeight_le_iff (t : N) (y : K) (g : K[X]) (i j : ℕ) :
    endpointWeight ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F)) t
        ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F) (algebraMap K N y))
        (g.map (algebraMap K N)) i ≤
      endpointWeight ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F)) t
        ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F) (algebraMap K N y))
        (g.map (algebraMap K N)) j ↔
    endpointWeight W.valuation (algebraMap N Ω t) (W.valuation (algebraMap K Ω y))
        (g.map (algebraMap K Ω)) i ≤
      endpointWeight W.valuation (algebraMap N Ω t) (W.valuation (algebraMap K Ω y))
        (g.map (algebraMap K Ω)) j := by
  rw [endpointWeight_comap, endpointWeight_comap, endpointWeight_eq_valuation (F := F),
    endpointWeight_eq_valuation (F := F)]
  exact valuation_le_iff_of_comap_eq rfl _ _

/-- The strict form of `endpointWeight_le_iff`. -/
theorem endpointWeight_lt_iff (t : N) (y : K) (g : K[X]) (i j : ℕ) :
    endpointWeight ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F)) t
        ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F) (algebraMap K N y))
        (g.map (algebraMap K N)) i <
      endpointWeight ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F)) t
        ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F) (algebraMap K N y))
        (g.map (algebraMap K N)) j ↔
    endpointWeight W.valuation (algebraMap N Ω t) (W.valuation (algebraMap K Ω y))
        (g.map (algebraMap K Ω)) i <
      endpointWeight W.valuation (algebraMap N Ω t) (W.valuation (algebraMap K Ω y))
        (g.map (algebraMap K Ω)) j := by
  rw [← not_le, ← not_le, endpointWeight_le_iff]

/-- The form of `endpointWeight_le_iff` for equal weights. -/
theorem endpointWeight_eq_iff (t : N) (y : K) (g : K[X]) (i j : ℕ) :
    endpointWeight ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F)) t
        ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F) (algebraMap K N y))
        (g.map (algebraMap K N)) i =
      endpointWeight ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F)) t
        ((W.comap (algebraMap F Ω)).valuation.comap (algebraMap N F) (algebraMap K N y))
        (g.map (algebraMap K N)) j ↔
    endpointWeight W.valuation (algebraMap N Ω t) (W.valuation (algebraMap K Ω y))
        (g.map (algebraMap K Ω)) i =
      endpointWeight W.valuation (algebraMap N Ω t) (W.valuation (algebraMap K Ω y))
        (g.map (algebraMap K Ω)) j := by
  rw [le_antisymm_iff, le_antisymm_iff, endpointWeight_le_iff, endpointWeight_le_iff]

end Transport

/-! ### Lemma A3.6 from Hensel's lemma -/

section Hensel

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {p : ℕ} [Fact p.Prime]
  [CharP k p] [CharP Ω p] {W : ValuationSubring Ω}

/-- **Lemma A3.6 in an algebraic extension of a henselian field.** Let `N` be henselian, let `T` be integral over `N`, and let `P = N(T)`. Let `E ⊆ P` and let `a ∈ Ω` not lie in `E + ℘(P)`. Then `w(a - ℘(x) - e) ≥ 1` for each `x ∈ P` and `e ∈ E`. Otherwise Hensel's lemma in `P` gives `u ∈ P` with `℘(u) = a - ℘(x) - e`, so `a = e + ℘(x + u)`. -/
theorem one_le_valuation_of_not_mem_add {N E : IntermediateField k Ω}
    (hN : IsHenselianIn W.valuation N) {T : Set Ω} (hT : ∀ t ∈ T, IsIntegral N t)
    (hE : E ≤ N ⊔ adjoin k T) {a : Ω} (ha : a ∈ N ⊔ adjoin k T)
    (h : ∀ e ∈ E, ∀ x ∈ N ⊔ adjoin k T, a ≠ e + (x ^ p - x)) {x e : Ω}
    (hx : x ∈ N ⊔ adjoin k T) (he : e ∈ E) : 1 ≤ W.valuation (a - (x ^ p - x) - e) := by
  set P := N ⊔ adjoin k T with hPdef
  have hPh : IsHenselianIn W.valuation P := by
    rw [hPdef, ← restrictScalars_adjoin_eq_sup]
    have := isAlgebraic_adjoin hT
    exact isHenselianIn_restrictScalars_of_isAlgebraic W.valuation hN _
  have hP : HenselianLocalRing (W.comap (algebraMap P Ω)) := by
    unfold IsHenselianIn at hPh
    rwa [ValuationSubring.valuationSubring_valuation] at hPh
  have : HenselianLocalRing (W.comap (algebraMap P Ω)).valuation.valuationSubring := by
    rwa [ValuationSubring.valuationSubring_valuation]
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hmem : a - (x ^ p - x) - e ∈ P :=
    sub_mem (sub_mem ha (sub_mem (pow_mem hx p) hx)) (hE he)
  by_contra hlt
  obtain ⟨u, hu⟩ := exists_pow_sub_self_eq_of_valuation_lt_one
    (W.comap (algebraMap P Ω)).valuation (p := p) (E := ⟨_, hmem⟩)
    (valuation_comap_lt_one (not_le.1 hlt))
  have hu' : (u : Ω) ^ p - u = a - (x ^ p - x) - e := congrArg Subtype.val hu
  refine h e he (x + u) (add_mem hx u.2) ?_
  rw [add_pow_char]
  linear_combination -hu'

end Hensel

/-! ### Values and residues of the fields of roots -/

section Fields

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {r : ℕ}
  {z : Fin r → Ω}

/-- **The values of a field of roots.** Let `y_i ^ (p ^ n) = z_i`, and let each nonzero element of `S` have the value of a Laurent monomial in `z`. If `e ^ (p ^ n) ∈ S` and `e ≠ 0`, then `e` has the value of a Laurent monomial in `y`. -/
theorem exists_valuation_eq_of_pow_mem {p n : ℕ} (hp : p ≠ 0) {y : Fin r → Ω}
    (hy : ∀ i, y i ^ p ^ n = z i) {S : IntermediateField k Ω}
    (hS : ∀ c ∈ S, c ≠ 0 → ∃ m, W.valuation c = W.valuation (laurentMonomial z m)) {e : Ω}
    (he : e ^ p ^ n ∈ S) (he0 : e ≠ 0) :
    ∃ m, W.valuation e = W.valuation (laurentMonomial y m) := by
  obtain ⟨m, hm⟩ := hS _ he (pow_ne_zero _ he0)
  refine ⟨m, (pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp)).1 ?_⟩
  have e1 := laurentMonomial_pow_eq (RingHom.id Ω) hy m
  rw [RingHom.id_apply] at e1
  rw [← map_pow, ← map_pow, hm, e1]

/-- **The residues of a field of roots.** Let each residue of `S` be a residue of `B`, and let each element of `B` have a `p ^ n`-th root in `E`. If `e ^ (p ^ n) ∈ S` and `w(e) = 1`, then `e` has the residue of an element of `E`. In characteristic `p`, `(e - d) ^ (p ^ n) = e ^ (p ^ n) - d ^ (p ^ n)`. -/
theorem exists_valuation_sub_lt_one_of_pow_mem {p n : ℕ} [Fact p.Prime] [CharP Ω p]
    {S B E : IntermediateField k Ω}
    (hres : ∀ c ∈ S, W.valuation c = 1 → ∃ b ∈ B, W.valuation (c - b) < 1)
    (hroot : ∀ b ∈ B, ∃ d ∈ E, d ^ p ^ n = b) {e : Ω} (he : e ^ p ^ n ∈ S)
    (he1 : W.valuation e = 1) : ∃ d ∈ E, W.valuation (e - d) < 1 := by
  obtain ⟨b, hb, hlt⟩ := hres _ he (by rw [map_pow, he1, one_pow])
  obtain ⟨d, hd, rfl⟩ := hroot b hb
  refine ⟨d, hd, ?_⟩
  rw [← sub_pow_char_pow, map_pow] at hlt
  by_contra h
  exact absurd hlt (not_lt.2 (one_le_pow₀ (not_lt.1 h)))

/-- A polynomial with coefficients in `S`, at a point of `S`, has its value in `S`. -/
theorem aeval_mem {E : Type*} [Field E] [Algebra E Ω] {S : IntermediateField k Ω}
    (hE : ∀ e : E, algebraMap E Ω e ∈ S) {t : Ω} (ht : t ∈ S) (P : E[X]) : aeval t P ∈ S := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hE _) (pow_mem ht _)

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **The graded `p`-basis of monomials with free values.** Let `S` be a field over `Ω`, and let `v` compare the values of `S` as `W` does. Let the values of `u` be free, let each nonzero element of `S` have the value of a Laurent monomial in `u`, and let the monomials `u ^ a` with `a ∈ {0, ..., p - 1} ^ r` span `S` over the `p`-th powers. Then these monomials are a graded `p`-basis of `S` for `v`. -/
theorem gradedPBasis_of_values {S : Type*} [Field S] [Algebra S Ω] {p : ℕ} [Fact p.Prime]
    (v : Valuation S Γ₀)
    (hv : ∀ a b : S, v a ≤ v b ↔ W.valuation (algebraMap S Ω a) ≤ W.valuation (algebraMap S Ω b))
    {u : Fin r → S} (hu : HasFreeValues W fun i => algebraMap S Ω (u i)) (hu0 : ∀ i, u i ≠ 0)
    (hval : ∀ s : S, s ≠ 0 → ∃ m, W.valuation (algebraMap S Ω s) =
      W.valuation (laurentMonomial (fun i => algebraMap S Ω (u i)) m))
    (hspan : ∀ s : S, ∃ b : (Fin r → Fin p) → S, ∑ a, b a ^ p * ∏ i, u i ^ (a i : ℕ) = s) :
    GradedPBasis v p fun a : Fin r → Fin p => ∏ i, u i ^ (a i : ℕ) := by
  have heq : ∀ a b : S, v a = v b ↔
      W.valuation (algebraMap S Ω a) = W.valuation (algebraMap S Ω b) := fun a b => by
    rw [le_antisymm_iff, le_antisymm_iff, hv, hv]
  have hprod : ∀ m : Fin r → ℤ, ∏ i, v (u i) ^ m i = v (laurentMonomial u m) := fun m => by
    simp only [laurentMonomial, map_prod, map_zpow₀]
  have hu0' : ∀ i, algebraMap S Ω (u i) ≠ 0 := fun i => (_root_.map_ne_zero _).2 (hu0 i)
  refine gradedPBasis_monomial v hu0 hspan (fun s hs => ?_) (fun m m' h => ?_)
  · obtain ⟨m, hm⟩ := hval s hs
    refine ⟨m, ?_⟩
    rw [hprod, heq, map_laurentMonomial]
    exact hm
  · rw [hprod, hprod, heq, map_laurentMonomial, map_laurentMonomial] at h
    exact laurentMonomial_eq_of_valuation_eq hu hu0' h

/-- **An immediate extension from values and residues.** Let `w` compare the values of `T` as `W` does. Let each nonzero element of `T` have the value of an element of `S`, and let each element of `T` of value `1` have the residue of an element of `S`. Then `T` is immediate over `S`. -/
theorem immediateOver_of_values {S T : Type*} [Field S] [Field T] [Algebra S T] [Algebra T Ω]
    [Algebra S Ω] [IsScalarTower S T Ω] (w : Valuation T Γ₀)
    (hw : ∀ a b : T, w a ≤ w b ↔ W.valuation (algebraMap T Ω a) ≤ W.valuation (algebraMap T Ω b))
    (hval : ∀ y : T, y ≠ 0 → ∃ c : S,
      W.valuation (algebraMap T Ω y) = W.valuation (algebraMap S Ω c))
    (hres : ∀ y : T, W.valuation (algebraMap T Ω y) = 1 → ∃ c : S,
      W.valuation (algebraMap T Ω y - algebraMap S Ω c) < 1) :
    ImmediateOver (w.comap (algebraMap S T)) w where
  valuation_algebraMap _ := rfl
  exists_valuation_eq y hy := by
    obtain ⟨c, hc⟩ := hval y hy
    refine ⟨c, ?_⟩
    rw [Valuation.comap_apply, le_antisymm_iff, hw, hw, ← IsScalarTower.algebraMap_apply, hc]
    exact ⟨le_rfl, le_rfl⟩
  exists_valuation_sub_lt_one y hy := by
    have h1 : W.valuation (algebraMap T Ω y) = 1 := by
      rw [← map_one w, le_antisymm_iff, hw, hw, map_one] at hy
      exact le_antisymm hy.1 hy.2
    obtain ⟨c, hc⟩ := hres y h1
    refine ⟨c, ?_⟩
    rw [← map_one w, ← not_le, hw, map_one, map_sub, ← IsScalarTower.algebraMap_apply, not_le]
    exact hc

end Fields

/-! ### The Artin-Schreier class over an algebraically maximal field -/

section ArtinSchreier

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]

omit [Algebra k Ω] in
/-- **The iterated Artin-Schreier equation.** If `θ ^ p - θ = a`, then `θ ^ (p ^ n) = θ + ∑_{i < n} a ^ (p ^ i)`. -/
theorem pow_pow_eq_add_sum {θ a : Ω} (h : θ ^ p - θ = a) (n : ℕ) :
    θ ^ p ^ n = θ + ∑ i ∈ range n, a ^ p ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : θ ^ p = θ + a := sub_eq_iff_eq_add'.1 h
    have hs : ∀ i, (a ^ p ^ i) ^ p = a ^ p ^ (i + 1) := fun i => by rw [← pow_mul, ← pow_succ]
    rw [pow_succ p n, pow_mul θ (p ^ n) p, ih, add_pow_char, sum_pow_char, sum_range_succ', h']
    simp only [hs, pow_zero, pow_one]
    ring

/-- **An Artin-Schreier root in a purely inseparable extension.** Let `θ ^ p - θ ∈ L`, and let `t ^ (p ^ n) ∈ L` for each `t ∈ T`. If `θ ∈ L(T)`, then `θ ∈ L`. The reason is `θ ^ (p ^ n) = θ + ∑_{i < n} (θ ^ p - θ) ^ (p ^ i)`. -/
theorem mem_of_mem_sup_of_artinSchreier {n : ℕ} {L : IntermediateField k Ω} {T : Set Ω}
    (hT : ∀ t ∈ T, t ^ p ^ n ∈ L) {θ : Ω} (hθ : θ ^ p - θ ∈ L) (h : θ ∈ L ⊔ adjoin k T) :
    θ ∈ L := by
  have : ExpChar Ω p := ExpChar.prime Fact.out
  have hpow : θ ^ p ^ n ∈ L := pow_mem_of_mem_sup hT h
  have e : θ = θ ^ p ^ n - ∑ i ∈ range n, (θ ^ p - θ) ^ p ^ i := by
    rw [pow_pow_eq_add_sum rfl n]
    ring
  rw [e]
  exact sub_mem hpow (sum_mem fun i _ => pow_mem hθ _)

/-- **No Artin-Schreier root over an algebraically maximal field** (Volume 9, Lemma 4.2.30 and Lemma A3.6). Let `K_E ⊆ L_E ⊆ F`, let `θ ∈ F` with `θ ∉ L_E`, and let `F` have the values and the residues of `K_E`. If `K_E` is algebraically maximal, then `℘(θ) ∉ K_E + ℘(L_E)`. Otherwise `t = θ - x` has `℘(t) ∈ K_E`, so `K_E(t)` is an algebraic immediate extension of `K_E`, and `t ∈ K_E`. Then `θ = t + x ∈ L_E`. -/
theorem artinSchreier_ne_of_isAlgebraicallyMaximalIn {W : ValuationSubring Ω}
    {KE LE F : IntermediateField k Ω} (hmax : IsAlgebraicallyMaximalIn KE W.valuation)
    (hKELE : KE ≤ LE) (hLEF : LE ≤ F) {θ : Ω} (hθF : θ ∈ F) (hθ : θ ∉ LE)
    (hval : ∀ u ∈ F, u ≠ 0 → ∃ c ∈ KE, W.valuation u = W.valuation c)
    (hres : ∀ u ∈ F, W.valuation u = 1 → ∃ c ∈ KE, W.valuation (u - c) < 1)
    {e x : Ω} (he : e ∈ KE) (hx : x ∈ LE) : θ ^ p - θ ≠ e + (x ^ p - x) := by
  intro h
  have hp : p.Prime := Fact.out
  have hte : (θ - x) ^ p - (θ - x) = e := by
    rw [sub_pow_char]
    linear_combination h
  have htF : θ - x ∈ F := sub_mem hθF (hLEF hx)
  have hint : IsIntegral KE (θ - x) := by
    refine ⟨X ^ p - (X + C ⟨e, he⟩), monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X_add_C]
      exact_mod_cast hp.one_lt
    · rw [eval₂_sub, eval₂_X_pow, eval₂_add, eval₂_X, eval₂_C, ← sub_sub, hte]
      exact sub_self _
  have hle : ∀ u ∈ IntermediateField.adjoin KE {θ - x}, u ∈ F := by
    intro u hu
    have hu' : u ∈ (IntermediateField.adjoin KE {θ - x}).restrictScalars k := hu
    rw [restrictScalars_adjoin] at hu'
    refine (adjoin_le_iff.2 (Set.union_subset (fun a ha => hLEF (hKELE ha)) ?_)) hu'
    exact Set.singleton_subset_iff.2 htF
  have himm : IsImmediateIn W.valuation (IntermediateField.adjoin KE {θ - x}) := by
    refine ⟨fun u hu hu0 => ?_, fun u hu hu1 => ?_⟩
    · obtain ⟨c, hc, hcu⟩ := hval u (hle u hu) hu0
      exact ⟨⟨c, hc⟩, hcu⟩
    · obtain ⟨c, hc, hcu⟩ := hres u (hle u hu) hu1
      exact ⟨⟨c, hc⟩, hcu⟩
  have hbot := hmax _ (isAlgebraic_adjoin_simple hint) himm
  have htmem : θ - x ∈ (⊥ : IntermediateField KE Ω) :=
    hbot ▸ IntermediateField.subset_adjoin KE {θ - x} rfl
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 htmem
  apply hθ
  have hθ' : θ = algebraMap KE Ω c + x := by
    rw [hc]
    ring
  rw [hθ']
  exact add_mem (hKELE c.2) hx

end ArtinSchreier

/-! ### The named hypotheses -/

section Hypotheses

/-- **H1: the values of the base** (Volume 9, Lemma 4.3.5 and Lemma 4.2.18). Each nonzero element of `B = k(z)^h` has the value of a Laurent monomial in `z`. The henselization is immediate over `k(z)`, and the value of a polynomial in `z` is the smallest value of its monomials. -/
def BaseValues (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∀ b ∈ henselization W.valuation (adjoin k (Set.range z)), b ≠ 0 →
          ∃ m : Fin r → ℤ, W.valuation b = W.valuation (laurentMonomial z m)

/-- **H2: the pseudo Cauchy sequence** (Volume 9, Theorem 4.2.6 of Kaplansky and Lemma A2). The coordinate `θ₀` is a limit of a pseudo Cauchy sequence in `B = k(z)^h` of transcendental type. -/
def TranscendentalLimit (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∃ c : ℕ → henselization W.valuation (adjoin k (Set.range z)),
          IsTranscendentalPseudoLimit W c θ₀

/-- **H3: a polynomial representative** (Volume 9, Lemma 4.2.29 and Lemma 4.2.19). There are `s ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`. The field `L = B(θ₀)^h` is dense in its completion, and `℘(θ) ∈ L` is approximated by elements of `B[θ₀]` up to an element of `℘(L)`. -/
def PolynomialRepresentative (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∃ s ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
          aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s)

/-- **H4: the value of a tie** (Volume 9, Theorem 4.4.2). Let the distance of `θ₀` to `B` be the value of `y₀ ∈ B`. Let `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)` for some `s ∈ L`. Let the weights of `g` at the indices `j ≥ 1` be at most the weight at the index `1`, and let the weight at an index `J ≥ 2` be equal to it. Then the value of `g_J(θ₀)` is the `p`-th power of a value of `B`. -/
def TieValue (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀) →
          ∀ s ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
            aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) → ∀ J, 2 ≤ J →
            (∀ j, 1 ≤ j → endpointWeight W.valuation θ₀ (W.valuation y₀)
              (g.map (algebraMap _ Ω)) j ≤
                endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap _ Ω)) 1) →
            endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap _ Ω)) J =
              endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap _ Ω)) 1 →
            ∃ b ∈ henselization W.valuation (adjoin k (Set.range z)),
              W.valuation (aeval θ₀ (hasseDeriv J g)) = W.valuation b ^ p

/-- **H5: the field of roots is algebraically maximal** (Volume 9, Theorem 4.2.5 of Kuhlmann, for the monomials `y`). Let `y_i ^ (p ^ n) = z_i` and `K_E = B(y)`. Then `K_E` is algebraically maximal in `Ω`: it has no proper algebraic immediate extension inside `Ω`. The field `K_E` is `k(y)^h`, and the values of `y` are free, so this is fact (M1) of Section 3.55 for `y`. With `artinSchreier_ne_of_isAlgebraicallyMaximalIn`, this gives Lemma 4.2.30 (1) and Lemma A3.6 over `K_E`. -/
def RootFieldMaximal (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∀ (n : ℕ) (y : Fin r → Ω), (∀ i, y i ^ p ^ n = z i) →
          IsAlgebraicallyMaximalIn
            (henselization W.valuation (adjoin k (Set.range z)) ⊔ adjoin k (Set.range y) :
              IntermediateField k Ω) W.valuation

/-- **H6: an archimedean value group.** The value group of `W` is archimedean. In Target T1 the valuation of `K` has rank `1` and `Ω/K` is algebraic, so this holds. -/
def ArchimedeanValues (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        MulArchimedean W.ValueGroup

end Hypotheses

/-! ### The assembly -/

/-! ### The graded `p`-bases of the base and of the field of roots -/

section Bases

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {r : ℕ}
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **The graded `p`-basis of the base** (Volume 9, Lemma 4.2.18 and Lemma 4.3.5). Let `B = k(z)^h`, where the values of `z` are free, and let each nonzero element of `B` have the value of a Laurent monomial in `z`. Then the monomials `z ^ a` with `a ∈ {0, ..., p - 1} ^ r` are a graded `p`-basis of `B`. The field `B` is separable over `k(z)`, so these monomials are a `p`-basis of `B`. -/
theorem gradedPBasis_henselization [IsAlgClosed k] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP k p]
    {z : Fin r → Ω} {B : IntermediateField k Ω}
    (hBdef : henselization W.valuation (adjoin k (Set.range z)) = B) [CharP B p]
    (hz : HasFreeValues W z) (hz0 : ∀ i, z i ≠ 0) (hind : AlgebraicIndependent k z)
    (h1 : ∀ b ∈ B, b ≠ 0 → ∃ m : Fin r → ℤ, W.valuation b = W.valuation (laurentMonomial z m))
    {zB : Fin r → B} (hzB : ∀ i, (zB i : Ω) = z i) (v : Valuation B Γ₀)
    (hv : ∀ a b : B, v a ≤ v b ↔
      W.valuation (algebraMap B Ω a) ≤ W.valuation (algebraMap B Ω b)) :
    GradedPBasis v p fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ) := by
  classical
  have hcomp : ⇑B.val ∘ zB = z := funext hzB
  have hfun : (fun i => algebraMap B Ω (zB i)) = z := funext hzB
  let E₀ := adjoin k (Set.range z)
  have hE₀B : E₀ ≤ B := hBdef ▸ (isHenselizationIn_henselization W.valuation E₀).le
  let E₀' : IntermediateField k B := adjoin k (Set.range zB)
  have hmem' : ∀ x : E₀, (⟨x, hE₀B x.2⟩ : B) ∈ E₀' := by
    intro x
    have h : (x : Ω) ∈ E₀'.map B.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, hcomp]
      exact x.2
    obtain ⟨x', hx', hxx⟩ := h
    have hx'' : x' = ⟨x, hE₀B x.2⟩ := Subtype.ext (by exact hxx)
    rw [← hx'']
    exact hx'
  let φ : E₀ →+* E₀' :=
    { toFun := fun x => ⟨⟨x, hE₀B x.2⟩, hmem' x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra E₀ E₀' := φ.toAlgebra
  let : Algebra E₀ B := (inclusion hE₀B).toRingHom.toAlgebra
  have : IsScalarTower E₀ E₀' B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E₀ B Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable E₀' B := by
    refine ⟨fun b => ?_⟩
    have hb' : (b : Ω) ∈ henselization W.valuation E₀ := by
      rw [hBdef]
      exact b.2
    have hb : (b : Ω) ∈ henselizationOver (F := E₀) W.valuation.valuationSubring := hb'
    have hs := henselizationOver_le_separableClosure (F := E₀) W.valuation.valuationSubring hb
    exact (IsSeparable.of_algHom (f := IsScalarTower.toAlgHom E₀ B Ω)
      (h := mem_separableClosure_iff.1 hs)).tower_top E₀'
  have hindB : AlgebraicIndependent k zB := AlgebraicIndependent.of_comp B.val (by rw [hcomp]; exact hind)
  refine gradedPBasis_of_values v hv (by rw [hfun]; exact hz) (fun i h0 => hz0 i ?_) (fun s hs => ?_)
    (fun s => (existsUnique_sum_pow_mul_monomial_of_algebraicIndependent hindB s).exists)
  · rw [← hzB i, h0, ZeroMemClass.coe_zero]
  · rw [hfun]
    exact h1 s s.2 fun h0 => hs (Subtype.ext h0)

/-- **The graded `p`-basis of the field of roots** (Volume 9, Section 4.3). Let `y_i ^ (p ^ n) = u_i` with `n ≥ 1`, and let `E = B(y)` with `E ^ (p ^ n) ⊆ B`. Let each element of `B` be a box sum for `p ^ n` in `u`. If the values of `y` are free and each nonzero element of `E` has the value of a Laurent monomial in `y`, then the monomials `y ^ a` with `a ∈ {0, ..., p - 1} ^ r` are a graded `p`-basis of `E`. -/
theorem gradedPBasis_radical {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) {B E : Type*} [Field B]
    [Field E] [Algebra B E] [Algebra E Ω] [CharP B p] {u : Fin r → B} {y : Fin r → E}
    (hy : ∀ i, y i ^ p ^ n = algebraMap B E (u i))
    (hEK : ∀ e : E, ∃ b : B, e ^ p ^ n = algebraMap B E b)
    (hK : ∀ b : B, IsBoxSum (p ^ n) u b) (hfree : HasFreeValues W fun i => algebraMap E Ω (y i))
    (hy0 : ∀ i, y i ≠ 0)
    (hval : ∀ s : E, s ≠ 0 → ∃ m, W.valuation (algebraMap E Ω s) =
      W.valuation (laurentMonomial (fun i => algebraMap E Ω (y i)) m))
    (v : Valuation E Γ₀)
    (hv : ∀ a b : E, v a ≤ v b ↔
      W.valuation (algebraMap E Ω a) ≤ W.valuation (algebraMap E Ω b)) :
    GradedPBasis v p fun a : Fin r → Fin p => ∏ i, y i ^ (a i : ℕ) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP E p := charP_of_injective_algebraMap (algebraMap B E).injective p
  refine gradedPBasis_of_values v hv hfree hy0 hval fun e => ?_
  obtain ⟨b, rfl⟩ := exists_sum_algebraMap_mul_prod hy hEK hK e
  have h : IsBoxSum (p ^ 1) y (∑ a, algebraMap B E (b a) * ∏ i, y i ^ (a i : ℕ)) := by
    refine isBoxSum_sum _ _ fun a _ => ?_
    obtain ⟨d, hd⟩ := exists_pow_eq_algebraMap_of_isBoxSum hy hK (b a)
    have hd' : d ^ p ^ n = (d ^ p ^ (n - 1)) ^ p ^ 1 := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hn]
    rw [← hd, hd']
    exact isBoxSum_pow_mul_prod (pow_ne_zero 1 hp.ne_zero) _ fun i => (a i : ℕ)
  rw [pow_one] at h
  exact h

end Bases

section Core

set_option maxHeartbeats 1600000 in
/-- **Kernel 13 in the setting of Theorem 4.4.4.** Let `θ₀` be a coordinate of `L` over `B = k(z)^h`, let `L(θ)/L` be a defect step, and let the distance of `θ₀` to `B` be the value of `y₀ ∈ B`. Then the conclusion of `DominanceAtValue` holds, from the data H1 to H6 of this file for this instance.

The proof feeds `exists_dominantIndex_one_of_radical_of_isGLB` with `K = B`, `N = L`, `M = L(θ, y)`, `E = K_E = B(y)` and the field `L(θ, y)` in the place of `Ω`. Here `y_i ^ (p ^ n) = z_i` with `n = deg g₀ + 1`. -/
theorem exists_isLinearlyDominant_of_data {k Ω : Type*} [Field k] [IsAlgClosed k] {p : ℕ}
    [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
    [MulArchimedean W.ValueGroup] {r : ℕ} {z : Fin r → Ω} {L B : IntermediateField k Ω}
    {θ₀ θ : Ω} (hBdef : henselization W.valuation (adjoin k (Set.range z)) = B)
    (hz : HasFreeValues W z) (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (h1 : ∀ b ∈ B, b ≠ 0 → ∃ m : Fin r → ℤ, W.valuation b = W.valuation (laurentMonomial z m))
    {c : ℕ → B} (hc : IsTranscendentalPseudoLimit W c θ₀)
    {s₀ : Ω} (hs₀ : s₀ ∈ L) {g₀ : B[X]} (hg₀ : aeval θ₀ g₀ = (θ ^ p - θ) - (s₀ ^ p - s₀))
    {y₀ : Ω} (hy₀ : y₀ ∈ B) (hy₀0 : y₀ ≠ 0)
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) (W.valuation y₀))
    (h4 : ∀ s ∈ L, ∀ g : B[X], aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) → ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) j ≤
        endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) 1) →
      endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) J =
        endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) 1 →
      ∃ b ∈ B, W.valuation (aeval θ₀ (hasseDeriv J g)) = W.valuation b ^ p)
    (h5 : ∀ (n : ℕ) (y : Fin r → Ω), (∀ i, y i ^ p ^ n = z i) →
      IsAlgebraicallyMaximalIn (B ⊔ adjoin k (Set.range y) : IntermediateField k Ω) W.valuation) :
    ∃ c ∈ L, ∃ g : B[X], aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
      IsLinearlyDominant W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) := by
  classical
  -- The characteristic.
  have hp : p.Prime := prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have hz0 : ∀ i, z i ≠ 0 := fun i => hC.algebraicIndependent.ne_zero (some i)
  -- The base, the coordinate and the defect step.
  have hBL : B ≤ L := hBdef ▸ base_le_of_isCoordinate hC
  have hzB : ∀ i, z i ∈ B := fun i => hBdef ▸ mem_base i
  have hvalθ := value_of_isDefectStep hC hD
  have hresθ := residue_of_isDefectStep hC hD
  rw [hBdef] at hvalθ hresθ
  have hvalC := hC.value
  have hresC := hC.residue
  rw [hBdef] at hvalC hresC
  have hθ₀L : θ₀ ∈ L := hC.mem
  have hzL : θ ^ p - θ ∈ L := hD.artinSchreier
  -- The roots.
  set n := g₀.natDegree + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (z i) (pow_pos hp.pos n)
  -- The fields.
  obtain ⟨Lθ, hLθ⟩ : ∃ Lθ : IntermediateField k Ω, L ⊔ adjoin k {θ} = Lθ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k Ω, Lθ ⊔ adjoin k (Set.range y) = F := ⟨_, rfl⟩
  obtain ⟨KE, hKE⟩ : ∃ KE : IntermediateField k Ω, B ⊔ adjoin k (Set.range y) = KE := ⟨_, rfl⟩
  have hLLθ : L ≤ Lθ := hLθ ▸ le_sup_left
  have hθLθ : θ ∈ Lθ := hLθ ▸ (le_sup_right : adjoin k {θ} ≤ _) (subset_adjoin k _ rfl)
  have hLθF : Lθ ≤ F := hF ▸ le_sup_left
  have hyF : ∀ i, y i ∈ F := fun i =>
    hF ▸ (le_sup_right : adjoin k (Set.range y) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  have hBKE : B ≤ KE := hKE ▸ le_sup_left
  have hyKE : ∀ i, y i ∈ KE := fun i =>
    hKE ▸ (le_sup_right : adjoin k (Set.range y) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  have hKEF : KE ≤ F := hKE ▸ hF ▸ sup_le_sup_right (hBL.trans hLLθ) _
  have hKEP : KE ≤ L ⊔ adjoin k (Set.range y) := hKE ▸ sup_le_sup_right hBL _
  have hBLθ : B ≤ Lθ := hBL.trans hLLθ
  -- The algebras.
  let : Algebra B L := (inclusion hBL).toRingHom.toAlgebra
  let : Algebra L F := (inclusion (hLLθ.trans hLθF)).toRingHom.toAlgebra
  let : Algebra B F := (inclusion (hBLθ.trans hLθF)).toRingHom.toAlgebra
  let : Algebra B KE := (inclusion hBKE).toRingHom.toAlgebra
  let : Algebra KE F := (inclusion hKEF).toRingHom.toAlgebra
  have : IsScalarTower B L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B KE F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower KE F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B KE Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP KE p := charP_of_injective_algebraMap (algebraMap k KE).injective p
  -- The valuations.
  let WF := W.comap (algebraMap F Ω)
  have : MulArchimedean WF.ValueGroup := mulArchimedean_comap
  let wN := WF.valuation.comap (algebraMap L F)
  let v := wN.comap (algebraMap B L)
  let vE := WF.valuation.comap (algebraMap KE F)
  have hwF : ∀ a b : F, WF.valuation a ≤ WF.valuation b ↔
      W.valuation (algebraMap F Ω a) ≤ W.valuation (algebraMap F Ω b) :=
    valuation_le_iff_of_comap_eq rfl
  -- The elements.
  let tL : L := ⟨θ₀, hθ₀L⟩
  let zL : L := ⟨θ ^ p - θ, hzL⟩
  let y₀B : B := ⟨y₀, hy₀⟩
  let zB : Fin r → B := fun i => ⟨z i, hzB i⟩
  let yE : Fin r → KE := fun i => ⟨y i, hyKE i⟩
  have hyE : ∀ i, yE i ^ p ^ n = algebraMap B KE (zB i) := fun i => Subtype.ext (hy i)
  have hfeval : ∀ g : B[X], (((g.map (algebraMap B L)).eval tL : L) : Ω) = aeval θ₀ g :=
    fun g => by
      rw [eval_map_algebraMap]
      change algebraMap L Ω (aeval tL g) = _
      rw [← aeval_algebraMap_apply]
      rfl
  have hFeval : ∀ P : KE[X], algebraMap F Ω (aeval (algebraMap L F tL) P) = aeval θ₀ P :=
    fun P => by
      rw [← aeval_algebraMap_apply]
      rfl
  -- The graded `p`-basis of `B`.
  have hvB : ∀ a b : B, v a ≤ v b ↔
      W.valuation (algebraMap B Ω a) ≤ W.valuation (algebraMap B Ω b) := fun a b =>
    hwF (algebraMap L F (algebraMap B L a)) (algebraMap L F (algebraMap B L b))
  have hB : GradedPBasis v p fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ) :=
    gradedPBasis_henselization hBdef hz hz0
      (hC.algebraicIndependent.comp some (Option.some_injective _)) h1 (fun _ => rfl) v hvB
  have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, zB i ^ (a i : ℕ) = ∏ j, zB j ^ d j :=
    fun a => ⟨fun j => a j, rfl⟩
  have hKbox : ∀ b : B, IsBoxSum (p ^ n) zB b := isBoxSum_of_gradedPBasis hB hx n
  have hroot : ∀ b : B, ∃ d : KE, d ^ p ^ n = algebraMap B KE b :=
    exists_pow_eq_algebraMap_of_isBoxSum hyE hKbox
  have hEK : ∀ e : KE, ∃ b : B, e ^ p ^ n = algebraMap B KE b := by
    intro e
    have he : (e : Ω) ∈ B ⊔ adjoin k (Set.range y) := hKE ▸ e.2
    have h := pow_mem_of_mem_sup (p := p) (n := n) (S := B) (T := Set.range y)
      (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hzB i) he
    exact ⟨⟨_, h⟩, Subtype.ext rfl⟩
  -- The values of `L(θ)`, `K_E` and `F`.
  have hLθval : ∀ c ∈ Lθ, c ≠ 0 → ∃ m, W.valuation c = W.valuation (laurentMonomial z m) := by
    intro c hc hc0
    obtain ⟨b, hb, hcb⟩ := hvalθ c (hLθ ▸ hc) hc0
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hcb
      exact hc0 hcb
    obtain ⟨m, hm⟩ := h1 b hb hb0
    exact ⟨m, hcb.trans hm⟩
  have hFpow : ∀ e ∈ F, e ^ p ^ n ∈ Lθ := fun e he =>
    pow_mem_of_mem_sup (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hBLθ (hzB i)) (hF ▸ he)
  have hKEpow : ∀ e ∈ KE, e ^ p ^ n ∈ B := fun e he =>
    pow_mem_of_mem_sup (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hzB i) (hKE ▸ he)
  have hvalF : ∀ e ∈ F, e ≠ 0 → ∃ m, W.valuation e = W.valuation (laurentMonomial y m) :=
    fun e he he0 => exists_valuation_eq_of_pow_mem hp.ne_zero hy hLθval (hFpow e he) he0
  have hvalKE : ∀ e ∈ KE, e ≠ 0 → ∃ m, W.valuation e = W.valuation (laurentMonomial y m) :=
    fun e he he0 => exists_valuation_eq_of_pow_mem hp.ne_zero hy h1 (hKEpow e he) he0
  have hlmKE : ∀ m, laurentMonomial y m ∈ KE := fun m =>
    prod_mem fun i _ => zpow_mem (hyKE i) _
  -- The graded `p`-basis of `K_E`.
  have hvKE : ∀ a b : KE, vE a ≤ vE b ↔
      W.valuation (algebraMap KE Ω a) ≤ W.valuation (algebraMap KE Ω b) := fun a b =>
    hwF (algebraMap KE F a) (algebraMap KE F b)
  have hyE0 : ∀ i, yE i ≠ 0 := fun i h0 => hz0 i (by
    rw [← hy i, show y i = 0 from congrArg Subtype.val h0, zero_pow (NeZero.ne _)])
  have hBE : GradedPBasis vE p fun a : Fin r → Fin p => ∏ i, yE i ^ (a i : ℕ) :=
    gradedPBasis_radical hn1 hyE hEK hKbox (hasFreeValues_of_pow_eq_self hz hy) hyE0
      (fun s hs => hvalKE s s.2 fun h0 => hs (Subtype.ext h0)) vE hvKE
  -- The immediate extensions.
  have hL : ImmediateOver v wN := by
    refine immediateOver_of_values wN (fun a b => hwF _ _) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨b, hb, h⟩ := hvalC u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨b, hb⟩, h⟩
    · obtain ⟨b, hb, h⟩ := hresC u u.2 hu
      exact ⟨⟨b, hb⟩, h⟩
  have hvalF' : ∀ u ∈ F, u ≠ 0 → ∃ c ∈ KE, W.valuation u = W.valuation c := fun u hu hu0 => by
    obtain ⟨m, hm⟩ := hvalF u hu hu0
    exact ⟨_, hlmKE m, hm⟩
  have hresF : ∀ u ∈ F, W.valuation u = 1 → ∃ d ∈ KE, W.valuation (u - d) < 1 :=
    fun u hu hu1 => exists_valuation_sub_lt_one_of_pow_mem (S := Lθ) (B := B) (E := KE)
      (fun c hc hc1 => hresθ c (hLθ ▸ hc) hc1)
      (fun b hb => by
        obtain ⟨d, hd⟩ := hroot ⟨b, hb⟩
        exact ⟨d, d.2, congrArg Subtype.val hd⟩)
      (hFpow u hu) hu1
  have hLE : ImmediateOver vE WF.valuation := by
    refine immediateOver_of_values WF.valuation hwF (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨d, hd, h⟩ := hvalF' u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨d, hd⟩, h⟩
    · obtain ⟨d, hd, h⟩ := hresF u u.2 hu
      exact ⟨⟨d, hd⟩, h⟩
  -- Lemma 4.2.30 (1) over `K_E`.
  have hmax : IsAlgebraicallyMaximalIn KE W.valuation := by
    have h := h5 n y hy
    rw [hKE] at h
    exact h
  have hLEF : L ⊔ adjoin k (Set.range y) ≤ F := hF ▸ sup_le_sup_right hLLθ _
  have hθLE : θ ∉ L ⊔ adjoin k (Set.range y) := fun h =>
    hD.not_mem (mem_of_mem_sup_of_artinSchreier (n := n)
      (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hBL (hzB i)) hzL h)
  have h5' : ∀ e ∈ KE, ∀ x ∈ L ⊔ adjoin k (Set.range y), θ ^ p - θ ≠ e + (x ^ p - x) :=
    fun e he x hx => artinSchreier_ne_of_isAlgebraicallyMaximalIn hmax hKEP hLEF
      (hLθF hθLθ) hθLE hvalF' hresF he hx
  -- The value grading.
  have hV := isValueGrading_radicalGrading (q := p ^ n) (F := F) hz hz0 hy hLθval
  have hV0 : ∀ u : L, algebraMap L F u ∈ radicalGrading (q := p ^ n) Lθ F y 0 :=
    fun u => ⟨u, hLLθ u.2, by simp; rfl⟩
  have hyV : ∀ a : Fin r → Fin (p ^ n), algebraMap KE F (∏ i, yE i ^ (a i : ℕ)) ∈
      radicalGrading (q := p ^ n) Lθ F y a := fun a => ⟨1, one_mem _, by simp [yE]; rfl⟩
  -- The transcendental pseudo limit and the distance.
  have hT : IsTranscendentalPseudoLimit WF c (algebraMap L F tL) :=
    isTranscendentalPseudoLimit_comap (t := algebraMap L F tL) hc
  have hℓ0 : v y₀B ≠ 0 := (Valuation.ne_zero_iff _).2 fun h0 => hy₀0 (congrArg Subtype.val h0)
  have hglbF : IsGLB (Set.range fun a : B => WF.valuation (algebraMap L F tL - algebraMap B F a))
      (v y₀B) :=
    isGLB_comap (F := F) (fun a : B => algebraMap L F tL - algebraMap B F a) (algebraMap B F y₀B)
      hglb
  -- Lemma A3.6 over `K_E`.
  have hT' : ∀ t ∈ Set.range y, IsIntegral L t := by
    rintro _ ⟨i, rfl⟩
    refine IsIntegral.of_pow (pow_pos hp.pos n) ?_
    rw [hy i]
    exact isIntegral_algebraMap (x := (⟨z i, hBL (hzB i)⟩ : L))
  have hA : ∀ x ∈ L ⊔ adjoin k (Set.range y), ∀ e ∈ KE,
      1 ≤ W.valuation ((θ ^ p - θ) - (x ^ p - x) - e) := fun x hx e he =>
    one_le_valuation_of_not_mem_add (isHenselianIn_of_isCoordinate hC) hT' hKEP
      ((le_sup_left : L ≤ _) hzL) h5' hx he
  have hA36N : ∀ s : L, ∀ e : KE,
      1 ≤ WF.valuation (algebraMap L F (zL - (s ^ p - s)) - algebraMap KE F e) := by
    intro s e
    refine one_le_valuation_comap ?_
    have h := hA s ((le_sup_left : L ≤ _) s.2) e e.2
    exact h
  have hA36 : ∀ P : KE[X], ∀ b : KE, 1 ≤ WF.valuation (algebraMap L F
      ((g₀.map (algebraMap B L)).eval tL) - (aeval (algebraMap L F tL) P ^ p -
        aeval (algebraMap L F tL) P) - algebraMap KE F b) := by
    intro P b
    refine one_le_valuation_comap ?_
    have hPx : s₀ + aeval θ₀ P ∈ L ⊔ adjoin k (Set.range y) :=
      add_mem ((le_sup_left : L ≤ _) hs₀) (aeval_mem (fun e => hKEP e.2)
        ((le_sup_left : L ≤ _) hθ₀L) P)
    have h := hA _ hPx b b.2
    rw [map_sub (algebraMap F Ω), map_sub (algebraMap F Ω), map_sub (algebraMap F Ω),
      map_pow (algebraMap F Ω), hFeval]
    change 1 ≤ W.valuation (((g₀.map (algebraMap B L)).eval tL : L) - _ - (b : Ω))
    rw [hfeval, hg₀]
    convert h using 3
    rw [add_pow_char]
    ring
  -- The tie values.
  have htie : ∀ f₀ ∈ artinSchreierRep B p tL zL, ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN tL (v y₀B) f₀ j ≤ endpointWeight wN tL (v y₀B) f₀ 1) →
      endpointWeight wN tL (v y₀B) f₀ J = endpointWeight wN tL (v y₀B) f₀ 1 →
      ∃ u ∈ radicalGrading (q := p ^ n) Lθ F y 0,
        wN ((hasseDeriv J f₀).eval tL) = WF.valuation u ^ p := by
    rintro f₀ ⟨⟨g, rfl⟩, s, hs⟩ J hJ hle heq
    have hs' : aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) := by
      rw [← hfeval, hs]
      rfl
    obtain ⟨b, hb, hbv⟩ := h4 s s.2 g hs' J hJ
      (fun j hj => (endpointWeight_le_iff (F := F) tL y₀B g j 1).1 (hle j hj))
      ((endpointWeight_eq_iff (F := F) tL y₀B g J 1).1 heq)
    refine ⟨algebraMap B F ⟨b, hb⟩, ⟨b, hBLθ hb, by simp; rfl⟩, ?_⟩
    change WF.valuation (algebraMap L F _) = _
    rw [← map_pow, valuation_eq_iff_of_comap_eq rfl]
    change W.valuation ((((hasseDeriv J (g.map (algebraMap B L))).eval tL : L)) : Ω) =
      W.valuation (b ^ p)
    rw [hasseDeriv_map, hfeval, map_pow]
    exact hbv
  -- The representative.
  have hfRep : g₀.map (algebraMap B L) ∈ artinSchreierRep B p tL zL :=
    ⟨⟨g₀, rfl⟩, ⟨s₀, hs₀⟩, Subtype.ext (by rw [hfeval, hg₀]; rfl)⟩
  have hdegf : (g₀.map (algebraMap B L)).natDegree < p ^ (n + 1) :=
    calc (g₀.map (algebraMap B L)).natDegree ≤ g₀.natDegree := natDegree_map_le
      _ < n + 1 := by omega
      _ < p ^ (n + 1) := Nat.lt_pow_self hp.one_lt
  have hθ₁F : θ - s₀ ∈ F := hLθF (sub_mem hθLθ (hLLθ hs₀))
  have hθ₁0 : (⟨θ - s₀, hθ₁F⟩ : F) ∈ radicalGrading (q := p ^ n) Lθ F y 0 :=
    ⟨θ - s₀, sub_mem hθLθ (hLLθ hs₀), by simp⟩
  have hθ₁ : (⟨θ - s₀, hθ₁F⟩ : F) ^ p - ⟨θ - s₀, hθ₁F⟩ =
      algebraMap F F (algebraMap L F ((g₀.map (algebraMap B L)).eval tL)) := by
    apply Subtype.ext
    change (θ - s₀) ^ p - (θ - s₀) = (((g₀.map (algebraMap B L)).eval tL : L) : Ω)
    rw [hfeval, hg₀, sub_pow_char]
    ring
  -- Kernel 13.
  obtain ⟨g, ⟨⟨g', rfl⟩, s, hs⟩, hdom, -⟩ :=
    exists_dominantIndex_one_of_radical_of_isGLB (K := B) (N := L) (M := F) (E := KE) (Ω := F)
      (W := WF) (v := v) (wN := wN) (x := fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ))
      (V := radicalGrading (q := p ^ n) Lθ F y) (z := zL) (nE := n) (u := zB) (y := yE)
      (deg := id) (vE := vE) (wΩ := WF.valuation)
      (xE := fun a : Fin r → Fin p => ∏ i, yE i ^ (a i : ℕ))
      (VΩ := radicalGrading (q := p ^ n) Lθ F y) hB hL (fun _ => rfl) hV hV0 hT hℓ0 hglbF
      hA36N ⟨y₀B, rfl⟩ htie hx hyE hEK Function.injective_id hyV hBE hLE (fun _ => rfl) hV
      (fun _ _ h => h) hfRep hdegf hθ₁0 hθ₁ hA36
  -- The conclusion in `Ω`.
  refine ⟨s, s.2, g', ?_, fun j hj => ?_⟩
  · rw [← hfeval, hs, sub_pow_char]
    change θ ^ p - θ - ((s : Ω) ^ p - s) = _
    ring
  · exact (endpointWeight_lt_iff (F := F) tL y₀B g' j 1).1 (hdom j hj)

end Core

/-! ### The dominance at a value -/

/-- **The dominance at a value from the named hypotheses** (Volume 9, Theorem 4.4.4, in the form of kernel 13). The hypotheses H1 to H6 imply `DominanceAtValue p r`. -/
theorem dominanceAtValue_of_hypotheses {p r : ℕ} (h1 : BaseValues.{u} p r)
    (h2 : TranscendentalLimit.{u} p r) (h3 : PolynomialRepresentative.{u} p r)
    (h4 : TieValue.{u} p r) (h5 : RootFieldMaximal.{u} p r)
    (h6 : ArchimedeanValues.{u} p r) : DominanceAtValue.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD y₀ hy₀ hy₀0 hglb
  have := h6 k K Ω V W hS z L θ₀ θ hz hC hD
  obtain ⟨c, hc⟩ := h2 k K Ω V W hS z L θ₀ θ hz hC hD
  obtain ⟨s₀, hs₀, g₀, hg₀⟩ := h3 k K Ω V W hS z L θ₀ θ hz hC hD
  exact exists_isLinearlyDominant_of_data rfl hz hC hD (h1 k K Ω V W hS z L θ₀ θ hz hC hD) hc
    hs₀ hg₀ hy₀ hy₀0 hglb (h4 k K Ω V W hS z L θ₀ θ hz hC hD y₀ hy₀ hy₀0 hglb)
    (h5 k K Ω V W hS z L θ₀ θ hz hC hD)

end Singularity.T1DominanceAtValue
