/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Fundamental
import Singularity.Statements.Embedded
import Singularity.Algebra.Multiplicity
import Singularity.Algebra.MvHasse
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Target T: the method of Jung for fourfolds in large characteristic

This file states the results of Section 3.21 of Volume 9 of the handbook (track TT, Target T) with the cited inputs as named hypotheses, and it proves the parts that are elementary.

Target T is resolution of 4-folds over an algebraically closed field of characteristic `p > 24 = 4!`. Theorem 3.21.7 of the handbook is [Cut09, Theorem 14.4] in dimension 4: under the hypotheses below, each valuation of a function field of dimension 4 dominates a regular local ring (`WeakLocalUniformizationInDim p 4`). Corollary 3.21.9 adds the patching statement of Zariski and gets a resolution.

The statements are definitions of type `Prop`. They are not axioms, and the library does not prove the open ones. Each hypothesis of a theorem is an explicit argument.

## Main definitions

* `Singularity.TargetT.LocalMonomializationInDim`: the local form of `Emb(P^n)` (Lemma 3.21.2). Along a valuation of `k(x_1, ..., x_n)`, a nonzero element becomes a unit times a monomial in a regular system of parameters. For `n = 4` this is open.
* `Singularity.TargetT.AlbaneseBoundInDim`: the theorem of Albanese (Hypothesis 3.21.3). There is a complete normal model whose closed points have multiplicity at most `n!`.
* `Singularity.TargetT.ReductionParametersInDim`: [Cut09, Theorem 4.1]. A local ring with an infinite residue field has a system of parameters whose ideal has the multiplicity of the maximal ideal.
* `Singularity.TargetT.AbhyankarLemmaInDim`: the form of the lemma of Abhyankar (Hypothesis 3.21.4) that Step 4 of the proof of Theorem 3.21.7 uses, together with the fundamental inequality and [Cut09, p. 46].
* `Singularity.TargetT.ResolutionAlgClosedInDim`: resolution of varieties of dimension at most `n` over algebraically closed fields of characteristic `p`.
* `Singularity.TargetT.PatchingZariskiInDim`: Conjecture 3.21.8, patching of local uniformizations without a finite set.
* `Singularity.TargetT.JungLocalUniformizationFour`: Theorem 3.21.7 with its cited inputs as hypotheses.

## Main results

* `Singularity.TargetT.resolutionAlgClosedInDim_of_resolutionInDim`: resolution over all fields gives resolution over algebraically closed fields.
* `Singularity.TargetT.resolution_of_jung_four`: Corollary 3.21.9. Theorem 3.21.7, its inputs and Conjecture 3.21.8 give resolution of 4-folds for `p > 24`.
* `Singularity.TargetT.regularModification_of_jung_four`: Theorem 3.21.7 and Theorem 3.24.4 with `Fund_4` give `Res_4^pr` for `p > 24`.
* `Singularity.TargetT.coeff_single_hasseDeriv`: the coefficient of `x_j` in `D^α F` is `(α_j + 1) c_(α + e_j)`.
* `Singularity.TargetT.exists_linear_coeff_ne_zero_iff`: Lemma 3.21.13 for one homogeneous form, for polynomials (not power series). Some `D^α F` with `|α| = e - 1` has a nonzero linear part if and only if `F` is not a polynomial in the `x_i^p`.
* `Singularity.TargetT.exists_linear_coeff_ne_zero_of_not_dvd`: the case `p ∤ e` of Lemma 3.21.13.
* `Singularity.TargetT.example_3_21_14_identity`: the identity behind Example 3.21.14.
* `Singularity.TargetT.hermitian_pow_identity` and `Singularity.TargetT.hermitian_sum_identity`: the identity behind Example 3.21.10.
* `Singularity.TargetT.exists_minimal_subset`, `Singularity.TargetT.prod_pow_blowup` and `Singularity.TargetT.remainder_sum_lt`: the combinatorial core of [Cut09, Lemma 14.3] (Lemma 3.69.2 of the handbook).

## The proof

The two corollaries are applications of the hypotheses. The Hasse derivative results use `Singularity.Algebra.MvHasse.coeff_hasseDeriv`: the coefficient of `x^γ` in `D^α F` is `binom(γ + α, α)` times the coefficient of `x^(γ + α)`, and `binom(e_j + α, α) = α_j + 1`. A monomial `x^β` of `F` with `p ∤ β_i` gives `α = β - e_i`. The identities are computations in a commutative ring, with `(a + b)^q = a^q + b^q` for `q = p^m` in characteristic `p`.

For Lemma 14.3, let `ā_i` be `a_i` modulo `e`. If `∑ ā_i ≥ e`, take a set `T` that is minimal with `∑_T ā_i ≥ e`, and blow up the ideal of the `y_i` with `i ∈ T`. In the chart of `y_j`, the exponent of `y_j` becomes `∑_T a_i`, the exponents of the `y_i` with `i ∉ T` do not change, and each `y_i` with `i ∈ T` and `i ≠ j` becomes `y_j t_i`, where `t_i` is a new parameter or a unit. So the new exponent of `t_i` is `a_i` or `0`. Then the sum of the remainders becomes smaller (`remainder_sum_lt`), and after finitely many blowups it is less than `e`.

## What is not proved

This file does not prove Theorem 3.21.7. The hypotheses of `JungLocalUniformizationFour` are the inputs that Section 3.21 of the handbook names as hypotheses (3.21.3 and 3.21.4), the reduction parameters of [Cut09, Theorem 4.1] and `LocalMonomializationInDim`. Some of them are theorems, but their proofs are long and not in Mathlib. The proof in the handbook also uses standard facts of commutative algebra that the statement does not list: the multiplicity in finite extensions [ZS60, VIII.10, Theorem 24], the theorem of Nagata on multiplicity 1, the normality of the completion of an excellent normal local ring, the subspace theorem of Zariski, the integral closure of a complete local domain, the fundamental inequality, the discriminant criterion for étale algebras, the finiteness of the integral closure with Zariski's Main Theorem, Hensel's lemma, the multiplicity of a hypersurface and composite valuations. Lemma 3.21.2, Lemma 3.21.6 and Example 3.21.10 are not in Lean beyond the identities above. The geometric part of Lemma 14.3 (the regular system of parameters after a blowup) is not in Lean.

The definitions differ from the handbook in these points.

* `LocalMonomializationInDim` asks for an affine model `A` that contains a given finite set `s ⊆ V`, not for a sequence of local blowups. It asks this for each valuation ring that contains `k` and each finite set, so it contains local uniformization of `k(x_1, ..., x_n)` for finite sets, and it is stronger than what the proof of Theorem 3.21.7 needs. The proof uses only valuations with residue field `k` and the set `{x_1, ..., x_n, f}` (Definition 3.69.1 of the handbook). Its proof from `Emb(P^n)` needs, besides Lemma 3.21.2, the monomial blowups of Zariski and composite valuations.
* `AlbaneseBoundInDim` asks for a complete normal model, not a projective one, and bounds the multiplicity at closed points. The proof uses only the local ring at the center of the valuation.
* `PatchingZariskiInDim` and `ResolutionAlgClosedInDim` cover the varieties of dimension at most `n`, not only dimension `n`. In dimension at most 3 the conclusion is a theorem of Cossart and Piltant.

## References

* Volume 9, Sections 3.21, 3.24 and 3.69 of the handbook.
* [Cut09] S. D. Cutkosky, *Resolution of singularities for 3-folds in positive characteristic*, Amer. J. Math. 131 (2009).
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra*, Volume II, 1960.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial Finsupp

universe u

namespace Singularity.TargetT

/-! ### The hypotheses -/

/-- The local form of `Emb(P^n)` (Lemma 3.21.2 of the handbook). Let `k` be algebraically closed of characteristic `p`, let `K = k(x_1, ..., x_n)` be a purely transcendental function field, and let `V` be a valuation of `K/k`. For each finite subset `s` of `V` and each nonzero `f ∈ s`, there is an affine model `A` of `K/k` with `s ⊆ A ⊆ V` such that the local ring of `A` at the center of `V` is regular, and `f` is a unit times a monomial in a regular system of parameters of this local ring.

For `n = 4`, `Emb(P^4)` gives this statement, and it is open. -/
def LocalMonomializationInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (x : Fin n → K), AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
    ∀ s : Finset K, (∀ y ∈ s, y ∈ V) → ∀ f ∈ s, f ≠ 0 →
      ∃ (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V), IsAffineModel A ∧ (s : Set K) ⊆ A ∧
        IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) ∧
        ∃ t : Finset (Localization.AtPrime (valuationCenter V A h)),
          IsRegularSystemOfParameters t ∧ ∃ a : A, (a : K) = f ∧
            ∃ (ε : (Localization.AtPrime (valuationCenter V A h))ˣ)
              (c : Localization.AtPrime (valuationCenter V A h) → ℕ),
              algebraMap A (Localization.AtPrime (valuationCenter V A h)) a =
                ε * ∏ y ∈ t, y ^ c y

/-- The theorem of Albanese (Hypothesis 3.21.3 of the handbook, [Cut09, Theorem 1.4]): each function field `K` of transcendence degree `n` over an algebraically closed field `k` of characteristic `p` has a complete normal model whose local rings at closed points have multiplicity at most `n!`.

The multiplicity is `Singularity.Algebra.samuelMultiplicity` of the maximal ideal, with `d = n`. -/
def AlbaneseBoundInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∃ M : Set (Subalgebra k K), IsCompleteNormalModel k M ∧
        ∀ A ∈ M, ∀ (P : Ideal A) [P.IsMaximal],
          Singularity.Algebra.samuelMultiplicity (maximalIdeal (Localization.AtPrime P))
            (Localization.AtPrime P) n ≤ n.factorial

/-- [Cut09, Theorem 4.1], or [ZS60, VIII.10, Theorem 22]: let `R` be a noetherian local ring of dimension `n` with an infinite residue field. Then there are `x_1, ..., x_n` in the maximal ideal such that the ideal `(x_1, ..., x_n)` has the same multiplicity as the maximal ideal.

This is a known theorem, and it is a hypothesis here. -/
def ReductionParametersInDim (n : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    Infinite (ResidueField R) → ringKrullDim R = (n : WithBot ℕ∞) →
      ∃ x : Fin n → R, (∀ i, x i ∈ maximalIdeal R) ∧
        Singularity.Algebra.samuelMultiplicity (Ideal.span (Set.range x)) R n =
          Singularity.Algebra.samuelMultiplicity (maximalIdeal R) R n

/-- The form of the lemma of Abhyankar (Hypothesis 3.21.4 of the handbook) that Step 4 of the proof of Theorem 3.21.7 uses. Let `k` be algebraically closed of characteristic `p`, let `K*` be the fraction field of `k[[y_1, ..., y_n]]`, and let `L*/K*` be a finite extension of degree less than `p`, generated by an element `r` that is integral over `k[[y]]`, such that the discriminant of `1, r, ..., r^(m-1)` is a unit times a monomial in the `y_i`. Then `L* = K*`, or there are a prime `q ≠ p` and `s ∈ L*` with `s ∉ K*` and `s^q` a monomial in the `y_i`.

The proof uses three facts. Since the discriminant is a unit away from `y_1 ⋯ y_n = 0`, the extension is unramified there. The fundamental inequality and the degree bound show that the ramification at each `(y_i)` is tame. Then the lemma of Abhyankar ([Cut09, Theorem 14.1 and Corollary 14.2]) gives `L* ⊆ K*(y^(1/N))` with `p ∤ N`, and Kummer theory gives `s` ([Cut09, p. 46]). This is a known theorem, and it is a hypothesis here. -/
def AbhyankarLemmaInDim (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (K L : Type u) [Field K] [Field L]
    [Algebra (MvPowerSeries (Fin n) k) K] [IsFractionRing (MvPowerSeries (Fin n) k) K]
    [Algebra K L] [FiniteDimensional K L], Module.finrank K L < p →
    ∀ r : L, IntermediateField.adjoin K {r} = ⊤ →
      (∃ g : Polynomial (MvPowerSeries (Fin n) k),
        g.Monic ∧ Polynomial.aeval r (g.map (algebraMap (MvPowerSeries (Fin n) k) K)) = 0) →
      (∃ (ε : MvPowerSeries (Fin n) k) (c : Fin n →₀ ℕ), IsUnit ε ∧
        Algebra.discr K (fun i : Fin (Module.finrank K L) => r ^ (i : ℕ)) =
          algebraMap (MvPowerSeries (Fin n) k) K (ε * MvPowerSeries.monomial c 1)) →
      Module.finrank K L = 1 ∨ ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ ∃ s : L, s ∉ Set.range (algebraMap K L) ∧
        ∃ c : Fin n →₀ ℕ,
          s ^ q = algebraMap K L (algebraMap (MvPowerSeries (Fin n) k) K (MvPowerSeries.monomial c 1))

/-- Resolution of singularities for varieties of dimension at most `n` over algebraically closed fields of characteristic `p`. This is `ResolutionInDim p n` for algebraically closed fields. -/
def ResolutionAlgClosedInDim (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsVariety X f], topologicalKrullDim X ≤ n → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- Patching in the form of Zariski (Conjecture 3.21.8 of the handbook): if each valuation of each function field of dimension `n` over an algebraically closed field of characteristic `p` dominates a regular local ring (`LU_n^-`, without a finite set), then each variety of dimension at most `n` over such a field has a resolution.

For `n = 4` this is open, also as a theorem about the method of Zariski in characteristic 0. -/
def PatchingZariskiInDim (p n : ℕ) : Prop :=
  WeakLocalUniformizationInDim.{u} p n → ResolutionAlgClosedInDim.{u} p n

/-- Theorem 3.21.7 of the handbook ([Cut09, Theorem 14.4] in dimension 4), with its cited inputs as hypotheses: for each prime `p > 24`, the reduction parameters, the bound of Albanese, the lemma of Abhyankar and the local form of `Emb(P^4)` give `LU_4^-`.

The file does not prove the statement. The docstring of the file lists the facts of commutative algebra that the proof also uses. -/
def JungLocalUniformizationFour : Prop :=
  ∀ p : ℕ, p.Prime → 24 < p → ReductionParametersInDim.{u} 4 → AlbaneseBoundInDim.{u} p 4 →
    AbhyankarLemmaInDim.{u} p 4 → LocalMonomializationInDim.{u} p 4 →
      WeakLocalUniformizationInDim.{u} p 4

/-! ### The corollaries -/

/-- Resolution over all fields of characteristic `p` gives resolution over the algebraically closed ones. -/
theorem resolutionAlgClosedInDim_of_resolutionInDim {p n : ℕ} (h : ResolutionInDim.{u} p n) :
    ResolutionAlgClosedInDim.{u} p n :=
  fun k _ _ _ X f _ hX => h k X f hX

/-- Corollary 3.21.9 of the handbook: Theorem 3.21.7, its cited inputs and patching in the form of Zariski give resolution of 4-folds over algebraically closed fields of characteristic `p > 24`. -/
theorem resolution_of_jung_four (hJ : JungLocalUniformizationFour.{u}) {p : ℕ} (hp : p.Prime)
    (h24 : 24 < p) (hRed : ReductionParametersInDim.{u} 4) (hAlb : AlbaneseBoundInDim.{u} p 4)
    (hAbh : AbhyankarLemmaInDim.{u} p 4) (hLM : LocalMonomializationInDim.{u} p 4)
    (hPatch : PatchingZariskiInDim.{u} p 4) : ResolutionAlgClosedInDim.{u} p 4 :=
  hPatch (hJ p hp h24 hRed hAlb hAbh hLM)

/-- Theorem 3.21.7 with Theorem 3.24.4 of the handbook: if the inputs of Theorem 3.21.7 hold and `Fund_4` holds, then each integral variety of dimension 4 over an algebraically closed field of characteristic `p > 24` has a regular modification (`Res_4^pr`). -/
theorem regularModification_of_jung_four (hJ : JungLocalUniformizationFour.{u})
    (h3244 : resolution_iff_weakLocalUniformization_fundamental_four.{u}) {p : ℕ} (hp : p.Prime)
    (h24 : 24 < p) (hRed : ReductionParametersInDim.{u} 4) (hAlb : AlbaneseBoundInDim.{u} p 4)
    (hAbh : AbhyankarLemmaInDim.{u} p 4) (hLM : LocalMonomializationInDim.{u} p 4)
    (hFund : FundamentalTheoremInDim.{u} p 4) : RegularModificationInDim.{u} p 4 :=
  (h3244 p hp).1 (hJ p hp h24 hRed hAlb hAbh hLM) hFund

/-! ### Lemma 3.21.13: the first level of maximal contact -/

section Hasse

open Singularity.Algebra.MvHasse

variable {σ : Type*}

/-- `binom(e_j + α, α) = α_j + 1`. -/
theorem choose_single_one_add (α : σ →₀ ℕ) (j : σ) : choose (single j 1 + α) α = α j + 1 := by
  classical
  rw [choose_eq_prod_of_subset _ α (Finset.subset_insert j α.support),
    Finset.prod_eq_single j]
  · rw [Finsupp.add_apply, single_eq_same, Nat.add_comm 1 (α j), Nat.choose_succ_self_right]
  · intro i _ hij
    rw [Finsupp.add_apply, single_eq_of_ne hij, zero_add, Nat.choose_self]
  · intro h
    exact absurd (Finset.mem_insert_self j _) h

variable {R : Type*} [CommSemiring R]

/-- The coefficient of `x_j` in `D^α F` is `(α_j + 1)` times the coefficient of `x^(α + e_j)` in `F`. -/
theorem coeff_single_hasseDeriv (α : σ →₀ ℕ) (j : σ) (F : MvPolynomial σ R) :
    (hasseDeriv α F).coeff (single j 1) = ((α j + 1 : ℕ) : R) * F.coeff (single j 1 + α) := by
  rw [coeff_hasseDeriv, choose_single_one_add]

end Hasse

section HasseCharP

open Singularity.Algebra.MvHasse

variable {σ R : Type*} [CommRing R] [IsDomain R] (p : ℕ) [CharP R p]

/-- Lemma 3.21.13 of the handbook, for one form. Let `R` be a domain of characteristic `p` and let `F` be a polynomial whose monomials all have degree `e`. Then some `D^α F` with `|α| + 1 = e` has a nonzero coefficient of some `x_j` if and only if `F` is not a polynomial in `x_1^p, ..., x_n^p`. -/
theorem exists_linear_coeff_ne_zero_iff {F : MvPolynomial σ R} {e : ℕ}
    (hF : ∀ β ∈ F.support, degree β = e) :
    (∃ α : σ →₀ ℕ, ∃ j : σ, degree α + 1 = e ∧ (hasseDeriv α F).coeff (single j 1) ≠ 0) ↔
      ¬ ∃ g, expand p g = F := by
  classical
  constructor
  · rintro ⟨α, j, -, h⟩ hg
    rw [coeff_single_hasseDeriv] at h
    have hdvd := (exists_expand_eq_iff F).mp hg (single j 1 + α)
      (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h)) j
    rw [Finsupp.add_apply, single_eq_same, Nat.add_comm] at hdvd
    exact left_ne_zero_of_mul h ((CharP.cast_eq_zero_iff R p _).mpr hdvd)
  · intro hne
    rw [exists_expand_eq_iff] at hne
    push Not at hne
    obtain ⟨β, hβ, i, hi⟩ := hne
    have hβi : 1 ≤ β i := Nat.one_le_iff_ne_zero.mpr fun h0 => hi (by rw [h0]; exact dvd_zero p)
    have hle : single i 1 ≤ β := Finsupp.single_le_iff.mpr hβi
    have hsum : single i 1 + (β - single i 1) = β := add_tsub_cancel_of_le hle
    refine ⟨β - single i 1, i, ?_, ?_⟩
    · have hdeg : degree (single i 1 + (β - single i 1)) = degree β := by rw [hsum]
      rw [map_add, degree_single] at hdeg
      rw [← hF β hβ, ← hdeg, Nat.add_comm]
    · rw [coeff_single_hasseDeriv, hsum]
      have hβi' : (single i 1 + (β - single i 1) : σ →₀ ℕ) i = β i := by rw [hsum]
      rw [Finsupp.add_apply, single_eq_same] at hβi'
      have hcast : (β - single i 1 : σ →₀ ℕ) i + 1 = β i := by omega
      rw [hcast]
      exact mul_ne_zero (fun h0 => hi ((CharP.cast_eq_zero_iff R p _).mp h0))
        (MvPolynomial.mem_support_iff.mp hβ)

/-- The case `p ∤ e` of Lemma 3.21.13: if `F ≠ 0` is a form of degree `e` and `p ∤ e`, then some `D^α F` with `|α| + 1 = e` has a nonzero linear part. -/
theorem exists_linear_coeff_ne_zero_of_not_dvd {F : MvPolynomial σ R} {e : ℕ} (hF0 : F ≠ 0)
    (hF : ∀ β ∈ F.support, degree β = e) (hpe : ¬ p ∣ e) :
    ∃ α : σ →₀ ℕ, ∃ j : σ, degree α + 1 = e ∧ (hasseDeriv α F).coeff (single j 1) ≠ 0 := by
  classical
  refine (exists_linear_coeff_ne_zero_iff p hF).mpr ?_
  rintro hg
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.mp hF0
  have hmem : β ∈ F.support := MvPolynomial.mem_support_iff.mpr hβ
  have hdiv := (exists_expand_eq_iff F).mp hg β hmem
  apply hpe
  rw [← hF β hmem, degree_apply]
  exact Finset.dvd_sum fun i _ => hdiv i

end HasseCharP

/-! ### The identities of Examples 3.21.10 and 3.21.14 -/

/-- The identity of Example 3.21.14: for `2r ≤ p`, `(z + x^r + x^(p-r))^2 - (2 + x^(p-2r)) x^p = z^2 + 2z(x^r + x^(p-r)) + x^(2r)`. It holds in each commutative ring. -/
theorem example_3_21_14_identity {R : Type*} [CommRing R] (x z : R) {r p : ℕ} (h : 2 * r ≤ p) :
    (z + x ^ r + x ^ (p - r)) ^ 2 - (2 + x ^ (p - 2 * r)) * x ^ p =
      z ^ 2 + 2 * z * (x ^ r + x ^ (p - r)) + x ^ (2 * r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : 2 * r + s - r = r + s := by omega
  have h2 : 2 * r + s - 2 * r = s := by omega
  rw [h1, h2]
  ring

/-- The identity of Example 3.21.10: in characteristic `p`, with `q = p^m`, `(a + t b)^(q + 1) = (a^q + t^q b^q)(a + t b)`. -/
theorem hermitian_pow_identity {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m : ℕ) (a b t : R) :
    (a + t * b) ^ (p ^ m + 1) = (a ^ p ^ m + t ^ p ^ m * b ^ p ^ m) * (a + t * b) := by
  rw [pow_succ, add_pow_char_pow, mul_pow]

/-- The expansion of Example 3.21.10: with `F(x) = ∑ x_i^(q+1)` and `q = p^m` in characteristic `p`, `F(x + t u) = F(x) + t ∑ x_i^q u_i + t^q ∑ u_i^q x_i + t^(q+1) F(u)`. -/
theorem hermitian_sum_identity {R ι : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m : ℕ) (s : Finset ι) (x u : ι → R) (t : R) :
    ∑ i ∈ s, (x i + t * u i) ^ (p ^ m + 1) =
      ∑ i ∈ s, x i ^ (p ^ m + 1) + t * ∑ i ∈ s, x i ^ p ^ m * u i +
        t ^ p ^ m * ∑ i ∈ s, u i ^ p ^ m * x i + t ^ (p ^ m + 1) * ∑ i ∈ s, u i ^ (p ^ m + 1) := by
  have key : ∀ i, (x i + t * u i) ^ (p ^ m + 1) = x i ^ (p ^ m + 1) + t * (x i ^ p ^ m * u i) +
      t ^ p ^ m * (u i ^ p ^ m * x i) + t ^ (p ^ m + 1) * u i ^ (p ^ m + 1) := by
    intro i
    rw [hermitian_pow_identity p m]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-! ### The combinatorial core of [Cut09, Lemma 14.3] -/

section Monomial

variable {ι : Type*} [DecidableEq ι]

/-- Each finite set `s` with `∑_s b_i ≥ e` contains a set `T` with `∑_T b_i ≥ e` that is minimal: removing one element of `T` gives a sum less than `e`. -/
theorem exists_minimal_subset (e : ℕ) (b : ι → ℕ) :
    ∀ s : Finset ι, e ≤ ∑ i ∈ s, b i →
      ∃ T ⊆ s, e ≤ ∑ i ∈ T, b i ∧ ∀ j ∈ T, ∑ i ∈ T.erase j, b i < e := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    by_cases h : ∀ j ∈ s, ∑ i ∈ s.erase j, b i < e
    · exact ⟨s, subset_rfl, hs, h⟩
    · push Not at h
      obtain ⟨j, hj, hle⟩ := h
      obtain ⟨T, hT, h1, h2⟩ := ih (s.erase j) (Finset.erase_ssubset hj) hle
      exact ⟨T, hT.trans (Finset.erase_subset _ _), h1, h2⟩

/-- The monomial in the chart of `y_j` of the blowup of `(y_i : i ∈ T)`: if `y_i = y_j t_i` for `i ∈ T` with `i ≠ j`, then `∏_T y_i^(a_i) = y_j^(∑_T a_i) ∏_(T - j) t_i^(a_i)`. -/
theorem prod_pow_blowup {R : Type*} [CommMonoid R] {T : Finset ι} {j : ι} (hj : j ∈ T)
    (y t : ι → R) (a : ι → ℕ) (hy : ∀ i ∈ T, i ≠ j → y i = y j * t i) :
    ∏ i ∈ T, y i ^ a i = y j ^ (∑ i ∈ T, a i) * ∏ i ∈ T.erase j, t i ^ a i := by
  have hS : ∑ i ∈ T, a i = a j + ∑ i ∈ T.erase j, a i := (Finset.add_sum_erase T a hj).symm
  have hP : ∏ i ∈ T, y i ^ a i = y j ^ a j * ∏ i ∈ T.erase j, y i ^ a i :=
    (Finset.mul_prod_erase T (fun i => y i ^ a i) hj).symm
  have h1 : ∏ i ∈ T.erase j, y i ^ a i = ∏ i ∈ T.erase j, (y j ^ a i * t i ^ a i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [hy i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), mul_pow]
  rw [hP, hS, pow_add, h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]

/-- The sum of the remainders modulo `e` goes down. Let `T ⊆ s` with `∑_T ā_i ≥ e`, where `ā_i = a_i mod e`, and let `j ∈ T` with `∑_(T - j) ā_i < e`. Let `a'` be the exponents after the blowup in the chart of `y_j`: `a'_j = ∑_T a_i`, `a'_i ∈ {a_i, 0}` for the other `i ∈ T`, and `a'_i = a_i` for `i ∈ s` outside `T`. Then `∑_s a'_i mod e < ∑_s a_i mod e`. -/
theorem remainder_sum_lt (e : ℕ) {s T : Finset ι} (hT : T ⊆ s) {j : ι} (hj : j ∈ T)
    (a a' : ι → ℕ) (hTe : e ≤ ∑ i ∈ T, a i % e) (hmin : ∑ i ∈ T.erase j, a i % e < e)
    (hj' : a' j = ∑ i ∈ T, a i) (hT' : ∀ i ∈ T.erase j, a' i = a i ∨ a' i = 0)
    (hout : ∀ i ∈ s, i ∉ T → a' i = a i) :
    ∑ i ∈ s, a' i % e < ∑ i ∈ s, a i % e := by
  have hout' : ∑ i ∈ s \ T, a' i % e = ∑ i ∈ s \ T, a i % e :=
    Finset.sum_congr rfl fun i hi => by
      rw [hout i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2]
  have hs' : ∑ i ∈ s, a' i % e = ∑ i ∈ s \ T, a' i % e + ∑ i ∈ T, a' i % e :=
    (Finset.sum_sdiff hT (f := fun i => a' i % e)).symm
  have hs : ∑ i ∈ s, a i % e = ∑ i ∈ s \ T, a i % e + ∑ i ∈ T, a i % e :=
    (Finset.sum_sdiff hT (f := fun i => a i % e)).symm
  rw [hs', hs, hout']
  suffices hT2 : ∑ i ∈ T, a' i % e < ∑ i ∈ T, a i % e by omega
  set X := ∑ i ∈ T, a i % e with hX
  have hX2 : X = a j % e + ∑ i ∈ T.erase j, a i % e :=
    (Finset.add_sum_erase T (fun i => a i % e) hj).symm
  have hlt2 : X - e < e := by
    have := Nat.mod_lt (a j) (show 0 < e by omega)
    omega
  have hmodj : a' j % e = X - e := by
    rw [hj', Finset.sum_nat_mod, ← hX, Nat.mod_eq_sub_mod hTe, Nat.mod_eq_of_lt hlt2]
  have herase : ∑ i ∈ T.erase j, a' i % e ≤ ∑ i ∈ T.erase j, a i % e := by
    refine Finset.sum_le_sum fun i hi => ?_
    rcases hT' i hi with h | h
    · rw [h]
    · rw [h, Nat.zero_mod]
      exact Nat.zero_le _
  have hT'' : ∑ i ∈ T, a' i % e = a' j % e + ∑ i ∈ T.erase j, a' i % e :=
    (Finset.add_sum_erase T (fun i => a' i % e) hj).symm
  rw [hT'', hmodj]
  omega

end Monomial

end Singularity.TargetT
