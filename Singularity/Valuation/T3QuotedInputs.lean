/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3FrobeniusLink
import Singularity.Valuation.T2UnionLevels
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The quoted inputs of the split disc

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It states the three results that Section 7.4 of Volume 9 of the handbook takes from outside the section for Proposition 7.4.15 (Proposition 6.9.5), Lemma 7.4.17 (Lemma 6.9.7) and Theorem 7.4.19 (Theorem 6.9.9). Each result is a definition of a proposition, not an axiom. The file also states `AbhyankarDefectless`, the defectless henselization of an Abhyankar base (box L3 of issue #673). It is the input from which `T3KnafKuhlmannFromStability.lean` proves `KnafKuhlmannTrivialBase`. The structure `T3SplitDiscHypotheses` collects them as named fields, in the same way as `Singularity.T3Assembly.T3Hypotheses`.

## Main definitions

* `Singularity.T3QuotedInputs.IsLimit W A y`: the element `y` of `Ω` is a limit of elements of the set `A` for the valuation ring `W`.
* `Singularity.T3QuotedInputs.IsClosedField W A` and `Singularity.T3QuotedInputs.IsSeqComplete W`: a closed subfield, and a sequentially complete field `Ω`.
* `Singularity.T3QuotedInputs.TemkinSplitDisc p`: the theorem of Temkin [Tem13, Theorem 3.2.6] (Theorem 7.4.13, which is Theorem 6.9.2), in the field form that Steps 1 to 3 of the proof of Proposition 7.4.15 take from it with the facts (A1) to (A6).
* `Singularity.T3QuotedInputs.KnafKuhlmannTrivialBase`: the theorem of Knaf and Kuhlmann [KK05, Theorem 3.4] (Theorem 7.4.14, which is Theorem 6.9.4), for a trivially valued algebraically closed base field, in the form that the proof of Lemma 7.4.17 uses.
* `Singularity.T3QuotedInputs.AbhyankarDefectless`: the generalized stability theorem of Kuhlmann [Kuh10, Theorem 1.1] in the Abhyankar case over a trivially valued algebraically closed base field: the henselization of `k(z)` is defectless when the values of `z` are free (Corollary 5.12.4, part 1, for a valuation of rank one). The file `T3KnafKuhlmannFromStability.lean` proves `KnafKuhlmannTrivialBase` from it.
* `Singularity.T3QuotedInputs.IsAnalyticBound k W ζ c`: the family `ζ` is analytically bounded with a bound given by the values of `c` (Definition 3.52.3).
* `Singularity.T3QuotedInputs.PerturbationOfGenerators`: the perturbation of generators, Theorem 3.52.6.
* `Singularity.T3QuotedInputs.T3SplitDiscHypotheses p`: the three named hypotheses.

## The proof

There is nothing to prove. The file gives the statements. The proofs that use them are in the files of box B8.

## The scope

* The library has no analytic curves, no rig-smooth spaces and no completed residue fields of points. So Theorem 7.4.13 cannot be stated in its own words. `TemkinSplitDisc` is its field form. It is the result of Steps 1 and 3 of the proof of Proposition 7.4.15: the theorem of Temkin, applied to the identity of the curve `C` of (A2) at the point `x_ν` of (A3), and read in the fields with the facts (A1) to (A6). The hypothesis also contains the facts (A1) to (A6), since the field form cannot be split into the theorem and the facts without analytic curves. Step 2 (the field `k'` lies in `\hat K_n`) is not in the hypothesis: the conclusion is given for each `n` such that the generators `S` of `k'` have `p ^ n`-th powers in `\hat K`.
* In `TemkinSplitDisc` the field `\hat K_n` is the field of the `a ∈ Ω` with `a ^ p ^ n ∈ \hat K`, and `\hat F_n` is the field that `\hat F` and `\hat K_n` generate. In the handbook `\hat K_n = \hat K(u)` and `\hat F_n = \hat F(u)` with `u = x ^ (1 / p ^ n)`. By Lemma 7.4.12, part 1, `φ_n(\hat K_n) = \hat K`, so the two forms agree.
* `KnafKuhlmannTrivialBase` keeps only the parts of [KK05, Theorem 3.4] that Lemma 7.4.17 uses: the base field is `k` with the trivial valuation, the residue field of `Ω` is `k`, and the conclusion keeps the values of the transcendence basis and the inclusion in the henselization. The part a) of the theorem says more: the values of the basis generate the value group. The part c) with the text after Theorem 2.6.5 of the handbook gives the henselization, because the residue field is algebraically closed.
* `PerturbationOfGenerators` takes the henselization `L = k(ζ)^h` inside an algebraically closed field `Ω`, and it takes the bound in the values of elements `c_i` of `Ω`. The real numbers `C_i` of Definition 3.52.3 are the values `ν(c_i)`. A larger bound is again a bound, and the value group of `Ω` is dense in `ℝ`, so this loses nothing for the uses in Section 7.4. By Lemma 3.52.4 it is enough to check the bound on `k(ζ)`, and `IsAnalyticBound` does so. The Hasse derivatives are the coefficients of the Taylor map `T : k(ζ) → k(ζ)[[Z]]` with `T(ζ_i) = ζ_i + Z_i`.
* `AbhyankarDefectless` uses the form `Singularity.UnionLevels.IsDefectlessIn` of defectlessness: each finite extension `E` of `B = h_Ω(k(z))` inside `Ω` has `[E : B] = e f`, with the value groups and the residue fields of the restrictions of `W`. The field `B` is henselian, so the restriction of `W` is the only extension of the valuation of `B` to `E`, and this is the usual defectlessness.
* Theorem 3.52.6 is a result of the project with a written proof. It is proved in Lean as `T3PerturbGenerators.perturbationOfGenerators_holds`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorems 7.4.13 and 7.4.14, the facts (A1) to (A6), Proposition 7.4.15 and Lemma 7.4.17.
* The handbook, Volume 9, Section 6.9: Theorems 6.9.2 and 6.9.4, Proposition 6.9.5 and Lemma 6.9.7.
* The handbook, Volume 9, Section 3.52: Definition 3.52.3, Lemma 3.52.4 and Theorem 3.52.6.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), 65-119, Theorem 3.2.6 (arXiv:0804.1554, p. 42).
* The handbook, Volume 9, Section 5.11 (Theorem 5.11.9) and Section 5.12 (Theorem 5.12.3 and Corollary 5.12.4).
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010), Theorem 1.1.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Ann. Sci. École Norm. Sup. (4) 38 (2005), 833-846, Theorem 3.4.
-/

open IntermediateField

namespace Singularity

namespace T3QuotedInputs

open T1DescentAssembly

universe u

section Closure

variable {Ω : Type*} [Field Ω]

/-- **A limit.** The element `y` is a limit of elements of `A` for the valuation ring `W`: for each `z ≠ 0` some `a ∈ A` has `v(y - a) < v(z)`. In additive notation, `ν(y - a) > γ` for each value `γ`. -/
def IsLimit (W : ValuationSubring Ω) (A : Set Ω) (y : Ω) : Prop :=
  ∀ z : Ω, z ≠ 0 → ∃ a ∈ A, W.valuation (y - a) < W.valuation z

/-- **A closed subfield.** Each limit of elements of `A` lies in `A`. -/
def IsClosedField (W : ValuationSubring Ω) (A : Subfield Ω) : Prop :=
  ∀ y : Ω, IsLimit W A y → y ∈ A

/-- **A sequentially complete field.** Each Cauchy sequence of `Ω` for the valuation ring `W` has a limit in `Ω`. -/
def IsSeqComplete (W : ValuationSubring Ω) : Prop :=
  ∀ s : ℕ → Ω, (∀ z : Ω, z ≠ 0 → ∃ N, ∀ i ≥ N, ∀ j ≥ N, W.valuation (s i - s j) < W.valuation z) →
    ∃ y : Ω, ∀ z : Ω, z ≠ 0 → ∃ N, ∀ i ≥ N, W.valuation (s i - y) < W.valuation z

theorem isLimit_of_mem (W : ValuationSubring Ω) {A : Set Ω} {y : Ω} (hy : y ∈ A) :
    IsLimit W A y := fun z hz => ⟨y, hy, by
  rw [sub_self, map_zero]
  exact zero_lt_iff.2 (W.valuation.ne_zero_iff.2 hz)⟩

theorem IsLimit.mono {W : ValuationSubring Ω} {A B : Set Ω} {y : Ω} (h : IsLimit W A y)
    (hAB : A ⊆ B) : IsLimit W B y := fun z hz => by
  obtain ⟨a, ha, h1⟩ := h z hz
  exact ⟨a, hAB ha, h1⟩

end Closure

/-- **The theorem of Temkin in the field form** (Volume 9, Theorem 7.4.13 of the handbook, which is Theorem 6.9.2, [Tem13, Theorem 3.2.6], with the facts (A1) to (A6) of Section 7.4, as Steps 1 and 3 of the proof of Proposition 7.4.15, which is Proposition 6.9.5, use them).

Let `k` be algebraically closed of characteristic `p`, and let `Ω` be algebraically closed and sequentially complete for a valuation ring `W` of rank one that is trivial on `k` and has the residue field `k`. Let `K ⊆ \hat K ⊆ \hat F` be subfields of `Ω`, with `\hat K` and `\hat F` closed, and let `F` be a field over `K` with `F ⊆ \hat F`, such that `K` is dense in `\hat K` and `F` is dense in `\hat F`. Let `F` be finitely generated over `K` and separable over `K(t)` for an element `t ∈ F` that is transcendental over `K`, so `F | K` is a separable function field of one variable. Let the value group of `\hat F` be torsion over the value group of `\hat K`, so `\hat F / \hat K` is transcendentally immediate. Then there is a finite set `S` (the generators of the field `k'` of Temkin, which is finite and purely inseparable over `\hat K`) such that: for each `n` with `a ^ p ^ n ∈ \hat K` for all `a ∈ S`, let `\hat K_n` be the field of the `a ∈ Ω` with `a ^ p ^ n ∈ \hat K`, and let `\hat F_n` be the field that `\hat F` and `\hat K_n` generate. Then there are a finite set `B ⊆ \hat F_n` of elements that are separable over `\hat K_n` and an element `T ∈ \hat F_n` such that each element of `\hat F_n` is a limit of elements of `l(T)`, where `l = \hat K_n(B)`.

In the handbook, `l = l' ⊗_{k'} \hat K_n` is the field of constants of the split disc over `\hat K_n` (facts (A4) and (A5)), and `T` is the coordinate at the point over `x_ν` (fact (A6)).

Status of the source: Theorem 7.4.13 is quoted from [Tem13, p. 42]. A reader of the project compared the quote with the paper. The facts (A1) to (A6) are standard facts on analytic curves over complete fields. The handbook does not prove them and did not check them against a textbook. The library has no analytic curves, so the facts (A2) to (A6) cannot be stated in Lean, and this field form contains them. It is not proved in Lean. -/
def TemkinSplitDisc (p : ℕ) : Prop :=
  p.Prime → ∀ (k Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω]
    [ExpChar Ω p] [Algebra k Ω] (W : ValuationSubring Ω), ringKrullDim W = 1 → IsSeqComplete W →
    (∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) →
    (∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) →
    ∀ (K Kc Fc : Subfield Ω) (F : IntermediateField K Ω) (t : Ω),
      K ≤ Kc → Kc ≤ Fc → (∀ a ∈ F, a ∈ Fc) →
      (∀ y ∈ Kc, IsLimit W K y) → (∀ y ∈ Fc, IsLimit W F y) →
      IsClosedField W Kc → IsClosedField W Fc →
      F.FG → t ∈ F → Transcendental K t → (∀ a ∈ F, IsSeparable K⟮t⟯ a) →
      (∀ a ∈ Fc, a ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ b ∈ Kc, W.valuation (a ^ n) = W.valuation b) →
      ∃ S : Finset Ω, (∀ a ∈ S, ∃ e : ℕ, a ^ p ^ e ∈ Kc) ∧
        ∀ n : ℕ, (∀ a ∈ S, a ^ p ^ n ∈ Kc) →
          ∃ (B : Finset Ω) (T : Ω),
            (∀ b ∈ B, b ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)) ∧
              IsSeparable (Kc.comap (iterateFrobenius Ω p n)) b) ∧
            T ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)) ∧
            ∀ y ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)),
              IsLimit W (Subfield.closure
                (insert T ((Kc.comap (iterateFrobenius Ω p n) : Set Ω) ∪ B))) y

/-- **The theorem of Knaf and Kuhlmann over a trivially valued base** (Volume 9, Theorem 7.4.14 of the handbook, which is Theorem 6.9.4 and Theorem 2.6.5, [KK05, Theorem 3.4], with the sentence after Theorem 2.6.5, in the form that the proof of Lemma 7.4.17, which is Lemma 6.9.7, uses).

Let `k` be algebraically closed, and let `Ω` be algebraically closed with a valuation ring `W` that is trivial on `k` and has the residue field `k`. Let `F ⊆ Ω` be a field over `k`, finitely generated over `k`, with the transcendence degree `ρ` over `k`, and let `F` have `ρ` nonzero elements with values that are linearly independent over `ℚ`. Then there is a transcendence basis `x_1, ..., x_ρ ∈ F` of `F` over `k` with values that are linearly independent over `ℚ`, such that `F ⊆ h_Ω(k(x))`.

The hypotheses of [KK05, Theorem 3.4] hold: the valued function field `F | k` has no transcendence defect, because the rational rank of the value group is `ρ` and the residue field of `F` is `k`; the residue extension `k | k` is separable; the trivially valued field `k` is defectless; and the value group is torsion free. Part b) of the theorem gives `τ = 0`, so the basis is `x_1, ..., x_ρ`. Part a) gives the values. Part c) says that `F` lies in the absolute inertia field of `k(x)`, which is the henselization because the residue field `k` is algebraically closed (the text after Theorem 2.6.5 of the handbook). Lemma 3.52.1, part 4, gives the henselization inside `Ω`.

Status of the source: quoted from [KK05, Theorem 3.4]. A reader of the project compared the quote with the paper. It is not proved in Lean. -/
def KnafKuhlmannTrivialBase : Prop :=
  ∀ (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (W : ValuationSubring Ω), (∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) →
    (∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) →
    ∀ (F : IntermediateField k Ω) (ρ : ℕ), F.FG → Algebra.trdeg k F = ρ →
      (∃ z : Fin ρ → Ω, (∀ i, z i ∈ F) ∧ (∀ i, z i ≠ 0) ∧ HasFreeValues W z) →
      ∃ x : Fin ρ → Ω, (∀ i, x i ∈ F) ∧ AlgebraicIndependent k x ∧ (∀ i, x i ≠ 0) ∧
        HasFreeValues W x ∧
        ∀ a ∈ F, a ∈ henselization W.valuation (adjoin k (Set.range x))

/-- **The henselization of an Abhyankar base is defectless** (Volume 9, Corollary 5.12.4, part 1, of the handbook, with Theorem 5.11.9 and Theorem 5.12.3, and [Kuh10, Theorem 1.1] in the Abhyankar case).

Let `k` be algebraically closed, and let `Ω` be algebraically closed with a valuation ring `W` that is trivial on `k` and has the residue field `k`. Let `z_1, ..., z_m ∈ Ω` be nonzero with values that are linearly independent over `ℤ` (`HasFreeValues`). Then the henselization `B = h_Ω(k(z))` is defectless: each field `E` with `B ⊆ E ⊆ Ω` and `E` finite over `B` has `[E : B] = (Γ_E : Γ_B) [κ_E : κ_B]` (`Singularity.UnionLevels.IsDefectlessIn`).

The field `k(z)` is a valued function field over `k` without transcendence defect: its transcendence degree is `m`, the rational rank of its value group is `m`, and its residue field is `k`. The trivially valued field `k` is defectless. So [Kuh10, Theorem 1.1] says that `k(z)` is a defectless field, and then its henselization is defectless. The values of `z` are free, so `z` is algebraically independent over `k` (`Singularity.algebraicIndependent_of_valuation_laurentMonomial`). For a valuation of rank one and `k` of characteristic `p > 0` this is Corollary 5.12.4, part 1, which the handbook proves without [Kuh10] from Theorem 5.11.9. In characteristic `0` the residue field has characteristic `0`, and each valued field of residue characteristic `0` is defectless.

Box L1 of issue #673 uses the same statement for the limit step of `LimitStepFacts` (`Singularity.T3LimitStepRF.henselizationDefect_eq_one_of_abhyankarDefectless`).

Status of the source: quoted from [Kuh10, Theorem 1.1]. The handbook has a second proof for rank one in Sections 5.11 and 5.12, which only the writer has read. It is not proved in Lean. -/
def AbhyankarDefectless : Prop :=
  ∀ (k Ω : Type u) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (W : ValuationSubring Ω), (∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) →
    (∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) →
    ∀ (m : ℕ) (z : Fin m → Ω), (∀ i, z i ≠ 0) → HasFreeValues W z →
      UnionLevels.IsDefectlessIn W (henselization W.valuation (adjoin k (Set.range z))).toSubfield

section Bound

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **An analytic bound** (Volume 9, Definition 3.52.3 of the handbook, with Lemma 3.52.4). Let `E = k(ζ_0, ..., ζ_n)`. There is a homomorphism of `k`-algebras `T : E → E[[Z_0, ..., Z_n]]` with `T(ζ_i) = ζ_i + Z_i`, the Taylor map, and its coefficients, the Hasse derivatives `∂^{[α]}(g)`, satisfy `ν(∂^{[α]}(g)) ≥ ν(g) - Σ_i α_i ν(c_i)` for each `g ∈ E`. In multiplicative notation this is `v(∂^{[α]}(g)) · Π_i v(c_i) ^ α_i ≤ v(g)`. So the real numbers `C_i = ν(c_i)` are a bound for `(ζ, ν)`. When `ζ` is algebraically independent, `T` exists and is unique. -/
def IsAnalyticBound (W : ValuationSubring Ω) {n : ℕ} (ζ c : Fin (n + 1) → Ω) : Prop :=
  ∃ T : adjoin k (Set.range ζ) →ₐ[k] MvPowerSeries (Fin (n + 1)) (adjoin k (Set.range ζ)),
    (∀ i, T ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩ =
      MvPowerSeries.C ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩ + MvPowerSeries.X i) ∧
    ∀ (g : adjoin k (Set.range ζ)) (α : Fin (n + 1) →₀ ℕ),
      W.valuation ((MvPowerSeries.coeff α (T g) : adjoin k (Set.range ζ)) : Ω) *
        ∏ i, W.valuation (c i) ^ α i ≤ W.valuation (g : Ω)

end Bound

/-- **The perturbation of generators** (Volume 9, Theorem 3.52.6 of the handbook). Let `ζ = (ζ_0, ..., ζ_n)` be algebraically independent over `k`, let the valuation of `Ω` have rank one and be not trivial on `k(ζ)`, and let the values of `c` be a bound for `(ζ, ν)`. Let `L = h_Ω(k(ζ))`, and let `ζ' ∈ L ^ (n + 1)` with `ν(ζ'_i - ζ_i) > ν(c_i)` for each `i`. Then `ζ'` is algebraically independent over `k` and `h_Ω(k(ζ')) = L`.

In the handbook the conclusion is `h_L(k(ζ')) = L`. The field `L` is henselian, so `h_L(k(ζ')) = h_Ω(k(ζ'))` by Lemma 7.4.12, part 2 (Lemma 3.52.1, part 1).

Status of the source: a result of the project with a written proof (Section 3.52). The proof is new and not in a journal. It is proved in Lean as `T3PerturbGenerators.perturbationOfGenerators_holds`. -/
def PerturbationOfGenerators : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (W : ValuationSubring Ω),
    ringKrullDim W = 1 → ∀ (n : ℕ) (ζ c ζ' : Fin (n + 1) → Ω), AlgebraicIndependent k ζ →
      (∃ a ∈ adjoin k (Set.range ζ), a ≠ 0 ∧ W.valuation a ≠ 1) → IsAnalyticBound k W ζ c →
      (∀ i, ζ' i ∈ henselization W.valuation (adjoin k (Set.range ζ))) →
      (∀ i, W.valuation (ζ' i - ζ i) < W.valuation (c i)) →
      AlgebraicIndependent k ζ' ∧
        henselization W.valuation (adjoin k (Set.range ζ')) =
          henselization W.valuation (adjoin k (Set.range ζ))

/-- **The inputs of the split disc.** The three named statements that Section 7.4 of Volume 9 of the handbook takes from outside the section for Proposition 7.4.15, Lemma 7.4.17 and Theorem 7.4.19. None of them is proved in Lean. -/
structure T3SplitDiscHypotheses (p : ℕ) : Prop where
  /-- Volume 9, Theorem 7.4.13, which is Theorem 6.9.2, [Tem13, Theorem 3.2.6], in the field form with the facts (A1) to (A6). Quoted. -/
  temkin : TemkinSplitDisc.{u} p
  /-- Volume 9, Theorem 7.4.14, which is Theorem 6.9.4, [KK05, Theorem 3.4], over a trivially valued base. Quoted. -/
  knafKuhlmann : KnafKuhlmannTrivialBase.{u}
  /-- Volume 9, Theorem 3.52.6, the perturbation of generators. A result of the project with a written proof. -/
  perturbation : PerturbationOfGenerators.{u}

end T3QuotedInputs

end Singularity
