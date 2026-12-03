/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1LocalUniformization
import Singularity.Valuation.T1Henselization
import Singularity.Valuation.AbhyankarSubfieldBasis
import Singularity.Valuation.Chevalley

/-!
# The assembly of the descent for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ r`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file `Singularity/Valuation/T1LocalUniformization.lean` deduces Target T1 from the proposition `Singularity.T1LocalUniformization.T1Descent`, the output of the descent. This file deduces `T1Descent p r` from eight named propositions. Each one is a statement of the handbook, or a part of one. The file does not prove them. It proves the steps that connect them.

## The setting

Let `k`, `K` and `V` be as in Target T1. Let `Ω` be an algebraic closure of `K`, and let `W` be a valuation subring of `Ω` with `W ∩ K = V` (`Singularity.T1DescentAssembly.IsT1Setting`). For an intermediate field `F` of `Ω/k`, `F^h` is the henselization `Singularity.henselization W.valuation F`. The field `K` is the field `F` of the handbook, and `K^h` is the henselization of the image of `K` in `Ω`.

The file defines two notions of Section 4.5 of the handbook (Volume 9).

* `IsCoordinate k W z L θ`: `θ` is a coordinate of `L` over the henselian monomial base `B = k(z)^h`. That is, `z, θ` are algebraically independent over `k`, `L = k(z, θ)^h`, `L/B` is immediate, and the distance of `θ` to `B` is finite.
* `IsDefectStep p k W L θ`: `L(θ)/L` is an Artin-Schreier defect step. That is, `θ^p - θ ∈ L`, `θ ∉ L`, and `L(θ)/L` is immediate.

## The proof

1. The value group of `V` is `ℤ ^ r`. So there are `x_1, ..., x_r ∈ K` whose values are a basis of the value group (`exists_isValueBasis`, proved).
2. There is `t` such that `(x, t)` is a `p`-basis of `K` (`PBasisExists`, Proposition 3.55.7).
3. If `t` is a limit of elements of `k(x)`, then `K ⊆ k(x, t)^h` (`CompleteCase`, Proposition 3.55.3). The Taylor points then follow from the density (`hasTaylorPoints_of_dense`, proved).
4. If `t` has a finite distance to `k(x)`, then the chain of Proposition 4.5.14 (`ChainExists`) and the defect step of Proposition 4.5.12 (`DefectStep`) give a coordinate of `K^h(y)` over `k(y)^h` (proved by induction on the chain). The tame descent of Proposition 4.6.2 (`TameDescent`) gives a coordinate `V'` of `K^h` over `k(x)^h`. The density of Lemma 4.5.1 (`HenselizationDense`) gives `s ∈ K` near `V'`. The perturbation lemma (`Perturbation`, Lemma 4.5.18) says that `s` is a coordinate. Lemma 4.6.12 (`TaylorPoints`) gives the Taylor points of `s`. This is Theorem 4.6.15, part 1.
5. In both cases there is `s ∈ K` with `K ⊆ k(x, s)^h`, `x, s` algebraically independent and Taylor points for `s`. Then `E = k(x, s)` has all the properties in `T1Descent` (`exists_chart_of_le_henselization`, proved). The extension `K/E` is separable because the henselization is separable over `E`. It is finite because `K` is finitely generated over `k`. The field `E` is dense in `K` by the density of `E` in `E^h`.

## Main results

* `Singularity.T1DescentAssembly.DescentHypotheses`: the eight named hypotheses.
* `Singularity.T1DescentAssembly.t1Descent_of_hypotheses`: the hypotheses give `T1Descent p r`.
* `Singularity.T1DescentAssembly.localUniformizationDefectOneFinitelyGenerated_of_hypotheses`: the hypotheses give the statement of Target T1.
* `Singularity.T1DescentAssembly.exists_chart_of_le_henselization`: step 5 of the proof.
* `Singularity.T1DescentAssembly.isSeparable_of_le_henselization` and `Singularity.T1DescentAssembly.denseSubfield_of_le_henselization`: if `K ⊆ E^h`, then `K/E` is separable and `E` is dense in `K`.
* `Singularity.T1DescentAssembly.hasTaylorPoints_of_dense`: an element that is a limit of elements of a subfield has Taylor points over it.
* `Singularity.T1DescentAssembly.exists_coordinate_of_chain`: the induction on the chain of defect steps.

## The hypotheses

* `HenselizationDense`: Lemma 4.5.1 (density). Each intermediate field `F` of `Ω/k` is dense in `F^h`.
* `PBasisExists`: Proposition 3.55.7. A basis of values extends to a `p`-basis.
* `CompleteCase`: Proposition 3.55.3, part 2. The complete case.
* `ChainExists`: Proposition 4.5.14, parts 2 and 3. The chain of defect steps.
* `DefectStep`: Proposition 4.5.12. One defect step over a henselian monomial base.
* `TameDescent`: Proposition 4.6.2, with Proposition 4.5.14, part 1. The tame descent.
* `Perturbation`: Lemma 4.5.18 (and Lemma 4.5.9, Lemma A7.1 of the notes). The perturbation lemma.
* `TaylorPoints`: Lemma 4.6.12. One point for finitely many polynomials.

## What is not proved

* The eight hypotheses above are not proved in this file.
* `DefectStep` is the content of Theorem 4.4.4 over each henselian monomial base. The merged kernels of Levels 2 to 5 prove parts of Theorem 4.4.4 under their own hypotheses. For example `Singularity.exists_dominantIndex_one_of_descent_of_artinSchreier` (kernel 13) has the hypotheses `hm`, `hF₀`, `hE`, `htie` and `h2b`. By the notes of issue #509, the inputs that are still open there are `hglb` (the greatest lower bound), Lemma A3.6 over `K_E` (it needs the defectless property of `K_E`; this is `hm`) and `hval` (the endpoint is a value). This file does not connect these kernels to `DefectStep`.
* `ChainExists` contains the whole proof of Proposition 4.5.14, parts 1 to 3: the `p`-part of the Galois group (step (e) of the proof), Lemma 4.5.16 (St1), and the standard facts (St2) to (St4) and (St6).
* `TameDescent` contains the whole proof of Proposition 4.6.2, with Lemma 4.6.1 and the lemmas of Section 4.5 that it uses. The merged modules `Singularity.Valuation.T1DescentGrading` and `Singularity.Valuation.T1DescentAverage` prove parts of it. This file does not use them.
* The hypotheses are stated for each `p` with `CharP k p`. The handbook treats the case `p > 0`. The proofs in this file do not use that `p` is prime.
* Target T1 is not proved here.

## References

* The handbook, Volume 9, Proposition 3.55.3, Proposition 3.55.7, Section 4.5 (Lemma 4.5.1, Proposition 4.5.12, Proposition 4.5.14, Lemma 4.5.18) and Section 4.6 (Proposition 4.6.2, Lemma 4.6.12, Theorem 4.6.15).
-/

open Polynomial IntermediateField IsLocalRing
open scoped algebraAdjoinAdjoin

namespace Singularity

namespace T1DescentAssembly

universe u

open T1RationalChart T1LocalUniformization

/-! ### Restriction of values -/

section Comap

variable {K L : Type*} [Field K] [Field L]

/-- The restriction of a valuation subring compares values in the same way as the valuation subring. -/
theorem valuation_le_iff_of_comap_eq {A : ValuationSubring L} {B : ValuationSubring K}
    {f : K →+* L} (h : A.comap f = B) (a b : K) :
    B.valuation a ≤ B.valuation b ↔ A.valuation (f a) ≤ A.valuation (f b) := by
  subst h
  exact Valuation.isEquiv_of_val_le_one (v := (A.comap f).valuation) (v' := A.valuation.comap f)
    (fun x => by
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]) a b

/-- The strict form of `valuation_le_iff_of_comap_eq`. -/
theorem valuation_lt_iff_of_comap_eq {A : ValuationSubring L} {B : ValuationSubring K}
    {f : K →+* L} (h : A.comap f = B) (a b : K) :
    B.valuation a < B.valuation b ↔ A.valuation (f a) < A.valuation (f b) := by
  rw [← not_le, ← not_le, valuation_le_iff_of_comap_eq h]

/-- The form of `valuation_le_iff_of_comap_eq` for equal values. -/
theorem valuation_eq_iff_of_comap_eq {A : ValuationSubring L} {B : ValuationSubring K}
    {f : K →+* L} (h : A.comap f = B) (a b : K) :
    B.valuation a = B.valuation b ↔ A.valuation (f a) = A.valuation (f b) := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_le_iff_of_comap_eq h,
    valuation_le_iff_of_comap_eq h]

/-- An element has value 1 for the restriction if and only if its image has value 1. -/
theorem valuation_eq_one_iff_of_comap_eq {A : ValuationSubring L} {B : ValuationSubring K}
    {f : K →+* L} (h : A.comap f = B) (a : K) :
    B.valuation a = 1 ↔ A.valuation (f a) = 1 := by
  have := valuation_eq_iff_of_comap_eq h a 1
  rwa [map_one, map_one, map_one] at this

/-- A ring homomorphism maps a Laurent monomial to the Laurent monomial of the images. -/
theorem map_laurentMonomial {n : ℕ} (f : K →+* L) (x : Fin n → K) (a : Fin n → ℤ) :
    f (laurentMonomial x a) = laurentMonomial (fun i => f (x i)) a := by
  simp [laurentMonomial, map_prod, map_zpow₀]

/-- Let `y_i ^ n₀ = f(x_i)`. Then `(y^a) ^ n₀ = f(x^a)` for each Laurent monomial. -/
theorem laurentMonomial_pow_eq {n n₀ : ℕ} (f : K →+* L) {x : Fin n → K} {y : Fin n → L}
    (hy : ∀ i, y i ^ n₀ = f (x i)) (a : Fin n → ℤ) :
    laurentMonomial y a ^ n₀ = f (laurentMonomial x a) := by
  rw [map_laurentMonomial, laurentMonomial, laurentMonomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hy i, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

end Comap

/-! ### The definitions -/

section Defs

variable {Ω : Type*} [Field Ω]

/-- The values of `x_1, ..., x_n` are a basis of the value group of `V`. That is, the `x_i` are not zero, the values of the Laurent monomials `x^a` with `a ≠ 0` are not 1, and each value is the value of a Laurent monomial. These are the first three fields of `Singularity.T1RationalChart.IsRationalChartData`. -/
structure IsValueBasis {K : Type*} [Field K] (V : ValuationSubring K) {n : ℕ} (x : Fin n → K) :
    Prop where
  /-- The elements are not zero. -/
  ne_zero : ∀ i, x i ≠ 0
  /-- The values are linearly independent over `ℤ`. -/
  independent : ∀ a : Fin n → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0
  /-- Each value is the value of a Laurent monomial. -/
  value : ∀ y : K, y ≠ 0 → ∃ a : Fin n → ℤ, V.valuation y = V.valuation (laurentMonomial x a)

/-- The data of Target T1 for the rational rank `r`: `K` is a function field over `k` with `trdeg_k K = r + 1`, and `V` is a valuation subring of `K` of dimension 1, with residue field `k` and a finitely generated value group of rational rank `r`. These are the hypotheses of `Singularity.T1LocalUniformization.T1Descent`. -/
structure IsT1Data (r : ℕ) (k K : Type*) [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] : Prop where
  /-- The field `K` is finitely generated over `k`. -/
  isFunctionField : IsFunctionField k K
  /-- The transcendence degree is `r + 1`. -/
  trdeg : Algebra.trdeg k K = (r + 1 : ℕ)
  /-- The valuation has rank 1. -/
  ringKrullDim_eq : ringKrullDim V = 1
  /-- The residue field is `k`. -/
  residue_surjective : Function.Surjective (algebraMap k (ResidueField V))
  /-- The value group is finitely generated. -/
  finite : Module.Finite ℤ (Additive V.ValueGroupˣ)
  /-- The rational rank is `r`. -/
  rationalRank_eq : rationalRank V = r

/-- The setting of Sections 4.5 and 4.6 of the handbook (Volume 9). The data `(k, K, V)` are as in Target T1, `Ω` is a field over `K`, and `W` is a valuation subring of `Ω` with `W ∩ K = V`. In the hypotheses of this file `Ω` is algebraically closed and algebraic over `K`. -/
structure IsT1Setting (r : ℕ) (k K Ω : Type*) [Field k] [Field K] [Algebra k K] [Field Ω]
    [Algebra K Ω] (V : ValuationSubring K) [Algebra k V] (W : ValuationSubring Ω) : Prop where
  /-- The data of Target T1. -/
  data : IsT1Data r k K V
  /-- The valuation subring `W` extends `V`. -/
  comap_eq : W.comap (algebraMap K Ω) = V

/-- The values of `z_1, ..., z_n` are linearly independent over `ℤ`. With `z` algebraically independent over `k`, this makes `k(z)^h` a henselian monomial base in the sense of Section 4.5 of the handbook (Volume 9). -/
def HasFreeValues (W : ValuationSubring Ω) {n : ℕ} (z : Fin n → Ω) : Prop :=
  ∀ a : Fin n → ℤ, W.valuation (laurentMonomial z a) = 1 → a = 0

/-- **A coordinate** (Volume 9, Section 4.5 of the handbook, the setting). The element `θ` is a coordinate of the field `L` over the henselian monomial base `B = k(z)^h`:

* `z_1, ..., z_n, θ` are algebraically independent over `k`, so `θ` is transcendental over `B`;
* `L = k(z, θ)^h`, which is `B(θ)^h`;
* `L/B` is immediate: each value of `L` is a value of `B`, and each element of value 1 of `L` has the residue of an element of `B`;
* the distance of `θ` to `B` is finite: there is `y ≠ 0` with `v(θ - b) ≤ v(y)` for each `b ∈ B`, in additive notation. -/
structure IsCoordinate (k : Type*) [Field k] [Algebra k Ω] (W : ValuationSubring Ω) {n : ℕ}
    (z : Fin n → Ω) (L : IntermediateField k Ω) (θ : Ω) : Prop where
  /-- The elements `z_1, ..., z_n, θ` are algebraically independent over `k`. -/
  algebraicIndependent : AlgebraicIndependent k (fun o : Option (Fin n) => o.elim θ z)
  /-- The field `L` is `k(z, θ)^h`. -/
  henselization_eq : henselization W.valuation (adjoin k (insert θ (Set.range z))) = L
  /-- Each value of `L` is a value of `B`. -/
  value : ∀ u ∈ L, u ≠ 0 →
    ∃ b ∈ henselization W.valuation (adjoin k (Set.range z)), W.valuation u = W.valuation b
  /-- Each residue of `L` is a residue of `B`. -/
  residue : ∀ u ∈ L, W.valuation u = 1 →
    ∃ b ∈ henselization W.valuation (adjoin k (Set.range z)), W.valuation (u - b) < 1
  /-- The distance of `θ` to `B` is finite. -/
  distance : ∃ y : Ω, y ≠ 0 ∧
    ∀ b ∈ henselization W.valuation (adjoin k (Set.range z)), W.valuation y ≤ W.valuation (θ - b)

/-- **A defect step** (Volume 9, Section 4.5 of the handbook, the setting). The extension `L(θ)/L` is an Artin-Schreier defect step: `θ^p - θ ∈ L`, `θ ∉ L`, and `L(θ)/L` is immediate. In characteristic `p` the polynomial `X^p - X - g` has no root in `L` if it has one root outside `L`, so `L(θ)/L` has degree `p`. -/
structure IsDefectStep (p : ℕ) (k : Type*) [Field k] [Algebra k Ω] (W : ValuationSubring Ω)
    (L : IntermediateField k Ω) (θ : Ω) : Prop where
  /-- The element `θ^p - θ` lies in `L`. -/
  artinSchreier : θ ^ p - θ ∈ L
  /-- The element `θ` does not lie in `L`. -/
  not_mem : θ ∉ L
  /-- Each value of `L(θ)` is a value of `L`. -/
  value : ∀ u ∈ L ⊔ adjoin k {θ}, u ≠ 0 → ∃ b ∈ L, W.valuation u = W.valuation b
  /-- Each residue of `L(θ)` is a residue of `L`. -/
  residue : ∀ u ∈ L ⊔ adjoin k {θ}, W.valuation u = 1 → ∃ b ∈ L, W.valuation (u - b) < 1

variable [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω] {W : ValuationSubring Ω} {n : ℕ}
  {z : Fin n → Ω} {L : IntermediateField k Ω} {θ : Ω}

/-- A coordinate of `L` lies in `L`. -/
theorem IsCoordinate.mem (h : IsCoordinate k W z L θ) : θ ∈ L := by
  rw [← h.henselization_eq]
  exact (isHenselizationIn_henselization W.valuation _).le
    (subset_adjoin k _ (Set.mem_insert θ _))

end Defs

/-! ### The hypotheses -/

section Hypotheses

/-- **Density** (Volume 9, Lemma 4.5.1 of the handbook, with Section 3.45, fact (b)). In the setting of Target T1, each intermediate field `F` of `Ω/k` is dense in its henselization `F^h`: for `z ∈ F^h` and `y ≠ 0` there is `c ∈ F` with `v(z - c) > v(y)`, in additive notation. The handbook assumes that the valuation is not trivial on `F`. If it is trivial on `F`, then `F` is henselian and `F^h = F`, so the statement holds also in this case. The proof uses the rank one: the completion of `F` is henselian. -/
def HenselizationDense (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W →
      ∀ (F : IntermediateField k Ω) (z y : Ω), z ∈ henselization W.valuation F → y ≠ 0 →
        ∃ c ∈ F, W.valuation (z - c) < W.valuation y

/-- **The `p`-basis** (Volume 9, Proposition 3.55.7, parts 1 and 2 of the handbook). In the setting of Target T1, let the values of `x_1, ..., x_r` be a basis of the value group. Then there is `t ∈ K` such that `(x, t)` is a `p`-basis of `K`. For such `t`, the elements `x_1, ..., x_r, t` are algebraically independent over `k`, and `K/k(x, t)` is finite and separable. The hypothesis states only the algebraic independence and the separability. -/
def PBasisExists (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsT1Data r k K V → ∀ x : Fin r → K, IsValueBasis V x →
      ∃ t : K, AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) ∧
        Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K

/-- **The complete case** (Volume 9, Proposition 3.55.3, part 2 of the handbook). In the setting of Target T1, let the values of `x_1, ..., x_r` be a basis of the value group, let `x, t` be algebraically independent over `k`, and let `K/k(x, t)` be separable. Let `Λ(t) = ∞`, that is, `t` is a limit of elements of `k(x)`. Then `h(E) = K^h` for `E = k(x, t)`, so `E ⊆ K ⊆ E^h`. The hypothesis states the inclusion of the image of `K` in the henselization of the image of `E`. The proposition asks that `K/k(x)` is immediate. This follows from the basis of values and the residue field `k` (Proposition 3.55.7, part 2). -/
def CompleteCase (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (x : Fin r → K) (t : K), IsValueBasis V x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) →
      Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K →
      (∀ y : K, y ≠ 0 → ∃ c ∈ adjoin k (Set.range x), V.valuation (t - c) < V.valuation y) →
        (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
          ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω))

/-- **The chain** (Volume 9, Proposition 4.5.14, parts 2 and 3 of the handbook). In the setting of Target T1, let the values of `x_1, ..., x_r` be a basis of the value group, let `x, t` be algebraically independent over `k`, and let `K/k(x, t)` be separable. Let the distance of `t` to `k(x)` be finite. Then there are `n₀ ≥ 1` prime to `p` and `y_1, ..., y_r ∈ Ω` with `y_i ^ n₀ = x_i`, and a tower `L_0 ⊆ L_1 ⊆ ... ⊆ L_n` of defect steps `L_{i+1} = L_i(θ_i)` with `L_n = K^h(y)`, such that `t` is a coordinate of `L_0` over `k(y)^h`.

The proposition assumes `m ≥ 2` through Theorem 4.1.2. For `r = 1` the hypothesis has no instance, because the distance of `t` to `k(x)` is then infinite (Volume 9, Corollary 3.55.8, part 3, and Remark 4.6.7). The fact that the Galois group of the chain is a `p`-group is step (e) of the proof. The merged module `Singularity.Valuation.T1TowerPGroup` proves the group theory of this step, and `Singularity.Valuation.T1RamificationCharacter` proves Lemmas A6.1 to A6.3 of the notes (the tame part of stage A6). This file does not use them. -/
def ChainExists (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (x : Fin r → K) (t : K), IsValueBasis V x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) →
      Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K →
      (∃ y : K, y ≠ 0 ∧ ∀ c ∈ adjoin k (Set.range x), V.valuation y ≤ V.valuation (t - c)) →
        ∃ (n₀ : ℕ) (y : Fin r → Ω) (n : ℕ) (θ : ℕ → Ω) (L : ℕ → IntermediateField k Ω),
          0 < n₀ ∧ n₀.Coprime p ∧ (∀ i, y i ^ n₀ = algebraMap K Ω (x i)) ∧
          IsCoordinate k W y (L 0) (algebraMap K Ω t) ∧
          (∀ i < n, IsDefectStep p k W (L i) (θ i) ∧ L (i + 1) = L i ⊔ adjoin k {θ i}) ∧
          L n = henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
            adjoin k (Set.range y)

/-- **One defect step over a henselian monomial base** (Volume 9, Proposition 4.5.12 of the handbook). In the setting of Target T1, let `B = k(z)^h` be a henselian monomial base with `r` elements `z_i`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Then there is `c ∈ L` such that `θ - c` is a coordinate of `L(θ)` over `B`. The proposition gives also `g - ℘(c) = f_1(θ₀)` with `J(f_1) = 1`. The hypothesis states only the coordinate.

The proof in the handbook goes through Theorem 4.4.4. The Lean kernels for Theorem 4.4.4 (for example `Singularity.exists_dominantIndex_one_of_descent_of_artinSchreier`) still need the greatest lower bound (`hglb`), Lemma A3.6 over `K_E` with the defectless property of `K_E` (`hm`), and `hval` (the endpoint is a value). This file does not connect them to this hypothesis. -/
def DefectStep (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∃ c ∈ L, IsCoordinate k W z (L ⊔ adjoin k {θ}) (θ - c)

/-- **The tame descent** (Volume 9, Proposition 4.6.2 of the handbook, with Proposition 4.5.14, part 1). In the setting of Target T1, let the values of `x_1, ..., x_r` be a basis of the value group, let `n₀ ≥ 1` be prime to `p`, and let `y_i ^ n₀ = x_i`. Let `θ` be a coordinate of `M = K^h(y)` over `K' = k(y)^h`. Then there is a coordinate `V'` of `K^h` over `k(x)^h`.

In the notation of the handbook, `F` is our `K` and `K = k(x)`. The proposition gives `V = y^{-a} T_a ∈ F^h` with `F^h = K^h(V)^h`, `V` transcendental over `K^h` and `dist(V, K^h) < ∞`. Then `F^h = k(x, V)^h` (Proposition 4.6.4, part 1, through Lemma 3.52.1, part 3), and `F^h/K^h` is immediate (Proposition 4.5.14, part 1). So `V` is a coordinate of `F^h` over `K^h` (Proposition 4.6.4, part 2). The proposition assumes `m ≥ 2`. With Lemma 4.5.18 in place of Lemma 4.5.9, its proof does not use `m ≥ 2` (Remark 4.6.9, item (B7)). The merged modules `Singularity.Valuation.T1DescentGrading` and `Singularity.Valuation.T1DescentAverage` prove Lemma 4.6.1 and steps of the proof. This file does not use them. -/
def TameDescent (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (x : Fin r → K) (n₀ : ℕ) (y : Fin r → Ω) (θ : Ω),
      IsValueBasis V x → 0 < n₀ → n₀.Coprime p → (∀ i, y i ^ n₀ = algebraMap K Ω (x i)) →
      IsCoordinate k W y (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
        adjoin k (Set.range y)) θ →
        ∃ θ' : Ω, IsCoordinate k W (fun i => algebraMap K Ω (x i))
          (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) θ'

/-- **Perturbation** (Volume 9, Lemma 4.5.18 of the handbook; Lemma 4.5.9 for `m ≥ 2`; Lemma A7.1 of the notes of issue #509). In the setting of Target T1, let `B = k(z)^h` be a henselian monomial base with `r` elements `z_i`, let `θ` be a coordinate of `L` over `B` with the distance `δ`, and let `θ' ∈ L` with `v(θ' - θ) > δ`, in additive notation. Then `θ'` is a coordinate of `L` over `B`. The lemma gives also that the distance of `θ'` is `δ`. Here `v(θ' - θ) > δ` is given by an element `y₀ ≠ 0` with `v(θ - b) ≤ v(y₀) < v(θ' - θ)` for each `b ∈ B`. -/
def Perturbation (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ θ' y₀ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ → θ' ∈ L → y₀ ≠ 0 →
      (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation y₀ ≤ W.valuation (θ - b)) →
      W.valuation (θ' - θ) < W.valuation y₀ → IsCoordinate k W z L θ'

/-- **Taylor points** (Volume 9, Lemma 4.6.12 of the handbook). In the setting of Target T1, let the values of `x_1, ..., x_r` be a basis of the value group, and let `s ∈ K` be a coordinate of `K^h` over `k(x)^h`. Then `s` has Taylor points over `k(x)` (`Singularity.T1RationalChart.HasTaylorPoints`). This is the lemma for `z = x`, `L = K^h` and the coordinate `s`. Parts 1 and 2 of the lemma give `ν(P^{[j]}(c)) + jγ > ν(P(s))` for each `j ≥ 1`, in additive notation, and this is the inequality of `HasTaylorPoints`. The lemma is stated for nonconstant polynomials over `k(z)` in `Ω`. For a constant polynomial the condition is empty, and the embedding of `K` in `Ω` carries the statement to `K`. -/
def TaylorPoints (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (x : Fin r → K) (s : K), IsValueBasis V x →
      IsCoordinate k W (fun i => algebraMap K Ω (x i))
        (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
        (algebraMap K Ω s) →
        HasTaylorPoints V (adjoin k (Set.range x)) s

/-- **The hypotheses of the descent.** The eight named statements of the handbook that this file uses. None of them is proved here. -/
structure DescentHypotheses (p r : ℕ) : Prop where
  /-- Lemma 4.5.1. -/
  dense : HenselizationDense.{u} p r
  /-- Proposition 3.55.7. -/
  pBasis : PBasisExists.{u} p r
  /-- Proposition 3.55.3, part 2. -/
  complete : CompleteCase.{u} p r
  /-- Proposition 4.5.14, parts 2 and 3. -/
  chain : ChainExists.{u} p r
  /-- Proposition 4.5.12. -/
  defect : DefectStep.{u} p r
  /-- Proposition 4.6.2. -/
  tame : TameDescent.{u} p r
  /-- Lemma 4.5.18. -/
  perturb : Perturbation.{u} p r
  /-- Lemma 4.6.12. -/
  taylor : TaylorPoints.{u} p r

end Hypotheses

/-! ### The basis of values -/

/-- **A basis of values** (Volume 9, Proposition 3.55.7, part 2 of the handbook, the first sentence). If the value group of `V` is finitely generated of rational rank `r`, then there are `x_1, ..., x_r ∈ K` whose values are a basis of the value group. -/
theorem exists_isValueBasis {K : Type*} [Field K] (V : ValuationSubring K)
    [Module.Finite ℤ (Additive V.ValueGroupˣ)] {r : ℕ} (hr : rationalRank V = r) :
    ∃ x : Fin r → K, IsValueBasis V x := by
  obtain ⟨e⟩ := nonempty_valueGroup_linearEquiv_fin V hr
  let b : Module.Basis (Fin r) ℤ (Additive V.ValueGroupˣ) := Module.Basis.ofEquivFun e
  have hx : ∀ i, ∃ z : K,
      V.valuation z = ((Additive.toMul (b i) : V.ValueGroupˣ) : V.ValueGroup) :=
    fun i => V.valuation_surjective _
  choose x hx using hx
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by
    have := hx i
    rw [h, map_zero] at this
    exact (Additive.toMul (b i)).ne_zero this.symm
  refine ⟨x, ⟨hx0, (linearIndependent_valuation_iff V hx0).mp ?_, fun z hz =>
    exists_valuation_eq_laurentMonomial_of_basis V b hx hz⟩⟩
  convert b.linearIndependent using 1
  funext i
  apply Additive.toMul.injective
  ext
  simp [hx i]

/-! ### Taylor points -/

section Taylor

variable {L F L' F' : Type*} [Field L] [Field F] [Algebra F L] [Field L'] [Field F']
  [Algebra F' L']

/-- **Transfer of Taylor points.** Let `f : L → L'` be a ring homomorphism, and let `e : F ≃ F'` be compatible with `f`. If `f(t)` has Taylor points over `F'` for `W'`, then `t` has Taylor points over `F` for the restriction of `W'` to `L`. -/
theorem hasTaylorPoints_comap (f : L →+* L') (e : F ≃+* F')
    (he : ∀ a, f (algebraMap F L a) = algebraMap F' L' (e a)) {W' : ValuationSubring L'} {t : L}
    (h : HasTaylorPoints W' F' (f t)) : HasTaylorPoints (W'.comap f) F t := by
  classical
  intro S hS
  obtain ⟨c', hc'⟩ := h (S.image (Polynomial.map (e : F →+* F'))) (by
    intro P' hP'
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    exact (Polynomial.map_ne_zero_iff e.injective).2 (hS P hP))
  refine ⟨e.symm c', fun P hP j hj => ?_⟩
  have hfe : f.comp (algebraMap F L) = (algebraMap F' L').comp (e : F →+* F') := RingHom.ext he
  have h1 := hc' (P.map (e : F →+* F')) (Finset.mem_image_of_mem _ hP) j hj
  have hcoef : e ((taylor (e.symm c') P).coeff j) =
      (taylor c' (P.map (e : F →+* F'))).coeff j := by
    rw [taylor_coeff, taylor_coeff, hasseDeriv_map, eval_map]
    conv_rhs => rw [← RingEquiv.apply_symm_apply e c']
    exact (eval₂_at_apply (e : F →+* F') (e.symm c')).symm
  have haeval : f (aeval t P) = aeval (f t) (P.map (e : F →+* F')) := by
    rw [aeval_def, aeval_def, hom_eval₂, hfe, eval₂_map]
  rw [valuation_lt_iff_of_comap_eq rfl, map_mul, map_pow, map_sub, he, he,
    RingEquiv.apply_symm_apply, hcoef, haeval]
  exact h1

/-- The value of `Q(z)` is at most `M B^N`, if the coefficients of `Q` have values at most `M`, `Q` has degree at most `N`, `1 ≤ B` and `v(z) ≤ B`. -/
theorem valuation_eval_le_of_coeff_le (W : ValuationSubring L) (Q : L[X]) {M B : W.ValueGroup}
    {N : ℕ} (hN : Q.natDegree ≤ N) (hM : ∀ i, W.valuation (Q.coeff i) ≤ M) (hB : 1 ≤ B)
    {z : L} (hz : W.valuation z ≤ B) : W.valuation (Q.eval z) ≤ M * B ^ N := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [map_mul, map_pow]
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul' (hM i) ((pow_le_pow_left' hz i).trans (pow_le_pow_right' hB hi'))

/-- **Taylor points from density.** Let `t` be transcendental over `F`, and let `t` be a limit of elements of `F`: for each `y ≠ 0` there is `c ∈ F` with `v(t - c) > v(y)`, in additive notation. Then `t` has Taylor points over `F`.

For a finite set of nonzero polynomials `P`, let `M_P` be the largest value of a coefficient of `P`, and let `R` be the larger of `v(t)` and 1. For `v(t - c) ≤ 1` each Taylor coefficient `P^{[j]}(c)` has value at most `M_P R^{deg P}`. So the point `c` is a Taylor point if `v(t - c) < v(P(t)) / (M_P R^{deg P})` for each `P`, and `v(t - c) < 1`. -/
theorem hasTaylorPoints_of_dense (W : ValuationSubring L) {t : L}
    (htr : ∀ P : F[X], P ≠ 0 → aeval t P ≠ 0)
    (hden : ∀ y : L, y ≠ 0 → ∃ c : F, W.valuation (t - algebraMap F L c) < W.valuation y) :
    HasTaylorPoints W F t := by
  classical
  intro S hS
  obtain ⟨R, hR1, hRt⟩ : ∃ R : L, 1 ≤ W.valuation R ∧ W.valuation t ≤ W.valuation R := by
    by_cases h : 1 ≤ W.valuation t
    · exact ⟨t, h, le_rfl⟩
    · exact ⟨1, by rw [map_one], by rw [map_one]; exact (not_le.1 h).le⟩
  have hR0 : R ≠ 0 := by
    rintro rfl
    rw [map_zero] at hR1
    exact absurd hR1 (not_le.2 zero_lt_one)
  have hmax : ∀ P : F[X], ∃ i, ∀ j, W.valuation (algebraMap F L (P.coeff j)) ≤
      W.valuation (algebraMap F L (P.coeff i)) := by
    intro P
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1))
      (fun j => W.valuation (algebraMap F L (P.coeff j))) ⟨0, by simp⟩
    refine ⟨i, fun j => ?_⟩
    by_cases hj : j ≤ P.natDegree
    · exact hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero, map_zero]
      exact zero_le
  choose ip hip using hmax
  have hcoeff0 : ∀ P ∈ S, algebraMap F L (P.coeff (ip P)) ≠ 0 := by
    intro P hP h0
    have h1 := hip P P.natDegree
    rw [h0, map_zero, le_zero_iff, map_eq_zero, map_eq_zero_iff _ (algebraMap F L).injective]
      at h1
    exact hS P hP (leadingCoeff_eq_zero.1 h1)
  -- The bound `v(P(t)) / (M_P R^{deg P})` as the value of an element.
  let yP : F[X] → L := fun P =>
    aeval t P * (algebraMap F L (P.coeff (ip P)) * R ^ P.natDegree)⁻¹
  let y' : F[X] → L := fun P => if W.valuation (yP P) ≤ 1 then yP P else 1
  have hyP0 : ∀ P ∈ S, yP P ≠ 0 := fun P hP =>
    mul_ne_zero (htr P (hS P hP)) (inv_ne_zero (mul_ne_zero (hcoeff0 P hP) (pow_ne_zero _ hR0)))
  have hy'0 : ∀ P ∈ S, y' P ≠ 0 := by
    intro P hP
    simp only [y']
    split_ifs
    · exact hyP0 P hP
    · exact one_ne_zero
  have hy'1 : ∀ P, W.valuation (y' P) ≤ 1 := by
    intro P
    simp only [y']
    split_ifs with h
    · exact h
    · rw [map_one]
  have hy'le : ∀ P, W.valuation (y' P) ≤ W.valuation (yP P) := by
    intro P
    simp only [y']
    split_ifs with h
    · exact le_rfl
    · rw [map_one]
      exact (not_le.1 h).le
  set Y := ∏ P ∈ S, y' P with hY
  have hY0 : Y ≠ 0 := Finset.prod_ne_zero_iff.2 hy'0
  have hY1 : W.valuation Y ≤ 1 := by
    rw [hY, map_prod]
    exact Finset.prod_le_one fun P _ => hy'1 P
  have hYle : ∀ P ∈ S, W.valuation Y ≤ W.valuation (y' P) := by
    intro P hP
    rw [hY, map_prod, ← Finset.mul_prod_erase S _ hP]
    exact mul_le_of_le_one_right' (Finset.prod_le_one fun Q _ => hy'1 Q)
  obtain ⟨c, hc⟩ := hden Y hY0
  refine ⟨c, fun P hP j hj => ?_⟩
  set δ := W.valuation (t - algebraMap F L c) with hδ
  have hδ1 : δ ≤ 1 := (hc.trans_le hY1).le
  have hcR : W.valuation (algebraMap F L c) ≤ W.valuation R := by
    have e : algebraMap F L c = t - (t - algebraMap F L c) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le hRt (hδ1.trans hR1))
  -- The bound for the Taylor coefficient.
  have hcoef : W.valuation (algebraMap F L ((taylor c P).coeff j)) ≤
      W.valuation (algebraMap F L (P.coeff (ip P))) * W.valuation R ^ P.natDegree := by
    have e : algebraMap F L ((taylor c P).coeff j) =
        (hasseDeriv j (P.map (algebraMap F L))).eval (algebraMap F L c) := by
      rw [taylor_coeff, hasseDeriv_map, eval_map, eval₂_at_apply]
    rw [e]
    refine valuation_eval_le_of_coeff_le W _ ?_ (fun i => ?_) hR1 hcR
    · exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans natDegree_map_le)
    · rw [hasseDeriv_coeff, coeff_map, map_mul]
      exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (natCast_mem W _))).trans
        (hip P _)
  -- The bound for the power.
  have hpow : δ ^ j ≤ δ := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hδ1 j')
  have hpos : 0 < W.valuation (algebraMap F L (P.coeff (ip P))) * W.valuation R ^ P.natDegree := by
    rw [← map_pow, ← map_mul]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (hcoeff0 P hP) (pow_ne_zero _ hR0)))
  have hδlt : δ * (W.valuation (algebraMap F L (P.coeff (ip P))) * W.valuation R ^ P.natDegree) <
      W.valuation (aeval t P) := by
    rw [← lt_mul_inv_iff₀ hpos]
    have h2 : W.valuation (yP P) = W.valuation (aeval t P) *
        (W.valuation (algebraMap F L (P.coeff (ip P))) * W.valuation R ^ P.natDegree)⁻¹ := by
      simp only [yP, map_mul, map_inv₀, map_pow]
    rw [← h2]
    exact hc.trans_le ((hYle P hP).trans (hy'le P))
  rw [map_mul, map_pow]
  calc W.valuation (algebraMap F L ((taylor c P).coeff j)) * δ ^ j
      ≤ (W.valuation (algebraMap F L (P.coeff (ip P))) * W.valuation R ^ P.natDegree) * δ :=
        mul_le_mul' hcoef hpow
    _ = δ * (W.valuation (algebraMap F L (P.coeff (ip P))) * W.valuation R ^ P.natDegree) :=
        mul_comm _ _
    _ < W.valuation (aeval t P) := hδlt

end Taylor

/-! ### The field `E = k(x, s)` -/

section Chart

/-- If `x, t` are algebraically independent over `k`, then `t` is transcendental over `k(x)`. -/
theorem transcendental_adjoin_of_algebraicIndependent {k L : Type*} [Field k] [Field L]
    [Algebra k L] {n : ℕ} {x : Fin n → L} {t : L}
    (h : AlgebraicIndependent k (fun o : Option (Fin n) => o.elim t x)) :
    Transcendental (adjoin k (Set.range x)) t :=
  IntermediateField.transcendental_adjoin_iff.2 (AlgebraicIndependent.option_iff.1 h).2

/-- The image of `k(x, s)` under an embedding `f` is `k(f(x), f(s))`. -/
theorem map_adjoin_insert_range {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω]
    [Algebra k Ω] (f : K →ₐ[k] Ω) {n : ℕ} (x : Fin n → K) (s : K) :
    (adjoin k (insert s (Set.range x))).map f = adjoin k (insert (f s) (Set.range fun i => f (x i))) := by
  rw [adjoin_map, Set.image_insert_eq, ← Set.range_comp]
  rfl

variable {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]

/-- **A field `E` with `K ⊆ E^h` is separable below `K`** (Volume 9, Theorem 4.6.15, part 1 of the handbook). Let `E` be an intermediate field of `K/k`, and let `K ⊆ E^h` in `Ω`. Then `K/E` is separable, because the henselization of `E` is in the separable closure of `E`. -/
theorem isSeparable_of_le_henselization {W : ValuationSubring Ω} {E : IntermediateField k K}
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤
      henselization W.valuation (E.map (IsScalarTower.toAlgHom k K Ω))) :
    Algebra.IsSeparable E K := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  have hXle : henselization W.valuation (E.map ι) ≤
      (henselizationOver (F := E) W.valuation.valuationSubring).restrictScalars k := by
    refine (isHenselizationIn_henselization W.valuation (E.map ι)).le_of_isHenselianIn _
      (henselianLocalRing_henselizationOver (F := E) W.valuation.valuationSubring) ?_
    intro z hz
    obtain ⟨e, he, rfl⟩ := (IntermediateField.mem_map _).1 hz
    exact (henselizationOver (F := E) W.valuation.valuationSubring).algebraMap_mem ⟨e, he⟩
  exact ⟨fun a => by
    have h1 : algebraMap K Ω a ∈ separableClosure E Ω :=
      henselizationOver_le_separableClosure (F := E) W.valuation.valuationSubring
        (hXle (hle (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)))
    exact _root_.IsSeparable.of_algHom (f := IsScalarTower.toAlgHom E K Ω) (h := h1)⟩

/-- **A field `E` with `K ⊆ E^h` is dense in `K`** (Volume 9, Lemma 4.5.1 of the handbook). Let `W ∩ K = V`, let `E` be an intermediate field of `K/k` with `K ⊆ E^h`, and let `E` be dense in `E^h`. Then `E` is dense in `K` for `V`. -/
theorem denseSubfield_of_le_henselization {V : ValuationSubring K} {W : ValuationSubring Ω}
    (hVW : W.comap (algebraMap K Ω) = V) {E : IntermediateField k K}
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤
      henselization W.valuation (E.map (IsScalarTower.toAlgHom k K Ω)))
    (hdense : ∀ z y : Ω, z ∈ henselization W.valuation (E.map (IsScalarTower.toAlgHom k K Ω)) →
      y ≠ 0 → ∃ c ∈ E.map (IsScalarTower.toAlgHom k K Ω), W.valuation (z - c) < W.valuation y) :
    DenseSubfield V.valuation E.toSubfield := by
  intro z y hy
  have hy' : algebraMap K Ω y ≠ 0 := (map_ne_zero_iff _ (algebraMap K Ω).injective).2 hy
  obtain ⟨c', hc', hlt⟩ := hdense (algebraMap K Ω z) (algebraMap K Ω y)
    (hle (AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)) hy'
  obtain ⟨c, hc, rfl⟩ := (IntermediateField.mem_map _).1 hc'
  refine ⟨c, hc, ?_⟩
  rw [valuation_lt_iff_of_comap_eq hVW, map_sub]
  exact hlt

/-- **The field `E = k(x, s)`** (Volume 9, Theorem 4.6.15, part 1 of the handbook, and Proposition 3.55.3, part 2). Let `W ∩ K = V`, and let the values of `x_1, ..., x_n` be a basis of the value group of `V`. Let `x, s` be algebraically independent over `k`, let `K ⊆ E^h` for `E = k(x, s)`, let `E` be dense in `E^h` (Lemma 4.5.1), and let `s` have Taylor points over `k(x)`. Then `K/E` is finite and separable, `E` is dense in `K`, and `(x, s)` is rational chart data for the restriction of `V` to `E`. These are the properties in `Singularity.T1LocalUniformization.T1Descent`. -/
theorem exists_chart_of_le_henselization {V : ValuationSubring K} {W : ValuationSubring Ω}
    (hVW : W.comap (algebraMap K Ω) = V) (hK : IsFunctionField k K) {n : ℕ} {x : Fin n → K}
    (hx : IsValueBasis V x) {s : K}
    (hind : AlgebraicIndependent k (fun o : Option (Fin n) => o.elim s x))
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((adjoin k (insert s (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)))
    (hdense : ∀ z y : Ω, z ∈ henselization W.valuation
      ((adjoin k (insert s (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) → y ≠ 0 →
        ∃ c ∈ (adjoin k (insert s (Set.range x))).map (IsScalarTower.toAlgHom k K Ω),
          W.valuation (z - c) < W.valuation y)
    (htay : HasTaylorPoints V (adjoin k (Set.range x)) s) :
    ∃ (E : IntermediateField k K) (x' : Fin n → E) (t : E),
      FiniteDimensional E K ∧ Algebra.IsSeparable E K ∧
        DenseSubfield V.valuation E.toSubfield ∧
          IsRationalChartData k (V.comap (algebraMap E K)) x' t := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set E := adjoin k (insert s (Set.range x)) with hE
  let xE : Fin n → E := fun i => ⟨x i, subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  let tE : E := ⟨s, subset_adjoin k _ (Set.mem_insert s _)⟩
  -- The separability: the henselization of `E` is separable over `E`.
  have hsep : Algebra.IsSeparable E K := isSeparable_of_le_henselization hle
  -- The finiteness: `K` is finitely generated over `k`, and so over `E`.
  have hfin : FiniteDimensional E K := by
    obtain ⟨S, hS⟩ := hK
    have htop : adjoin E (S : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have ha : a ∈ adjoin k (S : Set K) := hS ▸ IntermediateField.mem_top
      exact (adjoin_le_iff.2 (subset_adjoin E (S : Set K)) :
        adjoin k (S : Set K) ≤ (adjoin E (S : Set K)).restrictScalars k) ha
    have : FiniteDimensional E (adjoin E (S : Set K)) :=
      finiteDimensional_adjoin fun a _ => (Algebra.IsSeparable.isSeparable E a).isIntegral
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  -- The density of `E` in `K`.
  have hden : DenseSubfield V.valuation E.toSubfield :=
    denseSubfield_of_le_henselization hVW hle hdense
  -- The image of a Laurent monomial in `E`.
  have hlm : ∀ a, algebraMap E K (laurentMonomial xE a) = laurentMonomial x a :=
    fun a => map_laurentMonomial (algebraMap E K) xE a
  -- The algebraic independence in `E`.
  have hindE : AlgebraicIndependent k (fun o : Option (Fin n) => o.elim tE xE) := by
    refine AlgebraicIndependent.of_comp E.val ?_
    have : (E.val ∘ fun o : Option (Fin n) => o.elim tE xE) = fun o => o.elim s x := by
      funext o
      cases o <;> rfl
    rw [this]
    exact hind
  -- The field `k(x)` in `E` and in `K`.
  have hmapx : (adjoin k (Set.range xE)).map E.val = adjoin k (Set.range x) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  let eF : adjoin k (Set.range xE) ≃+* adjoin k (Set.range x) :=
    ((IntermediateField.equivMap (adjoin k (Set.range xE)) E.val).trans
      (IntermediateField.equivOfEq hmapx)).toRingEquiv
  refine ⟨E, xE, tE, hfin, hsep, hden, ⟨fun i h => hx.ne_zero i (congrArg Subtype.val h), ?_, ?_,
    ?_, transcendental_adjoin_of_algebraicIndependent hindE, ?_⟩⟩
  · intro a ha
    refine hx.independent a ?_
    rw [← hlm]
    exact (valuation_eq_one_iff_of_comap_eq rfl _).1 ha
  · intro y hy
    obtain ⟨a, ha⟩ := hx.value (y : K) (fun h => hy (Subtype.ext h))
    refine ⟨a, (valuation_eq_iff_of_comap_eq rfl _ _).2 ?_⟩
    rw [hlm]
    exact ha
  · apply IntermediateField.map_injective E.val
    rw [adjoin_map, Set.image_insert_eq, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      fieldRange_val]
    rfl
  · exact hasTaylorPoints_comap (algebraMap E K) eF (fun _ => rfl) htay

end Chart

/-! ### The chain -/

section Chain

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The images of a basis of values have free values in `Ω`. -/
theorem hasFreeValues_of_isValueBasis (hVW : W.comap (algebraMap K Ω) = V) {x : Fin r → K}
    (hx : IsValueBasis V x) : HasFreeValues W (fun i => algebraMap K Ω (x i)) := fun a ha =>
  hx.independent a ((valuation_eq_one_iff_of_comap_eq hVW _).2 (by
    rw [map_laurentMonomial]
    exact ha))

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The roots `y_i` of the `x_i` have free values in `Ω`. -/
theorem hasFreeValues_of_pow_eq (hVW : W.comap (algebraMap K Ω) = V) {x : Fin r → K}
    (hx : IsValueBasis V x) {n₀ : ℕ} {y : Fin r → Ω} (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) :
    HasFreeValues W y := fun a ha =>
  hx.independent a ((valuation_eq_one_iff_of_comap_eq hVW _).2 (by
    rw [← laurentMonomial_pow_eq (algebraMap K Ω) hy, map_pow, ha, one_pow]))

/-- **The induction on the chain** (Volume 9, Proposition 4.5.14, part 4 of the handbook). Let `t` be a coordinate of `L_0` over `k(y)^h`, and let each `L_{i+1} = L_i(θ_i)` be a defect step. Then `Proposition 4.5.12` (`DefectStep`) gives a coordinate of each `L_i`, and so of `L_n`. -/
theorem exists_coordinate_of_chain (hD : DefectStep.{u} p r)
    (hS : IsT1Setting r k K Ω V W) {y : Fin r → Ω} (hy : HasFreeValues W y) {n : ℕ}
    {θ : ℕ → Ω} {L : ℕ → IntermediateField k Ω} {θ₀ : Ω} (h0 : IsCoordinate k W y (L 0) θ₀)
    (hstep : ∀ i < n, IsDefectStep p k W (L i) (θ i) ∧ L (i + 1) = L i ⊔ adjoin k {θ i}) :
    ∃ θ' : Ω, IsCoordinate k W y (L n) θ' := by
  suffices ∀ i ≤ n, ∃ θ' : Ω, IsCoordinate k W y (L i) θ' from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => ⟨θ₀, h0⟩
  | succ i ih =>
    intro hi
    obtain ⟨θ', hθ'⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨hd, hL⟩ := hstep i (Nat.lt_of_succ_le hi)
    obtain ⟨c, -, hc⟩ := hD k K Ω V W hS y (L i) θ' (θ i) hy hθ' hd
    rw [hL]
    exact ⟨_, hc⟩

/-- **The case of a finite distance** (Volume 9, Theorem 4.6.15, part 1 of the handbook). Let `t` have a finite distance to `k(x)`. Then there is `s ∈ K` such that `x, s` are algebraically independent over `k`, `K ⊆ k(x, s)^h`, and `s` has Taylor points over `k(x)`. -/
theorem exists_point_of_finite_distance (h : DescentHypotheses.{u} p r)
    (hS : IsT1Setting r k K Ω V W) {x : Fin r → K} (hx : IsValueBasis V x) {t : K}
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x))
    (hsep : Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K)
    (hfd : ∃ y : K, y ≠ 0 ∧ ∀ c ∈ adjoin k (Set.range x), V.valuation y ≤ V.valuation (t - c)) :
    ∃ s : K, AlgebraicIndependent k (fun o : Option (Fin r) => o.elim s x) ∧
      (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
        ((adjoin k (insert s (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) ∧
      HasTaylorPoints V (adjoin k (Set.range x)) s := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  obtain ⟨n₀, y, n, θ, L, hn₀, hcop, hy, h0, hstep, htop⟩ :=
    h.chain k K Ω V W hS x t hx hind hsep hfd
  obtain ⟨θn, hθn⟩ := exists_coordinate_of_chain h.defect hS
    (hasFreeValues_of_pow_eq hS.comap_eq hx hy) h0 hstep
  rw [htop] at hθn
  obtain ⟨V', hV'⟩ := h.tame k K Ω V W hS x n₀ y θn hx hn₀ hcop hy hθn
  obtain ⟨y₂, hy₂, hdist⟩ := hV'.distance
  obtain ⟨c, hc, hlt⟩ := h.dense k K Ω V W hS ι.fieldRange V' y₂ hV'.mem hy₂
  obtain ⟨s, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  have hHle : ι.fieldRange ≤ henselization W.valuation ι.fieldRange :=
    (isHenselizationIn_henselization W.valuation ι.fieldRange).le
  have hcoord : IsCoordinate k W (fun i => algebraMap K Ω (x i))
      (henselization W.valuation ι.fieldRange) (algebraMap K Ω s) :=
    h.perturb k K Ω V W hS _ _ V' (ι s) y₂ (hasFreeValues_of_isValueBasis hS.comap_eq hx) hV'
      (hHle (AlgHom.mem_fieldRange.2 ⟨s, rfl⟩)) hy₂ hdist
      (by rw [Valuation.map_sub_swap]; exact hlt)
  refine ⟨s, ?_, ?_, h.taylor k K Ω V W hS x s hx hcoord⟩
  · refine AlgebraicIndependent.of_comp ι ?_
    have : (ι ∘ fun o : Option (Fin r) => o.elim s x) =
        fun o => o.elim (algebraMap K Ω s) (fun i => algebraMap K Ω (x i)) := by
      funext o
      cases o <;> rfl
    rw [this]
    exact hcoord.algebraicIndependent
  · rw [map_adjoin_insert_range]
    refine hHle.trans (le_of_eq ?_)
    rw [← hcoord.henselization_eq]
    rfl

end Chain

/-! ### The main theorem -/

/-- **The descent from the hypotheses.** The eight named hypotheses `DescentHypotheses p r` give `Singularity.T1LocalUniformization.T1Descent p r`.

The proof takes an algebraic closure `Ω` of `K` and an extension `W` of `V` to `Ω`, a basis of values `x` and the element `t` of the `p`-basis. If `t` is a limit of elements of `k(x)`, then `CompleteCase` and `hasTaylorPoints_of_dense` give the chart with `s = t`. Otherwise `exists_point_of_finite_distance` gives `s`. Then `exists_chart_of_le_henselization` gives the field `E = k(x, s)`. -/
theorem t1Descent_of_hypotheses {p r : ℕ} (h : DescentHypotheses.{u} p r) :
    T1Descent.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hdim hres hfin hrank
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
  have hS : IsT1Setting r k K (AlgebraicClosure K) V W :=
    ⟨⟨hK, htr, hdim, hres, hfin, hrank⟩, hW⟩
  obtain ⟨x, hx⟩ := exists_isValueBasis V hrank
  obtain ⟨t, hind, hsep⟩ := h.pBasis k K V hS.data x hx
  by_cases hΛ : ∀ y : K, y ≠ 0 →
      ∃ c ∈ adjoin k (Set.range x), V.valuation (t - c) < V.valuation y
  · refine exists_chart_of_le_henselization hW hK hx hind
      (h.complete k K (AlgebraicClosure K) V W hS x t hx hind hsep hΛ)
      (h.dense k K (AlgebraicClosure K) V W hS _) (hasTaylorPoints_of_dense V ?_ ?_)
    · intro P hP h0
      exact transcendental_adjoin_of_algebraicIndependent hind ⟨P, hP, h0⟩
    · intro y hy
      obtain ⟨c, hc, hlt⟩ := hΛ y hy
      exact ⟨⟨c, hc⟩, hlt⟩
  · push Not at hΛ
    obtain ⟨s, hind', hle, htay⟩ := exists_point_of_finite_distance (Ω := AlgebraicClosure K) h hS
      hx hind hsep hΛ
    exact exists_chart_of_le_henselization hW hK hx hind' hle
      (h.dense k K (AlgebraicClosure K) V W hS _) htay

/-- **Target T1 from the hypotheses.** The eight named hypotheses `DescentHypotheses p r` give the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`). This is not a proof of Target T1: the hypotheses are not proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_hypotheses {p r : ℕ}
    (h : DescentHypotheses.{u} p r) : LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  localUniformizationDefectOneFinitelyGenerated_of_descent (t1Descent_of_hypotheses h)

end T1DescentAssembly

end Singularity
