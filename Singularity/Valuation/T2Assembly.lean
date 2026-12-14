/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T1EtaleLift
import Singularity.Valuation.TameCorankOne

/-!
# The assembly of Target T2 from named hypotheses

This file is a step to Target T2 of the milestone HR2 (issue #580). It proves the statements `Singularity.LocalUniformizationTameCorankOne p r` and `Singularity.PropertyMTameCorankOne p r` from a small set of named hypotheses of type `Prop`. Each hypothesis is one statement of the handbook, Volume 9, Chapter 5 and Section 3.55, cited by its number. The reduction is fully proved. This file does not prove the hypotheses. For a prime `p`, each hypothesis is proved in another module, and `Singularity/Valuation/T2Proof.lean` puts them together.

The proof follows Theorem 5.1.1 of the handbook in the form of Corollary 5.10.5. Let `G` be the value group of `V`.

1. **The case split of Theorem 5.1.1.** If `G` is finitely generated, then local uniformization is Target T1 (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`), and the property M comes from Proposition 5.9.2 with Lemma 5.9.3. If `G` is not finitely generated, both come from Lemma 5.5.6 with Proposition 5.5.8. The two main theorems do the case split with `by_cases` on `Module.Finite ℤ (Additive V.ValueGroupˣ)`.
2. **The monomials.** Take `x_1, ..., x_r ∈ K` whose values `g_i` are independent modulo `p`. If `G` is finitely generated, take the values of `x` to be a basis of `G` (step (i) of the proof of Theorem 5.1.1), so `Γ = G`. Lemma 3.55.11 (`MonomialSection`) gives the homomorphism `φ : G → Ωˣ` with `v(φ(g)) = g`, `φ(g_i) = x_i` and `φ(g) ∈ K^h`. The union base is `B = h(k(φ(G)))` (`unionBase`).
3. **The `p`-basis.** Proposition 3.55.7, part 1 (`PBasisExists`), gives `t ∈ K` such that `x, t` are algebraically independent over `k` and `K/k(x, t)` is separable. Let `λ` be the distance of `t` to `B`.
4. **The case `λ = ∞`.** Lemma 3.55.18 with the first part of the proof of Proposition 3.55.19 (`CompleteChoice`) gives `t'` with `K ⊆ k(x, t')^h`, and Lemma 3.55.15, part 4 (`CompleteSupport`), gives the support of `t'`.
5. **The case `λ < ∞`.** The chain of Proposition 5.4.10 (`ChainExists`) and the defect step of Proposition 5.4.9 (`DefectStep`) give a coordinate of `K^h(x^{G'})` over the union base of `G' = n₀⁻¹G` (proved by induction on the chain). The tame descent of Proposition 5.4.12 (`TameDescent`) gives a coordinate `V'` of `K^h` over `B`. Lemma 5.5.1, part 2 (`SupportSequence`), gives its support. The density of Lemma 4.5.1 (proved here from `Singularity.T1HenselizationDense`) gives `s ∈ K` near `V'`. Lemma 5.4.3 (`Perturbation`) says that `s` is a coordinate, and `IsSupport.of_valuation_sub_lt` (proved here) says that `s` has the same support. Step 2 of the proof of Theorem 5.5.3 (`MonomialChange`) gives a coordinate `V_1` whose support generates `G` with the values of `x`. The density and the perturbation give `V'' ∈ K` with the same support. Lemma 5.5.2 with step 4 of the proof of Theorem 5.5.3 (`RationalSubfield`) gives `K ⊆ k(x, V'')^h`.
6. **The property M of `E' = k(x, w)`.** Here `w` is `t'` or `V''`. If `G` is finitely generated, Proposition 5.9.2 with Lemma 5.9.3 (`FiniteChainM`) gives M(`E'`). If not, Lemma 5.5.6 with Proposition 5.5.8 (`ChainM`) gives M(`E'`) and local uniformization of `E'`.
7. **The transfer.** The field `K` is finite and separable over `E'`, and `E'` is dense in `K` (proved here from `K ⊆ E'^h`). Theorem 5.10.3 (`Transfer`) gives M(`K`). The étale lift `Singularity.T1EtaleLift.hasLocalUniformization_of_denseSubfield` gives local uniformization of `K` from local uniformization of `E'`.

## Main definitions

* `IsT2Data`, `IsT2Setting`: the data of Target T2 with no condition on the value group, and an extension `W` of `V` to `Ω`.
* `IsMonomialData`: the values `g_i` of `x_i` are independent modulo `p`.
* `IsMonomialMap`: the homomorphism `φ` of Lemma 3.55.11.
* `unionBase`: the union base `h(k(φ(G)))` of Section 5.4.
* `IsCoordinateOver`: a coordinate of a field over a henselian base, as in Section 5.4.
* `IsSupport`: the support sequence `(a_n, c_n)` of an element, as in Lemma 5.5.1, part 2, and Lemma 3.55.15, part 4.
* `T2Hypotheses`: the fourteen named hypotheses.

## Main results

* `localUniformizationTameCorankOne_of_hypotheses`: `T2Hypotheses p r` and the statement of Target T1 give `Singularity.LocalUniformizationTameCorankOne p r`.
* `localUniformizationTameCorankOne_of_descentHypotheses`: the same, with the eight hypotheses of `Singularity.T1DescentAssembly.DescentHypotheses` in place of the statement of Target T1.
* `propertyMTameCorankOne_of_hypotheses`: `T2Hypotheses p r` give `Singularity.PropertyMTameCorankOne p r`.
* `exists_valuation_sub_lt`: Lemma 4.5.1 in the setting of Target T2.
* `finite_separable_dense_of_le_henselization`: if `K ⊆ E^h`, then `K/E` is finite and separable and `E` is dense in `K`.
* `IsSupport.of_valuation_sub_lt`: an element near `w` has the support of `w` (the support part of Lemma 5.5.1, part 3).
* `exists_rationalSubfield`: steps 3 to 5 above.

## The choices

* The value group is `Additive V.ValueGroupˣ`, as in `Singularity.LocalUniformizationTameCorankOne`. The map `φ` is a homomorphism `V.ValueGroupˣ →* Ωˣ`. The group `G' = n₀⁻¹G` of Proposition 5.4.10 is isomorphic to `G` by the division by `n₀`, so its monomials are a homomorphism `ψ : V.ValueGroupˣ →* Ωˣ` with `ψ(u) ^ n₀ = φ(u)`. The union base of `G'` is then `unionBase k W ψ` (Lemma 5.4.5, part 3).
* The hypotheses use the binders of `Singularity.T1DescentAssembly`: `Ω` is algebraically closed and algebraic over `K`, and `W ∩ K = V`. The values are in multiplicative notation, so `v(a) < v(b)` says that `a` is nearer to `0` than `b`.
* The support of `w` is a strictly increasing sequence `a_0 < a_1 < ...` in `G` (additive notation) with coefficients `c_n ∈ k^×`, such that `v(w - ∑_{i < n} c_i φ(a_i)) = a_n` for each `n`, and such that `v(w - b) < a_n` for each `b ∈ B` and some `n`. The last condition is Lemma 4.5.2 for a coordinate, and the condition `ν(W - c) < δ` of Proposition 5.9.2. The index starts at `0`. The handbook starts at `1`.
* The condition that the support generates `G` with the values of `x` is `Subgroup.closure (Set.range g ∪ Set.range a) = ⊤`. This is `G_W = G` of Section 5.5 and `G(t') = Γ_F` of Lemma 3.55.18.
* `PBasisExists` is not `Singularity.T1DescentAssembly.PBasisExists`: the T1 form needs a basis of values. `Transfer` and `FiniteChainM` are new. The T1 form of the perturbation needs `HasFreeValues`, and the T2 form uses the union base.
* The statement of Target T1 is an argument of the theorem on local uniformization. The merged module `Singularity.Valuation.T1DescentAssembly` reduces it to eight named hypotheses.

## What is not proved

* This file does not prove the fourteen hypotheses of `T2Hypotheses`. For a prime `p` they are proved in other modules, and `Singularity.T2Proof.t2Hypotheses_holds` collects them. For `p = 0` they are proved in `Singularity.Valuation.T2CharZeroMaximal`, `Singularity.Valuation.T2CharZeroComplete` and `Singularity.Valuation.T2CharZeroChain`, and `Singularity.T2CharZero.t2Hypotheses_zero` collects them.
* The file does not use Lemma 3.45.6 (M gives local uniformization, `Singularity.hasLocalUniformization_of_hasPropertyM`). For this reason the local uniformization in the case of a finitely generated value group comes from Target T1, and `ChainM` gives local uniformization of `E'` with the property M.
* Partial Lean results for the hypotheses: `Singularity.CoherentMonomials.exists_monoidHom_of_isIndependentModP` (Lemma 3.55.11 for a henselian valuation ring with a separably closed residue field, used for `MonomialSection`), the kernels of `Singularity.Valuation.T2DistanceKernel` and of the modules of Target T1 (used for `DefectStep`), and `Singularity.T1PBasisExists.exists_isPBasis_superset_of_perfectField` (used for `PBasisExists`). This file does not use them.

## References

* The handbook, Volume 9, Theorem 5.1.1, Sections 5.4, 5.5, 5.9 and 5.10 (Proposition 5.4.9, Proposition 5.4.10, Proposition 5.4.12, Lemma 5.4.3, Lemma 5.5.1, Lemma 5.5.2, Theorem 5.5.3, Lemma 5.5.6, Proposition 5.5.8, Proposition 5.9.2, Lemma 5.9.3, Theorem 5.10.3, Corollary 5.10.5), and Section 3.55 (Proposition 3.55.7, Lemma 3.55.11, Lemma 3.55.15, Lemma 3.55.18, Proposition 3.55.19).
-/

open Polynomial IntermediateField IsLocalRing
open scoped algebraAdjoinAdjoin

namespace Singularity

namespace T2Assembly

universe u

open T1DescentAssembly

/-! ### The definitions -/

section Defs

/-- The data of Target T2 for the rational rank `r`, with no condition on the value group: `K` is a function field over `k` with `trdeg_k K = r + 1`, and `V` is a valuation subring of `K` of dimension 1, with residue field `k` and rational rank `r`. These are the hypotheses of `Singularity.LocalUniformizationTameCorankOne` without the condition on `Γ/pΓ`. -/
structure IsT2Data (r : ℕ) (k K : Type*) [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] : Prop where
  /-- The field `K` is finitely generated over `k`. -/
  isFunctionField : IsFunctionField k K
  /-- The transcendence degree is `r + 1`. -/
  trdeg : Algebra.trdeg k K = (r + 1 : ℕ)
  /-- The valuation has rank 1. -/
  ringKrullDim_eq : ringKrullDim V = 1
  /-- The residue field is `k`. -/
  residue_surjective : Function.Surjective (algebraMap k (ResidueField V))
  /-- The rational rank is `r`. -/
  rationalRank_eq : rationalRank V = r

/-- The setting of Section 5.4 of the handbook (Volume 9). The data `(k, K, V)` are as in Target T2, `Ω` is a field over `K`, and `W` is a valuation subring of `Ω` with `W ∩ K = V`. In the hypotheses of this file `Ω` is algebraically closed and algebraic over `K`. -/
structure IsT2Setting (r : ℕ) (k K Ω : Type*) [Field k] [Field K] [Algebra k K] [Field Ω]
    [Algebra K Ω] (V : ValuationSubring K) [Algebra k V] (W : ValuationSubring Ω) : Prop where
  /-- The data of Target T2. -/
  data : IsT2Data r k K V
  /-- The valuation subring `W` extends `V`. -/
  comap_eq : W.comap (algebraMap K Ω) = V

/-- **The monomial data** (Volume 9, Section 5.4 of the handbook, the setting). The value of `x_i` is `g_i`, and `g_1, ..., g_r` are independent modulo `p`. -/
structure IsMonomialData (p : ℕ) {K : Type*} [Field K] (V : ValuationSubring K) {r : ℕ}
    (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K) : Prop where
  /-- The values are independent modulo `p`. -/
  independent : IsIndependentModP p g
  /-- The value of `x_i` is `g_i`. -/
  valuation_eq : ∀ i, V.valuation (x i) = ((Additive.toMul (g i) : V.ValueGroupˣ) : V.ValueGroup)

/-- **The monomials** (Volume 9, Lemma 3.55.11 of the handbook). The homomorphism `φ : G → Ωˣ` has `v(φ(g)) = g` for each `g` in the value group `G` of `V`, `φ(g_i) = x_i`, and `φ(g) ∈ K^h`. We write `x^g = φ(g)`. -/
structure IsMonomialMap (k K : Type*) {Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] (V : ValuationSubring K)
    (W : ValuationSubring Ω) {r : ℕ} (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
    (φ : V.ValueGroupˣ →* Ωˣ) : Prop where
  /-- The value of `φ(u)` is `u`. -/
  valuation_eq : ∀ (u : V.ValueGroupˣ) (a : K), V.valuation a = u →
    W.valuation (φ u : Ω) = W.valuation (algebraMap K Ω a)
  /-- The value `g_i` goes to `x_i`. -/
  apply_eq : ∀ i, (φ (Additive.toMul (g i)) : Ω) = algebraMap K Ω (x i)
  /-- The monomials lie in `K^h`. -/
  mem : ∀ u, (φ u : Ω) ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange

variable {Ω : Type*} [Field Ω]

/-- **The union base** (Volume 9, Section 5.4 of the handbook). For a homomorphism `φ : G → Ωˣ`, this is `B = h(K_G)` with `K_G = k(φ(G))`. -/
noncomputable def unionBase (k : Type*) [Field k] [Algebra k Ω] (W : ValuationSubring Ω)
    {G : Type*} [Monoid G] (φ : G →* Ωˣ) : IntermediateField k Ω :=
  henselization W.valuation (adjoin k (Set.range fun u => (φ u : Ω)))

/-- **A coordinate over a henselian base** (Volume 9, Section 5.4 of the handbook, the setting, with Section 4.5). The element `θ` is a coordinate of the field `L` over the base `B`:

* `θ` is transcendental over `B`;
* `L = B(θ)^h`;
* `L/B` is immediate: each value of `L` is a value of `B`, and each element of value 1 of `L` has the residue of an element of `B`;
* the distance of `θ` to `B` is finite: there is `y ≠ 0` with `v(θ - b) ≤ v(y)` for each `b ∈ B`, in additive notation. -/
structure IsCoordinateOver {k : Type*} [Field k] [Algebra k Ω] (W : ValuationSubring Ω)
    (B L : IntermediateField k Ω) (θ : Ω) : Prop where
  /-- The element `θ` is transcendental over `B`. -/
  transcendental : Transcendental B θ
  /-- The field `L` is `B(θ)^h`. -/
  henselization_eq : henselization W.valuation (B ⊔ adjoin k {θ}) = L
  /-- Each value of `L` is a value of `B`. -/
  value : ∀ u ∈ L, u ≠ 0 → ∃ b ∈ B, W.valuation u = W.valuation b
  /-- Each residue of `L` is a residue of `B`. -/
  residue : ∀ u ∈ L, W.valuation u = 1 → ∃ b ∈ B, W.valuation (u - b) < 1
  /-- The distance of `θ` to `B` is finite. -/
  distance : ∃ y : Ω, y ≠ 0 ∧ ∀ b ∈ B, W.valuation y ≤ W.valuation (θ - b)

/-- **The support of an element** (Volume 9, Lemma 5.5.1, part 2, and Lemma 3.55.15, part 4, of the handbook). The values `a_0 < a_1 < ...` (additive notation) and the coefficients `c_n ≠ 0` are the support of `w` over the union base `B = h(k(φ(G)))`:

* `v(w - ∑_{i < n} c_i x^{a_i}) = a_n` for each `n`;
* for each `b ∈ B` there is `n` with `v(w - b) < a_n`, in additive notation.

The last condition says that the supremum of the `a_n` is larger than each `v(w - b)`. -/
structure IsSupport (k : Type*) [Field k] [Algebra k Ω] (W : ValuationSubring Ω) {G : Type*}
    [Monoid G] (φ : G →* Ωˣ) (w : Ω) (a : ℕ → G) (c : ℕ → k) : Prop where
  /-- The coefficients are not zero. -/
  ne_zero : ∀ i, c i ≠ 0
  /-- The values `a_n` increase strictly, in additive notation. -/
  strictAnti : StrictAnti fun n => W.valuation (φ (a n) : Ω)
  /-- The value of `w` minus a partial sum. -/
  valuation_sub : ∀ n, W.valuation (w - ∑ i ∈ Finset.range n, algebraMap k Ω (c i) * (φ (a i) : Ω))
    = W.valuation (φ (a n) : Ω)
  /-- The values `a_n` go beyond the distance of `w` to `B`. -/
  lt_dist : ∀ b ∈ unionBase k W φ, ∃ n, W.valuation (φ (a n) : Ω) < W.valuation (w - b)

end Defs

/-! ### The hypotheses -/

section Hypotheses

/-- **The `p`-basis** (Volume 9, Proposition 3.55.7, part 1 of the handbook). In the setting of Target T2, let the values of `x_1, ..., x_r` be independent modulo `p`. Then there is `t ∈ K` such that `(x, t)` is a `p`-basis of `K`. For such `t`, the elements `x_1, ..., x_r, t` are algebraically independent over `k`, and `K/k(x, t)` is finite and separable. The hypothesis states only the algebraic independence and the separability. -/
def PBasisExists (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsT2Data r k K V → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K),
      IsMonomialData p V g x →
        ∃ t : K, AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) ∧
          Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K

/-- **The monomials** (Volume 9, Lemma 3.55.11 of the handbook). In the setting of Target T2, let the values of `x_1, ..., x_r` be independent modulo `p`. Then there is a homomorphism `φ` from the value group to `(K^h)ˣ` with `v(φ(g)) = g` and `φ(g_i) = x_i`. The merged theorem `Singularity.CoherentMonomials.exists_monoidHom_of_isIndependentModP` proves this for a henselian valuation ring with a separably closed residue field. This file does not connect it to the hypothesis. -/
def MonomialSection (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K),
      IsMonomialData p V g x → ∃ φ : V.ValueGroupˣ →* Ωˣ, IsMonomialMap k K V W g x φ

/-- **The choice of `t'` in the complete case** (Volume 9, Lemma 3.55.18 and the first part of the proof of Proposition 3.55.19 of the handbook, with Theorem 5.8.3, part 1). In the setting of Section 5.4, let `x, t` be algebraically independent over `k`, let `K/k(x, t)` be separable, and let `λ = dist(t, B) = ∞`. Then there is `t' ∈ K` such that `x, t'` are algebraically independent over `k`, `K ⊆ k(x, t')^h`, `t'` is a limit of elements of `B`, and the support of `t'` generates the value group with the values of `x` (`G(t') = Γ_F`). -/
def CompleteChoice (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (t : K), IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) →
      Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K →
      (∀ y : Ω, y ≠ 0 → ∃ b ∈ unionBase k W φ, W.valuation (algebraMap K Ω t - b) < W.valuation y) →
        ∃ t' : K, AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t' x) ∧
          (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
            ((adjoin k (insert t' (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) ∧
          (∀ y : Ω, y ≠ 0 →
            ∃ b ∈ unionBase k W φ, W.valuation (algebraMap K Ω t' - b) < W.valuation y) ∧
          ∀ (a : ℕ → V.ValueGroupˣ) (c : ℕ → k), IsSupport k W φ (algebraMap K Ω t') a c →
            Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) = ⊤

/-- **The support in the complete case** (Volume 9, Lemma 3.55.15, part 4 of the handbook, with part 1 of the proof of Corollary 5.9.4). In the setting of Section 5.4, let `t' ∈ K` be a limit of elements of `B` such that `x, t'` are algebraically independent over `k`. Then `t'` has a support. The support is infinite because `t'` is transcendental over `k(x)`, and its points go to infinity. -/
def CompleteSupport (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (t' : K), IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t' x) →
      (∀ y : Ω, y ≠ 0 → ∃ b ∈ unionBase k W φ, W.valuation (algebraMap K Ω t' - b) < W.valuation y) →
        ∃ (a : ℕ → V.ValueGroupˣ) (c : ℕ → k), IsSupport k W φ (algebraMap K Ω t') a c

/-- **The chain over a union base** (Volume 9, Proposition 5.4.10 of the handbook). In the setting of Section 5.4, let `x, t` be algebraically independent over `k`, let `K/k(x, t)` be separable, and let `λ = dist(t, B) < ∞`. Then there are `n₀ ≥ 1` prime to `p`, the monomials `ψ` of `G' = n₀⁻¹G` with `ψ(u) ^ n₀ = φ(u)`, and a tower `L_0 ⊆ L_1 ⊆ ... ⊆ L_n` of defect steps `L_{i+1} = L_i(θ_i)` with `L_n = K^h(x^{G'})`, such that `t` is a coordinate of `L_0` over the union base `K' = h(k(x^{G'}))`. The proposition gives also the induction of its step (f). This file proves the induction from `DefectStep` (`exists_coordinate_of_chain`). -/
def ChainExists (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (t : K), IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) →
      Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K →
      (∃ y : Ω, y ≠ 0 ∧ ∀ b ∈ unionBase k W φ, W.valuation y ≤ W.valuation (algebraMap K Ω t - b)) →
        ∃ (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (n : ℕ) (θ : ℕ → Ω) (L : ℕ → IntermediateField k Ω),
          0 < n₀ ∧ n₀.Coprime p ∧ (∀ u, ψ u ^ n₀ = φ u) ∧
          IsCoordinateOver W (unionBase k W ψ) (L 0) (algebraMap K Ω t) ∧
          (∀ i < n, IsDefectStep p k W (L i) (θ i) ∧ L (i + 1) = L i ⊔ adjoin k {θ i}) ∧
          L n = henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
            adjoin k (Set.range fun u => (ψ u : Ω))

/-- **One defect step over a union base** (Volume 9, Proposition 5.4.9 of the handbook). In the setting of Section 5.4, let `n₀ ≥ 1` be prime to `p`, let `ψ` be the monomials of `G' = n₀⁻¹G`, and let `B_0 = h(k(x^{G'}))`. Let `θ₀` be a coordinate of `L` over `B_0`, and let `L(θ)/L` be a defect step. Then there is `c ∈ L` such that `θ - c` is a coordinate of `L(θ)` over `B_0`. The proposition gives also `g - ℘(c) = f_1(θ₀)` with `J(f_1) = 1`. The hypothesis states only the coordinate. The proof in the handbook goes through Theorem 5.3.8 (the dominant index theorem over a union base) and Theorem 5.3.7 (the ties). -/
def DefectStep (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        ∃ c ∈ L, IsCoordinateOver W (unionBase k W ψ) (L ⊔ adjoin k {θ}) (θ - c)

/-- **The tame descent over a union base** (Volume 9, Proposition 5.4.12 of the handbook, with Lemma 5.4.11). In the setting of Section 5.4, let `n₀ ≥ 1` be prime to `p`, and let `ψ` be the monomials of `G' = n₀⁻¹G`. Let `θ` be a coordinate of `M = K^h(x^{G'})` over `K' = h(k(x^{G'}))`. Then there is a coordinate `V` of `K^h` over `B`. -/
def TameDescent (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (θ : Ω),
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ → n₀.Coprime p →
      (∀ u, ψ u ^ n₀ = φ u) →
      IsCoordinateOver W (unionBase k W ψ)
        (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
          adjoin k (Set.range fun u => (ψ u : Ω))) θ →
        ∃ θ' : Ω, IsCoordinateOver W (unionBase k W φ)
          (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) θ'

/-- **The support sequence** (Volume 9, Lemma 5.5.1, part 2 of the handbook, with Lemma 5.4.2 and Lemma 4.5.2). In the setting of Section 5.4, each coordinate `θ` of `K^h` over `B` has a support: the points `a_1 < a_2 < ...` of `S(θ)` with their coefficients. The condition `IsSupport.lt_dist` is Lemma 4.5.2 for the immediate extension `K^h/B`. -/
def SupportSequence (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      IsCoordinateOver W (unionBase k W φ)
        (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) θ →
        ∃ (a : ℕ → V.ValueGroupˣ) (c : ℕ → k), IsSupport k W φ θ a c

/-- **Perturbation over the union base** (Volume 9, Lemma 5.4.3 of the handbook, and Lemma 5.5.1, part 3). In the setting of Section 5.4, let `θ` be a coordinate of `L` over `B` with the distance `δ`, and let `θ' ∈ L` with `v(θ' - θ) > δ`, in additive notation. Then `θ'` is a coordinate of `L` over `B`. Here `v(θ' - θ) > δ` is given by an element `y₀ ≠ 0` with `v(θ - b) ≤ v(y₀) < v(θ' - θ)` for each `b ∈ B`. The equality `S(θ') = S(θ)` of Lemma 5.5.1, part 3, is proved in this file (`IsSupport.of_valuation_sub_lt`). -/
def Perturbation (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω) (θ θ' y₀ : Ω),
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      IsCoordinateOver W (unionBase k W φ) L θ → θ' ∈ L → y₀ ≠ 0 →
      (∀ b ∈ unionBase k W φ, W.valuation y₀ ≤ W.valuation (θ - b)) →
      W.valuation (θ' - θ) < W.valuation y₀ → IsCoordinateOver W (unionBase k W φ) L θ'

/-- **The change by monomials** (Volume 9, Theorem 5.5.3, step 2 of the proof, with Lemma 5.5.2, part 3). In the setting of Section 5.4, let `s ∈ K` be a coordinate of `K^h` over `B` with a support. Then there is a coordinate `V_1 = s + b` of `K^h` over `B`, with `b ∈ K_G`, whose support generates the value group with the values of `x` (`G_{V_1} = G`). Lemma 5.5.2, part 3, for `s ∈ K` says that `G/G_s` is finite, and step 2 adds monomials `x^{g'_j}` below the distance. -/
def MonomialChange (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (s : K) (a : ℕ → V.ValueGroupˣ) (c : ℕ → k),
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      IsCoordinateOver W (unionBase k W φ)
        (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (algebraMap K Ω s) →
      IsSupport k W φ (algebraMap K Ω s) a c →
        ∃ (w₁ : Ω) (a' : ℕ → V.ValueGroupˣ) (c' : ℕ → k),
          IsCoordinateOver W (unionBase k W φ)
            (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) w₁ ∧
          IsSupport k W φ w₁ a' c' ∧
          Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a') = ⊤

/-- **The rational subfield with the full value group** (Volume 9, Lemma 5.5.2, parts 1 and 2, and Theorem 5.5.3, step 4 of the proof). In the setting of Section 5.4, let `w ∈ K` be a coordinate of `K^h` over `B` whose support generates the value group with the values of `x`. Then `x, w` are algebraically independent over `k`, and `K^h = h(k(x, w))`, so `K ⊆ k(x, w)^h`. -/
def RationalSubfield (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (w : K) (a : ℕ → V.ValueGroupˣ) (c : ℕ → k),
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      IsCoordinateOver W (unionBase k W φ)
        (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (algebraMap K Ω w) →
      IsSupport k W φ (algebraMap K Ω w) a c →
      Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) = ⊤ →
        AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) ∧
          (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
            ((adjoin k (insert w (Set.range x))).map (IsScalarTower.toAlgHom k K Ω))

/-- **The property M from the chain of the support** (Volume 9, Lemma 5.5.6 and Proposition 5.5.8 of the handbook, with part 2 of Corollary 5.9.4). In the setting of Section 5.4, let the value group `G` not be finitely generated. Let `x, w` be algebraically independent over `k`, and let `w` have a support that generates `G` with the values of `x`, so `G^* = G` is not finitely generated. Then `E' = k(x, w)` has the property M and local uniformization. The proof in the handbook rests on the toric chart of Propositions 3.47.5 and 3.47.7. -/
def ChainM (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (w : K) (a : ℕ → V.ValueGroupˣ) (c : ℕ → k),
      ¬ Module.Finite ℤ (Additive V.ValueGroupˣ) →
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) →
      IsSupport k W φ (algebraMap K Ω w) a c →
      Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) = ⊤ →
        HasPropertyM k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K)) ∧
          HasLocalUniformization k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K))

/-- **The property M in the case `G = Γ`** (Volume 9, Proposition 5.9.2 and Lemma 5.9.3 of the handbook, with part 1 of Corollary 5.9.4). In the setting of Section 5.4, let the values of `x_1, ..., x_r` be a basis of the value group, so `G = Γ` and `B = h(k(x))`. Let `x, w` be algebraically independent over `k`, and let `w` have a support. Then `E' = k(x, w)` has the property M. Proposition 5.9.2 gives the charts and Lemma 5.9.3 gives M(`E'`) from the charts. The condition `ν(W - c) < δ` of Proposition 5.9.2 is `IsSupport.lt_dist`. -/
def FiniteChainM (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (w : K) (a : ℕ → V.ValueGroupˣ) (c : ℕ → k),
      IsValueBasis V x → IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) →
      IsSupport k W φ (algebraMap K Ω w) a c →
        HasPropertyM k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K))

/-- **The transfer of the property M** (Volume 9, Theorem 5.10.3 of the handbook). Let `K` be a function field over `k` and let `V` have rank 1 and residue field `k`. Let `E` be a subfield of `K` that contains `k`, such that `K/E` is finite and separable and `E` is dense in `K`. If `E` has the property M for `V ∩ E`, then `K` has the property M for `V`. -/
def Transfer (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsFunctionField k K → ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
      ∀ E : IntermediateField k K, FiniteDimensional E K → Algebra.IsSeparable E K →
        DenseSubfield V.valuation E.toSubfield → HasPropertyM k (V.comap (algebraMap E K)) →
          HasPropertyM k V

/-- **The hypotheses of Target T2.** The fourteen named statements of the handbook that this file uses. None of them is proved here. -/
structure T2Hypotheses (p r : ℕ) : Prop where
  /-- Proposition 3.55.7, part 1. -/
  pBasis : PBasisExists.{u} p r
  /-- Lemma 3.55.11. -/
  monomials : MonomialSection.{u} p r
  /-- Lemma 3.55.18 and Proposition 3.55.19. -/
  complete : CompleteChoice.{u} p r
  /-- Lemma 3.55.15, part 4. -/
  completeSupport : CompleteSupport.{u} p r
  /-- Proposition 5.4.10. -/
  chain : ChainExists.{u} p r
  /-- Proposition 5.4.9. -/
  defect : DefectStep.{u} p r
  /-- Proposition 5.4.12. -/
  tame : TameDescent.{u} p r
  /-- Lemma 5.5.1, part 2. -/
  support : SupportSequence.{u} p r
  /-- Lemma 5.4.3. -/
  perturb : Perturbation.{u} p r
  /-- Theorem 5.5.3, step 2. -/
  change : MonomialChange.{u} p r
  /-- Lemma 5.5.2 and Theorem 5.5.3, step 4. -/
  rational : RationalSubfield.{u} p r
  /-- Lemma 5.5.6 and Proposition 5.5.8. -/
  chainM : ChainM.{u} p r
  /-- Proposition 5.9.2 and Lemma 5.9.3. -/
  finiteChainM : FiniteChainM.{u} p r
  /-- Theorem 5.10.3. -/
  transfer : Transfer.{u} p

end Hypotheses

/-! ### The proved steps -/

section Basic

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω}

/-- A coordinate of `L` lies in `L`. -/
theorem IsCoordinateOver.mem {B L : IntermediateField k Ω} {θ : Ω}
    (h : IsCoordinateOver W B L θ) : θ ∈ L := by
  rw [← h.henselization_eq]
  exact (isHenselizationIn_henselization W.valuation _).le
    ((le_sup_right : adjoin k {θ} ≤ B ⊔ adjoin k {θ}) (subset_adjoin k _ (Set.mem_singleton θ)))

/-- The monomials `φ(u)` lie in the union base. -/
theorem mem_unionBase {G : Type*} [Monoid G] (φ : G →* Ωˣ) (u : G) :
    (φ u : Ω) ∈ unionBase k W φ :=
  (isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ ⟨u, rfl⟩)

/-- The partial sums `∑_{i < n} c_i x^{a_i}` lie in the union base. -/
theorem sum_mem_unionBase {G : Type*} [Monoid G] (φ : G →* Ωˣ) (a : ℕ → G) (c : ℕ → k) (n : ℕ) :
    ∑ i ∈ Finset.range n, algebraMap k Ω (c i) * (φ (a i) : Ω) ∈ unionBase k W φ :=
  sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ (c i)) (mem_unionBase φ (a i))

omit [IsAlgClosed Ω] in
/-- Let `v(θ - b) ≥ v(y₀) > v(θ' - θ)` for each `b ∈ B`, in additive notation. Then `v(θ' - b) = v(θ - b)` for each `b ∈ B`. -/
theorem valuation_sub_eq_of_lt {B : IntermediateField k Ω} {θ θ' y₀ : Ω}
    (hdist : ∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ - b))
    (hlt : W.valuation (θ' - θ) < W.valuation y₀) {b : Ω} (hb : b ∈ B) :
    W.valuation (θ' - b) = W.valuation (θ - b) := by
  have h : θ' - b = (θ' - θ) + (θ - b) := by ring
  rw [h, Valuation.map_add_eq_of_lt_right _ (lt_of_lt_of_le hlt (hdist b hb))]

/-- **The support does not change under a small perturbation** (Volume 9, Lemma 5.5.1, part 3 of the handbook, the equality `S(W') = S(W)`). Let `w` have the support `(a, c)`, let `v(w - b) ≥ v(y₀)` for each `b ∈ B`, and let `v(w' - w) > v(y₀)`, in additive notation. Then `w'` has the support `(a, c)`. -/
theorem IsSupport.of_valuation_sub_lt {G : Type*} [Monoid G] {φ : G →* Ωˣ} {w w' y₀ : Ω}
    {a : ℕ → G} {c : ℕ → k} (hs : IsSupport k W φ w a c)
    (hdist : ∀ b ∈ unionBase k W φ, W.valuation y₀ ≤ W.valuation (w - b))
    (hlt : W.valuation (w' - w) < W.valuation y₀) : IsSupport k W φ w' a c where
  ne_zero := hs.ne_zero
  strictAnti := hs.strictAnti
  valuation_sub n := by
    rw [valuation_sub_eq_of_lt hdist hlt (sum_mem_unionBase φ a c n)]
    exact hs.valuation_sub n
  lt_dist b hb := by
    rw [valuation_sub_eq_of_lt hdist hlt hb]
    exact hs.lt_dist b hb

end Basic

section Setting

variable {r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] {W : ValuationSubring Ω}

omit [IsScalarTower k K Ω] in
/-- **Density** (Volume 9, Lemma 4.5.1 of the handbook, in the setting of Target T2). Each intermediate field `F` of `Ω/k` is dense in its henselization `F^h`. The value group of `W` is archimedean, because `V` has rank 1 and `Ω/K` is algebraic (`Singularity.exists_valuation_pow_lt_of_comap_eq`), and then the merged theorem `Singularity.exists_valuation_sub_lt_of_mem_henselization` applies. The proof does not use that the value group is finitely generated. -/
theorem exists_valuation_sub_lt (hS : IsT2Setting r k K Ω V W) (F : IntermediateField k Ω)
    {z y : Ω} (hz : z ∈ henselization W.valuation F) (hy : y ≠ 0) :
    ∃ c ∈ F, W.valuation (z - c) < W.valuation y :=
  Singularity.exists_valuation_sub_lt_of_mem_henselization W
    (fun _ _ he hy => Singularity.exists_valuation_pow_lt_of_comap_eq hS.comap_eq
      hS.data.ringKrullDim_eq he hy) F hz hy

omit [Algebra.IsAlgebraic K Ω] [Algebra k V] in
/-- **The field `E`** (Volume 9, Corollary 5.10.5 of the handbook, the two cases of the proof). Let `W ∩ K = V`, let `E` be a subfield of `K` that contains `k`, let `K ⊆ E^h`, and let `E` be dense in `E^h` (Lemma 4.5.1). Then `K/E` is finite and separable, and `E` is dense in `K`. These are the hypotheses of Theorem 5.10.3 and of the étale lift. The proof is the first part of the proof of `Singularity.T1DescentAssembly.exists_chart_of_le_henselization`. -/
theorem finite_separable_dense_of_le_henselization (hVW : W.comap (algebraMap K Ω) = V)
    (hK : IsFunctionField k K) {E : IntermediateField k K}
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤
      henselization W.valuation (E.map (IsScalarTower.toAlgHom k K Ω)))
    (hdense : ∀ z y : Ω, z ∈ henselization W.valuation (E.map (IsScalarTower.toAlgHom k K Ω)) →
      y ≠ 0 → ∃ c ∈ E.map (IsScalarTower.toAlgHom k K Ω), W.valuation (z - c) < W.valuation y) :
    FiniteDimensional E K ∧ Algebra.IsSeparable E K ∧ DenseSubfield V.valuation E.toSubfield := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  -- The separability: the henselization of `E` is separable over `E`.
  have hXle : henselization W.valuation (E.map ι) ≤
      (henselizationOver (F := E) W.valuation.valuationSubring).restrictScalars k := by
    refine (isHenselizationIn_henselization W.valuation (E.map ι)).le_of_isHenselianIn _
      (henselianLocalRing_henselizationOver (F := E) W.valuation.valuationSubring) ?_
    intro z hz
    obtain ⟨e, he, rfl⟩ := (IntermediateField.mem_map _).1 hz
    exact (henselizationOver (F := E) W.valuation.valuationSubring).algebraMap_mem ⟨e, he⟩
  have hsep : Algebra.IsSeparable E K := ⟨fun a => by
    have h1 : algebraMap K Ω a ∈ separableClosure E Ω :=
      henselizationOver_le_separableClosure (F := E) W.valuation.valuationSubring
        (hXle (hle (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)))
    exact _root_.IsSeparable.of_algHom (f := IsScalarTower.toAlgHom E K Ω) (h := h1)⟩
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
  have hden : DenseSubfield V.valuation E.toSubfield := by
    intro z y hy
    have hy' : algebraMap K Ω y ≠ 0 := (map_ne_zero_iff _ (algebraMap K Ω).injective).2 hy
    obtain ⟨c', hc', hlt⟩ := hdense (algebraMap K Ω z) (algebraMap K Ω y)
      (hle (AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)) hy'
    obtain ⟨c, hc, rfl⟩ := (IntermediateField.mem_map _).1 hc'
    refine ⟨c, hc, ?_⟩
    rw [valuation_lt_iff_of_comap_eq hVW, map_sub]
    exact hlt
  exact ⟨hfin, hsep, hden⟩

end Setting

/-- **The monomial data in the finitely generated case** (Volume 9, step (i) of the proof of Theorem 5.1.1 of the handbook). If the value group of `V` is finitely generated of rational rank `r`, then there are `x_1, ..., x_r ∈ K` whose values are a basis of the value group. The values are independent modulo `p`. -/
theorem exists_isMonomialData_isValueBasis {K : Type*} [Field K] (V : ValuationSubring K)
    [Module.Finite ℤ (Additive V.ValueGroupˣ)] {r : ℕ} (hr : rationalRank V = r) (p : ℕ) :
    ∃ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K),
      IsMonomialData p V g x ∧ IsValueBasis V x := by
  classical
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
  refine ⟨fun i => b i, x, ⟨?_, hx⟩, ⟨hx0, (linearIndependent_valuation_iff V hx0).mp ?_,
    fun z hz => exists_valuation_eq_laurentMonomial_of_basis V b hx hz⟩⟩
  · have hb : (fun i => b i) = fun i => e.symm (Pi.single i (1 : ℤ)) :=
      Module.Basis.coe_ofEquivFun e
    rw [hb]
    exact isIndependentModP_of_linearEquiv e p
  · convert b.linearIndependent using 1
    funext i
    apply Additive.toMul.injective
    ext
    simp [hx i]

/-! ### The chain and the rational subfield -/

section Chain

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

/-- **The induction on the chain** (Volume 9, Proposition 5.4.10, step (f) of the proof). Let `t` be a coordinate of `L_0` over the union base `K'` of `G' = n₀⁻¹G`, and let each `L_{i+1} = L_i(θ_i)` be a defect step. Then Proposition 5.4.9 (`DefectStep`) gives a coordinate of each `L_i` over `K'`, and so of `L_n`. -/
theorem exists_coordinate_of_chain (hD : DefectStep.{u} p r) (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ ψ : V.ValueGroupˣ →* Ωˣ}
    (hM : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hcop : n₀.Coprime p) (hψ : ∀ u, ψ u ^ n₀ = φ u) {n : ℕ} {θ : ℕ → Ω}
    {L : ℕ → IntermediateField k Ω} {θ₀ : Ω} (h0 : IsCoordinateOver W (unionBase k W ψ) (L 0) θ₀)
    (hstep : ∀ i < n, IsDefectStep p k W (L i) (θ i) ∧ L (i + 1) = L i ⊔ adjoin k {θ i}) :
    ∃ θ' : Ω, IsCoordinateOver W (unionBase k W ψ) (L n) θ' := by
  suffices ∀ i ≤ n, ∃ θ' : Ω, IsCoordinateOver W (unionBase k W ψ) (L i) θ' from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => ⟨θ₀, h0⟩
  | succ i ih =>
    intro hi
    obtain ⟨θ', hθ'⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨hd, hL⟩ := hstep i (Nat.lt_of_succ_le hi)
    obtain ⟨c, -, hc⟩ := hD k K Ω V W hS g x φ n₀ ψ (L i) θ' (θ i) hM hφ hn₀ hcop hψ hθ' hd
    rw [hL]
    exact ⟨_, hc⟩

/-- **A point in `K` near a coordinate** (Volume 9, Lemma 4.5.1, Lemma 5.4.3 and Lemma 5.5.1, part 3, of the handbook). Let `θ` be a coordinate of `K^h` over `B` with the support `(a, c)`. Then there is `s ∈ K` that is a coordinate of `K^h` over `B` with the same support. -/
theorem exists_point_of_coordinate (h : T2Hypotheses.{u} p r) (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}
    (hM : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ) {θ : Ω}
    {a : ℕ → V.ValueGroupˣ} {c : ℕ → k}
    (hθ : IsCoordinateOver W (unionBase k W φ)
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) θ)
    (hs : IsSupport k W φ θ a c) :
    ∃ s : K, IsCoordinateOver W (unionBase k W φ)
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (algebraMap K Ω s) ∧
      IsSupport k W φ (algebraMap K Ω s) a c := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  obtain ⟨y₀, hy₀, hdist⟩ := hθ.distance
  obtain ⟨c', hc', hlt⟩ := exists_valuation_sub_lt hS ι.fieldRange hθ.mem hy₀
  obtain ⟨s, rfl⟩ := AlgHom.mem_fieldRange.1 hc'
  have hlt' : W.valuation (algebraMap K Ω s - θ) < W.valuation y₀ := by
    rw [Valuation.map_sub_swap]
    exact hlt
  have hHle : ι.fieldRange ≤ henselization W.valuation ι.fieldRange :=
    (isHenselizationIn_henselization W.valuation ι.fieldRange).le
  exact ⟨s, h.perturb k K Ω V W hS g x φ _ θ (algebraMap K Ω s) y₀ hM hφ hθ
    (hHle (AlgHom.mem_fieldRange.2 ⟨s, rfl⟩)) hy₀ hdist hlt', hs.of_valuation_sub_lt hdist hlt'⟩

/-- **The rational subfield** (Volume 9, steps (ii) to (v) of the proof of Theorem 5.1.1 of the handbook, in the form of Corollary 5.10.5). In the setting of Section 5.4, there is `w ∈ K` such that `x, w` are algebraically independent over `k`, `K ⊆ k(x, w)^h`, and `w` has a support that generates the value group with the values of `x`.

The proof takes `t` of the `p`-basis (`PBasisExists`). If `λ = dist(t, B) = ∞`, then `CompleteChoice` and `CompleteSupport` give `w = t'`. If `λ < ∞`, then `ChainExists`, `exists_coordinate_of_chain` and `TameDescent` give a coordinate `V'` of `K^h` over `B`, `SupportSequence` gives its support, `exists_point_of_coordinate` gives `s ∈ K`, `MonomialChange` gives `V_1`, `exists_point_of_coordinate` gives `V'' ∈ K`, and `RationalSubfield` gives `K ⊆ k(x, V'')^h`. -/
theorem exists_rationalSubfield (h : T2Hypotheses.{u} p r) (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}
    (hM : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ) :
    ∃ (w : K) (a : ℕ → V.ValueGroupˣ) (c : ℕ → k),
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) ∧
      (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
        ((adjoin k (insert w (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) ∧
      IsSupport k W φ (algebraMap K Ω w) a c ∧
      Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) = ⊤ := by
  obtain ⟨t, hind, hsep⟩ := h.pBasis k K V hS.data g x hM
  by_cases hΛ : ∀ y : Ω, y ≠ 0 →
      ∃ b ∈ unionBase k W φ, W.valuation (algebraMap K Ω t - b) < W.valuation y
  · -- The case `λ = ∞`.
    obtain ⟨t', hind', hle', hlim', hcl'⟩ := h.complete k K Ω V W hS g x φ t hM hφ hind hsep hΛ
    obtain ⟨a, c, hs⟩ := h.completeSupport k K Ω V W hS g x φ t' hM hφ hind' hlim'
    exact ⟨t', a, c, hind', hle', hs, hcl' a c hs⟩
  · -- The case `λ < ∞`.
    push Not at hΛ
    obtain ⟨n₀, ψ, n, θ, L, hn₀, hcop, hψ, h0, hstep, htop⟩ :=
      h.chain k K Ω V W hS g x φ t hM hφ hind hsep hΛ
    obtain ⟨θn, hθn⟩ := exists_coordinate_of_chain h.defect hS hM hφ hn₀ hcop hψ h0 hstep
    rw [htop] at hθn
    obtain ⟨V', hV'⟩ := h.tame k K Ω V W hS g x φ n₀ ψ θn hM hφ hn₀ hcop hψ hθn
    obtain ⟨a, c, hs⟩ := h.support k K Ω V W hS g x φ V' hM hφ hV'
    obtain ⟨s, hs₁, hs₂⟩ := exists_point_of_coordinate h hS hM hφ hV' hs
    obtain ⟨w₁, a', c', hw₁, hs₁', hcl⟩ := h.change k K Ω V W hS g x φ s a c hM hφ hs₁ hs₂
    obtain ⟨v, hv₁, hv₂⟩ := exists_point_of_coordinate h hS hM hφ hw₁ hs₁'
    obtain ⟨hind', hle'⟩ := h.rational k K Ω V W hS g x φ v a' c' hM hφ hv₁ hv₂ hcl
    exact ⟨v, a', c', hind', hle', hv₂, hcl⟩

end Chain

/-! ### The main theorems -/

/-- **The local uniformization of Target T2 from the hypotheses** (Volume 9, Theorem 5.1.1 and Corollary 5.10.5 of the handbook). The fourteen named hypotheses `T2Hypotheses p r` and the statement of Target T1 give `Singularity.LocalUniformizationTameCorankOne p r`.

The proof takes an algebraic closure `Ω` of `K` and an extension `W` of `V` to `Ω`. If the value group is finitely generated, then the statement of Target T1 applies. If not, then the proof takes `x_i` with the values `g_i`, the monomials `φ` (`MonomialSection`), and `w` of `exists_rationalSubfield`. `ChainM` gives local uniformization of `E' = k(x, w)`, and `Singularity.T1EtaleLift.hasLocalUniformization_of_denseSubfield` lifts it to `K`. This file does not prove the hypotheses. For a prime `p`, `Singularity.T2Proof` proves them. -/
theorem localUniformizationTameCorankOne_of_hypotheses {p r : ℕ} (h : T2Hypotheses.{u} p r)
    (h1 : LocalUniformizationDefectOneFinitelyGenerated.{u} p r) :
    LocalUniformizationTameCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hg
  by_cases hfin : Module.Finite ℤ (Additive V.ValueGroupˣ)
  · -- The value group is finitely generated: Target T1.
    exact h1 k K hK htr V hV hres hfin hr
  · -- The value group is not finitely generated.
    obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
    have hS : IsT2Setting r k K (AlgebraicClosure K) V W := ⟨⟨hK, htr, hV, hres, hr⟩, hW⟩
    obtain ⟨g, hg⟩ := hg
    choose x hx using fun i => V.valuation_surjective
      ((Additive.toMul (g i) : V.ValueGroupˣ) : V.ValueGroup)
    have hM : IsMonomialData p V g x := ⟨hg, hx⟩
    obtain ⟨φ, hφ⟩ := h.monomials k K (AlgebraicClosure K) V W hS g x hM
    obtain ⟨w, a, c, hind, hle, hs, hcl⟩ := exists_rationalSubfield h hS hM hφ
    obtain ⟨-, hLU⟩ := h.chainM k K (AlgebraicClosure K) V W hS g x φ w a c hfin hM hφ hind hs hcl
    obtain ⟨hfd, hsep, hden⟩ := finite_separable_dense_of_le_henselization hW hK hle
      (fun _ _ hz hy => exists_valuation_sub_lt hS _ hz hy)
    exact T1EtaleLift.hasLocalUniformization_of_denseSubfield hden hLU

/-- **The local uniformization of Target T2 from the hypotheses of Target T2 and Target T1.** The fourteen named hypotheses `T2Hypotheses p r` and the eight named hypotheses `Singularity.T1DescentAssembly.DescentHypotheses p r` give `Singularity.LocalUniformizationTameCorankOne p r`. This file does not prove the hypotheses. For a prime `p`, `Singularity.T2Proof` proves them. -/
theorem localUniformizationTameCorankOne_of_descentHypotheses {p r : ℕ}
    (h : T2Hypotheses.{u} p r) (h1 : DescentHypotheses.{u} p r) :
    LocalUniformizationTameCorankOne.{u} p r :=
  localUniformizationTameCorankOne_of_hypotheses h
    (localUniformizationDefectOneFinitelyGenerated_of_hypotheses h1)

/-- **The property M of Target T2 from the hypotheses** (Volume 9, Theorem 5.1.1 and Corollary 5.10.5 of the handbook). The fourteen named hypotheses `T2Hypotheses p r` give `Singularity.PropertyMTameCorankOne p r`.

The proof takes an algebraic closure `Ω` of `K` and an extension `W` of `V` to `Ω`. If the value group is finitely generated, then it takes `x` whose values are a basis of the value group (`exists_isMonomialData_isValueBasis`), and `FiniteChainM` gives the property M of `E' = k(x, w)`. If not, then it takes `x_i` with the values `g_i`, and `ChainM` gives the property M of `E'`. In both cases `w` comes from `exists_rationalSubfield`, and `Transfer` gives the property M of `K`. This file does not prove the hypotheses. For a prime `p`, `Singularity.T2Proof` proves them. -/
theorem propertyMTameCorankOne_of_hypotheses {p r : ℕ} (h : T2Hypotheses.{u} p r) :
    PropertyMTameCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hg
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
  have hS : IsT2Setting r k K (AlgebraicClosure K) V W := ⟨⟨hK, htr, hV, hres, hr⟩, hW⟩
  by_cases hfin : Module.Finite ℤ (Additive V.ValueGroupˣ)
  · -- The value group is finitely generated: Proposition 5.9.2 and Lemma 5.9.3.
    obtain ⟨g, x, hM, hx⟩ := exists_isMonomialData_isValueBasis V hr p
    obtain ⟨φ, hφ⟩ := h.monomials k K (AlgebraicClosure K) V W hS g x hM
    obtain ⟨w, a, c, hind, hle, hs, -⟩ := exists_rationalSubfield h hS hM hφ
    obtain ⟨hfd, hsep, hden⟩ := finite_separable_dense_of_le_henselization hW hK hle
      (fun _ _ hz hy => exists_valuation_sub_lt hS _ hz hy)
    exact h.transfer k K V hK hV hres _ hfd hsep hden
      (h.finiteChainM k K (AlgebraicClosure K) V W hS g x φ w a c hx hM hφ hind hs)
  · -- The value group is not finitely generated: Lemma 5.5.6 and Proposition 5.5.8.
    obtain ⟨g, hg⟩ := hg
    choose x hx using fun i => V.valuation_surjective
      ((Additive.toMul (g i) : V.ValueGroupˣ) : V.ValueGroup)
    have hM : IsMonomialData p V g x := ⟨hg, hx⟩
    obtain ⟨φ, hφ⟩ := h.monomials k K (AlgebraicClosure K) V W hS g x hM
    obtain ⟨w, a, c, hind, hle, hs, hcl⟩ := exists_rationalSubfield h hS hM hφ
    obtain ⟨hfd, hsep, hden⟩ := finite_separable_dense_of_le_henselization hW hK hle
      (fun _ _ hz hy => exists_valuation_sub_lt hS _ hz hy)
    exact h.transfer k K V hK hV hres _ hfd hsep hden
      (h.chainM k K (AlgebraicClosure K) V W hS g x φ w a c hfin hM hφ hind hs hcl).1

end T2Assembly

end Singularity
