/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1Final
import Singularity.Valuation.T1RationalFrobenius
import Singularity.Valuation.T1CompleteCase
import Singularity.Valuation.T2TameRootChange
import Singularity.Valuation.T2MonomialSection
import Singularity.Valuation.T2SupportSequence
import Singularity.Valuation.T2FiniteChainM
import Singularity.Valuation.T2Transfer

/-!
# The property M for Target T1

This file is part of the Lean work on Target T1 (milestone S10, issue #509, box A4). Box F2 of Target T4 (milestone S12, issue #676) needs its main theorem. The setting is the setting of Target T1. Let `k` be an algebraically closed field of characteristic `p`, and let `K` be a function field over `k` of transcendence degree `r + 1`. Let `V` be a valuation of `K/k` of rank 1, with residue field `k` and a finitely generated value group of rational rank `r`. Then `K` has the property M for `V` (Volume 9, Definition 3.47.1 of the handbook). The Lean statement is `Singularity.PropertyMDefectOneFinitelyGenerated p r`. Its hypotheses are the hypotheses of `Singularity.LocalUniformizationDefectOneFinitelyGenerated p r`, and its conclusion is `Singularity.HasPropertyM k V`.

## Main results

* `Singularity.PropertyMDefectOneFinitelyGenerated`: the statement of Target T1 for the property M.
* `Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds`: for a prime `p` and each `r`, the statement `PropertyMDefectOneFinitelyGenerated p r` holds.
* `Singularity.T1PropertyM.propertyMDefectOneFinitelyGeneratedFour_holds`: for a prime `p`, the statement in dimension 4 (`r = 3`) holds.

## The proof

The proof follows the finitely generated case of Volume 9, Corollary 5.9.4 of the handbook, part 1. It uses the descent of Target T1 in place of the descent of Target T2. So it does not use the defect step over a union base (Proposition 5.4.9, the hypothesis `Singularity.T2Assembly.DefectStep`).

* The eight hypotheses of the descent of Target T1 hold for a prime `p` (`descentHypotheses_holds`). This is the proof of `Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`, one step before the end.
* Let `Ω` be an algebraic closure of `K`, and let `W` extend `V` to `Ω`. Take `x_1, ..., x_r ∈ K` whose values are a basis of the value group, and the monomials `φ` (`Singularity.T2MonomialSection.monomialSection_holds`). Each monomial `φ(u)` is the image of a Laurent monomial in `x`. So the union base `B = h(k(φ(G)))` is the henselian monomial base `k(x)^h` (`unionBase_eq_henselization`).
* Take `t` of the `p`-basis. If `t` is a limit of elements of `k(x)`, then it is also a limit in `Ω`, because the values of `K` are coinitial in the values of `Ω`. The complete case of Target T1 gives `K ⊆ k(x, t)^h`, and `Singularity.T2SupportSequence.completeSupport_holds` gives a support of `t`.
* Otherwise, the chain, the defect steps, the tame descent, the density and the perturbation of Target T1 give `s ∈ K` that is a coordinate of `K^h` over `k(x)^h` (`exists_coordinate_of_finite_distance`). Then `s` is transcendental over `k(x)^h` (`transcendental_henselization_of_algebraicIndependent`), so `s` is a coordinate over the base `B` (`Singularity.T1RationalFrobenius.isCoordinateOver_of_isCoordinate`). `Singularity.T2SupportSequence.supportSequence_holds` gives a support of `s`.
* In both cases there is `w ∈ K` with a support, such that `x, w` are algebraically independent and `K ⊆ k(x, w)^h`. The hypothesis B13 (`Singularity.T2FiniteChainM.finiteChainM_holds_of_prime`) gives the property M for `E = k(x, w)`. The field `K` is finite, separable and dense over `E`, and the transfer (`Singularity.T2Transfer.transfer_holds`, Theorem 5.10.3) gives the property M for `K`.

## The scope of the result

* The statement is about one class of valuations: rank 1, residue field `k`, and a finitely generated value group. The property M of all valuations in characteristic `p` in dimension 4 or more is not proved here.
* The case `p = 0` is not in this file.
* `#print axioms` of the two main theorems shows only `propext`, `Classical.choice` and `Quot.sound`. The result has not yet been checked by a reader outside the project.

## References

* The handbook, Volume 9, Part 4 (Sections 4.2 to 4.8), with Definition 3.47.1, Corollary 5.9.4 and Theorem 5.10.3.
-/

open Polynomial IntermediateField IsLocalRing

namespace Singularity

universe u

/-- **The statement of Target T1 for the property M**: the hypotheses of `Singularity.LocalUniformizationDefectOneFinitelyGenerated`, with the conclusion that `K` has the property M for `V` (`Singularity.HasPropertyM`). -/
def PropertyMDefectOneFinitelyGenerated (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          Module.Finite ℤ (Additive V.ValueGroupˣ) → rationalRank V = r →
            HasPropertyM k V

/-- **The statement of Target T1 for the property M in dimension 4**: the case `r = 3` of `Singularity.PropertyMDefectOneFinitelyGenerated`. -/
def PropertyMDefectOneFinitelyGeneratedFour (p : ℕ) : Prop :=
  PropertyMDefectOneFinitelyGenerated.{u} p 3

namespace T1PropertyM

open T1DescentAssembly T2Assembly

/-- **The descent of Target T1.** For a prime `p`, the eight hypotheses `DescentHypotheses p r` of the descent hold. The proof is the proof of `Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`: the two cases of Case 1 give `CaseOneDichotomy`, and the other open hypotheses of `Singularity.T1Assembly.descentHypotheses_of_open` are proved. -/
theorem descentHypotheses_holds (p r : ℕ) [Fact p.Prime] : DescentHypotheses.{u} p r :=
  T1Assembly.descentHypotheses_of_open (T1OddPart.oddPartObstruction_holds p r)
    (T1CaseOne.caseOneDichotomy_of_cases (T2RadicalBase.caseOneIrrational_holds p r)
      (T1RationalFrobenius.caseOneRational_of_tameRootChange
        T2TameRootChange.tameRootChange_holds))
    (T1SubCaseTwoB.caseTwoOffValue_holds p r)
    (T1DominanceOffCases.baseAlgebraicallyMaximal_holds p r)
    (T1ConjugateSwap.conjugateApproximation_holds p r) (T1ConjugateSwap.swapCoordinate_holds p r)

section Base

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- If `z_1, ..., z_n, θ` are algebraically independent over `k`, then `θ` is transcendental over the henselization `k(z)^h`. The field `k(z)^h` is algebraic over `k(z)`, so an element algebraic over `k(z)^h` is algebraic over `k(z)`. -/
theorem transcendental_henselization_of_algebraicIndependent (W : ValuationSubring Ω) {n : ℕ}
    {z : Fin n → Ω} {θ : Ω} (h : AlgebraicIndependent k (fun o : Option (Fin n) => o.elim θ z)) :
    Transcendental (henselization W.valuation (adjoin k (Set.range z))) θ := by
  intro halg
  refine transcendental_adjoin_of_algebraicIndependent h ?_
  set F := adjoin k (Set.range z) with hF
  set B := henselization W.valuation F with hB
  set A := algebraicClosure F Ω with hA
  have hle : ∀ x ∈ B, x ∈ A := fun x hx => mem_algebraicClosure_iff.2
    (mem_separableClosure_iff.1
      (henselizationOver_le_separableClosure (F := F) W.valuation.valuationSubring
        hx)).isIntegral.isAlgebraic
  let ψ : B →+* A :=
    { toFun := fun x => ⟨x, hle x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra B A := ψ.toAlgebra
  have : IsScalarTower B A Ω := .of_algebraMap_eq fun _ => rfl
  have hψ : Function.Injective (algebraMap B A) := fun x y h =>
    Subtype.ext (congrArg (fun a : A => (a : Ω)) h)
  have hmem : θ ∈ algebraicClosure A Ω := mem_algebraicClosure_iff.2 (halg.extendScalars hψ)
  rw [algebraicClosure.algebraicClosure_eq_bot, mem_bot] at hmem
  obtain ⟨x, rfl⟩ := hmem
  exact mem_algebraicClosure_iff.1 x.2

end Base

section Union

variable {p r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} {W : ValuationSubring Ω}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}

/-- **The union base for a basis of values** (Volume 9, Section 5.4 of the handbook, the case `G = Γ`). Let the values of `x_1, ..., x_r` be a basis of the value group. Then each monomial `φ(u)` is the image of a Laurent monomial in `x`, and `φ(g_i) = x_i`. So the union base `B = h(k(φ(G)))` is the henselian monomial base `k(x)^h`. -/
theorem unionBase_eq_henselization (hx : IsValueBasis V x) (hM : IsMonomialData p V g x)
    (hφ : IsMonomialMap k K V W g x φ) :
    unionBase k W φ =
      henselization W.valuation (adjoin k (Set.range fun i => algebraMap K Ω (x i))) := by
  unfold unionBase
  congr 1
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
  · rintro _ ⟨u, rfl⟩
    obtain ⟨e, he⟩ := T2FiniteChainM.exists_exponents hx hM hφ (fun _ => u)
    show (φ u : Ω) ∈ adjoin k (Set.range fun i => algebraMap K Ω (x i))
    rw [show (φ u : Ω) = algebraMap K Ω (laurentMonomial x (e 0)) from he 0,
      map_laurentMonomial]
    exact T2FiniteChainM.laurentMonomial_mem
      (L := adjoin k (Set.range fun i => algebraMap K Ω (x i)))
      (fun i => subset_adjoin k _ ⟨i, rfl⟩) _
  · rintro _ ⟨i, rfl⟩
    show algebraMap K Ω (x i) ∈ adjoin k (Set.range fun u => (φ u : Ω))
    rw [← hφ.apply_eq i]
    exact subset_adjoin k _ ⟨_, rfl⟩

end Union

section Chain

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

/-- **A coordinate in the case of a finite distance** (Volume 9, Theorem 4.6.15, part 1 of the handbook, the first step). Let the values of `x_1, ..., x_r` be a basis of the value group, and let `t` have a finite distance to `k(x)`. Then there is `s ∈ K` that is a coordinate of `K^h` over `k(x)^h`. The proof is the first part of the proof of `Singularity.T1DescentAssembly.exists_point_of_finite_distance`: the chain, the defect steps, the tame descent, the density and the perturbation. -/
theorem exists_coordinate_of_finite_distance (h : DescentHypotheses.{u} p r)
    (hS : IsT1Setting r k K Ω V W) {x : Fin r → K} (hx : IsValueBasis V x) {t : K}
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x))
    (hsep : Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K)
    (hfd : ∃ y : K, y ≠ 0 ∧ ∀ c ∈ adjoin k (Set.range x), V.valuation y ≤ V.valuation (t - c)) :
    ∃ s : K, IsCoordinate k W (fun i => algebraMap K Ω (x i))
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (algebraMap K Ω s) := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  obtain ⟨n₀, y, n, θ, L, hn₀, hcop, hy, h0, hstep, htop⟩ :=
    h.chain k K Ω V W hS x t hx hind hsep hfd
  obtain ⟨θn, hθn⟩ := T1DescentAssembly.exists_coordinate_of_chain h.defect hS
    (hasFreeValues_of_pow_eq hS.comap_eq hx hy) h0 hstep
  rw [htop] at hθn
  obtain ⟨V', hV'⟩ := h.tame k K Ω V W hS x n₀ y θn hx hn₀ hcop hy hθn
  obtain ⟨y₂, hy₂, hdist⟩ := hV'.distance
  obtain ⟨c, hc, hlt⟩ := h.dense k K Ω V W hS ι.fieldRange V' y₂ hV'.mem hy₂
  obtain ⟨s, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  have hHle : ι.fieldRange ≤ henselization W.valuation ι.fieldRange :=
    (isHenselizationIn_henselization W.valuation ι.fieldRange).le
  exact ⟨s, h.perturb k K Ω V W hS _ _ V' (ι s) y₂ (hasFreeValues_of_isValueBasis hS.comap_eq hx)
    hV' (hHle (AlgHom.mem_fieldRange.2 ⟨s, rfl⟩)) hy₂ hdist
    (by rw [Valuation.map_sub_swap]; exact hlt)⟩

/-- **An element with a support** (Volume 9, Corollary 5.9.4 of the handbook, part 1, the case `G = Γ`). Let the values of `x_1, ..., x_r` be a basis of the value group. Then there is `w ∈ K` such that `x, w` are algebraically independent over `k`, `K ⊆ k(x, w)^h`, and `w` has a support over the union base. The proof uses the descent of Target T1 and not the defect step over a union base. -/
theorem exists_support_of_isValueBasis (h : DescentHypotheses.{u} p r)
    (hS : IsT1Setting r k K Ω V W) {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
    {φ : V.ValueGroupˣ →* Ωˣ} (hx : IsValueBasis V x) (hM : IsMonomialData p V g x)
    (hφ : IsMonomialMap k K V W g x φ) :
    ∃ (w : K) (a : ℕ → V.ValueGroupˣ) (c : ℕ → k),
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) ∧
      (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
        ((adjoin k (insert w (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) ∧
      IsSupport k W φ (algebraMap K Ω w) a c := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  have hS₂ : IsT2Setting r k K Ω V W := ⟨⟨hS.data.isFunctionField, hS.data.trdeg,
    hS.data.ringKrullDim_eq, hS.data.residue_surjective, hS.data.rationalRank_eq⟩, hS.comap_eq⟩
  have hB := unionBase_eq_henselization hx hM hφ
  obtain ⟨t, hind, hsep⟩ := h.pBasis k K V hS.data x hx
  by_cases hΛ : ∀ y : K, y ≠ 0 →
      ∃ c ∈ adjoin k (Set.range x), V.valuation (t - c) < V.valuation y
  · -- The case `Λ(t) = ∞`: the limit in `K` is a limit in `Ω`.
    have hlim : ∀ y : Ω, y ≠ 0 →
        ∃ b ∈ unionBase k W φ, W.valuation (algebraMap K Ω t - b) < W.valuation y := by
      intro y hy
      obtain ⟨c, hc0, hcle⟩ := T1CompleteCase.exists_valuation_algebraMap_le (K := K) W.valuation hy
      obtain ⟨d, hd, hlt⟩ := hΛ c hc0
      refine ⟨algebraMap K Ω d, ?_, ?_⟩
      · rw [hB]
        refine (isHenselizationIn_henselization W.valuation _).le ?_
        rw [show adjoin k (Set.range fun i => algebraMap K Ω (x i)) = (adjoin k (Set.range x)).map ι
          by rw [adjoin_map, ← Set.range_comp]; rfl]
        exact (IntermediateField.mem_map _).2 ⟨d, hd, rfl⟩
      · rw [← map_sub]
        exact ((valuation_lt_iff_of_comap_eq hS.comap_eq _ _).1 hlt).trans_le hcle
    obtain ⟨a, c, hs⟩ :=
      T2SupportSequence.completeSupport_holds p r k K Ω V W hS₂ g x φ t hM hφ hind hlim
    exact ⟨t, a, c, hind, h.complete k K Ω V W hS x t hx hind hsep hΛ, hs⟩
  · -- The case `Λ(t) < ∞`: a coordinate of `K^h` over `k(x)^h`.
    push Not at hΛ
    obtain ⟨s, hcoord⟩ := exists_coordinate_of_finite_distance h hS hx hind hsep hΛ
    have hC := T1RationalFrobenius.isCoordinateOver_of_isCoordinate hcoord
      (transcendental_henselization_of_algebraicIndependent W hcoord.algebraicIndependent)
    rw [← hB] at hC
    obtain ⟨a, c, hs⟩ :=
      T2SupportSequence.supportSequence_holds p r k K Ω V W hS₂ g x φ _ hM hφ hC
    have hHle : ι.fieldRange ≤ henselization W.valuation ι.fieldRange :=
      (isHenselizationIn_henselization W.valuation ι.fieldRange).le
    refine ⟨s, a, c, ?_, ?_, hs⟩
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

/-- **The property M for Target T1.** For a prime `p` and each `r`, the statement `Singularity.PropertyMDefectOneFinitelyGenerated p r` holds. This means that a valuation of rank 1 of a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, with residue field `k` and a finitely generated value group of rational rank `r`, has the property M. The proof finds `w ∈ K` with a support such that `K` is finite, separable and dense over `E = k(x, w)` (`exists_support_of_isValueBasis`). Then the hypothesis B13 gives the property M for `E`, and the transfer gives it for `K`. -/
theorem propertyMDefectOneFinitelyGenerated_holds (p r : ℕ) [Fact p.Prime] :
    PropertyMDefectOneFinitelyGenerated.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hfin hr
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
  have hS : IsT2Setting r k K (AlgebraicClosure K) V W := ⟨⟨hK, htr, hV, hres, hr⟩, hW⟩
  have hS₁ : IsT1Setting r k K (AlgebraicClosure K) V W := ⟨⟨hK, htr, hV, hres, hfin, hr⟩, hW⟩
  obtain ⟨g, x, hM, hx⟩ := exists_isMonomialData_isValueBasis V hr p
  obtain ⟨φ, hφ⟩ :=
    T2MonomialSection.monomialSection_holds p r k K (AlgebraicClosure K) V W hS g x hM
  obtain ⟨w, a, c, hind, hle, hs⟩ :=
    exists_support_of_isValueBasis (descentHypotheses_holds p r) hS₁ hx hM hφ
  obtain ⟨hfd, hsep, hden⟩ := finite_separable_dense_of_le_henselization hW hK hle
    (fun _ _ hz hy => exists_valuation_sub_lt hS _ hz hy)
  exact T2Transfer.transfer_holds p k K V hK hV hres _ hfd hsep hden
    (T2FiniteChainM.finiteChainM_holds_of_prime p r k K (AlgebraicClosure K) V W hS g x φ w a c
      hx hM hφ hind hs)

/-- **The property M for Target T1 in dimension 4.** For a prime `p`, the statement `Singularity.PropertyMDefectOneFinitelyGeneratedFour p` holds: the case `r = 3` of `propertyMDefectOneFinitelyGenerated_holds`. -/
theorem propertyMDefectOneFinitelyGeneratedFour_holds (p : ℕ) [Fact p.Prime] :
    PropertyMDefectOneFinitelyGeneratedFour.{u} p :=
  propertyMDefectOneFinitelyGenerated_holds p 3

end T1PropertyM

end Singularity
