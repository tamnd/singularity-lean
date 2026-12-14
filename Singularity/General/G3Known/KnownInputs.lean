/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.Statement
import Singularity.Scheme.BlowupSequence
import Singularity.Valuation.T0OpenInDim
import Singularity.Valuation.T6RankReduction

/-!
# The known inputs of the tree (target G3)

This file is issue G3-1 (#1246) of milestone "G3. Known inputs". It collects the theorems of the literature that the target tree uses (note 20, Section 4, sub-targets G3.1 to G3.13) as the fields of one structure `KnownInputs`. So each use of a known input is a visible hypothesis. The handbook text is Volume 10, Chapter 3.

* Target: G3 (G3.1 to G3.13).
* Handbook: Volume 10, Chapter 3.
* Status: known (cited). The structure is not proved.
* Source: note 20, Section 4; tracking issue #1234.

Each field is one of these:

* a statement that the library already has, with the reference of the cited theorem in its docstring;
* a new statement in this file (G3.13, the criterion of Kiraly and Lutkebohmert);
* a named proposition with no content, when a faithful statement needs objects that the library does not have (stacks, foliations, the degree of an alteration). The docstring of the field gives the follow-up issue of the statement. These names are `opaque`: no theorem proves them or their negation. So a proof of `KnownInputs` must supply them, and no field is `True` or another empty statement.

No field is an axiom. The structure is not proved: its fields are cited.

## Main definitions

* `KnownInputs`: the fields G3.1 to G3.13.
* `Singularity.General.G3`: the statement of target G3, `Nonempty KnownInputs`.
* `KiralyLutkebohmert`: the criterion of Kiraly and Lutkebohmert (G3.13).
* `GaloisAndPAlterations`, `TameDestackification`, `FoliationResolutionThree`, `SpecialClassesResolution`, `MonomialCaseReduction`: the named propositions of G3.8 (in part), G3.9, G3.10, G3.11 and G3.12.

## Main results

* `KnownInputs.localUniformizationInDim_two`, `KnownInputs.localUniformizationInDim_three`: the fields of G3.1 in the form of the fields `two` and `three` of `Singularity.T0OpenInDim.T0OpenKernelsInDim`.
* `KnownInputs.localUniformization_abhyankar`: G3.4 gives the theorem of Knaf and Kuhlmann [KK05].
* `KnownInputs.toOpenKernelsInDim`: the known inputs and the three open fields `cell`, `ground` and `patch` give `T0OpenKernelsInDim p n`. So in the assembly of G2.1 the cited fields come from `KnownInputs`.

## The fields and the sub-targets

| Sub-target | Fields |
|---|---|
| G3.1 | `luTwo`, `luThree` |
| G3.2 | `resThree` |
| G3.3 | `embeddedDimTwo`, `embeddedBoundaryDimTwo` |
| G3.4 | `abhyankar` |
| G3.5 | `completeCase` |
| G3.6 | `inseparable` |
| G3.7 | `rankOne` (proved in Lean, with a default value) |
| G3.8 | `deJong`, `alterations` (named proposition, #1248) |
| G3.9 | `destackification` (named proposition, #1249) |
| G3.10 | `foliations` (named proposition, #1250) |
| G3.11 | `specialClasses` (named proposition, #1251) |
| G3.12 | `monomialCase` (named proposition, #1252) |
| G3.13 | `kiralyLutkebohmert` |

## References

* [Abh56] S. S. Abhyankar, *Local uniformization on algebraic surfaces over ground fields of characteristic p ≠ 0*, Ann. of Math. 63 (1956) 491-526.
* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. 107 (1978) 151-207.
* [CP08] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic I*, J. Algebra 320 (2008).
* [CP09] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic II*, J. Algebra 321 (2009).
* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019) 268-535, arXiv:1412.0868.
* [CJS20] V. Cossart, U. Jannsen and S. Saito, *Desingularization: invariants and strategy*, Lecture Notes in Mathematics 2270, 2020, arXiv:0905.2191.
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* [Cut22] S. D. Cutkosky, *Local uniformization of Abhyankar valuations*, Michigan Math. J. 71 (2022), arXiv:2003.06374.
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013), arXiv:0804.1554.
* [NS14] J. Novacoski and M. Spivakovsky, *Reduction of local uniformization to the rank one case*, arXiv:1204.4751.
* [Tem23] M. Temkin, *Height reduction for local uniformization of varieties and non-archimedean spaces*, arXiv:2301.09160.
* [dJ96] A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996), Theorem 4.1.
* [dJ97] A. J. de Jong, *Families of curves and alterations*, Ann. Inst. Fourier 47 (1997), Corollary 5.15.
* [ILO14] L. Illusie, Y. Laszlo and F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la cohomologie étale des schémas quasi-excellents*, Astérisque 363-364 (2014).
* [Tem17] M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186 (2017), arXiv:1508.06255.
* [Ber17] D. Bergh, *Functorial destackification of tame stacks with abelian stabilisers*, Compositio Math. 153 (2017), arXiv:1409.5713.
* [BR19] D. Bergh and D. Rydh, *Functorial destackification and weak factorization of orbifolds*, arXiv:1905.00872.
* [Pos24] Q. Posva, *Resolution of 1-foliations singularities on surfaces and threefolds*, arXiv:2405.05735.
* [BV10] A. Bravo and O. Villamayor, *Singularities in positive characteristic, stratification and simplification of the singular locus*, Adv. Math. 224 (2010) 1349-1418, arXiv:0807.4308.
* [KM12] H. Kawanoue and K. Matsuki, arXiv:1205.4556 and arXiv:1507.05195.
* [KL13] F. Kiraly and W. Lütkebohmert, *Group actions of prime order on local normal rings*, Algebra Number Theory 7 (2013) 63-74, arXiv:1001.1945.
-/

universe u

namespace Singularity.General

/-! ### The criterion of Kiraly and Lutkebohmert (G3.13) -/

section KiralyLutkebohmert

variable {B : Type u} [CommRing B]

/-- The ring of invariants `B ^ σ` of a ring automorphism `σ` of `B`: the elements `b` with `σ b = b`. It is also the ring of invariants of the group that `σ` generates. -/
def invariantSubring (σ : RingAut B) : Subring B :=
  (σ : B →+* B).eqLocus (RingHom.id B)

/-- The augmentation ideal of a ring automorphism `σ` of `B`: the ideal of `B` generated by the elements `σ b - b`. It is also the augmentation ideal of the group that `σ` generates, because `σ ^ i b - b` is a sum of elements `σ c - c`. -/
def augmentationIdealOf (σ : RingAut B) : Ideal B :=
  Ideal.span (Set.range fun b : B => σ b - b)

end KiralyLutkebohmert

/-- **The criterion of Kiraly and Lutkebohmert** (G3.13, [KL13]). Let `B` be a Noetherian normal local ring, and let `σ` be a ring automorphism of `B` of prime order. Let `A = B ^ σ` be the ring of invariants, and assume that `A` is Noetherian. Then:

1. `B` is a monogenous `A`-algebra (`B = A[x]` for one `x` in `B`) if and only if the augmentation ideal of `σ` is principal;
2. if `B` is regular and the augmentation ideal of `σ` is principal, then `A` is regular.

A ring automorphism of a local ring maps the maximal ideal to itself, so `σ` is a local automorphism. A normal local ring is an integrally closed domain. The statement is the abstract of [KL13] (checked in note 90). Source: Kiraly and Lutkebohmert, Algebra Number Theory 7 (2013) 63-74, arXiv:1001.1945 (arXiv title *Invariants of normal local rings by p-cyclic group actions*). Status: cited. It is a definition of a proposition, not an axiom, and the library does not prove it. -/
def KiralyLutkebohmert : Prop :=
  ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsDomain B]
    [IsIntegrallyClosed B] (σ : RingAut B), (orderOf σ).Prime →
      IsNoetherianRing (invariantSubring σ) →
        ((∃ x : B, Subring.closure ((invariantSubring σ : Set B) ∪ {x}) = ⊤) ↔
            (augmentationIdealOf σ).IsPrincipal) ∧
          (IsRegularLocalRing B → (augmentationIdealOf σ).IsPrincipal →
            IsRegularLocalRing (invariantSubring σ))

/-! ### Named propositions with a follow-up issue -/

/-- **Galois alterations, prime-to-`ℓ` alterations and `p`-alterations** (G3.8, the parts after [dJ96]). Placeholder name. Statement: issue G3.8-1 (#1248).

The theorems are: Galois alterations [dJ97, Corollary 5.15]; Gabber's prime-to-`ℓ` alterations [ILO14]; Temkin's `p`-alterations [Tem17]: each scheme `X` of finite type over a quasi-excellent threefold has a regular alteration whose degree is divisible only by primes that are not invertible on `X`. A Lean form needs the degree of an alteration and Galois alterations. The constant is `opaque`: no theorem proves it or its negation. -/
opaque GaloisAndPAlterations : Prop

/-- **Tame destackification** (G3.9, [Ber17], [BR19, Theorems A and B]). Placeholder name. Statement: issue G3.9-1 (#1249).

For a smooth tame algebraic stack with finite inertia, a functorial sequence of stacky blowups with smooth centres first makes the stabilizers abelian and then removes them. Mathlib has no algebraic stacks. The constant is `opaque`: no theorem proves it or its negation. -/
opaque TameDestackification : Prop

/-- **Resolution of 1-foliations in dimension at most 3** (G3.10, [Pos24]). Placeholder name. Statement: issue G3.10-1 (#1250).

On a variety of dimension at most 3 over a field of characteristic `p`, the singularities of a 1-foliation can be simplified into multiplicative singularities, and they can be resolved completely on a tame regular Deligne-Mumford stack. The library has no 1-foliations. The constant is `opaque`: no theorem proves it or its negation. -/
opaque FoliationResolutionThree : Prop

/-- **The special classes in every dimension** (G3.11). Placeholder name. Statement: issue G3.11-1 (#1251).

The classes: log regular schemes (Kato 1994, Niziol 2006); binomial ideals (Blanco, Blanco-Encinas, Bierstone-Milman 2006); tame quasi-ordinary singularities (Cutkosky); a Hilbert-Samuel bound below `p` (Bierstone, Grigoriev, Milman and Wlodarczyk, arXiv:1206.3090, Theorem 7.0.4); toric local uniformization of Abhyankar valuations (Teissier, arXiv:1401.5204); equivariant resolution of `T`-varieties of complexity at most three over algebraically closed fields (Martinez-Nunez, arXiv:2611.18258, 2026 preprint, content not verified). The constant is `opaque`: no theorem proves it or its negation. -/
opaque SpecialClassesResolution : Prop

/-- **The reduction to the monomial case** (G3.12, [BV10], [KM12]). Placeholder name. Statement: issue G3.12-1 (#1252).

Over a perfect field, an upper semicontinuous function stratifies the locus of highest multiplicity of a hypersurface, and blowups along its maximum stratum reduce the hypersurface to the monomial case [BV10]. Kawanoue and Matsuki prove Step 1 of their program (the reduction to the monomial case) in every dimension [KM12]. The constant is `opaque`: no theorem proves it or its negation. -/
opaque MonomialCaseReduction : Prop

/-! ### The structure -/

/-- **The known inputs of the tree** (target G3, note 20, Section 4). Each field is a theorem of the literature that the tree uses, with its reference. The fields are cited, not proved, except `rankOne`, which is proved in Lean and has a default value. Five fields are named propositions with a follow-up issue (see the module docstring). Volume 10, Chapter 3 of the handbook states each input with its hypotheses. -/
structure KnownInputs : Type where
  /-- G3.1, transcendence degree 2. Each valuation of a function field of transcendence degree 2 over any field has local uniformization (`Singularity.LocalUniformizationTrdegTwo`, Volume 5, Proposition 3.1.2 of the handbook). Sources: Abhyankar [Abh56] over algebraically closed fields of characteristic `p`; over any field, from the resolution of excellent surfaces of Lipman [Lip78]. Status: cited. It is the field `two` of `Singularity.T0OpenInDim.T0OpenKernelsInDim` (`localUniformizationInDim_two`). -/
  luTwo : LocalUniformizationTrdegTwo.{u}
  /-- G3.1, transcendence degree 3. Each valuation of a function field of transcendence degree 3 over a field of characteristic `p > 0` has local uniformization (`Singularity.localUniformization_three`). Sources: Cossart and Piltant [CP08], [CP09] when `[k : k ^ p]` is finite, and [CP19] in general. Status: cited. It is the field `three` of `Singularity.T0OpenInDim.T0OpenKernelsInDim` (`localUniformizationInDim_three`). -/
  luThree : localUniformization_three.{u}
  /-- G3.2, variety form. For each prime `p`, each variety of dimension at most 3 over a field of characteristic `p` has a resolution (`Singularity.ResolutionInDim p 3`). Source: Cossart and Piltant [CP19, Section 4.1], who prove resolution of each reduced separated Noetherian quasi-excellent scheme of dimension at most 3, an isomorphism over the regular locus, with a simple normal crossings exceptional locus. A variety over a field is excellent. Status: cited. The quasi-excellent form is issue G3.2-1 (#1247). -/
  resThree : ∀ p : ℕ, p.Prime → ResolutionInDim.{u} p 3
  /-- G3.3, embedded resolution of excellent schemes of dimension at most 2 in a regular excellent ambient scheme, by a sequence of blowups in regular centres in the singular locus (`Singularity.EmbeddedResolutionDimTwo`). Source: Cossart, Jannsen and Saito [CJS20, Theorem 0.2], arXiv:0905.2191 (arXiv title *Canonical embedded and non-embedded resolution of singularities for excellent two-dimensional schemes*). Status: cited. The statement does not say that the resolution is canonical or functorial. -/
  embeddedDimTwo : EmbeddedResolutionDimTwo.{u}
  /-- G3.3, the form with a boundary (`Singularity.EmbeddedResolutionWithBoundaryDimTwo`). Source: [CJS20, Theorem 0.3], in the form of [CJS20, Theorem 5.9]. Status: cited. -/
  embeddedBoundaryDimTwo : EmbeddedResolutionWithBoundaryDimTwo.{u}
  /-- G3.4, the Abhyankar valuations. Each Abhyankar valuation of a function field over any field has local uniformization, with no condition on the residue field (`Singularity.LocalUniformizationAbhyankarInseparable`). Sources: Cutkosky [Cut22, Theorem 1.1], arXiv:2003.06374; Knaf and Kuhlmann [KK05] when the residue field is separable over `k` (`localUniformization_abhyankar`). Status: cited. The cell `(n, 0)` over algebraically closed fields is also proved in Lean (`Singularity.localUniformizationCellAlgClosed_abhyankar_holds`). -/
  abhyankar : LocalUniformizationAbhyankarInseparable.{u}
  /-- G3.5, the complete case. For each prime `p`, each valuation of a function field over an algebraically closed field of characteristic `p` in the complete case (`Singularity.IsCompleteCase`: the field lies in the completion of a subfield on which the valuation is Abhyankar) has local uniformization (`Singularity.LocalUniformizationCompleteCase`). Source: Knaf and Kuhlmann [KK09, Theorem 1.5]. Status: cited. It is the complete part of the cells with `s ≥ 2` (G4.2). -/
  completeCase : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p
  /-- G3.6, inseparable local uniformization. Each valuation of a function field becomes uniformizable after a finite purely inseparable extension of the function field (`Singularity.localUniformization_inseparable`). Source: Temkin [Tem13, Theorem 1.3.2], arXiv:0804.1554. Status: cited. It is the input of the Frobenius sandwich (G2.3). -/
  inseparable : localUniformization_inseparable.{u}
  /-- G3.7, the reduction to rank 1. For each `p` and `n`, local uniformization of the valuations of rank 1 in each transcendence degree `m ≤ n` gives local uniformization in transcendence degree `n` (`Singularity.RankOneReductionInDim`). Sources: Novacoski and Spivakovsky [NS14], arXiv:1204.4751; the height reduction of Temkin [Tem23], arXiv:2301.09160. Status: proved in Lean (`Singularity.T6RankReduction.rankOneReductionInDim_holds`), so the field has that default value. It is the input of rank reduction (G2.2). -/
  rankOne : ∀ p n : ℕ, RankOneReductionInDim.{u} p n := T6RankReduction.rankOneReductionInDim_holds
  /-- G3.8, regular alterations (`Singularity.deJongAlteration`): each integral variety over a field, with a closed subset other than the whole space, has an alteration from an open subscheme of a regular proper integral scheme on which the preimage of the closed subset and the boundary form a strict normal crossings divisor. Source: de Jong [dJ96, Theorem 4.1]. The Lean form is weaker than [dJ96] in two points (proper for projective, and no generically étale part), see the docstring of `deJongAlteration`. Status: cited. -/
  deJong : deJongAlteration.{u}
  /-- G3.8, Galois alterations [dJ97, Corollary 5.15], prime-to-`ℓ` alterations [ILO14] and `p`-alterations [Tem17]. Named proposition `GaloisAndPAlterations`. Statement: issue G3.8-1 (#1248). Status: cited. -/
  alterations : GaloisAndPAlterations
  /-- G3.9, tame destackification [Ber17], [BR19]. Named proposition `TameDestackification`. Statement: issue G3.9-1 (#1249). Status: cited. It is the input of G9.3. -/
  destackification : TameDestackification
  /-- G3.10, resolution of 1-foliations on surfaces and threefolds up to multiplicative singularities [Pos24]. Named proposition `FoliationResolutionThree`. Statement: issue G3.10-1 (#1250). Status: cited. It is the global form of G5.2 for `n ≤ 3`. -/
  foliations : FoliationResolutionThree
  /-- G3.11, the special classes in every dimension (log regular, binomial, tame quasi-ordinary, Hilbert-Samuel bound below `p`, toric local uniformization of Abhyankar valuations, `T`-varieties of complexity at most three). Named proposition `SpecialClassesResolution`. Statement: issue G3.11-1 (#1251). Status: cited (one part is a 2026 preprint). -/
  specialClasses : SpecialClassesResolution
  /-- G3.12, the reduction to the monomial case in every dimension [BV10], [KM12]. Named proposition `MonomialCaseReduction`. Statement: issue G3.12-1 (#1252). Status: cited. It is the start of G10.5. -/
  monomialCase : MonomialCaseReduction
  /-- G3.13, the criterion of Kiraly and Lutkebohmert (`KiralyLutkebohmert`). Source: [KL13], Algebra Number Theory 7 (2013) 63-74, arXiv:1001.1945. Status: cited. It is the end state of G5.4 and G9.7. -/
  kiralyLutkebohmert : KiralyLutkebohmert.{u}

/-- **Target G3: the known inputs.** The conjunction of the theorems G3.1 to G3.13 of the literature (note 20, Section 4), each used as a cited leaf of the tree. Status: known. It is a definition of a proposition, not an axiom, and the library does not prove it. -/
def G3 : Prop :=
  Nonempty KnownInputs.{u}

namespace KnownInputs

variable {p n : ℕ}

/-- **G3.1 in transcendence degree 2 at `p`.** The field `luTwo` gives `LocalUniformizationInDim p 2`, the field `two` of `Singularity.T0OpenInDim.T0OpenKernelsInDim`. -/
theorem localUniformizationInDim_two (K : KnownInputs.{u}) (p : ℕ) :
    LocalUniformizationInDim.{u} p 2 :=
  fun k L _ _ _ _ hL htr V _ _ => K.luTwo k L hL htr V

/-- **G3.1 in transcendence degree 3 at a prime `p`.** The field `luThree` gives `LocalUniformizationInDim p 3`, the field `three` of `Singularity.T0OpenInDim.T0OpenKernelsInDim`. -/
theorem localUniformizationInDim_three (K : KnownInputs.{u}) (hp : p.Prime) :
    LocalUniformizationInDim.{u} p 3 :=
  K.luThree p hp

/-- **G3.4 gives the theorem of Knaf and Kuhlmann.** The field `abhyankar` (Cutkosky, with no condition on the residue field) gives `Singularity.localUniformization_abhyankar` [KK05]. -/
theorem localUniformization_abhyankar (K : KnownInputs.{u}) :
    Singularity.localUniformization_abhyankar.{u} :=
  fun k L _ _ _ hL V _ _ hA _ => K.abhyankar k L hL V hA

/-- **The assembly in dimension `n` with the known inputs** (G2.1). Let `p` be a prime. The known inputs, with the open fields `cell`, `ground` and `patch`, give `Singularity.T0OpenInDim.T0OpenKernelsInDim p n`. The cited fields `two` and `three` come from G3.1. -/
theorem toOpenKernelsInDim (K : KnownInputs.{u}) (hp : p.Prime)
    (cell : ∀ m, 4 ≤ m → m ≤ n → ∀ r s : ℕ, r + s = m → 1 ≤ r → 2 ≤ s →
      LocalUniformizationCellAlgClosed.{u} p r s)
    (ground : ∀ m, 4 ≤ m → m ≤ n →
      LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m)
    (patch : T0Statements.PatchInDim.{u} p n) :
    T0OpenInDim.T0OpenKernelsInDim.{u} p n where
  two := K.localUniformizationInDim_two p
  three := K.localUniformizationInDim_three hp
  cell := cell
  ground := ground
  patch := patch

end KnownInputs

end Singularity.General
