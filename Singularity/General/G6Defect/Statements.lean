/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.Targets
import Singularity.General.G4LayerI.Parts
import Singularity.Valuation.PropertyM
import Mathlib.FieldTheory.Relrank
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Trace.Defs

/-!
# The statements of target G6 (defect)

This file states the data of a degree `p` step with defect and the open targets G6.1 to G6.4 of the target tree, with the two gaps of note 33 in the form that note 33 recommends for Lean. Each statement is a definition of a proposition, not an axiom. This file proves none of them. The proofs of the easy parts are in `Singularity.General.G6Defect.Basic` and `Singularity.General.G6Defect.PrimeToP`.

* Target: G6 (`Singularity.General.G6`), G6.1 to G6.4, and the two gaps of note 33 (statements only).
* Handbook: Volume 9, Definition 14.14.3, Definition 14.26.1 and Definition 14.26.8; Volume 10, Chapter 6.
* Status: G6.1(a) and G6.1(b) are known on paper (note 33, Theorem B). G6.1(c) (`PerfIndepTerminates`) and Gap 1 (`PerfectionTowerTerminates`) are false in general (note 38, Theorems 2.1 and 3.4; handbook Volume 10, Example 6.5.3); they are recorded, not targets. The repair G6.1(c') by a separable limit is also false (note 42, Theorem 2.5), and the replacement G6.1(c''), with a base that may change, is open (handbook Volume 10, Remark 6.4.5). G6.1(c') is not stated. The three forms (A), (B) and (0) of G6.1(c'') (note 44, Definition 5.1) are stated in `Singularity.General.G6Defect.BaseChange`. G6.2, G6.3, G6.4 and `StepRootAscent` are open. Lemma 3.1 and Theorem A of note 33 are proved on paper.
* Source: the target tree, Section 7 (G6); note 33, Sections 0, 1, 3 and 6; tracking issue #1237; issue #1298.

## Main definitions

The valued field data. All fields are intermediate fields of one field `Ω` over a field `k`, and the valuation is one valuation subring `W` of `Ω`. The valuations are multiplicative, as in Mathlib: a small value is a large additive value.

* `distanceCut W K t`: the distance `dist(t, K)` of `t` to the field `K`, as the set of the values `g` with `v(t - c) ≤ g` for some `c ∈ K`.
* `levelCut W E t p j`: the same cut for `t ^ (p ^ j)` and `E`, scaled by `p ^ j`. On paper, its supremum is `σ_j = p^{-j} sup_{c ∈ E} ν(t^{p^j} - c)` of note 33, Corollary 6.1.
* `HasLimitIn W K c`, `IsWitness W c P`, `IsOfDegree W K c d`, `IsOfTranscendentalType W K c`: a limit of a pseudo Cauchy sequence in `K`, a witness of algebraic type, the degree of the sequence over `K`, and transcendental type.
* `IsDependent W K p c` and `IsIndependent W K p c`: the two kinds of a pseudo Cauchy sequence of degree `p` (handbook Definition 14.26.1).
* `IsImmediate W K L` and `IsDependentExtension W K p θ`: an immediate extension, and Kuhlmann's dependent kind of an extension `K(θ)/K` [Kuh10b, Section 4].
* `IsHenselization W E Eh`, `IsStep W F E t`, `IsApproxSeq W E t c`: the henselization of `E` inside `Ω`, a step `(E, t)` of `F` (handbook Definition 14.14.3), and a pseudo Cauchy sequence in `E` that approximates `t`.
* `IsStepOfDegree`, `IsTranscendentalStep`, `IsDependentStep`, `IsIndependentStep`, `IsInCompletion`: the letters of a level of the perfection tower.
* `IsPerfectionLevel p E j Ej` and `IsPerfectHull p E Einf`: the fields `E_j = E^{1/p^j}` and `E_∞`.
* `IsOpenPair k m V` and `IsDegreePStep k p m W F E t`: the open class `K3_m` and the setting of note 33, Section 1.2.

The targets.

* `PerfIndepTop p`: G6.1(a). `PerfIndepDistance p`: G6.1(b). `PerfIndepTerminates p`: G6.1(c), false in general (note 38, Theorem 2.1).
* `PerfectionTowerTerminates p`: Gap 1 in the form of note 33, Corollary 6.1, false in general (note 38, Theorems 2.1 and 3.4).
* `IndepChain p`: G6.2. `AlmostEtale p`: G6.3. `HenselianDescent p`: G6.4 (HD).
* `StepRootAscent p`: Gap 2, the special ascent.
* `DegreePStepLocalUniformization p m` and `Singularity.General.G6`: G6, local uniformization at the steps of degree `p` of the pairs of `K3_m`.
* `NormalizedTraceValuationLe p`: Lemma 3.1 of note 33. `HasValuationRetraction W K K'`: its conclusion in the abstract form. `PrimeToPKeepsKind p`: Theorem A of note 33.

## The choices

The fields are intermediate fields of one field `Ω` over `k`. In the targets `Ω` is algebraically closed. Then the henselization, the fields `E^{1/p^j}` and the `p`-th roots are subfields of `Ω`, and a valuation of a subfield `F` is the restriction `W.comap (algebraMap F Ω)` of `W`. The pair `(F, ν)` of the handbook is `F` with this restriction.

The henselization `IsHenselization W E Eh` is the least field `Eh` between `E` and `Ω` such that each element of `Eh` is separable over `E` and the restriction of `W` to `Eh` is a henselian local ring. On paper this is the decomposition field of the restriction of `W` to the separable closure of `E` in `Ω`. It exists and it is unique.

A step has many approximating sequences. On paper the degree, the limits and the kind do not depend on the choice, because two cofinal sequences have the same limits and the same witnesses. Here `IsDependentStep` and the other letters ask for one approximating sequence.

The cut `distanceCut W K t` is a subset of the value group of `Ω`, which is divisible. So it is the cut in the divisible hull of note 33, Section 0. A larger distance is a larger cut. The level cut `levelCut W E t p j` uses only `E` and `t`, as in note 33, Corollary 6.1: it has no henselization and no witness.

## What is not stated here

G6.5 (henselian rationality over cell bases), G6.6 (the defect type word) and G6.7 (wild polydisc descent) are not stated here. The statement `Singularity.General.G6` is at the end of this file and not in `Singularity/General/Targets.lean`, because this file imports `Targets.lean`. The letter `H` of note 33 (algebraic type of degree `p ^ b` with `2 ≤ b`) has no definition here.

## References

* Volume 9, Sections 14.14 and 14.26 of the handbook.
* [Kuh10b] F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010), 397 to 448.
* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321.
-/

universe u

namespace Singularity.General.G6Defect

open Polynomial

section ValuedField

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

/-- **The distance cut** (note 33, Section 0; [Kuh10b, Section 2.3]). The set of the values `g` of `Ω` such that `v(t - c) ≤ g` for some `c ∈ K`. In additive notation this is the least initial segment that contains `v(t - K)`, so it is the distance `dist(t, K)`. A larger cut is a larger distance. -/
def distanceCut (W : ValuationSubring Ω) (K : IntermediateField k Ω) (t : Ω) : Set W.ValueGroup :=
  {g | ∃ c ∈ K, W.valuation (t - c) ≤ g}

/-- **The level cut** (note 33, Corollary 6.1). The set of the values `g` of `Ω` such that `v(t ^ (p ^ j) - c) ≤ g ^ (p ^ j)` for some `c ∈ E`. In additive notation, `g ≥ p^{-j} ν(t^{p^j} - c)` for some `c ∈ E`. So its supremum is `σ_j = p^{-j} sup_{c ∈ E} ν(t^{p^j} - c)`, which is the distance `λ_j` of `t` to `E^{1/p^j}` (note 33, Corollary 6.1). It uses only `E` and `t`. -/
def levelCut (W : ValuationSubring Ω) (E : IntermediateField k Ω) (t : Ω) (p j : ℕ) :
    Set W.ValueGroup :=
  {g | ∃ c ∈ E, W.valuation (t ^ (p ^ j) - c) ≤ g ^ (p ^ j)}

/-- **A limit in `K`** (Kaplansky [Kap42]). The pseudo Cauchy sequence `c` has a limit `b ∈ K`: `v(b - c ρ) = v(c σ - c ρ)` for all `ρ < σ` (`Singularity.IsPseudoLimit`). -/
def HasLimitIn (W : ValuationSubring Ω) (K : IntermediateField k Ω) (c : ℕ → Ω) : Prop :=
  ∃ b ∈ K, IsPseudoLimit W c b

/-- **A pseudo Cauchy sequence in `K`.** Each term is in `K`, and `c` is a pseudo Cauchy sequence for `W` (`Singularity.IsPseudoCauchySeq`). -/
def IsPseudoCauchyIn (W : ValuationSubring Ω) (K : IntermediateField k Ω) (c : ℕ → Ω) : Prop :=
  (∀ n, c n ∈ K) ∧ IsPseudoCauchySeq W c

/-- **A witness of algebraic type** (Kaplansky [Kap42]; handbook Section 14.26). The values `v(P(c n))` of the polynomial `P` over `K` are not eventually constant. -/
def IsWitness (W : ValuationSubring Ω) {K : IntermediateField k Ω} (c : ℕ → Ω) (P : K[X]) : Prop :=
  ¬ ∃ N, ∀ n ≥ N, W.valuation (aeval (c n) P) = W.valuation (aeval (c N) P)

/-- **The degree of a pseudo Cauchy sequence over `K`.** The sequence `c` has no limit in `K`, some witness over `K` has degree `d`, and each witness over `K` has degree at least `d`. Then `c` is of algebraic type of degree `d`, and a monic witness of degree `d` is a first witness. -/
def IsOfDegree (W : ValuationSubring Ω) (K : IntermediateField k Ω) (c : ℕ → Ω) (d : ℕ) : Prop :=
  ¬ HasLimitIn W K c ∧ (∃ P : K[X], P.natDegree = d ∧ IsWitness W c P) ∧
    ∀ P : K[X], IsWitness W c P → d ≤ P.natDegree

/-- **Transcendental type.** The sequence `c` has no limit in `K`, and no polynomial over `K` is a witness. -/
def IsOfTranscendentalType (W : ValuationSubring Ω) (K : IntermediateField k Ω) (c : ℕ → Ω) :
    Prop :=
  ¬ HasLimitIn W K c ∧ ∀ P : K[X], ¬ IsWitness W c P

/-- **The dependent kind** (handbook Definition 14.26.1; [Kuh10b, Section 4]). Some limit `η` of `c` in `Ω` has `η ^ p ∈ K` and `η ∉ K`. For a step, `K` is the henselization of the base. -/
def IsDependent (W : ValuationSubring Ω) (K : IntermediateField k Ω) (p : ℕ) (c : ℕ → Ω) : Prop :=
  ∃ η : Ω, η ^ p ∈ K ∧ η ∉ K ∧ IsPseudoLimit W c η

/-- **The independent kind** (handbook Definition 14.26.1). The sequence `c` is of degree `p` over `K`, and it is not dependent. -/
def IsIndependent (W : ValuationSubring Ω) (K : IntermediateField k Ω) (p : ℕ) (c : ℕ → Ω) :
    Prop :=
  IsOfDegree W K c p ∧ ¬ IsDependent W K p c

/-- **An immediate extension.** `K ≤ L`, and for each `x ≠ 0` in `L` some `y ∈ K` has `v(x - y) < v(x)`. This holds if and only if `L` and `K` have the same value group and the same residue field. -/
def IsImmediate (W : ValuationSubring Ω) (K L : IntermediateField k Ω) : Prop :=
  K ≤ L ∧ ∀ x ∈ L, x ≠ 0 → ∃ y ∈ K, W.valuation (x - y) < W.valuation x

/-- **Kuhlmann's dependent kind of an extension** [Kuh10b, Section 4]. Some `η` with `η ^ p ∈ K` and `η ∉ K` gives an immediate extension `K(η)/K`, and `v(θ - η)` is larger than the distance `dist(θ, K)`: `v(θ - η) < v(θ - c)` for each `c ∈ K`, in multiplicative notation. -/
def IsDependentExtension (W : ValuationSubring Ω) (K : IntermediateField k Ω) (p : ℕ) (θ : Ω) :
    Prop :=
  ∃ η : Ω, η ^ p ∈ K ∧ η ∉ K ∧ IsImmediate W K (K ⊔ IntermediateField.adjoin k {η}) ∧
    ∀ c ∈ K, W.valuation (θ - η) < W.valuation (θ - c)

/-- **The henselization inside `Ω`.** `E ≤ Eh`, each element of `Eh` is separable over `E`, the restriction of `W` to `Eh` is a henselian local ring, and `Eh` is contained in each other field with these three properties. -/
def IsHenselization (W : ValuationSubring Ω) (E Eh : IntermediateField k Ω) : Prop :=
  E ≤ Eh ∧ (∀ x ∈ Eh, IsSeparable E x) ∧ HenselianLocalRing (W.comap (algebraMap Eh Ω)) ∧
    ∀ L : IntermediateField k Ω, E ≤ L → (∀ x ∈ L, IsSeparable E x) →
      HenselianLocalRing (W.comap (algebraMap L Ω)) → Eh ≤ L

/-- **The field `F` is in the henselization of `L`.** Some henselization `Lh` of `L` inside `Ω` contains `F`. -/
def IsInHenselization (W : ValuationSubring Ω) (L F : IntermediateField k Ω) : Prop :=
  ∃ Lh, IsHenselization W L Lh ∧ F ≤ Lh

/-- **A step** (handbook Definition 14.14.3). `E ≤ F`, `trdeg_k E + 1 = trdeg_k F`, `t ∈ F` is transcendental over `E`, `F` is in the henselization of `E(t)`, and `E` has the full value group: each value of an element of `F` is the value of an element of `E`. -/
def IsStep (W : ValuationSubring Ω) (F E : IntermediateField k Ω) (t : Ω) : Prop :=
  E ≤ F ∧ Algebra.trdeg k E + 1 = Algebra.trdeg k F ∧ t ∈ F ∧ Transcendental E t ∧
    IsInHenselization W (E ⊔ IntermediateField.adjoin k {t}) F ∧
    ∀ x ∈ F, ∃ y ∈ E, W.valuation x = W.valuation y

/-- **An approximating sequence of `t` in `E`.** Each term is in `E`, the values `v(t - c n)` strictly decrease (in additive notation they strictly increase), and they are cofinal in `v(t - E)`. Then `c` is a pseudo Cauchy sequence with the limit `t`. -/
def IsApproxSeq (W : ValuationSubring Ω) (E : IntermediateField k Ω) (t : Ω) (c : ℕ → Ω) : Prop :=
  (∀ n, c n ∈ E) ∧ StrictAnti (fun n => W.valuation (t - c n)) ∧
    ∀ e ∈ E, ∃ n, W.valuation (t - c n) < W.valuation (t - e)

/-- **A step of degree `d`.** Some approximating sequence of `t` in `E` is of degree `d` over the henselization of `E`. -/
def IsStepOfDegree (W : ValuationSubring Ω) (E : IntermediateField k Ω) (t : Ω) (d : ℕ) : Prop :=
  ∃ c Eh, IsApproxSeq W E t c ∧ IsHenselization W E Eh ∧ IsOfDegree W Eh c d

/-- **A step of transcendental type: the letter `X`.** Some approximating sequence of `t` in `E` is of transcendental type over the henselization of `E`. -/
def IsTranscendentalStep (W : ValuationSubring Ω) (E : IntermediateField k Ω) (t : Ω) : Prop :=
  ∃ c Eh, IsApproxSeq W E t c ∧ IsHenselization W E Eh ∧ IsOfTranscendentalType W Eh c

/-- **A dependent step of degree `p`: the letter `D`** (handbook Definition 14.26.1). Some approximating sequence of `t` in `E` is of degree `p` over the henselization `Eh` of `E`, and it is dependent over `Eh`. -/
def IsDependentStep (W : ValuationSubring Ω) (E : IntermediateField k Ω) (t : Ω) (p : ℕ) : Prop :=
  ∃ c Eh, IsApproxSeq W E t c ∧ IsHenselization W E Eh ∧ IsOfDegree W Eh c p ∧
    IsDependent W Eh p c

/-- **An independent step of degree `p`: the letter `I`** (handbook Definition 14.26.1). Some approximating sequence of `t` in `E` is independent of degree `p` over the henselization of `E`. -/
def IsIndependentStep (W : ValuationSubring Ω) (E : IntermediateField k Ω) (t : Ω) (p : ℕ) :
    Prop :=
  ∃ c Eh, IsApproxSeq W E t c ∧ IsHenselization W E Eh ∧ IsIndependent W Eh p c

/-- **The letter `C`: `t` is in the completion of `E`.** For each nonzero value `g` some `c ∈ E` has `v(t - c) < g`. In additive notation the distance of `t` to `E` is `∞`. -/
def IsInCompletion (W : ValuationSubring Ω) (E : IntermediateField k Ω) (t : Ω) : Prop :=
  ∀ g : W.ValueGroup, g ≠ 0 → ∃ c ∈ E, W.valuation (t - c) < g

/-- **The level `j` of the perfection tower** (note 33, Section 1.2). `Ej = E^{1/p^j}`: an element `x` of `Ω` is in `Ej` if and only if `x ^ (p ^ j) ∈ E`. -/
def IsPerfectionLevel (p : ℕ) (E : IntermediateField k Ω) (j : ℕ) (Ej : IntermediateField k Ω) :
    Prop :=
  ∀ x : Ω, x ∈ Ej ↔ x ^ (p ^ j) ∈ E

/-- **The perfect hull `E_∞`** (note 33, Section 1.2). An element `x` of `Ω` is in `Einf` if and only if `x ^ (p ^ j) ∈ E` for some `j`. -/
def IsPerfectHull (p : ℕ) (E Einf : IntermediateField k Ω) : Prop :=
  ∀ x : Ω, x ∈ Einf ↔ ∃ j : ℕ, x ^ (p ^ j) ∈ E

/-- **A valuation retraction from `K'` to `K`** (note 33, Lemma 3.1, abstract form). A map `τ : Ω → Ω` that sends `K'` into `K`, fixes each element of `K`, is additive on `K'`, and does not lower values on `K'`: `v(τ z) ≤ v(z)` in multiplicative notation. For a henselian `K` and `[K' : K]` prime to `p`, the normalized trace is such a map. -/
def HasValuationRetraction (W : ValuationSubring Ω) (K K' : IntermediateField k Ω) : Prop :=
  ∃ τ : Ω → Ω, (∀ z ∈ K', τ z ∈ K) ∧ (∀ c ∈ K, τ c = c) ∧
    (∀ x ∈ K', ∀ y ∈ K', τ (x - y) = τ x - τ y) ∧ ∀ z ∈ K', W.valuation (τ z) ≤ W.valuation z

end ValuedField

section Pairs

/-- **The open class `K3_m`** (note 20, Section 5). `F` is a function field over `k`, and `V` is in a cell `(r, s)` with `r + s = m`, `1 ≤ r` and `2 ≤ s`, and not in its complete part. The cell asks for rank one, a residue field algebraic over `k` and rational rank `r` (`Singularity.General.InCell`). The part `Z(1, s)` is empty over an algebraically closed field. -/
def IsOpenPair (k : Type u) [Field k] (m : ℕ) {F : Type u} [Field F] [Algebra k F]
    (V : ValuationSubring F) [Algebra k V] : Prop :=
  IsFunctionField k F ∧ ∃ r s : ℕ, r + s = m ∧ 1 ≤ r ∧ 2 ≤ s ∧ InCell k r s V ∧ ¬ IsCompleteCase k V

variable (k : Type u) {Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

/-- **The setting of note 33, Section 1.2.** The restriction of `W` to `F` is a valuation of `F/k` in the open class `K3_m`, `(E, t)` is a step of `F`, and the step is of degree `p`. -/
def IsDegreePStep (p m : ℕ) (W : ValuationSubring Ω) (F E : IntermediateField k Ω) (t : Ω) : Prop :=
  (∃ (_ : Algebra k (W.comap (algebraMap F Ω)))
      (_ : IsScalarTower k (W.comap (algebraMap F Ω)) F),
      IsOpenPair k m (W.comap (algebraMap F Ω))) ∧
    IsStep W F E t ∧ IsStepOfDegree W E t p

/-- **Local uniformization on `F`.** The restriction of `W` to `F` has local uniformization over `k` (`Singularity.HasLocalUniformization`), for each structure of `k`-algebra on it that is compatible with `F`. -/
def HasLocalUniformizationOn (W : ValuationSubring Ω) (F : IntermediateField k Ω) : Prop :=
  ∀ [Algebra k (W.comap (algebraMap F Ω))] [IsScalarTower k (W.comap (algebraMap F Ω)) F],
    HasLocalUniformization k (W.comap (algebraMap F Ω))

end Pairs

/-- **G6.1(a), the top of the perfection tower** (note 33, Theorem B(4); note 02, Lemma 7.4.1). If `(E_∞, t)` is a step of degree `p`, then it is independent. It is known on paper. -/
def PerfIndepTop (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (m : ℕ) (F E Einf : IntermediateField k Ω) (t : Ω),
    IsDegreePStep k p m W F E t → IsPerfectHull p E Einf → IsStepOfDegree W Einf t p →
      IsIndependentStep W Einf t p

/-- **G6.1(b), a dependent level raises the distance** (note 33, Theorem B(1); note 02, Lemma 7.4.2). If the level `j` of the perfection tower is a dependent step of degree `p`, then the distance of `t` to the level `j + 1` is strictly larger: the cut at level `j` is a proper subset of the cut at level `j + 1`. It is known on paper, with its converse. -/
def PerfIndepDistance (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (m : ℕ) (F E Ej Ej' : IntermediateField k Ω) (t : Ω) (j : ℕ),
    IsDegreePStep k p m W F E t → IsPerfectionLevel p E j Ej → IsPerfectionLevel p E (j + 1) Ej' →
      IsDependentStep W Ej t p → distanceCut W Ej t ⊂ distanceCut W Ej' t

/-- **G6.1(c), the perfection word reaches `I`, `X` or `C`** (note 33, Section 1.2 and Corollary B.1; note 02, Lemma G8.a). For each step of degree `p` of a pair of `K3_m`, some level `E_j` of the perfection tower is a step of transcendental type (letter `X`), or `t` is in the completion of `E_j` (letter `C`), or `(E_j, t)` is independent of degree `p` (letter `I`). This statement is false in general. Note 38, Theorem 2.1 gives a step of degree `p` in `N(1, 2)`, not in the complete case, with every level dependent and `λ_j = (1 - p^{-j})/(p - 1)` strictly increasing for all `j` (handbook Volume 10, Example 6.5.3); note 38, Theorem 3.4 gives such a step in `Z(2, 2)`. It is recorded here as the statement of G6.1(c) of note 33, not as a target. It is not a hypothesis of any statement of the project. -/
def PerfIndepTerminates (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (m : ℕ) (F E : IntermediateField k Ω) (t : Ω)
    (lev : ℕ → IntermediateField k Ω),
    IsDegreePStep k p m W F E t → (∀ j, IsPerfectionLevel p E j (lev j)) →
      ∃ j, IsTranscendentalStep W (lev j) t ∨ IsInCompletion W (lev j) t ∨
        IsIndependentStep W (lev j) t p

/-- **Gap 1, the perfection tower terminates** (note 33, Section 6.4 and Corollary 6.1). For each step `(E, t)` of degree `p` of a pair of `K3_m`, the level cuts `levelCut W E t p j` are eventually constant. On paper they increase with `j`, and they are constant from a level with the letter `I`, `X` or `C` on (note 33, Theorem B). At a dependent level they grow strictly. So, as long as the letters are `D` and `I`, this is G6.1(c). A level with the letter `H` (algebraic type of degree `p ^ b` with `2 ≤ b`) is not covered by Theorem B. This statement is false in general: the steps of note 38, Theorem 2.1 (in `N(1, 2)`) and Theorem 3.4 (in `Z(2, 2)`) have every level dependent, so their level cuts grow strictly for all `j` (handbook Volume 10, Example 6.5.3). It is recorded here as Gap 1 of note 33, not as a target. It is not a hypothesis of any statement of the project. -/
def PerfectionTowerTerminates (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (m : ℕ) (F E : IntermediateField k Ω) (t : Ω),
    IsDegreePStep k p m W F E t → ∃ N, ∀ j ≥ N, levelCut W E t p j = levelCut W E t p N

/-- **A root of a first witness.** Some approximating sequence `c` of `t` in `E` and some monic polynomial `P` of degree `d` over the henselization `Eh` of `E` give a witness of `c`, and `a` is a root of `P`. -/
def IsFirstWitnessRoot {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)
    (E : IntermediateField k Ω) (t : Ω) (d : ℕ) (a : Ω) : Prop :=
  ∃ c Eh, IsApproxSeq W E t c ∧ IsHenselization W E Eh ∧ IsOfDegree W Eh c d ∧
    ∃ P : Eh[X], P.Monic ∧ P.natDegree = d ∧ IsWitness W c P ∧ aeval a P = 0

/-- **G6.2, independent chains terminate (IndepChain)** (handbook Theorem 14.26.10 and Corollary 14.26.11; note 33, Section 1.2). For each independent step `(E, t)` of degree `p` of a pair of `K3_m`, there is no infinite chain `E = E_0 ≤ E_1 ≤ ...` in which each `(E_i, t)` is independent of degree `p` and `E_{i+1} = E_i(a_i)` for a root `a_i` of a first witness of `(E_i, t)` that lies in the henselization of `F`. It is open. -/
def IndepChain (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (m : ℕ) (F Fh E : IntermediateField k Ω) (t : Ω)
    (chain : ℕ → IntermediateField k Ω),
    IsDegreePStep k p m W F E t → IsHenselization W F Fh → chain 0 = E →
      ¬ ∀ i, IsIndependentStep W (chain i) t p ∧
        ∃ a ∈ Fh, IsFirstWitnessRoot W (chain i) t p a ∧
          chain (i + 1) = chain i ⊔ IntermediateField.adjoin k {a}

/-- **G6.3, almost étale descent (AlmostEtale)** (note 33, Section 1.2; Cutkosky, Kuhlmann and Rzepka, arXiv 2305.10022, Theorem 1.4). Let the restriction of `W` to `F` be in `K3_m`, and let `θ ∉ F` with `θ ^ p - θ ∈ F`, so that `F' = F(θ)` is a Galois Artin-Schreier extension of degree `p`. Let `θ` not be in the henselization `Fh` of `F`, so that the valuation of `F` has a unique extension to `F'`. Let `Fh(θ)/Fh` be immediate and not of Kuhlmann's dependent kind. If the restriction of `W` to `F'` has local uniformization, then the restriction of `W` to `F` has local uniformization. It is open. -/
def AlmostEtale (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (m : ℕ) (F Fh : IntermediateField k Ω) (θ : Ω),
    (∃ (_ : Algebra k (W.comap (algebraMap F Ω)))
      (_ : IsScalarTower k (W.comap (algebraMap F Ω)) F),
      IsOpenPair k m (W.comap (algebraMap F Ω))) →
    θ ∉ F → θ ^ p - θ ∈ F → IsHenselization W F Fh → θ ∉ Fh →
    IsImmediate W Fh (Fh ⊔ IntermediateField.adjoin k {θ}) → ¬ IsDependentExtension W Fh p θ →
    HasLocalUniformizationOn k W (F ⊔ IntermediateField.adjoin k {θ}) →
      HasLocalUniformizationOn k W F

/-- **G6.4, henselian descent (HD)** (note 33, Section 1.2; note 02, G7; handbook ledger HD). Let the restriction of `W` to `F` be in `K3_m`, and let `F ≤ F' ≤ Fh` with `Fh` the henselization of `F` and `F'` generated over `F` by a finite set, so that `F'/F` is finite. If the restriction of `W` to `F'` has local uniformization, then the restriction of `W` to `F` has local uniformization. It is open. -/
def HenselianDescent (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (m : ℕ) (F F' Fh : IntermediateField k Ω),
    (∃ (_ : Algebra k (W.comap (algebraMap F Ω)))
      (_ : IsScalarTower k (W.comap (algebraMap F Ω)) F),
      IsOpenPair k m (W.comap (algebraMap F Ω))) →
    IsHenselization W F Fh → F' ≤ Fh → (∃ s : Finset Ω, F' = F ⊔ IntermediateField.adjoin k ↑s) →
    HasLocalUniformizationOn k W F' → HasLocalUniformizationOn k W F

/-- **Gap 2, the special ascent** (note 33, Section 6.4). Let the restriction of `W` to `M` be in `K3_m` with local uniformization, let `(E, a)` be a step of `M`, and let `b ^ p = a`. Then the restriction of `W` to `M(b)` has local uniformization. This is the additive case of G5.2 in which the derivation `∂/∂b` kills the base `E`. It is open. -/
def StepRootAscent (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (m : ℕ) (M E : IntermediateField k Ω) (a b : Ω),
    (∃ (_ : Algebra k (W.comap (algebraMap M Ω)))
      (_ : IsScalarTower k (W.comap (algebraMap M Ω)) M),
      IsOpenPair k m (W.comap (algebraMap M Ω))) →
    IsStep W M E a → b ^ p = a → HasLocalUniformizationOn k W M →
      HasLocalUniformizationOn k W (M ⊔ IntermediateField.adjoin k {b})

/-- **Lemma 3.1 of note 33, the normalized trace.** Let `K ≤ K'` with the restriction of `W` to `K` a henselian local ring and `n = [K' : K]` prime to `p` (so `n ≠ 0` and `K'/K` is finite). Then the normalized trace `τ = n⁻¹ Tr_{K'/K}` does not lower values: `v(τ z) ≤ v(z)` in multiplicative notation, for each `z ∈ K'`. On paper `τ` is also `K`-linear and fixes `K`. It is proved on paper. -/
def NormalizedTraceValuationLe (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [CharP Ω p] (W : ValuationSubring Ω)
    (K K' : IntermediateField k Ω) (h : K ≤ K'), HenselianLocalRing (W.comap (algebraMap K Ω)) →
    ¬ p ∣ K.relfinrank K' → ∀ z : IntermediateField.extendScalars h,
      W.valuation (((K.relfinrank K' : ℕ) : Ω)⁻¹ *
        ((Algebra.trace K (IntermediateField.extendScalars h) z : K) : Ω)) ≤ W.valuation (z : Ω)

/-- **Theorem A of note 33, prime to `p` base change keeps the kind.** Let the restriction of `W` to `K` be a henselian local ring, let `c` be a pseudo Cauchy sequence in `K` of degree `p`, and let `K ≤ K'` with `[K' : K]` prime to `p`. Then (1) `c` is of degree `p` over `K'`, (2) `c` is dependent over `K'` if and only if it is dependent over `K`, and (3) if the values `v(t - c n)` are cofinal in `v(t - K)` for a limit `t` of `c`, then they are cofinal in `v(t - K')`. It is proved on paper. -/
def PrimeToPKeepsKind (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [CharP Ω p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (K K' : IntermediateField k Ω) (c : ℕ → Ω),
    HenselianLocalRing (W.comap (algebraMap K Ω)) → K ≤ K' → ¬ p ∣ K.relfinrank K' →
    IsPseudoCauchyIn W K c → IsOfDegree W K c p →
      IsOfDegree W K' c p ∧ (IsDependent W K' p c ↔ IsDependent W K p c) ∧
        ∀ t : Ω, IsPseudoLimit W c t → (∀ e ∈ K, ∃ n, W.valuation (t - c n) < W.valuation (t - e)) →
          ∀ e ∈ K', ∃ n, W.valuation (t - c n) < W.valuation (t - e)

/-- **Local uniformization at a step of degree `p`** (note 20, G6; handbook Volume 10, Chapter 6). Let `k` be an algebraically closed field of characteristic `p`, inside an algebraically closed field `Ω` with a valuation subring `W`. Let `F` be a subfield of `Ω` such that the restriction of `W` to `F` is a valuation of `F/k` in the open class `K3_m` (a cell `(r, s)` with `r + s = m`, `1 ≤ r`, `2 ≤ s`, not in the complete case), and let `(E, t)` be a step of `F` of degree `p` (`IsDegreePStep`). Then the restriction of `W` to `F` has local uniformization. A step of degree `p` is immediate and of algebraic type of degree `p`, so it has defect `p`. -/
def DegreePStepLocalUniformization (p m : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (F E : IntermediateField k Ω) (t : Ω),
    IsDegreePStep k p m W F E t → HasLocalUniformizationOn k W F

end Singularity.General.G6Defect

namespace Singularity.General

/-- **G6. Defect** (note 20, G6; handbook Volume 10, Chapter 6). For each prime `p` and each `m`, `Singularity.General.G6Defect.DegreePStepLocalUniformization p m`: local uniformization across the immediate algebraic steps of degree `p` with defect, in the cells with `s ≥ 2` over an algebraically closed field. This is the defect case of G4 and the hard part of G5. It is open for each `m ≥ 4`. G4 gives G6 (`Singularity.General.G6Defect.G6_of_G4`). This is a definition of a proposition, not an axiom. It is in this file and not in `Singularity/General/Targets.lean`, because this file imports `Targets.lean`. -/
def G6 : Prop :=
  ∀ p m : ℕ, p.Prime → G6Defect.DegreePStepLocalUniformization.{u} p m

end Singularity.General
