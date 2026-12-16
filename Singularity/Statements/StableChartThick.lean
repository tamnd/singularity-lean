/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Singularity.Algebra.PBasis
import Singularity.Charts.NearIdentity
import Singularity.Statements.Flow
import Singularity.Statements.StableChart

/-!
# Stable charts, the restated F-finite form

This file states the restated form of Statement C over an F-finite field `k` that the SC22 proposal on issue #1435 sets out (item SC23 of the plan for Statement C), next to the current form `StableChartOver` of `Singularity/Statements/StableChart.lean`. Nothing here is proved about it, and no consumer uses it yet.

Over an imperfect `k` a flow near the identity on `k` moves the constants of `k` by power series, so it does not preserve the ordinary henselization `K(a)^h`, and the corank induction cannot keep the conclusion at `Hens(R[a])`. The restated form changes four notions and keeps the shape of the statement.

1. **p-basis charts.** A chart `(R; x; y; W)` is a p-basis chart of `K` when `R` is the local ring at the centre of an affine model over `k`, `x, y` generate the maximal ideal, the `|x_i|` are multiplicatively independent with `r = rr(K)`, the residues of `W` form an absolute `p`-basis of `κ(R)`, the residue field `κ_v` of `K` is integral over `κ(R)`, and `(x, y, W)` is an absolute `p`-basis of `K`. A regular log coordinate system is the same without the conditions on `r`, independence and integrality. A coordinate translation is a ring map `K → K⟦X⟧`, not a `k`-algebra map, so it may translate lifts of `p`-basis elements of `k`.
2. **Sharp henselization.** `F^♯_k` is made of the coordinates of nonsingular solutions, with unit Jacobian, of square systems `G_j(y, φ_1(y_{I_1}), …, φ_r(y_{I_r})) = 0` with polynomials `G_j` over `F` and power series `φ_l` over `k` whose arguments have absolute value below `1`. The local version `D^♯` replaces `Hens(R[a])`.
3. **Flows.** A flow is an isometric automorphism of `Ω` near the identity on `k` that fixes `a` and preserves `K(a)^♯_k`. It is sharply stable at a chart `C` when it preserves `(R[a])^♯` and `g(x_i) / x_i ∈ (R[a])^♯`.
4. **Thickness and LM at thick embeddings.** Thickness, every derivation of `K` over `𝔽_p` bounded, replaces fullness, and local monomialization at every ring map `Q : K₀ → Ω` with `Q(K₀)` thick, which need not fix `k`, replaces LM at all `k`-embeddings.

The conclusion is clauses (i) to (iii) of the current form, read with these notions.

## Main definitions

* `Charts.groundField k κ`: the constants `k` as a subfield of `Ω`.
* `Charts.ratRankOf`, `Charts.localRingOf`, `Charts.IsAffineModelOver`: the rational rank, the local ring of a model and the affine models of a subfield of `Ω` over a ground subfield `E`, for subfields and subrings of `Ω`.
* `Charts.PChart`: the data `(R; x; y; W)` of a chart whose model is a subring of `Ω`, with `Charts.PChart.residueField`, `Charts.PChart.IsMonomial`, `Charts.PChart.IsAdapted`, `Charts.PChart.HasMonomialDenominators` as in Definitions 20.1.4.
* `Charts.IsPBasisLocalChart`, `Charts.IsPBasisChart`: regular log coordinate systems and p-basis charts (item 2 of the proposal).
* `Charts.PChart.IsCoordinateTranslation`: coordinate translations of a p-basis chart, as ring maps `K → K⟦X⟧`.
* `Charts.IsSeriesValue`, `Charts.SharpSystem`, `Charts.SharpSystem.IsSolution`, `Charts.IsSharpClosed`: the square systems with power series over `k` (item 3).
* `Charts.sharpHenselization k F`: the sharp henselization `F^♯_k`; `Charts.sharpClosure k D`: its local version `D^♯`; `Charts.chartSharp k C a`: the ring `(R[a])^♯`.
* `Charts.IsSharpFlow`, `Charts.IsSharpStableAt`: flows and sharp stability (item 4).
* `Charts.IsThickField`: thickness of a subfield of `Ω` (item 5).
* `Charts.HasLMAtThickEmbeddings`: LM at thick embeddings (item 6).
* `Charts.ThickDatum`, `Charts.ThickDatum.IsDatum`, `Charts.ThickDatum.Solution`, `Charts.ThickDatum.Solution.IsSolution`: the data and solutions (item 7).
* `StableChartThickOver k n`: the restated Statement C over `k`.
* `StableChartThickFFiniteInDim p n`: the restated Statement C over every F-finite field of characteristic `p`.

## Main results

* `Charts.ratRank_eq_ratRankOf`, `Charts.coe_localRing`, `Charts.IsAffineModelIn.isAffineModelOver`: the notions for subrings agree with those of the current form on `k`-subalgebras.
* `Charts.subset_sharpHenselization`, `Charts.isSharpClosed_sharpHenselization`, `Charts.sharpHenselization_le`, `Charts.sharpHenselization_mono`: `F ⊆ F^♯_k`, and `F^♯_k` is the smallest sharply closed subfield that contains `F`.
* `Charts.le_sharpClosure`, `Charts.inv_mem_sharpClosure`, `Charts.isSharpClosed_sharpClosure`, `Charts.sharpClosure_le`: the same for `D^♯`.
* `Charts.IsSharpFlow.nearIdentityFlows`, `Charts.IsSharpFlow.fixesGround`: a flow is a generic flow of the F-finite form, and over a perfect `k` it fixes `k`.

## The choices

The proposal leaves some points open. Where it does, the reading closest to `Charts.StableChartWith` is chosen.

* **Charts over a ground subfield.** LM at thick embeddings asks for charts of `Q(K₀)` over `Q(k)`, which need not contain `k`, so the charts of this file have a model that is a subring of `Ω` (`Charts.PChart`), and the affine models are taken over a ground subfield `E` of `Ω` (`Charts.IsAffineModelOver`): a finitely generated `E`-algebra `A ⊆ L` with fraction field `L` and `|A| ≤ 1`. For `K` and `K(u)` the ground is `k` itself (`Charts.groundField`), and a `k`-subalgebra that is an affine model in the current sense is one in this sense (`Charts.IsAffineModelIn.isAffineModelOver`). The model `A` of the datum stays a `k`-subalgebra, as now. If `Q(k)` contains an element of absolute value larger than `1`, then `Q(K₀)` has no affine model over `Q(k)` and the condition at `Q` is empty.
* **p-bases.** An absolute `p`-basis is a `p`-basis over the prime field, `Singularity.Algebra.IsPBasis (⊥ : Subfield L) p`, as in `Singularity/Charts/ChartPBasis.lean`, of the finite set of the coordinates read in `L`, together with injectivity of the coordinates, so that `(x, y, W)` is a `p`-basis as a family. The residue field `κ(R)` is the subfield of `κ` generated by the residues of `R`, and `κ_v` is the set of residues of the `f ∈ K` with `|f| ≤ 1`. The count `s(K) + pdeg(k)` of the residue coordinates is a consequence and is not asked. In `StableChartThickOver k n` the prime is `ringChar k`.
* **Power series values.** The value of a power series `φ` over `k` at `y ∈ Ω^m` is given as a relation, `Charts.IsSeriesValue φ y v`: the finite partial sums of `∑_e φ_e y^e` converge to `v` along the finite sets of exponents. The arguments of `φ_l` are the variables that occur in `φ_l`, and each of them has absolute value below `1`, so the series converges.
* **Unit Jacobian.** The polynomials `G_j` have coefficients of absolute value at most `1`, the solution has `|y_i| ≤ 1`, and the Jacobian is that of `y ↦ G(y, φ(y))`, with the formal partial derivatives of the `φ_l` evaluated at `y`; it is a unit when its determinant has absolute value `1`. The solution is also asked to be the Hensel lift of an approximate solution in the ring, `|y_i - y₀_i| < 1` with `y₀_i` in it, exactly as the Hensel roots of `Charts.hensClosure`. Without this condition the roots of polynomials with an irreducible separable reduction would be included, so the set would be the strict henselization and not `F^h` when there are no power series.
* **Closure.** `F^♯_k` is the smallest subfield of `Ω` that contains `F` and the coordinates of these solutions with coefficients and approximate solution in it, and `D^♯` is the smallest subring that contains `D`, the inverses of its elements of absolute value `1` and these coordinates, as `Hens(D)` is defined in the current form. The closure contains the coordinates of every single system over `F`, and is closed under nesting systems.
* **Thickness.** The derivations of `K` over `𝔽_p` are the additive derivations, `Derivation ℤ K K`, and thickness is `Singularity.IsAbsolutelyThick` for the absolute value of `Ω` restricted to `K`.
* **Everything else as now.** The datum keeps the Gauss tuple `a`, the group laws, the torus flows, the caps, `γ`, the model `A` and `Ψ`; the solution keeps the new variables, their radii, the map `ℓ`, the extensions `α'` and clauses (i) to (iii), with `Charts.Chart` replaced by `Charts.PChart`, monomial charts by p-basis charts, the regular local charts of the translations by regular log coordinate systems, generic flows by `Charts.IsSharpFlow` and stability by `Charts.IsSharpStableAt`. The field `κ` ranges over the fields of Definition 20.2.1 (`Charts.IsModelField`). Extensions `α'` fixing `u` exist and are unique, so clause (iii) is not vacuous.

## Warnings

Over a perfect `k` the restated form and `StableChartPerfectInDim` are not known to imply each other: p-basis charts are then the monomial charts, but `K(a)^♯_k` is larger than `K(a)^h` and `(R[a])^♯` is larger than `Hens(R[a])`. So `StableChartFFiniteInDim.perfect` has no analogue here.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

open Singularity.Algebra (IsPBasis)

noncomputable section ThickVocabulary

section Ground

variable {κ : Type u} [Field κ]

/-- The rational rank of a subfield `L` of `Ω`: the dimension over `ℚ` of the span of the values `ord f` of the non-zero `f ∈ L`. For an intermediate field it is `Charts.ratRank` (`Charts.ratRank_eq_ratRankOf`). -/
def ratRankOf (L : Subfield (HahnSeries ℝ κ)) : Cardinal :=
  Module.rank ℚ (Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x})

/-- The local ring `R_A` of a subring `A ⊆ Ω` at its centre `{a ∈ A : |a| < 1}`: the quotients `a / s` with `a, s ∈ A` and `|s| = 1`. For a `k`-subalgebra it is `Charts.localRing` (`Charts.coe_localRing`). -/
def localRingOf (A : Subring (HahnSeries ℝ κ)) : Subring (HahnSeries ℝ κ) where
  carrier := {f | ∃ a ∈ A, ∃ s ∈ A, absVal s = 1 ∧ f = a / s}
  mul_mem' := by
    rintro _ _ ⟨a, ha, s, hs, hs1, rfl⟩ ⟨b, hb, t, ht, ht1, rfl⟩
    exact ⟨a * b, A.mul_mem ha hb, s * t, A.mul_mem hs ht, by rw [map_mul, hs1, ht1, one_mul],
      div_mul_div_comm a s b t⟩
  one_mem' := ⟨1, A.one_mem, 1, A.one_mem, map_one _, (div_one _).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, s, hs, hs1, rfl⟩ ⟨b, hb, t, ht, ht1, rfl⟩
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
    have ht0 : t ≠ 0 := fun h => by simp [h] at ht1
    exact ⟨a * t + s * b, A.add_mem (A.mul_mem ha ht) (A.mul_mem hs hb), s * t, A.mul_mem hs ht,
      by rw [map_mul, hs1, ht1, one_mul], div_add_div a b hs0 ht0⟩
  zero_mem' := ⟨0, A.zero_mem, 1, A.one_mem, map_one _, (zero_div _).symm⟩
  neg_mem' := by
    rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
    exact ⟨-a, A.neg_mem ha, s, hs, hs1, (neg_div s a).symm⟩

/-- The subring `A` of `Ω` is an affine model of the subfield `L` over the ground subfield `E` (Definition 20.1.1 over `E`): `A` is generated as a ring by `E` and finitely many elements, `A ⊆ L`, every element of `L` is a quotient of elements of `A`, and `|a| ≤ 1` for all `a ∈ A`. -/
def IsAffineModelOver (E L : Subfield (HahnSeries ℝ κ)) (A : Subring (HahnSeries ℝ κ)) : Prop :=
  (∃ S : Finset (HahnSeries ℝ κ), A = Subring.closure ((E : Set (HahnSeries ℝ κ)) ∪ S)) ∧
    (A : Set (HahnSeries ℝ κ)) ⊆ L ∧ (∀ f ∈ L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ f = a / b) ∧
      ∀ a ∈ A, absVal a ≤ 1

variable (κ) in
/-- The data of a chart `C = (R; x_1, …, x_r; y_1, …, y_c; w_1, …, w_s)` in `Ω` whose model is a subring of `Ω`: the model `model` with ring `R = R_A`, the monomial coordinates `x`, the non-monomial coordinates `y` and the residue coordinates `w`. It is `Charts.Chart` with a subring in place of a `k`-subalgebra, so that the ground of the model may be any subfield of `Ω`, for instance `Q(k)`. -/
structure PChart where
  /-- The model `A`, with `R = R_A`. -/
  model : Subring (HahnSeries ℝ κ)
  /-- The number of monomial coordinates. -/
  r : ℕ
  /-- The number of non-monomial coordinates. -/
  c : ℕ
  /-- The number of residue coordinates. -/
  s : ℕ
  /-- The monomial coordinates. -/
  x : Fin r → HahnSeries ℝ κ
  /-- The non-monomial coordinates. -/
  y : Fin c → HahnSeries ℝ κ
  /-- The residue coordinates. -/
  w : Fin s → HahnSeries ℝ κ

namespace PChart

/-- The indices of the coordinates `ξ = (x, y, w)` of a chart. -/
abbrev Idx (C : PChart κ) : Type :=
  Fin C.r ⊕ (Fin C.c ⊕ Fin C.s)

/-- The coordinates `ξ = (x, y, w)` of a chart. -/
def coord (C : PChart κ) : C.Idx → HahnSeries ℝ κ :=
  Sum.elim C.x (Sum.elim C.y C.w)

/-- The normalizers of the coordinates: `n_l = x_l` for a monomial coordinate and `n_l = 1` otherwise. -/
def normalizer (C : PChart κ) : C.Idx → HahnSeries ℝ κ :=
  Sum.elim C.x fun _ => 1

/-- The ring `R = R_A` of a chart. -/
def ring (C : PChart κ) : Subring (HahnSeries ℝ κ) :=
  localRingOf C.model

/-- The residue field `κ(R)` of the ring of a chart: the subfield of `κ` generated by the residues of the elements of `R`. -/
def residueField (C : PChart κ) : Subfield κ :=
  Subfield.closure (residue '' (C.ring : Set (HahnSeries ℝ κ)))

/-- `f` is a monomial of the chart `C` (Definition 20.1.4): `f = e x^m` with `e` a unit of `R` and `m ∈ ℤ^r`. -/
def IsMonomial (C : PChart κ) (f : HahnSeries ℝ κ) : Prop :=
  ∃ e ∈ C.ring, e ≠ 0 ∧ e⁻¹ ∈ C.ring ∧ ∃ m : Fin C.r → ℤ, f = e * ∏ i, C.x i ^ m i

/-- `f` is an adapted monomial of `C` (Definition 20.1.4): a monomial with `f ∈ R` when `|f| ≤ 1`, and `f / (x_1 ⋯ x_r) ∈ R` when `|f| < 1`. -/
def IsAdapted (C : PChart κ) (f : HahnSeries ℝ κ) : Prop :=
  C.IsMonomial f ∧ (absVal f ≤ 1 → f ∈ C.ring) ∧ (absVal f < 1 → f / ∏ i, C.x i ∈ C.ring)

/-- The chart `C` has monomial denominators over the set `A` (Definition 20.1.4): `A ⊆ R`, and each `f ∈ R` has a monomial `b ∈ A` of `C` with `f b ∈ A`. -/
def HasMonomialDenominators (C : PChart κ) (A : Set (HahnSeries ℝ κ)) : Prop :=
  A ⊆ (C.ring : Set (HahnSeries ℝ κ)) ∧ ∀ f ∈ C.ring, ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

end PChart

open scoped Classical in
/-- `C` is a regular log coordinate system of the subfield `L` over the ground subfield `E` (item 2 of the SC22 proposal): the ring is the local ring at the centre of an affine model of `L` over `E`, the coordinates lie in it, `x` and `y` generate its maximal ideal, `x_i ≠ 0`, `|x_i| < 1`, `|y_j| < 1`, the residues of `w` form an absolute `p`-basis of the residue field `κ(R)`, and `(x, y, w)` is an absolute `p`-basis of `L`. The maximal ideal is read off the absolute value as in `Charts.IsRegularLocalChart`. -/
structure IsPBasisLocalChart (p : ℕ) (E L : Subfield (HahnSeries ℝ κ)) (C : PChart κ) :
    Prop where
  model : IsAffineModelOver E L C.model
  x_mem : ∀ i, C.x i ∈ C.ring
  y_mem : ∀ j, C.y j ∈ C.ring
  w_mem : ∀ l, C.w l ∈ C.ring
  x_ne_zero : ∀ i, C.x i ≠ 0
  absVal_x_lt_one : ∀ i, absVal (C.x i) < 1
  absVal_y_lt_one : ∀ j, absVal (C.y j) < 1
  maximalIdeal : ∀ f ∈ C.ring, absVal f < 1 ↔
    ∃ (g : Fin C.r → HahnSeries ℝ κ) (h : Fin C.c → HahnSeries ℝ κ),
      (∀ i, g i ∈ C.ring) ∧ (∀ j, h j ∈ C.ring) ∧ f = ∑ i, g i * C.x i + ∑ j, h j * C.y j
  residue_pBasis : ∃ w' : Fin C.s → C.residueField, (∀ l, (w' l : κ) = residue (C.w l)) ∧
    Function.Injective w' ∧ IsPBasis (⊥ : Subfield C.residueField) p (Finset.univ.image w')
  coord_pBasis : ∃ ξ : C.Idx → L, (∀ l, (ξ l : HahnSeries ℝ κ) = C.coord l) ∧
    Function.Injective ξ ∧ IsPBasis (⊥ : Subfield L) p (Finset.univ.image ξ)

/-- `C` is a p-basis chart of the subfield `L` over the ground subfield `E` (item 2 of the SC22 proposal): a regular log coordinate system with the values `|x_i|` multiplicatively independent, `r = rr(L)`, and the residue field of `L` integral over `κ(R)`. -/
structure IsPBasisChart (p : ℕ) (E L : Subfield (HahnSeries ℝ κ)) (C : PChart κ) : Prop
    extends IsPBasisLocalChart p E L C where
  order_linearIndependent : LinearIndependent ℤ fun i => (C.x i).order
  r_eq : (C.r : Cardinal) = ratRankOf L
  residue_isIntegral : ∀ f ∈ L, absVal f ≤ 1 → IsIntegral C.residueField (residue f)

/-- The subfield `L` of `Ω` is thick (item 5 of the SC22 proposal; Definitions 8.3.2 and 18.4.3): every additive derivation `∂` of `L`, that is every derivation over `𝔽_p`, is bounded, `|∂ f| ≤ B |f|`, for the absolute value of `Ω` restricted to `L`. -/
def IsThickField (L : Subfield (HahnSeries ℝ κ)) : Prop :=
  IsAbsolutelyThick ((absVal (κ := κ)).comap L.subtype)

end Ground

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable (k κ) in
/-- The ground field `k` as a subfield of `Ω`: the constants `c ∈ k ⊆ κ`. -/
def groundField : Subfield (HahnSeries ℝ κ) :=
  (algebraMap k (HahnSeries ℝ κ)).fieldRange

/-- The rational rank of an intermediate field is that of its subfield. -/
theorem ratRank_eq_ratRankOf (L : IntermediateField k (HahnSeries ℝ κ)) :
    ratRank L = ratRankOf L.toSubfield :=
  rfl

/-- The local ring of a `k`-subalgebra `A` is the local ring of `A` as a subring. -/
theorem coe_localRing (A : Subalgebra k (HahnSeries ℝ κ)) :
    (localRing A : Set (HahnSeries ℝ κ)) = localRingOf A.toSubring :=
  rfl

/-- An affine model of `L` in the sense of the current form, a finitely generated `k`-subalgebra, is an affine model of `L` over the ground `k`. -/
theorem IsAffineModelIn.isAffineModelOver {L : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (h : IsAffineModelIn L A) :
    IsAffineModelOver (groundField k κ) L.toSubfield A.toSubring := by
  obtain ⟨⟨S, rfl⟩, hsub, hfrac, hle⟩ := h
  refine ⟨⟨S, ?_⟩, hsub, hfrac, hle⟩
  rw [Algebra.adjoin_eq_ring_closure, groundField, RingHom.coe_fieldRange]

/-- The map `α : L → L⟦X⟧` is a coordinate translation along the coordinate `ξ_l` of the chart `C` (item 2 of the SC22 proposal): a ring map, not necessarily a `k`-algebra map, with constant coefficient the identity, `α(ξ_l) = ξ_l + n_l X`, and `α(ξ_m) = ξ_m` for `m ≠ l`. -/
structure PChart.IsCoordinateTranslation (C : PChart κ) (L : IntermediateField k (HahnSeries ℝ κ))
    (l : C.Idx) (α : L →+* PowerSeries L) : Prop where
  constantCoeff_eq : ∀ f : L, PowerSeries.constantCoeff (α f) = f
  map_self : α (ofAmbient L (C.coord l)) =
    PowerSeries.C (ofAmbient L (C.coord l)) +
      PowerSeries.C (ofAmbient L (C.normalizer l)) * PowerSeries.X
  map_other : ∀ m, m ≠ l → α (ofAmbient L (C.coord m)) = PowerSeries.C (ofAmbient L (C.coord m))

section Sharp

/-- `v ∈ Ω` is the value at `y ∈ Ω^m` of the power series `φ` with coefficients in `k`: the finite partial sums of `∑_e φ_e y^e` converge to `v`, that is for every `ε > 0` there is a finite set `S` of exponents with `|v - ∑_{e ∈ S'} φ_e y^e| < ε` for every finite `S' ⊇ S`. -/
def IsSeriesValue {m : ℕ} (φ : MvPowerSeries (Fin m) k) (y : Fin m → HahnSeries ℝ κ)
    (v : HahnSeries ℝ κ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ S : Finset (Fin m →₀ ℕ), ∀ S' : Finset (Fin m →₀ ℕ), S ⊆ S' →
    absVal (v - ∑ e ∈ S', algebraMap k (HahnSeries ℝ κ) (MvPowerSeries.coeff e φ) *
      e.prod fun i n => y i ^ n) < ε

variable (k κ) in
/-- A square system with power series (item 3 of the SC22 proposal) in the unknowns `y_1, …, y_m`: power series `φ_1, …, φ_r` in `y` with coefficients in `k`, and polynomials `G_1, …, G_m` over `Ω` in `y` and `r` more variables `Z`, for the equations `G_j(y, φ_1(y), …, φ_r(y)) = 0`. -/
structure SharpSystem (m : ℕ) where
  /-- The number of power series. -/
  r : ℕ
  /-- The polynomials `G_j(Y, Z)`. -/
  G : Fin m → MvPolynomial (Fin m ⊕ Fin r) (HahnSeries ℝ κ)
  /-- The power series `φ_l(Y)` with coefficients in `k`. -/
  φ : Fin r → MvPowerSeries (Fin m) k

namespace SharpSystem

variable {m : ℕ}

/-- The Jacobian matrix at `y` of `y ↦ G(y, φ(y))`, by the chain rule: `∂G_j/∂Y_i (y, z) + ∑_l ∂G_j/∂Z_l (y, z) w_{l i}`, where `z_l` is the value of `φ_l` at `y` and `w_{l i}` that of `∂φ_l/∂Y_i`. -/
def jacobianAt (P : SharpSystem k κ m) (y : Fin m → HahnSeries ℝ κ)
    (z : Fin P.r → HahnSeries ℝ κ) (w : Fin P.r → Fin m → HahnSeries ℝ κ) :
    Matrix (Fin m) (Fin m) (HahnSeries ℝ κ) :=
  Matrix.of fun j i =>
    MvPolynomial.eval (Sum.elim y z) (MvPolynomial.pderiv (Sum.inl i) (P.G j)) +
      ∑ l, MvPolynomial.eval (Sum.elim y z) (MvPolynomial.pderiv (Sum.inr l) (P.G j)) * w l i

/-- `y` is a nonsingular solution with unit Jacobian of the system `P` over the set `S` (item 3 of the SC22 proposal), with values `z_l = φ_l(y)` and `w_{l i} = ∂φ_l/∂Y_i (y)`, and the Hensel lift of the approximate solution `y₀`.

* The coefficients of the `G_j` lie in `S` and have absolute value at most `1`, and `|y_i| ≤ 1`.
* Every variable `y_i` that occurs in some `φ_l` has `|y_i| < 1`.
* `z` and `w` are the values at `y` of the `φ_l` and of their formal partial derivatives.
* `G_j(y, z) = 0` for every `j`, and the Jacobian of `y ↦ G(y, φ(y))` at `y` has determinant of absolute value `1`.
* `y₀ ∈ S^m` and `|y_i - y₀_i| < 1` for every `i`. -/
structure IsSolution (S : Set (HahnSeries ℝ κ)) (P : SharpSystem k κ m)
    (y : Fin m → HahnSeries ℝ κ) (z : Fin P.r → HahnSeries ℝ κ)
    (w : Fin P.r → Fin m → HahnSeries ℝ κ) (y₀ : Fin m → HahnSeries ℝ κ) : Prop where
  coeff_mem : ∀ j e, (P.G j).coeff e ∈ S
  absVal_coeff_le : ∀ j e, absVal ((P.G j).coeff e) ≤ 1
  absVal_le_one : ∀ i, absVal (y i) ≤ 1
  absVal_lt_one : ∀ l e i, MvPowerSeries.coeff e (P.φ l) ≠ 0 → e i ≠ 0 → absVal (y i) < 1
  value : ∀ l, IsSeriesValue (P.φ l) y (z l)
  deriv : ∀ l i, IsSeriesValue (MvPowerSeries.pderiv i (P.φ l)) y (w l i)
  eval_eq_zero : ∀ j, MvPolynomial.eval (Sum.elim y z) (P.G j) = 0
  absVal_det : absVal (P.jacobianAt y z w).det = 1
  approx_mem : ∀ i, y₀ i ∈ S
  absVal_sub_lt_one : ∀ i, absVal (y i - y₀ i) < 1

/-- A solution over `S` is a solution over every larger set. -/
theorem IsSolution.mono {S T : Set (HahnSeries ℝ κ)} {P : SharpSystem k κ m}
    {y : Fin m → HahnSeries ℝ κ} {z : Fin P.r → HahnSeries ℝ κ}
    {w : Fin P.r → Fin m → HahnSeries ℝ κ} {y₀ : Fin m → HahnSeries ℝ κ}
    (h : P.IsSolution S y z w y₀) (hST : S ⊆ T) : P.IsSolution T y z w y₀ :=
  { h with
    coeff_mem := fun j e => hST (h.coeff_mem j e)
    approx_mem := fun i => hST (h.approx_mem i) }

end SharpSystem

variable (k) in
/-- The set `S ⊆ Ω` is sharply closed over `k`: it contains every coordinate of every solution over `S` of a square system with power series over `k` (`Charts.SharpSystem.IsSolution`). -/
def IsSharpClosed (S : Set (HahnSeries ℝ κ)) : Prop :=
  ∀ (m : ℕ) (P : SharpSystem k κ m) (y : Fin m → HahnSeries ℝ κ) (z : Fin P.r → HahnSeries ℝ κ)
    (w : Fin P.r → Fin m → HahnSeries ℝ κ) (y₀ : Fin m → HahnSeries ℝ κ),
    P.IsSolution S y z w y₀ → ∀ i, y i ∈ S

variable (k) in
/-- The sharp henselization `F^♯_k` of the subfield `F` (item 3 of the SC22 proposal): the smallest subfield of `Ω` that contains `F` and is sharply closed over `k`. With no power series it is the henselization `F^h`. -/
def sharpHenselization (F : IntermediateField k (HahnSeries ℝ κ)) : Subfield (HahnSeries ℝ κ) :=
  sInf {S : Subfield (HahnSeries ℝ κ) | (F : Set (HahnSeries ℝ κ)) ⊆ S ∧
    IsSharpClosed k (S : Set (HahnSeries ℝ κ))}

variable (k) in
/-- The local sharp henselization `D^♯` of the subring `D` (item 3 of the SC22 proposal): the smallest subring of `Ω` that contains `D`, contains the inverses of its elements of absolute value `1`, and is sharply closed over `k`. With no power series it is `Hens(D)` (`Charts.hensClosure`). -/
def sharpClosure (D : Subring (HahnSeries ℝ κ)) : Subring (HahnSeries ℝ κ) :=
  sInf {S : Subring (HahnSeries ℝ κ) | D ≤ S ∧ (∀ s ∈ S, absVal s = 1 → s⁻¹ ∈ S) ∧
    IsSharpClosed k (S : Set (HahnSeries ℝ κ))}

variable (k) in
/-- The ring `(R[a])^♯` of the chart `C` and the tuple `a`, which replaces `H(C, a) = Hens(R[a])`. -/
def chartSharp (C : PChart κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) : Subring (HahnSeries ℝ κ) :=
  sharpClosure k (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))

/-- `F ⊆ F^♯_k`. -/
theorem subset_sharpHenselization (F : IntermediateField k (HahnSeries ℝ κ)) :
    (F : Set (HahnSeries ℝ κ)) ⊆ sharpHenselization k F := fun _ hf =>
  Subfield.mem_sInf.2 fun _ hS => hS.1 hf

/-- `F^♯_k` is sharply closed over `k`. -/
theorem isSharpClosed_sharpHenselization (F : IntermediateField k (HahnSeries ℝ κ)) :
    IsSharpClosed k (sharpHenselization k F : Set (HahnSeries ℝ κ)) :=
  fun _ P _ _ _ _ h i => Subfield.mem_sInf.2 fun S hS =>
    hS.2 _ P _ _ _ _ (h.mono fun _ hx => Subfield.mem_sInf.1 hx S hS) i

/-- `F^♯_k` lies in every sharply closed subfield that contains `F`. -/
theorem sharpHenselization_le {F : IntermediateField k (HahnSeries ℝ κ)}
    {S : Subfield (HahnSeries ℝ κ)} (hF : (F : Set (HahnSeries ℝ κ)) ⊆ S)
    (hS : IsSharpClosed k (S : Set (HahnSeries ℝ κ))) : sharpHenselization k F ≤ S :=
  sInf_le ⟨hF, hS⟩

/-- The sharp henselization is monotone. -/
theorem sharpHenselization_mono {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F') :
    sharpHenselization k F ≤ sharpHenselization k F' :=
  sharpHenselization_le ((subset_sharpHenselization F').trans' h)
    (isSharpClosed_sharpHenselization F')

/-- `D ⊆ D^♯`. -/
theorem le_sharpClosure (D : Subring (HahnSeries ℝ κ)) : D ≤ sharpClosure k D := fun _ hx =>
  Subring.mem_sInf.2 fun _ hS => hS.1 hx

/-- `D^♯` contains the inverses of its elements of absolute value `1`. -/
theorem inv_mem_sharpClosure {D : Subring (HahnSeries ℝ κ)} {s : HahnSeries ℝ κ}
    (hs : s ∈ sharpClosure k D) (h1 : absVal s = 1) : s⁻¹ ∈ sharpClosure k D :=
  Subring.mem_sInf.2 fun S hS => hS.2.1 s (Subring.mem_sInf.1 hs S hS) h1

/-- `D^♯` is sharply closed over `k`. -/
theorem isSharpClosed_sharpClosure (D : Subring (HahnSeries ℝ κ)) :
    IsSharpClosed k (sharpClosure k D : Set (HahnSeries ℝ κ)) :=
  fun _ P _ _ _ _ h i => Subring.mem_sInf.2 fun S hS =>
    hS.2.2 _ P _ _ _ _ (h.mono fun _ hx => Subring.mem_sInf.1 hx S hS) i

/-- `D^♯` lies in every subring that contains `D`, the inverses of its elements of absolute value `1`, and is sharply closed. -/
theorem sharpClosure_le {D S : Subring (HahnSeries ℝ κ)} (hD : D ≤ S)
    (hinv : ∀ s ∈ S, absVal s = 1 → s⁻¹ ∈ S) (hS : IsSharpClosed k (S : Set (HahnSeries ℝ κ))) :
    sharpClosure k D ≤ S :=
  sInf_le ⟨hD, hinv, hS⟩

end Sharp

section Flows

variable (k) in
/-- `g` is a flow over `(L, a)` (item 4 of the SC22 proposal): an isometric automorphism of `Ω` near the identity on `k`, a generic flow of the F-finite form (`Charts.nearIdentityFlows`), that fixes each `a_i` and maps the sharp henselization `L(a)^♯_k` onto itself. -/
def IsSharpFlow (L : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ} (a : Fin N → HahnSeries ℝ κ)
    (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) : Prop :=
  nearIdentityFlows k κ g ∧ (∀ i, g (a i) = a i) ∧
    g '' (sharpHenselization k (adjoinTuple L a) : Set (HahnSeries ℝ κ)) =
      sharpHenselization k (adjoinTuple L a)

variable (k) in
/-- The flow `g` is sharply stable at the chart `C` (item 4 of the SC22 proposal): `g((R[a])^♯) = (R[a])^♯`, and `g(x_i) / x_i ∈ (R[a])^♯` for each monomial coordinate `x_i`. -/
def IsSharpStableAt (C : PChart κ) {N : ℕ} (a : Fin N → HahnSeries ℝ κ)
    (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) : Prop :=
  g '' (chartSharp k C a : Set (HahnSeries ℝ κ)) = chartSharp k C a ∧
    ∀ i, g (C.x i) / C.x i ∈ chartSharp k C a

variable {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- A flow is a generic flow of the F-finite form: isometric and near the identity on `k`. -/
theorem IsSharpFlow.nearIdentityFlows (h : IsSharpFlow k L a g) : nearIdentityFlows k κ g :=
  h.1

/-- Over a perfect field `k` of characteristic `p` a flow fixes `k` (Lemma 20.3.7(a)). -/
theorem IsSharpFlow.fixesGround (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (h : IsSharpFlow k L a g) : FixesGround k g :=
  (fixesGround_iff_isNearIdentityOn p g).2 h.1.2

end Flows

/-- The field `L` has local monomialization at thick embeddings (item 6 of the SC22 proposal): for every ring map `Q : L → Ω`, which need not fix `k`, with `Q(L)` thick, every affine model `A` of `Q(L)` over `Q(k)` and every finite set `Ψ` of non-zero elements of `Q(L)`, there is a p-basis chart of `Q(L)` over `Q(k)` with monomial denominators over `A` in which every `ψ ∈ Ψ` is an adapted monomial. -/
def HasLMAtThickEmbeddings (p : ℕ) (L : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  ∀ Q : L →+* HahnSeries ℝ κ, IsThickField Q.fieldRange →
    ∀ A : Subring (HahnSeries ℝ κ),
      IsAffineModelOver (Q.comp (algebraMap k L)).fieldRange Q.fieldRange A →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ ψ ∈ Ψ, ψ ∈ Q.fieldRange ∧ ψ ≠ 0) →
        ∃ C : PChart κ, IsPBasisChart p (Q.comp (algebraMap k L)).fieldRange Q.fieldRange C ∧
          C.HasMonomialDenominators A ∧ ∀ ψ ∈ Ψ, C.IsAdapted ψ

variable (k κ) in
/-- A datum of the restated Statement C (item 7 of the SC22 proposal), before its hypotheses: as `Charts.Datum`, with charts `Charts.PChart` and translations that are ring maps. -/
structure ThickDatum where
  /-- The field `K₀`. -/
  K₀ : IntermediateField k (HahnSeries ℝ κ)
  /-- The number of elements `T_i`. -/
  j : ℕ
  /-- The elements `T_1, …, T_j`, with `K = K₀(T)`. -/
  T : Fin j → HahnSeries ℝ κ
  /-- The length of the tuple `a`. -/
  N : ℕ
  /-- The tuple `a` of generic parameters. -/
  a : Fin N → HahnSeries ℝ κ
  /-- The number of flows. -/
  q : ℕ
  /-- The flows `g_1, …, g_q`. -/
  g : Fin q → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ
  /-- The number of translations. -/
  m : ℕ
  /-- The regular log coordinate systems `σ_1, …, σ_m` of the translations. -/
  σ : Fin m → PChart κ
  /-- The coordinate of `σ_l` along which `α_l` translates. -/
  dir : ∀ l, (σ l).Idx
  /-- The coordinate translations `α_1, …, α_m` of `K`, ring maps `K → K⟦X⟧`. -/
  α : Fin m → adjoinTuple K₀ T →+* PowerSeries (adjoinTuple K₀ T)
  /-- The caps of the translations. -/
  cap : Fin m → ℝ≥0
  /-- The constant `γ > 1`. -/
  γ : ℝ≥0
  /-- The affine model `A` of `K`. -/
  A : Subalgebra k (HahnSeries ℝ κ)
  /-- The finite set `Ψ ⊆ K^×`. -/
  Ψ : Finset (HahnSeries ℝ κ)

namespace ThickDatum

/-- The field `K = K₀(T)` of a datum. -/
def field (D : ThickDatum k κ) : IntermediateField k (HahnSeries ℝ κ) :=
  adjoinTuple D.K₀ D.T

/-- The hypotheses of the restated Statement C on a datum, in transcendence degree `n`, for the prime `p`. They are (H1) to (H6) of `Charts.Datum.IsDatum` with LM at thick embeddings, thickness, flows, regular log coordinate systems and ring-map translations.

* (H1) `K₀` is finitely generated over `k`, `trdeg_k K₀ ≤ n`, and `K₀` has LM at thick embeddings.
* (H2) `T` is algebraically independent over `K₀`, and `K = K₀(T)` is thick.
* (H3) `N ≥ 1` and `a` is a Gauss tuple of radius `1` over `K`.
* (H4) each `g_t` is a flow over `(K, a)` with a group law, and for each `i ≤ j` some `g_t` is a torus flow for `T_i` over `K₀`.
* (H5) each `α_l` is a coordinate translation of the regular log coordinate system `σ_l` of `K`, with cap in `(0, 1)`.
* (H6) `γ > 1`, `A` is an affine model of `K`, and `Ψ` is a finite set of non-zero elements of `K`. -/
structure IsDatum (p n : ℕ) (D : ThickDatum k κ) : Prop where
  fg : D.K₀.FG
  trdeg_le : Algebra.trdeg k D.K₀ ≤ n
  lm : HasLMAtThickEmbeddings p D.K₀
  algebraicIndependent : AlgebraicIndependent D.K₀ D.T
  thick : IsThickField D.field.toSubfield
  N_pos : 0 < D.N
  gauss : IsGaussTuple D.field D.a fun _ => 1
  flow : ∀ t, IsSharpFlow k D.field D.a (D.g t)
  groupLaw : ∀ t, HasGroupLaw D.field D.a (D.g t)
  torus : ∀ i, ∃ t, IsTorusFlow D.K₀ D.T i D.a (D.g t)
  chart : ∀ l, IsPBasisLocalChart p (groundField k κ) D.field.toSubfield (D.σ l)
  translation : ∀ l, (D.σ l).IsCoordinateTranslation D.field (D.dir l) (D.α l)
  cap_pos : ∀ l, 0 < D.cap l
  cap_lt_one : ∀ l, D.cap l < 1
  one_lt_γ : 1 < D.γ
  model : IsAffineModelIn D.field D.A
  Ψ_mem : ∀ ψ ∈ D.Ψ, ψ ∈ D.field ∧ ψ ≠ 0

/-- A candidate solution of a datum: as `Charts.Datum.Solution`, with a chart `Charts.PChart`. -/
structure Solution (D : ThickDatum k κ) where
  /-- The number of new variables. -/
  d : ℕ
  /-- The new variables `u_1, …, u_d`. -/
  u : Fin d → HahnSeries ℝ κ
  /-- The radii `c_1, …, c_d` of the new variables. -/
  c : Fin d → ℝ≥0
  /-- The new variable `u_{ℓ(l)}` that rescales the translation `α_l`. -/
  ℓ : Fin D.m → Fin d
  /-- The chart `C` of `K(u)`. -/
  C : PChart κ
  /-- The flows `g'_t`, which extend the `g_t`. -/
  g' : Fin D.q → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ
  /-- The torus flows `θ_b` of the new variables. -/
  θ : Fin d → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ
  /-- The extensions `α'_l` of the translations to `K(u)`. -/
  α' : Fin D.m → adjoinTuple D.field u →+* PowerSeries (adjoinTuple D.field u)

/-- The field `K(u)` of a candidate solution. -/
def Solution.field {D : ThickDatum k κ} (S : D.Solution) : IntermediateField k (HahnSeries ℝ κ) :=
  adjoinTuple D.field S.u

/-- The conclusions (i) to (iii) of the restated Statement C for a candidate solution, for the prime `p`: those of `Charts.Datum.Solution.IsSolution`, read with p-basis charts, flows and sharp stability.

* `u` is a Gauss tuple over `K(a)` with radii `c ∈ (0, 1)^d`, and `C` is a p-basis chart of `K(u)` over `k`.
* (i) `C` has monomial denominators over `A[u]`, and every `ψ ∈ Ψ` and every `u_b` is an adapted monomial of `C`.
* (ii) `g'_t` is a flow over `(K(u), a)` that agrees with `g_t` on `K`, fixes every `u_b` and is sharply stable at `C`; `θ_b` is a flow over `(K(u), a)`, a torus flow for `u_b` over `K`, and sharply stable at `C`.
* (iii) `α'_l` agrees with `α_l` on `K` and fixes `u`, and with `b = ℓ(l)` and `v = u_b`: (a) `c_b ≤ cap(α_l)` and `c_b < γ s` for every `s > 0` at which `α_l` is not norm-nonincreasing; (b) `v^e coeff_e α'_l(f) ∈ R` for `f ∈ R`, and `v^e coeff_e α'_l(x_i) / x_i ∈ R`; (c) if `c_b < cap(α_l)`, some `e ≥ 1` makes one of these elements of absolute value `1`. -/
structure Solution.IsSolution (p : ℕ) {D : ThickDatum k κ} (S : D.Solution) : Prop where
  radius_pos : ∀ b, 0 < S.c b
  radius_lt_one : ∀ b, S.c b < 1
  gauss : IsGaussTuple (adjoinTuple D.field D.a) S.u S.c
  chart : IsPBasisChart p (groundField k κ) S.field.toSubfield S.C
  denominators : S.C.HasMonomialDenominators
    (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range S.u))
  adapted_Ψ : ∀ ψ ∈ D.Ψ, S.C.IsAdapted ψ
  adapted_u : ∀ b, S.C.IsAdapted (S.u b)
  flow : ∀ t, IsSharpFlow k S.field D.a (S.g' t)
  flow_eq : ∀ t, ∀ f ∈ D.field, S.g' t f = D.g t f
  flow_fix : ∀ t b, S.g' t (S.u b) = S.u b
  flow_stable : ∀ t, IsSharpStableAt k S.C D.a (S.g' t)
  torus : ∀ b, IsSharpFlow k S.field D.a (S.θ b)
  torus_isTorusFlow : ∀ b, IsTorusFlow D.field S.u b D.a (S.θ b)
  torus_stable : ∀ b, IsSharpStableAt k S.C D.a (S.θ b)
  extension : ∀ l, ∀ f ∈ D.field, ∀ e,
    seriesCoeff S.field (S.α' l) e f = seriesCoeff D.field (D.α l) e f
  extension_fix : ∀ l b,
    S.α' l (ofAmbient S.field (S.u b)) = PowerSeries.C (ofAmbient S.field (S.u b))
  cap : ∀ l, S.c (S.ℓ l) ≤ D.cap l
  radius : ∀ l (s : ℝ≥0), 0 < s → ¬ IsNormNonincreasingAt D.field (D.α l) s →
    S.c (S.ℓ l) < D.γ * s
  integral : ∀ l, ∀ f ∈ S.C.ring, ∀ e,
    S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f ∈ S.C.ring
  integral_x : ∀ l i e,
    S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.x i) / S.C.x i ∈ S.C.ring
  visible : ∀ l, S.c (S.ℓ l) < D.cap l → ∃ e, 1 ≤ e ∧
    ((∃ f ∈ S.C.ring, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f) = 1) ∨
      ∃ i, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.x i) / S.C.x i) = 1)

end ThickDatum

end ThickVocabulary

end Charts

open Charts

/-- The restated Statement C over the field `k` (the SC22 proposal on issue #1435), for subfields `K₀` of transcendence degree at most `n`: for every field `κ` of Definition 20.2.1, every datum of the restated form in `HahnSeries ℝ κ` has a solution. The prime of the `p`-bases is `ringChar k`. -/
def StableChartThickOver (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsModelField k κ →
    ∀ D : ThickDatum k κ, D.IsDatum (ringChar k) n →
      ∃ S : D.Solution, S.IsSolution (ringChar k)

/-- The restated Statement C over every F-finite field of characteristic `p`, in transcendence degree at most `n`. -/
def StableChartThickFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → StableChartThickOver k n

end Singularity
