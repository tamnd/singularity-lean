/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Singularity.Charts.HahnModel
import Singularity.Charts.RadiusPos
import Singularity.Flows.Proof.Wound.Defs
import Singularity.Flows.Proof.Wound.GenericPoint
import Singularity.Flows.Proof.Wound.SpanEquations
import Singularity.Flows.Proof.Wound.Splitting

/-!
# Finite orbits of wound stabilisers

This file is the third part of item F32c of the plan for the proof of Statement F (issue #1434), part (b) of item F32: over an algebraically closed field, wound stabilisers have finite orbits. It uses the bound on wound transporters, `Singularity.Wound.unitriangularNormLeOneOfWound` of `Proof/Wound/Splitting.lean`.

Let `κ` be an algebraically closed field of characteristic `p`, let `J` be a wound set of polynomials of bounded total degree over `κ` with span `W`, and let `Q₁, ..., Q_N` be polynomials over `κ` that are linearly independent modulo `W`. Let `S` be a set of pairs `(g, A)` of matrices over `κ` with `g` lower unitriangular, the linear substitution of `g` stabilising `W`, and `g Q_i ≡ ∑ A_il Q_l` modulo `W` for every `i`. Then every entry of `A` takes only finitely many values on `S` (`Singularity.Wound.finite_image_of_isWound`).

In the application, `Q_i` gives the element `w_i` of a field `L` over `κ` in terms of a frame `x` of `L`, `J` is the space of relations of bounded degree of `x`, and `S` comes from a group of automorphisms of `L` acting on `x` by `g` and on the `κ`-independent family `w` by `A`: the orbit of each `w_i` is finite (`Singularity.Wound.finite_orbit_of_isWound`).

## The proof

Suppose that the entry `A_il` takes infinitely many values. Let `M = κ((t^ℝ))` be the Hahn field, which is algebraically closed with residue field `κ`, and `t = t^{-1}`, which is transcendental over `κ` (`Singularity.Wound.transcendental_single_neg_one`). The generic point of `Proof/Wound/GenericPoint.lean` gives a pair `(g_z, A_z)` over `M` with `A_z i l = t` that satisfies every polynomial identity of `S`. With the span equations of `Proof/Wound/SpanEquations.lean` the identities say that `g_z` is lower unitriangular, stabilises the span of `J` over `M`, and `g_z Q_i ≡ ∑ A_z il Q_l` modulo that span.

The bound on wound transporters, applied over `M` with the empty `p`-bases of the perfect fields `κ` and `M` (`Singularity.Wound.absVal_le_one_of_isWound`), shows that the entries of `g_z` are integral. So the coefficients of `g_z Q_i` are integral and have no term in `t^{-1}`. Taking the coefficient of `t^{-1}` in every coefficient of the relation (the slice of `Proof/Wound/SpanEquations.lean`) gives `∑_l c_l Q_l ∈ W` with `c_l` the coefficient of `t^{-1}` in `A_z il`, so `c_l = 1`. This contradicts the independence of the `Q_l` modulo `W`.

## Main results

* `Singularity.Wound.isAbsolutePBasis_of_isEmpty`, `Singularity.Wound.isOrthonormalPBasis_of_isEmpty`: over a perfect field the empty family is an orthonormal `p`-basis.
* `Singularity.Wound.absVal_le_one_of_isWound`: the bound on wound transporters over the Hahn field, with `φ₁ = φ₂` the inclusion of `κ`.
* `Singularity.Wound.finite_image_of_isWound`: finite orbits of wound stabilisers.
* `Singularity.Wound.finite_orbit_of_isWound`: the same for `κ`-algebra maps of `L` acting on a point `x` whose relations of bounded degree are wound.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity

namespace Wound

section PBasis

variable {p : ℕ} {K : Type*} [Field K] [ExpChar K p] {ι : Type*} [Fintype ι] [IsEmpty ι]

/-- Over a perfect field the empty family is an absolute `p`-basis. -/
theorem isAbsolutePBasis_of_isEmpty [PerfectRing K p] (τ : ι → K) : IsAbsolutePBasis p τ := by
  have hprod : ∀ α : ι → Fin p, ∏ i, τ i ^ (α i : ℕ) = 1 := fun α => Finset.prod_of_isEmpty _
  refine ⟨?_, ?_⟩
  · rw [linearIndependent_unique_iff, hprod]
    exact one_ne_zero
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, rfl⟩ := surjective_frobenius K p x
    have hx : frobenius K p y = (⟨frobenius K p y, y, rfl⟩ : (frobenius K p).fieldRange) •
        ∏ i, τ i ^ ((default : ι → Fin p) i : ℕ) := by
      rw [hprod, Subfield.smul_def, smul_eq_mul, mul_one]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨default, rfl⟩)

/-- Over a perfect field the empty family is an orthonormal `p`-basis for every valuation. -/
theorem isOrthonormalPBasis_of_isEmpty [DecidableEq ι] [PerfectRing K p] (v : Valuation K ℝ≥0)
    (τ : ι → K) : IsOrthonormalPBasis p v τ :=
  ⟨⟨isAbsolutePBasis_of_isEmpty τ, fun a => by simp [Finset.univ_unique]⟩, isEmptyElim⟩

end PBasis

section Hahn

variable {κ : Type u} [Field κ]

theorem algebraMap_hahnSeries_apply (c : κ) :
    algebraMap κ (HahnSeries ℝ κ) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

/-- The coefficient of `t^{-1}`, as a `κ`-linear map for the algebra structure. -/
noncomputable def coeffNegOne :
    @LinearMap κ κ _ _ (RingHom.id κ) (HahnSeries ℝ κ) κ _ _ Algebra.toModule _ :=
  @LinearMap.mk κ κ _ _ (RingHom.id κ) (HahnSeries ℝ κ) κ _ _ Algebra.toModule _
    ⟨fun x => x.coeff (-1), fun _ _ => rfl⟩ fun c x => by
      change (algebraMap κ (HahnSeries ℝ κ) c * x).coeff (-1) = c * x.coeff (-1)
      rw [algebraMap_hahnSeries_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        smul_eq_mul]

/-- The Hahn series `t = t^1` is transcendental over `κ`: it is the image of the variable under the
embedding of the power series. -/
theorem transcendental_single_one : Transcendental κ (HahnSeries.single (1 : ℝ) (1 : κ)) := by
  have key : (Polynomial.aeval (HahnSeries.single (1 : ℝ) (1 : κ))).toRingHom =
      (HahnSeries.ofPowerSeries ℝ κ).comp Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [algebraMap_hahnSeries_apply, HahnSeries.ofPowerSeries_C]
    · simp [HahnSeries.ofPowerSeries_X]
  rintro ⟨q, hq0, hq⟩
  apply hq0
  have h := DFunLike.congr_fun key q
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hq, RingHom.coe_comp,
    Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] at h
  have h2 : HahnSeries.ofPowerSeries ℝ κ (q : PowerSeries κ) = HahnSeries.ofPowerSeries ℝ κ 0 := by
    rw [← h, map_zero]
  exact Polynomial.coe_eq_zero_iff.1 (HahnSeries.ofPowerSeries_injective h2)

/-- The Hahn series `t^{-1}` is transcendental over `κ`. -/
theorem transcendental_single_neg_one :
    Transcendental κ (HahnSeries.single (-1 : ℝ) (1 : κ)) := by
  have h : HahnSeries.single (-1 : ℝ) (1 : κ) = (HahnSeries.single (1 : ℝ) (1 : κ))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
  rw [h]
  exact fun hA => transcendental_single_one (IsAlgebraic.inv_iff.1 hA)

/-- An integral Hahn series has no term in `t^{-1}`. -/
theorem coeff_neg_one_eq_zero {x : HahnSeries ℝ κ} (hx : Charts.absVal x ≤ 1) :
    x.coeff (-1) = 0 := by
  rcases eq_or_ne x 0 with rfl | h0
  · rfl
  exact HahnSeries.coeff_eq_zero_of_lt_order
    (by linarith [Charts.order_nonneg_of_absVal_le_one h0 hx])

theorem absVal_algebraMap_le_one (c : κ) :
    Charts.absVal (algebraMap κ (HahnSeries ℝ κ) c) ≤ 1 := by
  rw [algebraMap_hahnSeries_apply]
  exact Charts.absVal_C_le_one c

variable [IsAlgClosed κ]

/-- **The bound on wound transporters over the Hahn field.** Let `κ` be algebraically closed and
`J` a wound set of polynomials of bounded total degree over `κ`. A lower unitriangular matrix over
`κ((t^ℝ))` whose linear substitution maps the span of `J` onto itself has integral entries. This
is the proved bound `unitriangularNormLeOneOfWound` with the empty `p`-bases of `κ` and
`κ((t^ℝ))`. -/
theorem absVal_le_one_of_isWound (p : ℕ) [Fact p.Prime] [CharP κ p] {m : ℕ}
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J) (hW : IsWound J)
    {τ : Matrix (Fin m) (Fin m) (HahnSeries ℝ κ)} (hτ : IsLowerUnitriangular τ)
    (h : (spanMap (algebraMap κ (HahnSeries ℝ κ)) J).map (linearSubst τ).toLinearMap =
      spanMap (algebraMap κ (HahnSeries ℝ κ)) J) (a l : Fin m) :
    Charts.absVal (τ a l) ≤ 1 := by
  have hM := Charts.isAlgClosed_model (κ := κ)
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have : PerfectField (HahnSeries ℝ κ) := hM.2
  have hroots : ∀ r : ℝ≥0, ∃ x : HahnSeries ℝ κ, Charts.absVal x = r ∧
      ∀ e : ℕ, ∃ y, y ^ p ^ e = x := by
    intro r
    obtain ⟨x, hx⟩ : ∃ x : HahnSeries ℝ κ, Charts.absVal x = r := by
      rcases eq_or_ne r 0 with rfl | hr
      · exact ⟨0, map_zero _⟩
      · exact Charts.exists_absVal_eq (pos_iff_ne_zero.2 hr)
    refine ⟨x, hx, fun e => ?_⟩
    obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv (HahnSeries ℝ κ) p e).surjective x
    exact ⟨y, hy⟩
  have hone : ∀ x : κ, x ≠ 0 → Charts.absVal (algebraMap κ (HahnSeries ℝ κ) x) = 1 ∧
      Charts.absVal (algebraMap κ (HahnSeries ℝ κ) x) = 1 := by
    intro x hx
    rw [algebraMap_hahnSeries_apply]
    exact ⟨Charts.absVal_C hx, Charts.absVal_C hx⟩
  exact unitriangularNormLeOneOfWound (p := p) κ 0 m Fin.elim0 J (isAbsolutePBasis_of_isEmpty _)
    hJ hW (HahnSeries ℝ κ) Charts.absVal
    hroots (algebraMap κ _) (algebraMap κ _) 0 Fin.elim0 hone
    (isOrthonormalPBasis_of_isEmpty _ _) τ hτ h a l

end Hahn

section Integral

variable {κ R : Type*} [CommRing κ] [CommRing R] {m : ℕ}

/-- If the entries of `g` lie in a subring `O` and `φ` maps into `O`, then the coefficients of
`g` applied to `φ Q` lie in `O`. -/
theorem coeff_linearSubst_map_mem (O : Subring R) {g : Matrix (Fin m) (Fin m) R}
    (hg : ∀ a l, g a l ∈ O) {φ : κ →+* R} (hφ : ∀ c, φ c ∈ O) (Q : MvPolynomial (Fin m) κ)
    (ν : Fin m →₀ ℕ) : (linearSubst g (MvPolynomial.map φ Q)).coeff ν ∈ O := by
  let g' : Matrix (Fin m) (Fin m) O := fun a l => ⟨g a l, hg a l⟩
  have hg' : g = g'.map O.subtype := rfl
  have hφ' : φ = O.subtype.comp (φ.codRestrict O hφ) := rfl
  rw [hg', hφ', ← map_map, ← map_linearSubst, coeff_map]
  exact Subtype.property _

end Integral

section Coordinates

variable {R : Type*} {m N : ℕ}

/-- The coordinates of a pair of square matrices: the entries of the first, then those of the
second. -/
def pairCoords (s : Matrix (Fin m) (Fin m) R × Matrix (Fin N) (Fin N) R) :
    (Fin m × Fin m) ⊕ (Fin N × Fin N) → R :=
  Sum.elim (fun z => s.1 z.1 z.2) fun z => s.2 z.1 z.2

/-- The first matrix of a point of coordinates. -/
def firstMatrix (c : (Fin m × Fin m) ⊕ (Fin N × Fin N) → R) : Matrix (Fin m) (Fin m) R :=
  fun a l => c (Sum.inl (a, l))

/-- The second matrix of a point of coordinates. -/
def secondMatrix (c : (Fin m × Fin m) ⊕ (Fin N × Fin N) → R) : Matrix (Fin N) (Fin N) R :=
  fun i l => c (Sum.inr (i, l))

theorem firstMatrix_map {R' : Type*} (f : R → R') (c : (Fin m × Fin m) ⊕ (Fin N × Fin N) → R) :
    (firstMatrix c).map f = firstMatrix (f ∘ c) :=
  rfl

theorem secondMatrix_map {R' : Type*} (f : R → R') (c : (Fin m × Fin m) ⊕ (Fin N × Fin N) → R) :
    (secondMatrix c).map f = secondMatrix (f ∘ c) :=
  rfl

end Coordinates

section Relation

variable {κ : Type*} [Field κ] {m N : ℕ}

variable {R R' : Type*} [CommRing R] [Algebra κ R] [CommRing R'] [Algebra κ R']

/-- The relation `g Q_i - ∑_l A_il Q_l` over a `κ`-algebra `R`. -/
noncomputable def relPoly (g : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin N) (Fin N) R)
    (Q : Fin N → MvPolynomial (Fin m) κ) (i : Fin N) : MvPolynomial (Fin m) R :=
  linearSubst g (MvPolynomial.map (algebraMap κ R) (Q i)) -
    ∑ l, C (A i l) * MvPolynomial.map (algebraMap κ R) (Q l)

theorem map_linearSubst_map (f : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R)
    (F : MvPolynomial (Fin m) κ) :
    MvPolynomial.map (f : R →+* R') (linearSubst g (MvPolynomial.map (algebraMap κ R) F)) =
      linearSubst (g.map f) (MvPolynomial.map (algebraMap κ R') F) := by
  rw [map_linearSubst, map_map, AlgHom.comp_algebraMap]
  rfl

theorem map_relPoly (f : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R)
    (A : Matrix (Fin N) (Fin N) R) (Q : Fin N → MvPolynomial (Fin m) κ) (i : Fin N) :
    MvPolynomial.map (f : R →+* R') (relPoly g A Q i) = relPoly (g.map f) (A.map f) Q i := by
  simp only [relPoly, map_sub, map_sum, map_mul, map_C, map_linearSubst_map, map_map,
    AlgHom.comp_algebraMap]
  rfl

theorem relPoly_self (g : Matrix (Fin m) (Fin m) κ) (A : Matrix (Fin N) (Fin N) κ)
    (Q : Fin N → MvPolynomial (Fin m) κ) (i : Fin N) :
    relPoly g A Q i = linearSubst g (Q i) - ∑ l, C (A i l) * Q l := by
  simp only [relPoly, Algebra.algebraMap_self, map_id]

end Relation

section FiniteOrbits

variable {κ : Type u} [Field κ] [IsAlgClosed κ] {m N : ℕ}

/-- **Finite orbits of wound stabilisers** (part (b) of item F32). Let `κ` be algebraically
closed, `J` a wound set of polynomials of bounded total degree over `κ`, and `Q` a family of
polynomials linearly independent modulo the span `W` of `J`. Let `S` be a set of pairs `(g, A)`
with `g` lower unitriangular, stabilising `W`, and `g Q_i - ∑_l A_il Q_l ∈ W` for every `i`.
Then every entry of `A` takes finitely many values on `S`. -/
theorem finite_image_of_isWound (p : ℕ) [Fact p.Prime] [CharP κ p]
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J) (hW : IsWound J)
    {Q : Fin N → MvPolynomial (Fin m) κ}
    (hQ : LinearIndependent κ fun i => (Submodule.span κ J).mkQ (Q i))
    {S : Set (Matrix (Fin m) (Fin m) κ × Matrix (Fin N) (Fin N) κ)}
    (hS : ∀ s ∈ S, IsLowerUnitriangular s.1 ∧ Stabilizes (RingHom.id κ) J s.1 ∧
      ∀ i, linearSubst s.1 (Q i) - ∑ l, C (s.2 i l) * Q l ∈ Submodule.span κ J)
    (i l : Fin N) : ((fun s => s.2 i l) '' S).Finite := by
  classical
  by_contra hinf
  obtain ⟨J₀, hJ₀fin, hJ₀⟩ := Submodule.fg_def.1 hJ.span_fg
  obtain ⟨B⟩ := exists_normalBasis (Submodule.fg_span hJ₀fin)
  rw [← hJ₀] at hQ hS
  replace hS : ∀ s ∈ S, IsLowerUnitriangular s.1 ∧ Stabilizes (algebraMap κ κ) J₀ s.1 ∧
      ∀ i, relPoly s.1 s.2 Q i ∈ Submodule.span κ J₀ := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hS s hs
    refine ⟨h1, ?_, fun i => (relPoly_self s.1 s.2 Q i).symm ▸ h3 i⟩
    rw [Algebra.algebraMap_self]
    exact (stabilizes_congr_span hJ₀).2 h2
  set M := HahnSeries ℝ κ
  set σ := (Fin m × Fin m) ⊕ (Fin N × Fin N)
  have hM := Charts.isAlgClosed_model (κ := κ)
  have : IsAlgClosed M := hM.1
  -- The generic point.
  have hT : ((fun c : σ → κ => c (Sum.inr (i, l))) '' (pairCoords '' S)).Infinite := by
    rw [Set.image_image]
    exact hinf
  obtain ⟨z, hzt, hz⟩ := exists_generic_point (M := M) transcendental_single_neg_one hT
  have hz' : ∀ f : MvPolynomial σ κ, (∀ s ∈ S, aeval (pairCoords s) f = 0) → aeval z f = 0 :=
    fun f hf => hz f (by rintro _ ⟨s, hs, rfl⟩; exact hf s hs)
  have heqn : ∀ P : MvPolynomial (Fin m) (MvPolynomial σ κ),
      (∀ s ∈ S, MvPolynomial.map ((aeval (pairCoords s) : MvPolynomial σ κ →ₐ[κ] κ) : MvPolynomial σ κ →+* κ) P ∈
        Submodule.span κ J₀) →
      ∀ ν, B.eqn M ν (MvPolynomial.map ((aeval z : MvPolynomial σ κ →ₐ[κ] M) : MvPolynomial σ κ →+* M) P) = 0 := by
    intro P hP ν
    rw [B.eqn_map]
    refine hz' _ fun s hs => ?_
    rw [← B.eqn_map]
    exact B.eqn_of_mem (hP s hs) ν
  set gU : Matrix (Fin m) (Fin m) (MvPolynomial σ κ) := firstMatrix X
  set AU : Matrix (Fin N) (Fin N) (MvPolynomial σ κ) := secondMatrix X
  have hgU : ∀ {R : Type u} [CommRing R] [Algebra κ R] (c : σ → R),
      gU.map (aeval c) = firstMatrix c := fun c => by
    rw [firstMatrix_map]
    congr 1
    funext x
    exact aeval_X c x
  have hAU : ∀ {R : Type u} [CommRing R] [Algebra κ R] (c : σ → R),
      AU.map (aeval c) = secondMatrix c := fun c => by
    rw [secondMatrix_map]
    congr 1
    funext x
    exact aeval_X c x
  set gz : Matrix (Fin m) (Fin m) M := firstMatrix z
  -- `g_z` is lower unitriangular.
  have hgz : IsLowerUnitriangular gz := by
    refine ⟨fun a b h => ?_, fun a => ?_⟩
    · have hab : a < b := OrderDual.toDual_lt_toDual.mp h
      have := hz' (X (Sum.inl (a, b))) fun s hs => by
        rw [aeval_X]
        exact (hS s hs).1.apply_eq_zero hab
      rwa [aeval_X] at this
    · have := hz' (X (Sum.inl (a, a)) - 1) fun s hs => by
        rw [map_sub, aeval_X, map_one]
        exact sub_eq_zero.2 ((hS s hs).1.2 a)
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  -- `g_z` stabilises the span of `J` over `M`.
  have hstab : Stabilizes (algebraMap κ M) J₀ gz := by
    rw [stabilizes_iff]
    intro F hF
    rw [B.mem_spanMap_iff]
    have := heqn (linearSubst gU (MvPolynomial.map (algebraMap κ _) F)) fun s hs => by
      rw [map_linearSubst_map, hgU]
      exact (B.mem_iff _).2 ((B.mem_spanMap_iff _).1 (stabilizes_iff.1 (hS s hs).2.1 F hF))
    simpa only [map_linearSubst_map, hgU] using this
  have hinv := hstab.inv_of_finite hJ₀fin hgz
  have hmap : (spanMap (algebraMap κ M) J).map (linearSubst gz).toLinearMap =
      spanMap (algebraMap κ M) J := by
    rw [← spanMap_congr_span _ hJ₀]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun G hG => hstab G hG) fun G hG => ?_
    exact ⟨linearSubst gz⁻¹ G, hinv G hG, hgz.linearSubst_apply_inv G⟩
  have hbound := absVal_le_one_of_isWound p hJ hW hgz hmap
  -- The relation over `M`.
  have hrel : relPoly gz (secondMatrix z) Q i ∈
      Submodule.span M (MvPolynomial.map (algebraMap κ M) '' (Submodule.span κ J₀ : Set _)) := by
    rw [B.mem_span_iff]
    have := heqn (relPoly gU AU Q i) fun s hs => by
      rw [map_relPoly, hgU, hAU]
      exact (hS s hs).2.2 i
    simpa only [map_relPoly, hgU, hAU] using this
  -- The slice at `t^{-1}`.
  let ℓ := coeffNegOne (κ := κ)
  have hℓ : ∀ x : M, ℓ x = x.coeff (-1) := fun _ => rfl
  have hslice := sliceMap_mem (Submodule.fg_span hJ₀fin) ℓ hrel
  have h0 : sliceMap ℓ (linearSubst gz (MvPolynomial.map (algebraMap κ M) (Q i))) = 0 := by
    refine MvPolynomial.ext _ _ fun ν => ?_
    rw [coeff_sliceMap, hℓ]
    refine (coeff_neg_one_eq_zero ((Valuation.mem_integer_iff _ _).1 ?_)).trans (by simp)
    exact coeff_linearSubst_map_mem _ (fun a b => hbound a b)
      (fun c => absVal_algebraMap_le_one c) _ ν
  rw [relPoly, sliceMap_sub, h0, zero_sub, sliceMap_sum] at hslice
  rw [Finset.sum_congr rfl fun b _ => sliceMap_C_mul_map ℓ (secondMatrix z i b) (Q b)] at hslice
  simp only [hℓ] at hslice
  have hsum : ∑ b, ((secondMatrix z) i b).coeff (-1) • (Submodule.span κ J₀).mkQ (Q b) = 0 := by
    have h := (Submodule.Quotient.mk_eq_zero (Submodule.span κ J₀)).2 (neg_mem_iff.1 hslice)
    rw [← Submodule.mkQ_apply, map_sum] at h
    simpa only [map_smul] using h
  have := Fintype.linearIndependent_iff.1 hQ _ hsum l
  simp only [secondMatrix, hzt, HahnSeries.coeff_single_same] at this
  exact one_ne_zero this

end FiniteOrbits

section Field

variable {κ : Type*} [Field κ] {L : Type*} [CommRing L] [Algebra κ L] {m : ℕ}

/-- The relations of total degree at most `D` of a point `x` of `L^m`. -/
def relationsLE (x : Fin m → L) (D : ℕ) : Set (MvPolynomial (Fin m) κ) :=
  {F | F.totalDegree ≤ D ∧ aeval x F = 0}

/-- Evaluating `g F` at `x` is evaluating `F` at `g x`. -/
theorem aeval_linearSubst (x : Fin m → L) (g : Matrix (Fin m) (Fin m) κ)
    (F : MvPolynomial (Fin m) κ) :
    aeval x (linearSubst g F) = aeval (fun a => ∑ l, algebraMap κ L (g a l) * x l) F := by
  rw [linearSubst, comp_aeval_apply]
  refine congrArg (fun f => aeval f F) (funext fun a => ?_)
  simp [map_sum]

end Field

section FieldFiniteOrbits

variable {κ : Type u} [Field κ] [IsAlgClosed κ] {m N : ℕ}
  {L : Type*} [CommRing L] [Algebra κ L]

/-- **Finite orbits of wound stabilisers**, for automorphisms (part (b) of item F32). Let `κ` be
algebraically closed, `L` a `κ`-algebra, `x` a point of `L^m` whose relations `J` of total degree
at most `D` form a wound set, and `w_i = Q_i(x)` elements of `L` that are linearly independent
over `κ`, with `deg Q_i ≤ D`. Let `G` be a set of `κ`-algebra maps `σ : L → L` that act on `x` by
lower unitriangular matrices over `κ`, `σ (x a) = ∑_l g_al x_l`, and on `w` by matrices over
`κ`, `σ (w i) = ∑_l A_il w_l`. Then every orbit `G w_i` is finite. -/
theorem finite_orbit_of_isWound (p : ℕ) [Fact p.Prime] [CharP κ p] {x : Fin m → L}
    {D : ℕ} (hW : IsWound (relationsLE (κ := κ) x D)) {Q : Fin N → MvPolynomial (Fin m) κ}
    (hQD : ∀ i, (Q i).totalDegree ≤ D) (hw : LinearIndependent κ fun i => aeval x (Q i))
    {G : Set (L →ₐ[κ] L)}
    (hG : ∀ σ ∈ G, ∃ (g : Matrix (Fin m) (Fin m) κ) (A : Matrix (Fin N) (Fin N) κ),
      IsLowerUnitriangular g ∧ (∀ a, σ (x a) = ∑ l, algebraMap κ L (g a l) * x l) ∧
        ∀ i, σ (aeval x (Q i)) = ∑ l, algebraMap κ L (A i l) * aeval x (Q l))
    (i : Fin N) : ((fun σ => σ (aeval x (Q i))) '' G).Finite := by
  classical
  choose! g A hg hgx hA using hG
  set J := relationsLE (κ := κ) x D
  have hJ : BoundedTotalDegree J := ⟨D, fun F hF => hF.1⟩
  have hker : Submodule.span κ J ≤ LinearMap.ker (aeval x).toLinearMap :=
    Submodule.span_le.2 fun F hF => hF.2
  have hQ : LinearIndependent κ fun i => (Submodule.span κ J).mkQ (Q i) :=
    LinearIndependent.of_comp ((Submodule.span κ J).liftQ _ hker) hw
  -- The point `σ x` is `g x`.
  have hsub : ∀ σ ∈ G, ∀ F : MvPolynomial (Fin m) κ,
      aeval x (linearSubst (g σ) F) = σ (aeval x F) := by
    intro σ hσ F
    rw [aeval_linearSubst, comp_aeval_apply]
    exact congrArg (fun f => aeval f F) (funext fun a => (hgx σ hσ a).symm)
  have hdeg : ∀ (σ : L →ₐ[κ] L) (F : MvPolynomial (Fin m) κ), F.totalDegree ≤ D →
      linearSubst (g σ) F ∈ restrictTotalDegree (Fin m) κ D := fun σ F hF =>
    (mem_restrictTotalDegree _ _ _).2 ((totalDegree_linearSubst_le _ _).trans hF)
  set S := (fun σ => (g σ, A σ)) '' G
  have hS : ∀ s ∈ S, IsLowerUnitriangular s.1 ∧ Stabilizes (RingHom.id κ) J s.1 ∧
      ∀ i, linearSubst s.1 (Q i) - ∑ l, C (s.2 i l) * Q l ∈ Submodule.span κ J := by
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨hg σ hσ, stabilizes_iff.2 fun F hF => ?_, fun i => Submodule.subset_span ⟨?_, ?_⟩⟩
    · rw [map_id]
      refine Submodule.subset_span ⟨linearSubst (g σ) F, ⟨?_, ?_⟩, map_id _⟩
      · exact (mem_restrictTotalDegree _ _ _).1 (hdeg σ F hF.1)
      · rw [hsub σ hσ, hF.2, map_zero]
    · refine (mem_restrictTotalDegree _ _ _).1 (sub_mem (hdeg σ _ (hQD i)) (sum_mem fun l _ => ?_))
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).2 (hQD l))
    · simp only [map_sub, map_sum, map_mul, aeval_C, hsub σ hσ, hA σ hσ i, sub_self]
  have hfin := fun l => finite_image_of_isWound p hJ hW hQ hS i l
  refine ((Set.Finite.pi' hfin).image
    fun r : Fin N → κ => ∑ l, algebraMap κ L (r l) * aeval x (Q l)).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨fun l => A σ i l, fun l => ⟨(g σ, A σ), ⟨σ, hσ, rfl⟩, rfl⟩, (hA σ hσ i).symm⟩

end FieldFiniteOrbits

end Wound

end Singularity
