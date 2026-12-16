/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussChoice
import Singularity.Control.MonomialCompare
import Singularity.Frames.WallDescent

/-!
# The parameter weights at the centre lie in `H_y`: the assembly of (G)

This file assembles (G) of the plan for P2 (item PC.5c.2 of issue #1432): under clause 2, the
weight `d_k` of every free parameter `z_k` of a homogeneous chart at the centre lies in the group
`H_y` of weights of homogeneous units, which is (W0). It puts together (G.1)
(`LogChart.exists_map_mono_eq`), (G.3a) (`LogChart.isLeadingInjective_of_taylorGaussSeminorm_eq`)
and (G.3b) (`LogChart.exists_map_mono_eq_unit_mul`) with Step 3 of the paper proof of (G).

## The proof

Let `φ : A → B` be a local map with `P_B ⊆ √(P_A B)` and equal Gauss points, and `ι : B → D_y` a
ring map under which the monomials of `A` become homogeneous fractions `κ_a t^{deg a}`. By (G.1),
`φ(x^a) = ε_a y^{h(a)}`, and by (G.3a) `φ` satisfies the comparison condition. Take a positive form
`ℓ` on `Q_B`; since `Q_A` generates `ℤ^{r_A}`, the form `ℓ ∘ h` is `μ ⬝ ·` for some `μ ∈ ℤ^{r_A}`,
positive on `Q_A ∖ 0` (`exists_dotProduct_eq_of_closure_eq_top`). For `z = z_k`, write
`z φ(g) = φ(f)` with leading parts of `f` and `g` along `μ` whose monomials have weights differing
by `d_k`. (G.3b) gives `φ(x^a) = u φ(x^b)` for a unit `u` of `B`, with `deg a = deg b + d_k`. In
`D_y` this reads `κ_a t^{deg a} = ι(u) κ_b t^{deg b}`, and a homogeneous fraction that is a unit
times another has its weight difference in `H_y` (`WallQuotient.sub_mem_unitDegrees`), by the
expansion lemma `WallQuotient.exists_expansion` used in both directions.

## Main results

* `Singularity.WallQuotient.sub_mem_unitDegrees`: if `κ t^d = u κ' t^{d'}` in `D_y` for a graded
  `D`, a unit `u` and `κ ≠ 0`, then `d - d' ∈ H_y`.
* `Singularity.WallQuotient.mem_unitDegrees_of_map`: (G) at ring level, for any `z ∉ I_{Q_B}`.
* `Singularity.WallQuotient.HomChart.dz_mem_unitDegrees`: (W0) for a homogeneous chart of `D_y`.
* `Singularity.GaussChoice.dz_mem_unitDegrees`: (G) for two choices of data `c₁, c₂` of the Gauss
  points at `w`, along a map `φ` of the local rings at the centres. The hypotheses `hφ` and
  `hgauss` have the form of the stalk map of Proposition 9.3.8(a) and of the comparison of the
  Gauss seminorms from Proposition 9.3.8(b), (G.3c) of the plan.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing LaurentPolynomial

universe u

namespace Singularity

/-- An additive map on a submonoid `Q` of `ℤ^r` that generates `ℤ^r` is the restriction of a linear
form `μ ⬝ ·`. -/
theorem exists_dotProduct_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (ψ : Q →+ ℤ) :
    ∃ μ : Fin r → ℤ, ∀ a : Q, μ ⬝ᵥ (a : Fin r → ℤ) = ψ a := by
  classical
  have hd : ∀ x : Fin r → ℤ, ∃ a b : Q, x = (a : Fin r → ℤ) - b := fun x => by
    obtain ⟨a, ha, b, hb, h⟩ :=
      WallQuotient.exists_sub_of_mem_closure Q (hQ ▸ AddSubgroup.mem_top x)
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
  choose a b hab using hd
  have hwd : ∀ a b a' b' : Q, (a : Fin r → ℤ) - b = a' - b' → ψ a - ψ b = ψ a' - ψ b' := by
    intro a b a' b' h
    have e : a + b' = a' + b := Subtype.ext (by
      rw [AddSubmonoid.coe_add, AddSubmonoid.coe_add]
      exact sub_eq_sub_iff_add_eq_add.mp h)
    have := congrArg ψ e
    rw [map_add, map_add] at this
    linarith
  let Ψ : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun x => ψ (a x) - ψ (b x)
      map_zero' := by
        show ψ (a 0) - ψ (b 0) = 0
        rw [hwd (a 0) (b 0) 0 0 (by simp [← hab]), sub_self]
      map_add' := fun x y => by
        show ψ (a (x + y)) - ψ (b (x + y)) = ψ (a x) - ψ (b x) + (ψ (a y) - ψ (b y))
        rw [hwd (a (x + y)) (b (x + y)) (a x + a y) (b x + b y) (by
          rw [← hab, AddSubmonoid.coe_add, AddSubmonoid.coe_add]
          linear_combination hab x + hab y), map_add, map_add]
        ring }
  have hΨ : ∀ x, Ψ x = (fun i => Ψ (Pi.single i 1)) ⬝ᵥ x := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Pi.single i (x i) : Fin r → ℤ) = x i • Pi.single i 1 := by
      ext j
      rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [hs, map_zsmul, smul_eq_mul, mul_comm]
  refine ⟨fun i => Ψ (Pi.single i 1), fun q => ?_⟩
  rw [← hΨ]
  show ψ (a q) - ψ (b q) = ψ q
  rw [hwd (a q) (b q) q 0 (by simp [← hab]), map_zero, sub_zero]

namespace WallQuotient

section Unit

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

/-- A fraction `κ t^d` with `κ ≠ 0` is nonzero in `D_y`. -/
theorem frac_ne_zero {κ : F} {d : ℤ} (h : IsFrac D y κ d) (hκ : κ ≠ 0) : frac D y κ d ≠ 0 :=
  fun h0 => hκ (frac_injective h (isFrac_of_mem (by simp)) (h0.trans (frac_zero d).symm))

/-- If `κ t^d = u κ' t^{d'}` in `D_y` for a graded `D` and a unit `u`, then `κ = κ' m` with
`m t^{d - d'}` a fraction. -/
theorem exists_isFrac_of_eq_unit_mul (hD : IsGraded D) {κ κ' : F} {d d' : ℤ}
    (h : IsFrac D y κ d) (h' : IsFrac D y κ' d') {u : (Localization.AtPrime y)ˣ}
    (hu : frac D y κ d = u * frac D y κ' d') : ∃ m : F, IsFrac D y m (d - d') ∧ κ = κ' * m := by
  classical
  obtain ⟨S, m, hm, hκ⟩ := exists_expansion hD (fun _ : Unit => κ') (fun _ => d') (fun _ => h') h
    (by
      rw [hu]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(), rfl⟩))
  by_cases hS : () ∈ S
  · refine ⟨m (), hm (), ?_⟩
    rw [hκ, show S = {()} from Finset.eq_singleton_iff_unique_mem.mpr ⟨hS, fun x _ => rfl⟩,
      Finset.sum_singleton]
  · refine ⟨0, isFrac_of_mem (by simp), ?_⟩
    rw [hκ, show S = ∅ from Finset.eq_empty_of_forall_notMem fun x hx => hS (by cases x; exact hx),
      Finset.sum_empty, mul_zero]

/-- **Homogeneous units.** If `κ t^d = u κ' t^{d'}` in `D_y` for a graded `D`, a unit `u` and
`κ ≠ 0`, then `d - d' ∈ H_y`: expanding each side in the other gives `κ = κ' m` and `κ' = κ m'`
with `m t^{d - d'}` and `m' t^{d' - d}` fractions, and `m m' = 1`. -/
theorem sub_mem_unitDegrees (hD : IsGraded D) {κ κ' : F} {d d' : ℤ} (h : IsFrac D y κ d)
    (h' : IsFrac D y κ' d') (hκ : κ ≠ 0) {u : (Localization.AtPrime y)ˣ}
    (hu : frac D y κ d = u * frac D y κ' d') : d - d' ∈ unitDegrees D y := by
  obtain ⟨m, hm, rfl⟩ := exists_isFrac_of_eq_unit_mul hD h h' hu
  obtain ⟨m', hm', hκ'⟩ := exists_isFrac_of_eq_unit_mul hD h' h (u := u⁻¹)
    (by rw [hu, ← mul_assoc, Units.inv_mul, one_mul])
  have hmm : m * m' = 1 :=
    mul_left_cancel₀ (left_ne_zero_of_mul hκ) (by rw [mul_one, ← mul_assoc]; exact hκ'.symm)
  exact mem_unitDegrees.mpr ⟨m, left_ne_zero_of_mul_eq_one hmm, hm,
    hm'.of_eq (eq_inv_of_mul_eq_one_right hmm) (neg_sub d d').symm⟩

end Unit

section Assembly

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
  {A B : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing B] {P_A : Ideal A} {P_B : Ideal B} {p : ℕ} [Fact p.Prime]

/-- **(G) at ring level.** Let `φ : A → B` be a local map of Noetherian local rings of
characteristic `p` with log charts, `P_B ⊆ √(P_A B)`, and equal Gauss points `η_B ∘ φ = η_A` of
seminorms `v_A, v_B ≤ 1` (the hypotheses of (G.1) and (G.3a)). Let `ι : B → D_y` be an injective
ring map, for a graded `D`, under which the monomials of `A` are homogeneous fractions
`κ_a t^{deg a}`. Let `z ∉ I_{Q_B}` and suppose that for every positive form `μ` on `Q_A` there are
`f, g` with `z φ(g) = φ(f)` and leading parts `∑_{a ∈ S} x^a c_a` of `f` and `∑_{b ∈ T} x^b d_b` of
`g` along `μ` with `deg a = deg b + e`. Then `e ∈ H_y`. -/
theorem mem_unitDegrees_of_map (hD : IsGraded D) (hp : (p : A) = 0) (C_A : LogChart A P_A)
    (C_B : LogChart B P_B) (φ : A →+* B) [IsLocalHom φ] (hP : P_B ≤ (P_A.map φ).radical)
    {sA : ℕ} {bA : Fin sA → A}
    {τA : A →+* MvPowerSeries (Fin C_A.rank ⊕ Fin C_A.dim ⊕ Fin sA) A}
    (hτA : IsLogTaylorMap C_A bA τA) (hL : C_A.HasLogLifting p bA)
    (hbA : ∃ _ : ExpChar (ResidueField A) p, IsAbsolutePBasis p (fun m => residue A (bA m)))
    {sB : ℕ} {bB : Fin sB → B}
    {τB : B →+* MvPowerSeries (Fin C_B.rank ⊕ Fin C_B.dim ⊕ Fin sB) B}
    (hτB : IsLogTaylorMap C_B bB τB) {vA : MulRingSeminorm A} {vB : MulRingSeminorm B}
    (hvA : ∀ f, vA f ≤ 1) (hvB : ∀ g, vB g ≤ 1) (hvA0 : ∀ a, 0 < vA (C_A.mono a))
    (hvB1 : ∀ g ∈ maximalIdeal B, vB g < 1)
    (hη : ∀ f, taylorGaussSeminorm vB τB hvB hτB.constantCoeff_eq (φ f) =
      taylorGaussSeminorm vA τA hvA hτA.constantCoeff_eq f)
    (ι : B →+* Localization.AtPrime y) (hι : Function.Injective ι)
    {κ : C_A.monoid → F} {deg : C_A.monoid → ℤ} (hκ : ∀ a, IsFrac D y (κ a) (deg a))
    (hιφ : ∀ a, ι (φ (C_A.mono a)) = frac D y (κ a) (deg a))
    {z : B} (hz : z ∉ C_B.boundaryIdeal) {e : ℤ}
    (hlead : ∀ μ : Fin C_A.rank → ℤ,
      (∀ a : C_A.monoid, a ≠ 0 → 0 < μ ⬝ᵥ (a : Fin C_A.rank → ℤ)) →
      ∃ (f g : A) (s t : ℤ) (S T : Finset C_A.monoid) (c d : C_A.monoid → A),
        z * φ g = φ f ∧
        (∀ a ∈ S, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = s) ∧
        f - ∑ a ∈ S, C_A.mono a * c a ∈ C_A.formIdeal μ (s + 1) ∧
        f ∉ C_A.formIdeal μ (s + 1) ∧
        (∀ b ∈ T, μ ⬝ᵥ (b : Fin C_A.rank → ℤ) = t) ∧
        g - ∑ b ∈ T, C_A.mono b * d b ∈ C_A.formIdeal μ (t + 1) ∧
        g ∉ C_A.formIdeal μ (t + 1) ∧
        ∀ a ∈ S, ∀ b ∈ T, deg a = deg b + e) :
    e ∈ unitDegrees D y := by
  classical
  have hpB : (p : B) = 0 := by rw [← map_natCast φ p, hp, map_zero]
  obtain ⟨h, ε, hφ, hh⟩ := LogChart.exists_map_mono_eq hpB C_A C_B φ hP
  have hInj := LogChart.isLeadingInjective_of_taylorGaussSeminorm_eq hp hφ hh hτA hL hbA hτB hvA
    hvB hvA0 hvB1 hη
  obtain ⟨ℓ, hℓ⟩ := C_B.exists_pos_dotProduct
  obtain ⟨μ, hμ⟩ := exists_dotProduct_eq_of_closure_eq_top C_A.isToric.closure_eq_top
    { toFun := fun a => ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ)
      map_zero' := by
        simp only [map_zero, ZeroMemClass.coe_zero, dotProduct_zero]
      map_add' := fun a b => by simp only [map_add, AddSubmonoid.coe_add, dotProduct_add] }
  have hμ' : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ) := hμ
  have hμpos : ∀ a : C_A.monoid, a ≠ 0 → 0 < μ ⬝ᵥ (a : Fin C_A.rank → ℤ) := fun a ha => by
    rw [hμ' a]
    exact hℓ _ (h a).2 fun h0 => hh a ha (Subtype.ext h0)
  obtain ⟨f, g, s, t, S, T, c, d, hfg, hS, hfS, hf, hT, hgT, hg, hdeg⟩ := hlead μ hμpos
  obtain ⟨a, ha, b, hb, -, u, hu⟩ :=
    LogChart.exists_map_mono_eq_unit_mul hp hφ hh hInj hμ' hℓ hz hfg hS hfS hf hT hgT hg
  obtain ⟨v, hv⟩ := u.isUnit.map ι
  have hu' : frac D y (κ a) (deg a) = v * frac D y (κ b) (deg b) := by
    rw [hv, ← hιφ, ← hιφ, hu, map_mul]
  have hκa : κ a ≠ 0 := fun h0 => by
    have h1 : ι (φ (C_A.mono a)) = 0 := by rw [hιφ, h0, frac_zero]
    rw [hφ, map_mul] at h1
    exact (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero (C_B.mono_mem (h a)))
      ((IsUnit.mul_right_eq_zero ((ε a).isUnit.map ι)).mp h1)
  have key := sub_mem_unitDegrees hD (hκ a) (hκ b) hκa hu'
  rwa [hdeg a ha b hb, add_sub_cancel_left] at key

/-- **(W0) from (G).** For a homogeneous chart `Ch` of `D_y`, a graded `D`, and `φ : A → D_y` as in
`WallQuotient.mem_unitDegrees_of_map`, if each parameter `z_k = ζ_k t^{d_k}` satisfies
`z_k φ(g) = φ(f)` with leading parts of weights differing by `d_k` along every positive form, then
every `d_k` lies in `H_y`. -/
theorem HomChart.dz_mem_unitDegrees {F : Type u} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D}
    [y.IsPrime] [IsNoetherianRing (Localization.AtPrime y)] {π : Ideal (Localization.AtPrime y)}
    (Ch : HomChart D y π) (hD : IsGraded D) (hp : (p : A) = 0) (C_A : LogChart A P_A)
    (φ : A →+* Localization.AtPrime y) [IsLocalHom φ] (hP : π ≤ (P_A.map φ).radical)
    {sA : ℕ} {bA : Fin sA → A}
    {τA : A →+* MvPowerSeries (Fin C_A.rank ⊕ Fin C_A.dim ⊕ Fin sA) A}
    (hτA : IsLogTaylorMap C_A bA τA) (hL : C_A.HasLogLifting p bA)
    (hbA : ∃ _ : ExpChar (ResidueField A) p, IsAbsolutePBasis p (fun m => residue A (bA m)))
    {sB : ℕ} {bB : Fin sB → Localization.AtPrime y}
    {τB : Localization.AtPrime y →+*
      MvPowerSeries (Fin Ch.chart.rank ⊕ Fin Ch.chart.dim ⊕ Fin sB) (Localization.AtPrime y)}
    (hτB : IsLogTaylorMap Ch.chart bB τB) {vA : MulRingSeminorm A}
    {vB : MulRingSeminorm (Localization.AtPrime y)}
    (hvA : ∀ f, vA f ≤ 1) (hvB : ∀ g, vB g ≤ 1) (hvA0 : ∀ a, 0 < vA (C_A.mono a))
    (hvB1 : ∀ g ∈ maximalIdeal (Localization.AtPrime y), vB g < 1)
    (hη : ∀ f, taylorGaussSeminorm vB τB hvB hτB.constantCoeff_eq (φ f) =
      taylorGaussSeminorm vA τA hvA hτA.constantCoeff_eq f)
    {κ : C_A.monoid → F} {deg : C_A.monoid → ℤ} (hκ : ∀ a, IsFrac D y (κ a) (deg a))
    (hφκ : ∀ a, φ (C_A.mono a) = frac D y (κ a) (deg a))
    (hlead : ∀ (k : Fin Ch.chart.dim) (μ : Fin C_A.rank → ℤ),
      (∀ a : C_A.monoid, a ≠ 0 → 0 < μ ⬝ᵥ (a : Fin C_A.rank → ℤ)) →
      ∃ (f g : A) (s t : ℤ) (S T : Finset C_A.monoid) (c d : C_A.monoid → A),
        Ch.chart.param k * φ g = φ f ∧
        (∀ a ∈ S, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = s) ∧
        f - ∑ a ∈ S, C_A.mono a * c a ∈ C_A.formIdeal μ (s + 1) ∧
        f ∉ C_A.formIdeal μ (s + 1) ∧
        (∀ b ∈ T, μ ⬝ᵥ (b : Fin C_A.rank → ℤ) = t) ∧
        g - ∑ b ∈ T, C_A.mono b * d b ∈ C_A.formIdeal μ (t + 1) ∧
        g ∉ C_A.formIdeal μ (t + 1) ∧
        ∀ a ∈ S, ∀ b ∈ T, deg a = deg b + Ch.dz k) :
    ∀ k, Ch.dz k ∈ unitDegrees D y := fun k =>
  mem_unitDegrees_of_map hD hp C_A Ch.chart φ hP hτA hL hbA hτB hvA hvB hvA0 hvB1 hη
    (RingHom.id _) Function.injective_id hκ hφκ (Ch.chart.param_notMem_boundaryIdeal k)
    (hlead k)

end Assembly

end WallQuotient

namespace GaussChoice

open AlgebraicGeometry WallQuotient

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {π I₁ I₂ : X.IdealSheafData} {w : BethPoint X}

/-- **(G) for the Gauss points.** Let `c₁` and `c₂` be choices of data for `I₁` and `I₂` at `w`, on
`Y` with centre `y` and on `Z` with centre `x`, and `φ : O_{Z,x} → O_{Y,y}` a local map with
`J O_{Y,y} = (J O_{Z,x}) O_{Y,y}` for every ideal sheaf `J` and `η_{c₁} ∘ φ = η_{c₂}`. In Step 3 of
the paper proof, `φ` is the stalk map of the local factorization of Proposition 9.3.8(a), and the
equality of the Gauss seminorms comes from Proposition 9.3.8(b); both are (G.3c) of the plan, and
`hφ` and `hgauss` have the form of its statements. Let `c₂` have the lifting property, its point
be nonzero on the monomials, and `ι : O_{Y,y} → D_y` be an injective map into the local ring of a
graded `D` under which the monomials of the chart of `c₂` are homogeneous fractions
`κ_a t^{deg a}`. If every parameter `z_k` of the chart of `c₁` satisfies `z_k φ(g) = φ(f)` with
leading parts of weights differing by `d_k` along every positive form, then every `d_k` lies in
`H_y`. -/
theorem dz_mem_unitDegrees (hp : ∀ x : X, (p : X.presheaf.stalk x) = 0)
    (c₁ : GaussChoice p π I₁ w) (c₂ : GaussChoice p π I₂ w)
    (φ : c₂.Y.presheaf.stalk c₂.point.centre →+* c₁.Y.presheaf.stalk c₁.point.centre)
    (hφ : IsLocalHom φ ∧ Function.Injective φ ∧ ∀ J : X.IdealSheafData,
      pullbackIdealAt c₁.f J c₁.point.centre = (pullbackIdealAt c₂.f J c₂.point.centre).map φ)
    (hgauss : ∀ g, c₁.gaussSeminorm (φ g) = c₂.gaussSeminorm g)
    (hL : c₂.chart.HasLogLifting p c₂.b)
    (hv0 : ∀ a, 0 < c₂.point.seminorm (c₂.chart.mono a))
    {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime] (hD : IsGraded D)
    (ι : c₁.Y.presheaf.stalk c₁.point.centre →+* Localization.AtPrime y)
    (hι : Function.Injective ι)
    {κ : c₂.chart.monoid → F} {deg : c₂.chart.monoid → ℤ} (hκ : ∀ a, IsFrac D y (κ a) (deg a))
    (hιφ : ∀ a, ι (φ (c₂.chart.mono a)) = frac D y (κ a) (deg a))
    (dz : Fin c₁.chart.dim → ℤ)
    (hlead : ∀ (k : Fin c₁.chart.dim) (μ : Fin c₂.chart.rank → ℤ),
      (∀ a : c₂.chart.monoid, a ≠ 0 → 0 < μ ⬝ᵥ (a : Fin c₂.chart.rank → ℤ)) →
      ∃ (f g : c₂.Y.presheaf.stalk c₂.point.centre) (s t : ℤ) (S T : Finset c₂.chart.monoid)
        (c d : c₂.chart.monoid → c₂.Y.presheaf.stalk c₂.point.centre),
        c₁.chart.param k * φ g = φ f ∧
        (∀ a ∈ S, μ ⬝ᵥ (a : Fin c₂.chart.rank → ℤ) = s) ∧
        f - ∑ a ∈ S, c₂.chart.mono a * c a ∈ c₂.chart.formIdeal μ (s + 1) ∧
        f ∉ c₂.chart.formIdeal μ (s + 1) ∧
        (∀ b ∈ T, μ ⬝ᵥ (b : Fin c₂.chart.rank → ℤ) = t) ∧
        g - ∑ b ∈ T, c₂.chart.mono b * d b ∈ c₂.chart.formIdeal μ (t + 1) ∧
        g ∉ c₂.chart.formIdeal μ (t + 1) ∧
        ∀ a ∈ S, ∀ b ∈ T, deg a = deg b + dz k) :
    ∀ k, dz k ∈ unitDegrees D y := fun k => by
  have := c₁.isNormalizedBlowup.isLocallyNoetherian
  have := c₂.isNormalizedBlowup.isLocallyNoetherian
  have := hφ.1
  have hp₂ : (p : c₂.Y.presheaf.stalk c₂.point.centre) = 0 := by
    rw [← map_natCast (c₂.f.stalkMap c₂.point.centre).hom, hp, map_zero]
  exact mem_unitDegrees_of_map hD hp₂ c₂.chart c₁.chart φ ((hφ.2.2 π).le.trans Ideal.le_radical)
    c₂.isLogTaylorMap hL c₂.isAbsolutePBasis c₁.isLogTaylorMap c₂.point.le_one c₁.point.le_one
    hv0 c₁.point.lt_one hgauss ι hι hκ hιφ (c₁.chart.param_notMem_boundaryIdeal k) (hlead k)

end GaussChoice

end Singularity
