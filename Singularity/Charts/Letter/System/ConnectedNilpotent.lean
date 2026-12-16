/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.CommutatorConnected
import Singularity.Algebra.Dimension.NilpotentExponent
import Singularity.Charts.Letter.System.FixingPair
import Singularity.Charts.Letter.System.FlatFact

/-!
# Connected subgroups of equivariant permutations are nilpotent

Block B3.2b of round R1 of Statement C (issue #1435), item T-4. Let `P` be a point over `k` whose
values have all their coefficients in `κ₀`, and let the automorphisms of `κ` over `κ₀` act on the
equivariant permutations of the graded classes over `k` of `P` through the coefficient action.
Every connected subgroup `H` for this action is nilpotent.

For a finite set `T` generating `K` over `k`, adding the elements of `T` one at a time costs one
step of the series `H ↦ ⟨h ^ p⟩ ⊔ ⁅H, H⁆` each. At each step the current subgroup is connected, so
it is the orbit subgroup of a generic element over a flat `A`. Fact 3 of the move system, for that
flat, gives a radius below which every shift of the next value of `P` is made by a fixing pair,
and the coefficient automorphisms fixing `A` move the generic element's pair by at most that
radius. After `T` is used up the iterate is trivial, so `H` is solvable of exponent a power of
`p`, hence nilpotent by the connected-subgroup results.

## Main results

* `Letter.conj_mem_fixingPair`: conjugating a fixing pair by an automorphism fixing `P`.
* `Letter.exists_radius_fixingPair`: the radius for one more value of `P`.
* `Letter.isNilpotent_of_isConnectedSubgroup`: connected subgroups are nilpotent.
* `Letter.isNilpotent_of_isConnectedSubgroup_of_injective`: the same for a group embedded in the
  equivariant permutations.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Pointwise HahnSeries Singularity.Dimension

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {P : pointsOver K}

theorem stabAut_apply_inv_apply (g : stabOver K P) (x : Ω) :
    stabAut P g (stabAut P g⁻¹ x) = x := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

/-- Two series with the same coefficients below `δ` differ by at most `|t^δ|`. -/
theorem absVal_sub_le_of_coeff_eq_of_lt {f g : Ω} {δ : ℝ}
    (h : ∀ γ < δ, f.coeff γ = g.coeff γ) : absVal (f - g) ≤ absVal (single δ (1 : κ)) := by
  refine absVal_le_iff.2 ?_
  rw [orderTop_single one_ne_zero]
  by_cases h0 : f - g = 0
  · rw [h0, orderTop_zero]
    exact le_top
  rw [← order_eq_orderTop_of_ne_zero h0, WithTop.coe_le_coe]
  by_contra hlt
  exact h0 (coeff_order_eq_zero.1 (by rw [coeff_sub, h _ (not_le.1 hlt), sub_self]))

/-- The displacement of `τ` by `y * y'⁻¹` is the distance between `y⁻¹ τ` and `y'⁻¹ τ`. -/
theorem absVal_stabAut_mul_inv_sub {y y' : stabOver K P} {τ u u' : Ω}
    (hu : stabAut P y⁻¹ τ = u) (hu' : stabAut P y'⁻¹ τ = u') :
    absVal (stabAut P (y * y'⁻¹) τ - τ) = absVal (u' - u) := by
  rw [map_mul, AlgEquiv.mul_apply, hu', ← stabAut_apply_inv_apply y τ, hu, ← map_sub,
    absVal_stabAut_apply]

/-! ### Conjugating fixing pairs -/

/-- The pair `(c • γ, c g c⁻¹)` conjugate to `(γ, g)` by `c`. -/
def conjPair (c : stabOver K P) (x : equivariantPermsOver K P × stabOver K P) :
    equivariantPermsOver K P × stabOver K P :=
  (c • x.1, c * x.2 * c⁻¹)

/-- **Conjugation.** Conjugating a fixing pair by an automorphism fixing every value of `P` gives a
fixing pair. -/
theorem conj_mem_fixingPair {T : Set K} {x : equivariantPermsOver K P × stabOver K P}
    (hx : x ∈ fixingPair P T) {c : stabOver K P} (hc : ∀ f, stabAut P c (P.1 f) = P.1 f) :
    conjPair c x ∈ fixingPair P T := by
  obtain ⟨h1, h2, h3⟩ := mem_fixingPair.1 hx
  have hc' : ∀ f, stabAut P c⁻¹ (P.1 f) = P.1 f := fun f => stabAut_inv_apply_eq (hc f)
  refine mem_fixingPair.2 ⟨Gp_normal.conj_mem _ h1 (c : isometricAut k κ), ?_, fun u hu => ?_⟩
  · change conjPermOver c x.1.1 ((c * x.2 * c⁻¹) • basePt P) = basePt P
    rw [mul_smul, mul_smul, smul_basePt_of_fix hc', conjPermOver_apply, inv_smul_smul, h2,
      smul_basePt_of_fix hc]
  · change stabAut P (c * x.2 * c⁻¹) (P.1 u) = P.1 u
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc', h3 u hu, hc]

/-! ### Graded-trivial automorphisms from Fact 3 -/

variable (P) in
/-- A graded-trivial ring automorphism of `Ω` fixing the image of `k`, as an element of `Gp` in
the stabilizer of the grade of `P`. -/
def gradedStabOf (ρ : Ω ≃+* Ω) (hρ : ρ ∈ gradedTrivial)
    (hk : ∀ c : k, ρ (algebraMap k Ω c) = algebraMap k Ω c) : stabOver K P :=
  ⟨⟨AlgEquiv.ofRingEquiv hk, gradedTrivial_le_isometryGroup hρ⟩, Gp_le_stabOver P hρ⟩

theorem gradedStabOf_mem_Gp {ρ : Ω ≃+* Ω} (hρ : ρ ∈ gradedTrivial)
    (hk : ∀ c : k, ρ (algebraMap k Ω c) = algebraMap k Ω c) :
    ((gradedStabOf P ρ hρ hk : stabOver K P) : isometricAut k κ) ∈ Gp k κ :=
  hρ

theorem stabAut_gradedStabOf {ρ : Ω ≃+* Ω} (hρ : ρ ∈ gradedTrivial)
    (hk : ∀ c : k, ρ (algebraMap k Ω c) = algebraMap k Ω c) (x : Ω) :
    stabAut P (gradedStabOf P ρ hρ hk) x = ρ x :=
  rfl

variable {κ₀ : IntermediateField k κ}

/-- A flat of the algebraic matroid over `κ₀` contains `κ₀`. -/
theorem coe_mem_of_isFlat {A : Set κ} (hA : (AlgebraicIndependent.matroid κ₀ κ).IsFlat A)
    (z : κ₀) : (z : κ) ∈ A := by
  rw [← hA.closure, ← coe_closureField]
  exact (closureField κ₀ A).algebraMap_mem z

/-! ### The radius -/

/-- **The radius.** Let the values of `P` have their coefficients in `κ₀`, let `A` be a flat over
`κ₀` and `x` a fixing pair for `T`. Some `s` has two properties. Every shift of `P t` by less than
`s` is made by a fixing pair `(1, h)` for `T`. For automorphisms `σ, σ'` of `κ` over `κ₀` fixing
`A`, the quotient of the conjugates of `x` by their coefficient actions is a fixing pair moving
`P t` by at most `s`. -/
theorem exists_radius_fixingPair (hM : GradedMoveFixingFlat κ₀)
    (hP : ∀ f : K, ∀ r, (P.1 f).coeff r ∈ κ₀)
    {A : Set κ} (hA : (AlgebraicIndependent.matroid κ₀ κ).IsFlat A) {T : Set K} (t : K)
    {x : equivariantPermsOver K P × stabOver K P} (hx : x ∈ fixingPair P T) :
    ∃ s : ℝ≥0, (∀ e : Ω, absVal e < s →
      ∃ h : stabOver K P, (1, h) ∈ fixingPair P T ∧ stabAut P h (P.1 t) = P.1 t + e) ∧
      ∀ σ σ' : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → (∀ a ∈ A, σ' a = a) →
        conjPair (coeffAutRestrict K κ₀ hP σ) x * (conjPair (coeffAutRestrict K κ₀ hP σ') x)⁻¹ ∈
          boundedPair P T (P.1 t) s := by
  set c := coeffAutRestrict K κ₀ hP
  have hfixP : ∀ σ : κ ≃ₐ[κ₀] κ, ∀ f, stabAut P (c σ) (P.1 f) = P.1 f :=
    fun σ f => coeffAutRestrict_fix hP σ f
  obtain ⟨b, hb⟩ : ∃ b, stabAut P x.2⁻¹ (P.1 t) = b := ⟨_, rfl⟩
  have e : ∀ τ : κ ≃ₐ[κ₀] κ,
      stabAut P (c τ * x.2 * (c τ)⁻¹)⁻¹ (P.1 t) = coeffEquiv τ.toRingEquiv b := fun τ => by
    simp only [mul_inv_rev, inv_inv, map_mul, AlgEquiv.mul_apply]
    rw [stabAut_inv_apply_eq (hfixP τ t), hb]
    rfl
  have bound : ∀ s : ℝ≥0, (∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) →
      absVal (coeffEquiv σ.toRingEquiv b - b) ≤ s) → ∀ σ σ' : κ ≃ₐ[κ₀] κ,
      (∀ a ∈ A, σ a = a) → (∀ a ∈ A, σ' a = a) →
      conjPair (c σ) x * (conjPair (c σ') x)⁻¹ ∈ boundedPair P T (P.1 t) s := by
    intro s hs σ σ' hσ hσ'
    refine mem_boundedPair.2 ⟨mul_mem (conj_mem_fixingPair hx (hfixP σ))
      (inv_mem (conj_mem_fixingPair hx (hfixP σ'))), ?_⟩
    change absVal (stabAut P ((c σ * x.2 * (c σ)⁻¹) * (c σ' * x.2 * (c σ')⁻¹)⁻¹) (P.1 t) -
      P.1 t) ≤ s
    rw [absVal_stabAut_mul_inv_sub (e σ) (e σ'), ← sub_sub_sub_cancel_right _ _ b]
    exact (absVal.map_sub _ _).trans (max_le (hs σ' hσ') (hs σ hσ))
  have hκ := coe_mem_of_isFlat hA
  by_cases hall : ∀ δ, b.coeff δ ∈ A
  · refine ⟨0, fun e he => absurd he (by simp), bound 0 fun σ hσ => ?_⟩
    have : coeffEquiv σ.toRingEquiv b = b := by
      ext δ
      rw [coeffEquiv_coeff]
      exact hσ _ (hall δ)
    rw [this, sub_self, map_zero]
  push Not at hall
  have h0A : (0 : κ) ∈ A := by simpa using hκ 0
  have hwf : {δ | b.coeff δ ∉ A}.IsWF :=
    b.isPWO_support.isWF.mono fun δ hδ h0 => hδ (by rw [h0]; exact h0A)
  have hmin := hwf.min_mem hall
  have hbelow : ∀ δ < hwf.min hall, b.coeff δ ∈ A := fun δ hδ =>
    of_not_not fun h => hwf.not_lt_min hall h hδ
  refine ⟨absVal (single (hwf.min hall) (1 : κ)), fun e he => ?_, bound _ fun σ hσ =>
    absVal_sub_le_of_coeff_eq_of_lt fun δ hδ => by
      rw [coeffEquiv_coeff]; exact hσ _ (hbelow δ hδ)⟩
  obtain ⟨ρ, hρ, hρb, hfix⟩ := hM A hA b (b + stabAut P x.2⁻¹ e) _ hmin hbelow fun δ hδ =>
    coeff_eq_of_absVal_sub_lt (by rwa [add_sub_cancel_left, absVal_stabAut_apply]) hδ
  have hk : ∀ c : k, ρ (algebraMap k Ω c) = algebraMap k Ω c :=
    fun c => hfix _ fun δ => hκ ⟨_, coeff_algebraMap_mem κ₀ c δ⟩
  have hρP : ∀ f, ρ (P.1 f) = P.1 f := fun f => hfix _ fun δ => hκ ⟨_, hP f δ⟩
  set r := gradedStabOf P ρ hρ hk
  have h6 : ((1 : equivariantPermsOver K P), r) ∈ fixingPair P T := by
    refine mem_fixingPair.2 ⟨gradedStabOf_mem_Gp hρ hk, ?_, fun u _ => hρP u⟩
    change (1 : equivariantPermsOver K P).1 (r • basePt P) = basePt P
    rw [smul_basePt_of_fix hρP]
    rfl
  refine ⟨x.2 * r * x.2⁻¹, ?_, ?_⟩
  · convert mul_mem (mul_mem hx h6) (inv_mem hx) using 1
    exact Prod.ext (by simp) rfl
  · rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hb, stabAut_gradedStabOf,
      hρb, map_add, stabAut_apply_inv_apply, ← hb, stabAut_apply_inv_apply]

/-! ### Connected subgroups are nilpotent -/

/-- The image of the subgroup generated by the `p`-th powers and the commutators of `H` lies in
the same subgroup for the image of `H`. -/
theorem map_powSupCommutator_le {G G': Type*} [Group G] [Group G'] (f : G →* G') (p : ℕ)
    (H : Subgroup G) : (powSupCommutator p H).map f ≤ powSupCommutator p (H.map f) := by
  rw [powSupCommutator, powSupCommutator, Subgroup.map_sup, MonoidHom.map_closure,
    Subgroup.map_commutator]
  refine sup_le_sup_right (Subgroup.closure_mono ?_) _
  rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
  exact ⟨⟨f h, Subgroup.mem_map_of_mem f h.2⟩, (map_pow f _ p).symm⟩

variable (κ₀) in
/-- **Connected subgroups are nilpotent, for a group embedded in the equivariant permutations.**
Let `κ` be algebraically closed of characteristic `p` with `trdeg_k κ > ℵ₀`, let the values of
`P` have their coefficients in `κ₀`, and let `K` be generated over `k` by a finite set. Let the
automorphisms of `κ` over `κ₀` act on a group `G` with supports of bounded rank, and let `φ`
embed `G` in the equivariant permutations, carrying this action to the coefficient action. Every
connected subgroup of `G` is nilpotent. -/
theorem isNilpotent_of_isConnectedSubgroup_of_injective {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ) (hP : ∀ f : K, ∀ r, (P.1 f).coeff r ∈ κ₀)
    {T : Finset K} (hT : IntermediateField.adjoin k (T : Set K) = ⊤)
    {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[κ₀] κ) G]
    (φ : G →* equivariantPermsOver K P) (hφ : Function.Injective φ)
    (hact : ∀ (σ : κ ≃ₐ[κ₀] κ) (γ : G), φ (σ • γ) = coeffAutRestrict K κ₀ hP σ • φ γ) {n : ℕ}
    (hG : IsHomogeneousAction (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ))
    (hF : HasBoundedSupport (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) G n)
    {H : Subgroup G}
    (hH : IsConnectedSubgroup (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) H) :
    Group.IsNilpotent H := by
  classical
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have hM : GradedMoveFixingFlat κ₀ := gradedMoveFixingFlat_of_aleph0_lt (p := p) h0 κ₀
  have hconn : ∀ m, IsConnectedSubgroup (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ)
      ((powSupCommutator p)^[m] H) := by
    intro m
    induction m with
    | zero => exact hH
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact isConnectedSubgroup_closure_pow_sup_commutator hG hF ih p
  have key : ∀ S : Finset K, ((powSupCommutator p)^[S.card] H).map φ ≤
      (fixingPair P (S : Set K)).map (MonoidHom.fst _ _) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.coe_empty, map_fst_fixingPair_empty h0 P]; exact le_top
    | insert t S ht ih =>
      rw [Finset.card_insert_of_notMem ht, Function.iterate_succ_apply', Finset.coe_insert]
      obtain ⟨B, g, hB, hg⟩ := hconn S.card
      obtain ⟨y, hy⟩ := exists_isGenericOver_orbitSubgroup hG hF hB hB subset_rfl g
      have hyH : orbitSubgroup (κ ≃ₐ[κ₀] κ) B y = (powSupCommutator p)^[S.card] H := by
        rw [hg]
        exact hy.orbitSubgroup_eq hG hF hB hB subset_rfl
      obtain ⟨x, hx, hxy⟩ := ih (Subgroup.mem_map_of_mem φ (by rw [hg]; exact hy.1))
      obtain ⟨s, hE, hbd⟩ := exists_radius_fixingPair hM hP hB.1 t hx
      refine (map_powSupCommutator_le φ p _).trans (powSupCommutator_le_fixingPair_insert hE ?_)
      rw [← hyH, Subgroup.map_le_iff_le_comap]
      refine orbitSubgroup_le fun z hz z' hz' => ?_
      obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 hz
      obtain ⟨σ', hσ', rfl⟩ := mem_typeOrbit_iff.1 hz'
      rw [Subgroup.mem_comap]
      refine ⟨_, hbd σ σ' (fun a ha => (mem_fixingSubgroup_iff _).1 hσ a ha)
        (fun a ha => (mem_fixingSubgroup_iff _).1 hσ' a ha), ?_⟩
      rw [map_mul φ, map_inv φ, hact σ, hact σ', ← hxy]
      rfl
  have hbot : (powSupCommutator p)^[T.card] H = ⊥ := by
    refine le_bot_iff.1 fun z hz => ?_
    have := (key T).trans_eq (map_fst_fixingPair_eq_bot h0 hT) (Subgroup.mem_map_of_mem φ hz)
    exact (Subgroup.mem_bot).2 (hφ ((Subgroup.mem_bot.1 this).trans (map_one φ).symm))
  obtain ⟨hsol, hexp⟩ := isSolvable_and_pow_eq_one_of_iterate_eq_bot p T.card H hbot
  exact isNilpotent_of_pow_eq_one hG hF hH Fact.out hexp

variable (κ₀) in
/-- **Connected subgroups are nilpotent.** Let `κ` be algebraically closed of characteristic `p`
with `trdeg_k κ > ℵ₀`, let the values of `P` have their coefficients in `κ₀`, and let `K` be
generated over `k` by a finite set. For the action of the automorphisms of `κ` over `κ₀` on the
equivariant permutations through the coefficient action, every connected subgroup is
nilpotent. -/
theorem isNilpotent_of_isConnectedSubgroup {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (hP : ∀ f : K, ∀ r, (P.1 f).coeff r ∈ κ₀) {T : Finset K}
    (hT : IntermediateField.adjoin k (T : Set K) = ⊤)
    [MulDistribMulAction (κ ≃ₐ[κ₀] κ) (equivariantPermsOver K P)]
    (hact : ∀ (σ : κ ≃ₐ[κ₀] κ) (γ : equivariantPermsOver K P),
      σ • γ = coeffAutRestrict K κ₀ hP σ • γ) {n : ℕ}
    (hG : IsHomogeneousAction (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ))
    (hF : HasBoundedSupport (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ)
      (equivariantPermsOver K P) n)
    {H : Subgroup (equivariantPermsOver K P)}
    (hH : IsConnectedSubgroup (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) H) :
    Group.IsNilpotent H :=
  isNilpotent_of_isConnectedSubgroup_of_injective κ₀ h0 hP hT (MonoidHom.id _)
    Function.injective_id hact hG hF hH

end

end Singularity.Charts.Letter
