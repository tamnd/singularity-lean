/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.ClosureMembership
import Singularity.Charts.Letter.Additive.Ore

/-!
# Parametrizing a connected vector subgroup of dimension at most one

Statement C, issue #1435 (R1 block B3.3). Let `κ` be algebraically closed of characteristic `p`
and of infinite rank over `L`, let `S` be a set of finite rank, and let `F` be the field of the
elements fixed by the automorphisms that fix `S`. A connected subgroup `C` of the vector group
`Multiplicative (ι → κ)` that these automorphisms keep has, below its dimension, nonzero
characters vanishing on it with coefficients in `F`. If `C` has dimension at most one and a
coordinate `i₀` maps `C` onto `κ`, then `C` is the set of vectors `(Q l (t))_l` for one vector
`Q` of p-polynomials over `F` with `Q i₀ ≠ 0`.

For each `l` a character vanishing on the coordinates `i₀` and `l` of `C` gives `a(z i₀) = b(z l)`
on `C` with `b ≠ 0`. The Ore condition gives one nonzero `u` with `a l ∘ u = b l ∘ Q l` for all `l`.
Then `C` and the range of `t ↦ (Q l (t))_l` each lie in finitely many cosets of the other, since
the vectors `z` with `b l (z l) = 0` for all `l` are finitely many, and both are connected.

* `exists_pow_eq_of_mem_fixedField`: the fixed field has the `p`-th roots of its elements.
* `exists_characterEval_eq_zero_fixedField`: characters over `F` vanishing on coordinates of `C`.
* `exists_param_of_surjective_coord` and `exists_param_option_of_surjective_none`: the
  parametrization, with the surjective coordinate any index or the index `none` of `Option ι`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w w'

section Param

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] (p : ℕ)
  [hp : Fact p.Prime] [CharP κ p] {ι : Type w} [Fintype ι]

/-- In characteristic `p`, the field of the elements fixed by the automorphisms fixing `S` has
the `p`-th roots of its elements. -/
theorem exists_pow_eq_of_mem_fixedField (S : Set κ) :
    ∀ x ∈ (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S)).toSubfield,
      ∃ y ∈ (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S)).toSubfield,
        y ^ p = x := by
  have : ExpChar κ p := .prime hp.out
  refine exists_pow_eq_of_pow_mem p fun x hx => ?_
  refine (IntermediateField.mem_toSubfield _ _).2
    ((IntermediateField.mem_fixedField_iff _ _).2 fun τ hτ => frobenius_inj κ p ?_)
  rw [frobenius_def, frobenius_def, ← map_pow]
  exact (IntermediateField.mem_fixedField_iff _ _).1 ((IntermediateField.mem_toSubfield _ _).1 hx)
    τ hτ

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
include hinf

/-- For a connected subgroup `C` kept by the automorphisms fixing a set `S` of finite rank, and
coordinates `e j` numbering more than the dimension of `C`, some nonzero character over the field
fixed by those automorphisms vanishes on these coordinates of `C`. -/
theorem exists_characterEval_eq_zero_fixedField {C : Subgroup (Multiplicative (ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) {S : Set κ}
    (hS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hCS : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, τ • c ∈ C) {σ : Type w'} [Fintype σ]
    (e : σ → ι) (hd : dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C < Fintype.card σ) :
    ∃ χ : σ → κ[X], χ ≠ 0 ∧
      (∀ j, CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S) : Set κ)
        (χ j)) ∧ ∀ c ∈ C, characterEval p χ (fun j => Multiplicative.toAdd c (e j)) = 0 := by
  classical
  have : ExpChar κ p := .prime hp.out
  have : ExpChar L p := (algebraMap L κ).expChar (algebraMap L κ).injective p
  let f : Multiplicative (ι → κ) →* Multiplicative (σ → κ) :=
    { toFun := fun z => Multiplicative.ofAdd fun j => Multiplicative.toAdd z (e j)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ x, f (τ • x) = τ • f x := fun _ _ _ => rfl
  obtain ⟨χ, hχ, h0, hc⟩ := exists_ne_zero_pow_mem_adjoin p _
    (map_mem_charAnnihilator_image p f hf hCS) (charAnnihilator_image_ne_bot p hinf hC hS f hf hd)
  exact ⟨χ, h0, fun j k => SetLike.mem_coe.2 ((IntermediateField.mem_fixedField_iff _ _).2
    ((forall_fixingSubgroup_apply_eq_iff p).2 (hc j k))), fun c hc' => hχ _ ⟨c, hc', rfl⟩⟩

/-- A connected subgroup `C` of dimension at most one, kept by the automorphisms fixing a set `S`
of finite rank, on which the coordinate `i₀` is onto, is the set of vectors `(Q l (t))_l` for a
vector `Q` of p-polynomials over the field fixed by those automorphisms, with `Q i₀ ≠ 0`. -/
theorem exists_param_of_surjective_coord {C : Subgroup (Multiplicative (ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hd : dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C ≤ 1) {S : Set κ}
    (hS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hCS : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, τ • c ∈ C) (i₀ : ι)
    (onto : ∀ t, ∃ c ∈ C, Multiplicative.toAdd c i₀ = t) :
    ∃ Q : ι → κ[X], Q i₀ ≠ 0 ∧
      (∀ l, CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S) : Set κ)
        (Q l)) ∧ ∀ z, z ∈ C ↔ ∃ t, ∀ l, Multiplicative.toAdd z l = additivePolyEval p (Q l) t := by
  classical
  set F := IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S) with hFdef
  have key : ∀ l, ∃ a b : κ[X], CoeffsMem (F.toSubfield : Set κ) a ∧
      CoeffsMem (F.toSubfield : Set κ) b ∧ b ≠ 0 ∧ (∀ c ∈ C, additivePolyEval p a
        (Multiplicative.toAdd c i₀) = additivePolyEval p b (Multiplicative.toAdd c l)) ∧
      (l = i₀ → a = 1 ∧ b = 1) := by
    intro l
    by_cases hl : l = i₀
    · exact ⟨1, 1, coeffsMem_one _, coeffsMem_one _, one_ne_zero, fun c _ => by rw [hl],
        fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨χ, h0, hχF, hχ⟩ := exists_characterEval_eq_zero_fixedField p hinf hC hS hCS
      (fun j : Bool => cond j l i₀)
      (hd.trans_lt (by rw [Fintype.card_bool]; exact_mod_cast one_lt_two))
    simp only [characterEval, Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at hχ
    have hb : χ true ≠ 0 := fun h => h0 (by
      have hfalse : χ false = 0 := eq_zero_of_forall_additivePolyEval_eq_zero p fun t => by
        obtain ⟨c, hc, rfl⟩ := onto t
        simpa [h, additivePolyEval_zero_left] using hχ c hc
      funext j
      cases j
      exacts [hfalse, h])
    refine ⟨-χ false, χ true, by simpa using (coeffsMem_zero F.toSubfield).sub (hχF false),
      hχF true, hb, fun c hc => ?_, fun h => absurd h hl⟩
    rw [additivePolyEval_neg_left]
    linear_combination -(hχ c hc)
  choose a b ha hb hb0 hab h1 using key
  obtain ⟨u, Q, -, hQ, hu0, e⟩ := exists_additiveComp_eq_additiveComp_finite p
    (exists_pow_eq_of_mem_fixedField p S) ha hb hb0
  have hQ0 : Q i₀ = u := additivePolyEval_ext p fun x => by
    have := congrArg (fun q => additivePolyEval p q x) (e i₀)
    simpa [(h1 i₀ rfl).1, (h1 i₀ rfl).2, additivePolyEval_additiveComp, additivePolyEval_one]
      using this.symm
  let f : Multiplicative (Unit → κ) →* Multiplicative (ι → κ) :=
    additivePolyMatrixHom p fun l _ => Q l
  have hf : ∀ t l, Multiplicative.toAdd (f t) l =
      additivePolyEval p (Q l) (Multiplicative.toAdd t ()) := fun t l => by
    simp [f, characterEval]
  have hfs : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ x, f (τ • x) = τ • f x := fun τ hτ x =>
    additivePolyMatrixHom_smul p (B := (F : Set κ)) (fun l _ => hQ l)
      ((mem_fixingSubgroup_iff _).2 fun y hy =>
        (IntermediateField.mem_fixedField_iff _ _).1 hy τ hτ) x
  set T : Set (Multiplicative (ι → κ)) :=
    {z | ∀ l, additivePolyEval p (b l) (Multiplicative.toAdd z l) = 0} with hTdef
  have hT : T.Finite :=
    (Set.Finite.pi' fun l => finite_setOf_additivePolyEval_eq p (hb0 l) 0).preimage
      Multiplicative.toAdd.injective.injOn
  have hk : ∀ c ∈ C, ∀ t, Multiplicative.toAdd c i₀ = Multiplicative.toAdd (f t) i₀ → ∀ l,
      additivePolyEval p (b l) (Multiplicative.toAdd c l) =
        additivePolyEval p (b l) (Multiplicative.toAdd (f t) l) := fun c hc t h l => by
    rw [← hab l c hc, h, hf, hf, hQ0, ← additivePolyEval_additiveComp, e,
      additivePolyEval_additiveComp]
  have hG := isHomogeneousAction_algebraicMatroid hinf
  have e1 : C ≤ f.range := by
    refine le_of_finite_cosets_cover hG hasBoundedSupport_pi hC hS ?_ hT fun c hc => ?_
    · rintro τ hτ _ ⟨x, rfl⟩
      exact ⟨τ • x, hfs τ hτ x⟩
    obtain ⟨t, ht⟩ := additivePolyEval_surjective p hu0 (Multiplicative.toAdd c i₀)
    refine ⟨f (Multiplicative.ofAdd fun _ => t), ⟨_, rfl⟩, _, ?_, (mul_inv_cancel_left _ c).symm⟩
    rw [hTdef, Set.mem_ofPred_eq]
    intro l
    have := hk c hc (Multiplicative.ofAdd fun _ => t) (by rw [hf, hQ0]; exact ht.symm) l
    simp only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, additivePolyEval_add_right,
      additivePolyEval_neg_right, this, neg_add_cancel]
  have e2 : f.range ≤ C := by
    refine le_of_finite_cosets_cover hG hasBoundedSupport_pi
      (isConnectedSubgroup_range_additivePolyMatrixHom p hinf _) hS hCS hT ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc, h⟩ := onto (Multiplicative.toAdd (f t) i₀)
    refine ⟨c, hc, _, ?_, (mul_inv_cancel_left c _).symm⟩
    rw [hTdef, Set.mem_ofPred_eq]
    intro l
    simp only [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, additivePolyEval_add_right,
      additivePolyEval_neg_right, hk c hc t h l, neg_add_cancel]
  refine ⟨Q, by rw [hQ0]; exact hu0, hQ, fun z => ⟨fun hz => ?_, fun ⟨t, ht⟩ =>
    e2 ⟨Multiplicative.ofAdd fun _ => t, multiplicativePi_ext fun l => (hf _ l).trans (ht l).symm⟩⟩⟩
  obtain ⟨t, rfl⟩ := e1 hz
  exact ⟨Multiplicative.toAdd t (), fun l => hf t l⟩

/-- The parametrization with the surjective coordinate the index `none` of `Option ι`: the
subgroup is the set of vectors with coordinate `P (t)` at `none` and `Q l (t)` at `some l`. -/
theorem exists_param_option_of_surjective_none {C : Subgroup (Multiplicative (Option ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hd : dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C ≤ 1) {S : Set κ}
    (hS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hCS : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, τ • c ∈ C)
    (onto : ∀ t, ∃ c ∈ C, Multiplicative.toAdd c none = t) :
    ∃ (P : κ[X]) (Q : ι → κ[X]), P ≠ 0 ∧
      CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S) : Set κ) P ∧
      (∀ l, CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S) : Set κ)
        (Q l)) ∧ ∀ z, z ∈ C ↔ ∃ t, Multiplicative.toAdd z none = additivePolyEval p P t ∧
          ∀ l, Multiplicative.toAdd z (some l) = additivePolyEval p (Q l) t := by
  obtain ⟨Q, h0, h1, h2⟩ := exists_param_of_surjective_coord p hinf hC hd hS hCS none onto
  exact ⟨Q none, fun l => Q (some l), h0, h1 _, fun l => h1 _, fun z => by
    simp only [h2, Option.forall]⟩

end Param

end Singularity.Charts.Letter
