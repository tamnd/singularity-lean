/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.BaseBound
import Singularity.Flows.Proof.Wound.OrbitTransfer

/-!
# The generic transporter over a field with a finite `p`-basis

This file is the second part of item D3-a of the split of item F33 of the plan for the proof of Statement F (issue #1434): finite orbits of wound stabilisers over a field `k₁` with a finite `p`-basis. Let `κ ⊆ k₁` be algebraically closed, `J` a wound set of polynomials over `k₁`, and `S` an infinite family of points `s` over `κ` at which the matrix `a(s) / μ(s)` of values of rational functions over `k₁` is lower unitriangular and stabilizes the span of `J`.

The main result, `Singularity.Wound.exists_generic_transporter`, gives a generic point `z` of a subfamily, with coordinates in `κ((t^ℝ))` and one coordinate `t^{-1}`, such that `μ` does not vanish at the image `y` of `z` in `k₁((t^ℝ))` and the matrix `a(y) / μ(y)` has entries of absolute value at most `1`. The proof splits `μ` along elements of `k₁` linearly independent over `κ` to keep `μ(y) ≠ 0`, carries the identities of the family to `a(y) / μ(y)` through the transfer of `Proof/Wound/OrbitTransfer.lean`, so that this matrix is lower unitriangular and stabilizes the span of `J`, and concludes with the bound on wound transporters of `Proof/Wound/BaseBound.lean`.

The file also shows that the ring map `hahnMap f` of Hahn series commutes with evaluation of polynomials (`Singularity.Wound.aeval_hahnMap_map`, `Singularity.Wound.aeval_hahnMap`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

section HahnEval

variable {τ : Type*}

/-- The algebra map into Hahn series over `A` is the constant series of the algebra map into `A`. -/
theorem algebraMap_hahnSeries_eq_C {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (r : R) :
    algebraMap R (HahnSeries ℝ A) r = HahnSeries.C (algebraMap R A r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

/-- A tower of algebras `R → A → B` makes `B((t^ℝ))` a tower over `R → A`, for the algebra
structures used by polynomial evaluation. The instance is scoped to `Singularity.Wound`. -/
scoped instance isScalarTower_hahnSeries {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    @IsScalarTower R A (HahnSeries ℝ B) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := HahnSeries ℝ B) fun c => by
    rw [algebraMap_hahnSeries_eq_C, algebraMap_hahnSeries_eq_C (R := A),
      ← IsScalarTower.algebraMap_apply]

/-- Evaluating `f P` at the image of `w` under `hahnMap f` is the image of `P(w)`. -/
theorem aeval_hahnMap_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (w : τ → HahnSeries ℝ R) (P : MvPolynomial τ R) :
    aeval (fun q => hahnMap f (w q)) (map f P) = hahnMap f (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [map_C, aeval_C, aeval_C, algebraMap_hahnSeries_eq_C, algebraMap_hahnSeries_eq_C,
      Algebra.algebraMap_self, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
      hahnMap_C]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ, map_add]
  | mul_X P q hP => rw [map_mul, map_mul, map_mul, hP, map_X, aeval_X, aeval_X, map_mul]

/-- Evaluating a polynomial over `κ` at the image of `z` in Hahn series over `K₁` is the image of
its value at `z`. -/
theorem aeval_hahnMap {κ K₁ : Type*} [Field κ] [Field K₁] [Algebra κ K₁]
    (z : τ → HahnSeries ℝ κ) (f : MvPolynomial τ κ) :
    aeval (fun q => hahnMap (algebraMap κ K₁) (z q)) f = hahnMap (algebraMap κ K₁) (aeval z f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, algebraMap_hahnSeries_eq_C, algebraMap_hahnSeries_eq_C,
      Algebra.algebraMap_self, RingHom.id_apply, hahnMap_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | mul_X P q hP => rw [map_mul, map_mul, hP, aeval_X, aeval_X, map_mul]

end HahnEval

section RatMat

variable {τ K₁ : Type*} [Field K₁] {m : ℕ}

/-- The matrix `a(w) / μ(w)` of values of rational functions with denominator `μ`. -/
noncomputable def ratMat {R : Type*} [Field R] [Algebra K₁ R] (μ : MvPolynomial τ K₁)
    (a : Matrix (Fin m) (Fin m) (MvPolynomial τ K₁)) (w : τ → R) : Matrix (Fin m) (Fin m) R :=
  fun b l => aeval w (a b l) / aeval w μ

/-- The matrix of the variables `X (b, l)`. -/
noncomputable def varMat (m : ℕ) (K₁ : Type*) [Field K₁] :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) K₁) :=
  fun b l => X (b, l)

/-- Evaluating the matrix of variables at the entries of `M` gives `M`. -/
theorem varMat_map_aeval {R : Type*} [CommRing R] [Algebra K₁ R] (M : Matrix (Fin m) (Fin m) R) :
    (varMat m K₁).map (aeval fun q : Fin m × Fin m => M q.1 q.2) = M := by
  ext b l
  exact aeval_X _ (b, l)

end RatMat

section Transporter

variable {p : ℕ} [Fact p.Prime] {κ k₁ : Type*} [Field κ] [IsAlgClosed κ] [Field k₁] [CharP k₁ p]
  [Algebra κ k₁] {τ : Type*} [Finite τ] {j m : ℕ}

/-- **The generic transporter.** Let `u` be a finite `p`-basis of `k₁ ⊇ κ`, `J` a wound set of
polynomials of bounded total degree over `k₁`, and `S` a family of points over `κ` whose
coordinate `i₀` takes infinitely many values. Let `μ` and `a` be polynomials over `k₁` such that
at every point `s` of `S`, `μ(s) ≠ 0` and `a(s) / μ(s)` is lower unitriangular and stabilizes the
span of `J`. Then some subfamily `S'` has a generic point `z` over `κ((t^ℝ))` with `z_{i₀} = t^{-1}`
such that, at the image `y` of `z` in `k₁((t^ℝ))`, `μ(y) ≠ 0` and `a(y) / μ(y)` is lower
unitriangular with entries of absolute value at most `1`. -/
theorem exists_generic_transporter {u : Fin j → k₁} (hu : IsAbsolutePBasis p u)
    {J : Set (MvPolynomial (Fin m) k₁)} (hJ : BoundedTotalDegree J) (hW : IsWound J)
    {S : Set (τ → κ)} {i₀ : τ} (hS : ((fun s => s i₀) '' S).Infinite)
    {μ : MvPolynomial τ k₁} {a : Matrix (Fin m) (Fin m) (MvPolynomial τ k₁)}
    (hμ : ∀ s ∈ S, aeval (fun q => algebraMap κ k₁ (s q)) μ ≠ 0)
    (ha : ∀ s ∈ S, IsLowerUnitriangular (ratMat μ a fun q => algebraMap κ k₁ (s q)) ∧
      Stabilizes (RingHom.id k₁) J (ratMat μ a fun q => algebraMap κ k₁ (s q))) :
    ∃ S' ⊆ S, ∃ z : τ → HahnSeries ℝ κ, z i₀ = HahnSeries.single (-1) 1 ∧
      (∀ f : MvPolynomial τ κ, (∀ s ∈ S', eval s f = 0) → aeval z f = 0) ∧
      aeval (fun q => hahnMap (algebraMap κ k₁) (z q)) μ ≠ 0 ∧
      IsLowerUnitriangular (ratMat μ a fun q => hahnMap (algebraMap κ k₁) (z q)) ∧
      ∀ b l, Charts.absVal (ratMat μ a (fun q => hahnMap (algebraMap κ k₁) (z q)) b l) ≤ 1 := by
  classical
  -- Split `μ` along elements of `k₁` linearly independent over `κ`.
  obtain ⟨r, b, Q, hb, hμQ⟩ := exists_sum_C_mul_map (κ := κ) μ
  have hμs : ∀ s : τ → κ, aeval (fun q => algebraMap κ k₁ (s q)) μ =
      ∑ β, b β * algebraMap κ k₁ (eval s (Q β)) := by
    intro s
    rw [hμQ]
    simp only [map_sum, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      aeval_map_algebraMap]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Function.comp_def (algebraMap κ k₁) s, aeval_algebraMap_apply]
    rfl
  have hβ : ∀ s ∈ S, ∃ β, eval s (Q β) ≠ 0 := by
    intro s hs
    by_contra h
    simp only [not_exists, not_not] at h
    exact hμ s hs (by simp [hμs, h])
  -- Some `Q_β` vanishes nowhere on an infinite part of the family.
  set T : Fin r → Set (τ → κ) := fun β => {s | s ∈ S ∧ eval s (Q β) ≠ 0} with hT
  obtain ⟨β, hβinf⟩ : ∃ β, ((fun s => s i₀) '' T β).Infinite := by
    by_contra h
    simp only [not_exists, Set.not_infinite] at h
    refine hS ((Set.finite_iUnion h).subset ?_)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨β, hβ⟩ := hβ s hs
    exact Set.mem_iUnion.2 ⟨β, s, ⟨hs, hβ⟩, rfl⟩
  -- The generic point.
  have : IsAlgClosed (HahnSeries ℝ κ) := (Charts.isAlgClosed_model (κ := κ)).1
  obtain ⟨z, hzt, hzQ, hz⟩ := exists_generic_point_ne (M := HahnSeries ℝ κ)
    transcendental_single_neg_one hβinf (Q β) fun s hs => hs.2
  refine ⟨T β, fun s hs => hs.1, z, hzt, hz, ?_⟩
  set y : τ → HahnSeries ℝ k₁ := fun q => hahnMap (algebraMap κ k₁) (z q) with hy_def
  have hy : ∀ f : MvPolynomial τ κ, (∀ s ∈ T β, eval s f = 0) → aeval y f = 0 := fun f hf => by
    rw [hy_def, aeval_hahnMap, hz f hf, map_zero]
  have hμy : aeval y μ ≠ 0 := by
    have h : aeval y μ =
        ∑ β, HahnSeries.C (b β) * hahnMap (algebraMap κ k₁) (aeval z (Q β)) := by
      rw [hμQ]
      simp only [map_sum, map_mul, aeval_C, algebraMap_hahnSeries_apply]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [aeval_hahnMap_map]
    rw [h]
    exact sum_C_mul_hahnMap_ne_zero hb hzQ
  refine ⟨hμy, ?_⟩
  -- Identities in the entries of `a / μ` pass from the family to `y`.
  have htr : ∀ P : MvPolynomial (Fin m × Fin m) k₁,
      (∀ s ∈ T β, aeval (fun q => ratMat μ a (fun i => algebraMap κ k₁ (s i)) q.1 q.2) P = 0) →
      aeval (fun q => ratMat μ a y q.1 q.2) P = 0 := by
    intro P hP
    have h := aeval_div_eq_zero_of_forall (a := fun q : Fin m × Fin m => a q.1 q.2) hy
      (fun s hs => hμ s hs.1) hμy (rename Sum.inl P) fun s hs => by
        rw [aeval_rename, Sum.elim_comp_inl]
        exact hP s hs
    rw [aeval_rename, Sum.elim_comp_inl] at h
    exact h
  set Az := ratMat μ a y with hAz_def
  -- `a(y) / μ(y)` is lower unitriangular.
  have hAz : IsLowerUnitriangular Az := by
    refine ⟨fun b' l h => ?_, fun b' => ?_⟩
    · have hbl : b' < l := OrderDual.toDual_lt_toDual.mp h
      have := htr (X (b', l)) fun s hs => by
        rw [aeval_X]
        exact (ha s hs.1).1.apply_eq_zero hbl
      rwa [aeval_X] at this
    · have := htr (X (b', b') - 1) fun s hs => by
        rw [map_sub, aeval_X, map_one]
        exact sub_eq_zero.2 ((ha s hs.1).1.2 b')
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  -- `a(y) / μ(y)` stabilizes the span of `J`.
  obtain ⟨J₀, hJ₀fin, hJ₀⟩ := Submodule.fg_def.1 hJ.span_fg
  obtain ⟨NB⟩ := exists_normalBasis (Submodule.fg_span hJ₀fin)
  have hstab : Stabilizes (algebraMap k₁ (HahnSeries ℝ k₁)) J₀ Az := by
    rw [stabilizes_iff]
    intro F hF
    rw [NB.mem_spanMap_iff]
    intro ν
    have key := htr (NB.eqn _ ν (linearSubst (varMat m k₁) (map (algebraMap k₁ _) F))) fun s hs => by
      have hs2 : Stabilizes (algebraMap k₁ k₁) J₀
          (ratMat μ a fun q => algebraMap κ k₁ (s q)) := by
        rw [Algebra.algebraMap_self]
        exact (stabilizes_congr_span hJ₀).2 (ha s hs.1).2
      rw [← NB.eqn_map, map_linearSubst_map, varMat_map_aeval]
      exact (NB.mem_spanMap_iff _).1 (stabilizes_iff.1 hs2 F hF) ν
    rw [← NB.eqn_map, map_linearSubst_map, varMat_map_aeval] at key
    exact key
  have hinv := hstab.inv_of_finite hJ₀fin hAz
  have hmap : (spanMap (algebraMap k₁ (HahnSeries ℝ k₁)) J).map (linearSubst Az).toLinearMap =
      spanMap (algebraMap k₁ (HahnSeries ℝ k₁)) J := by
    rw [← spanMap_congr_span _ hJ₀]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun G hG => hstab G hG) fun G hG => ?_
    exact ⟨linearSubst Az⁻¹ G, hinv G hG, hAz.linearSubst_apply_inv G⟩
  exact ⟨hAz, fun b' l => absVal_le_one_of_isWound_pBasis hu hJ hW hAz hmap b' l⟩

end Transporter

end Wound

end Singularity
