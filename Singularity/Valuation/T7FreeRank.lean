/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The free rank of a value group (Target T7)

Test file.
-/

open Module Cardinal TensorProduct

universe u v

namespace Singularity

namespace T7FreeRank

section Defs

variable (Γ : Type*) [AddCommGroup Γ]

/-- **Definition 11.51.1, the free rank** (Volume 9 of the handbook). The free rank `h(Γ)` of an abelian group `Γ` is the rank of the group `Hom(Γ, ℤ)`. Lemma 11.51.2, part 1 (`free_finite_dual`), shows that `Hom(Γ, ℤ)` is free of finite rank when `Γ` is torsion-free of finite rational rank. -/
noncomputable def freeRank : ℕ :=
  finrank ℤ (Dual ℤ Γ)

/-- **Definition 11.51.1, the number `ρ(Γ)`** (Volume 9 of the handbook). This is `dim_{𝔽_p} Γ/pΓ`. In Lean the quotient `Γ/pΓ` is the tensor product `𝔽_p ⊗ Γ` (`tmul_eq_zero_iff`). -/
noncomputable def pRank (p : ℕ) : ℕ :=
  finrank (ZMod p) (ZMod p ⊗[ℤ] Γ)

/-- The group `Γ` is `n`-divisible: `Γ = nΓ`. -/
def IsDivisibleBy (n : ℕ) : Prop :=
  ∀ x : Γ, ∃ y : Γ, (n : ℤ) • y = x

end Defs

section Dual

variable {Γ : Type*} [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

theorem smul_eq_zero_of_ne {n : ℤ} (hn : n ≠ 0) {x : Γ} (h : n • x = 0) : x = 0 :=
  (smul_eq_zero_iff_right hn).mp h

omit [Module.IsTorsionFree ℤ Γ] in
/-- A homomorphism to `ℤ` that is zero on a set `s` of `Γ` is zero on each element of `Γ` that has a nonzero multiple in the span of `s`. -/
theorem dual_eq_zero_of_smul_mem {s : Set Γ} {φ : Dual ℤ Γ} (hφ : ∀ x ∈ s, φ x = 0) {x : Γ}
    {a : ℤ} (ha : a ≠ 0) (hx : a • x ∈ Submodule.span ℤ s) : φ x = 0 := by
  have h1 : Submodule.span ℤ s ≤ LinearMap.ker φ := Submodule.span_le.mpr hφ
  have h2 := h1 hx
  rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left ha

omit [Module.IsTorsionFree ℤ Γ] in
/-- **Lemma 11.51.2, part 1, the restriction** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank. For a maximal linearly independent family `s` of `Γ`, the restriction `Hom(Γ, ℤ) → ℤ^s` is injective, and `s` has at most `rank Γ` elements. -/
theorem exists_dual_injective (hΓ : Module.rank ℤ Γ < ℵ₀) :
    ∃ (s : Finset Γ) (f : Dual ℤ Γ →ₗ[ℤ] (s → ℤ)), Function.Injective f ∧
      s.card ≤ finrank ℤ Γ := by
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn ℤ (id : Γ → Γ)
  have hli : LinearIndependent ℤ (fun x : s => (x : Γ)) := hs
  have hcard : #s ≤ Module.rank ℤ Γ := hli.cardinal_le_rank
  have hfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard.trans_lt hΓ)
  set t := hfin.toFinset
  have hts : (t : Set Γ) = s := hfin.coe_toFinset
  refine ⟨t, LinearMap.pi fun i : t => Dual.eval ℤ Γ (i : Γ), ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun φ hφ => LinearMap.ext fun x => ?_
    have h0 : ∀ y ∈ s, φ y = 0 := fun y hy => by
      have := congrFun hφ ⟨y, by rw [← Finset.mem_coe, hts]; exact hy⟩
      simpa using this
    by_cases hx : x ∈ s
    · simpa using h0 x hx
    · obtain ⟨a, ha, hax⟩ := hmax x hx
      rw [Set.image_id] at hax
      simpa using dual_eq_zero_of_smul_mem h0 ha hax
  · have h1 : (#s : Cardinal) = (t.card : Cardinal) := by
      rw [← hts]
      exact Cardinal.mk_coe_finset
    have h2 : Module.rank ℤ Γ = (finrank ℤ Γ : Cardinal) :=
      (Cardinal.cast_toNat_of_lt_aleph0 hΓ).symm
    rw [h1, h2] at hcard
    exact_mod_cast hcard

omit [Module.IsTorsionFree ℤ Γ] in
/-- **Lemma 11.51.2, part 1** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank `n`. Then `Hom(Γ, ℤ)` is free of finite rank `h(Γ) ≤ n`. -/
theorem free_finite_dual (hΓ : Module.rank ℤ Γ < ℵ₀) :
    Module.Free ℤ (Dual ℤ Γ) ∧ Module.Finite ℤ (Dual ℤ Γ) ∧ freeRank Γ ≤ finrank ℤ Γ := by
  obtain ⟨s, f, hf, hs⟩ := exists_dual_injective hΓ
  have hfin : Module.Finite ℤ (Dual ℤ Γ) := Module.Finite.of_injective f hf
  have htf : Module.IsTorsionFree ℤ (Dual ℤ Γ) := hf.moduleIsTorsionFree f (map_smul f)
  refine ⟨inferInstance, hfin, ?_⟩
  calc freeRank Γ ≤ finrank ℤ (s → ℤ) := LinearMap.finrank_le_finrank_of_injective hf
    _ = s.card := by simp
    _ ≤ finrank ℤ Γ := hs

omit [Module.IsTorsionFree ℤ Γ] in
theorem free_dual (hΓ : Module.rank ℤ Γ < ℵ₀) : Module.Free ℤ (Dual ℤ Γ) :=
  (free_finite_dual hΓ).1

omit [Module.IsTorsionFree ℤ Γ] in
theorem finite_dual (hΓ : Module.rank ℤ Γ < ℵ₀) : Module.Finite ℤ (Dual ℤ Γ) :=
  (free_finite_dual hΓ).2.1

omit [Module.IsTorsionFree ℤ Γ] in
theorem freeRank_le_finrank (hΓ : Module.rank ℤ Γ < ℵ₀) : freeRank Γ ≤ finrank ℤ Γ :=
  (free_finite_dual hΓ).2.2

end Dual

section Sum

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The free rank is a property of the group: isomorphic groups have the same free rank. -/
theorem freeRank_congr (e : A ≃ₗ[ℤ] B) : freeRank A = freeRank B :=
  (e.dualMap.finrank_eq).symm

/-- `h(ℤ^s) = s`. -/
@[simp]
theorem freeRank_pi (s : ℕ) : freeRank (Fin s → ℤ) = s := by
  rw [freeRank, Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin s)).dualBasis, Fintype.card_fin]

/-- The free rank is additive over a direct sum, when both duals are free of finite rank. -/
theorem freeRank_prod_of_dual [Module.Free ℤ (Dual ℤ A)] [Module.Finite ℤ (Dual ℤ A)]
    [Module.Free ℤ (Dual ℤ B)] [Module.Finite ℤ (Dual ℤ B)] :
    freeRank (A × B) = freeRank A + freeRank B := by
  rw [freeRank, ← (Module.dualProdDualEquivDual ℤ A B).finrank_eq, Module.finrank_prod]
  rfl

/-- **Lemma 11.51.2, part 3, for `h`** (Volume 9 of the handbook). For torsion-free groups `A` and `B` of finite rational rank, `h(A ⊕ B) = h(A) + h(B)`. -/
theorem freeRank_prod [Module.IsTorsionFree ℤ A] [Module.IsTorsionFree ℤ B]
    (hA : Module.rank ℤ A < ℵ₀) (hB : Module.rank ℤ B < ℵ₀) :
    freeRank (A × B) = freeRank A + freeRank B := by
  have := free_dual hA
  have := finite_dual hA
  have := free_dual hB
  have := finite_dual hB
  exact freeRank_prod_of_dual

/-- **Lemma 11.51.2, part 3, for `h`** (Volume 9 of the handbook). `h(A ⊕ ℤ^s) = h(A) + s` for each torsion-free group `A` of finite rational rank. -/
theorem freeRank_prod_pi [Module.IsTorsionFree ℤ A] (hA : Module.rank ℤ A < ℵ₀) (s : ℕ) :
    freeRank (A × (Fin s → ℤ)) = freeRank A + s := by
  rw [freeRank_prod hA (by simp), freeRank_pi]

theorem rank_prod_lt {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.rank ℤ A < ℵ₀) (hB : Module.rank ℤ B < ℵ₀) :
    Module.rank ℤ (A × B) < ℵ₀ := by
  let e : B ≃ₗ[ℤ] LinearMap.ker (LinearMap.fst ℤ A B) :=
    (LinearEquiv.ofInjective _ LinearMap.inr_injective).trans
      (LinearEquiv.ofEq _ _ (LinearMap.ker_fst ℤ A B).symm)
  have h1 := LinearMap.lift_rank_eq_of_surjective (f := LinearMap.fst ℤ A B)
    LinearMap.fst_surjective
  have h3 : Module.rank ℤ (LinearMap.ker (LinearMap.fst ℤ A B)) < ℵ₀ := by
    have h := e.lift_rank_eq
    have h' : Cardinal.lift.{max u v} (Module.rank ℤ B) < ℵ₀ := Cardinal.lift_lt_aleph0.mpr hB
    rw [h] at h'
    exact Cardinal.lift_lt_aleph0.mp h'
  have h4 : Cardinal.lift.{u} (Module.rank ℤ (A × B)) < ℵ₀ := by
    rw [h1]
    exact Cardinal.add_lt_aleph0 (Cardinal.lift_lt_aleph0.mpr hA) (Cardinal.lift_lt_aleph0.mpr h3)
  exact Cardinal.lift_lt_aleph0.mp h4

/-- A group with an injective map to a torsion-free group of finite rational rank is torsion-free of finite rational rank. -/
theorem of_injective [Module.IsTorsionFree ℤ B] (hB : Module.rank ℤ B < ℵ₀) (f : A →ₗ[ℤ] B)
    (hf : Function.Injective f) : Module.IsTorsionFree ℤ A ∧ Module.rank ℤ A < ℵ₀ :=
  ⟨hf.moduleIsTorsionFree f (map_smul f), Cardinal.lift_lt_aleph0.mp
    ((LinearMap.lift_rank_le_of_injective f hf).trans_lt (Cardinal.lift_lt_aleph0.mpr hB))⟩

end Sum

section Split

variable {Γ : Type u} [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

/-- **Lemma 11.51.2, part 1, the largest free summand** (Volume 9 of the handbook). If `Γ ≅ A ⊕ ℤ^s`, then `s ≤ h(Γ)`. -/
theorem le_freeRank_of_equiv (hΓ : Module.rank ℤ Γ < ℵ₀) {A : Type*} [AddCommGroup A] {s : ℕ}
    (e : Γ ≃ₗ[ℤ] A × (Fin s → ℤ)) : s ≤ freeRank Γ := by
  obtain ⟨_, hA⟩ := of_injective hΓ (e.symm.toLinearMap ∘ₗ LinearMap.inl ℤ A (Fin s → ℤ))
    (e.symm.injective.comp LinearMap.inl_injective)
  rw [freeRank_congr e, freeRank_prod_pi hA]
  omega

/-- The dual of a free group of finite rank has the same rank. -/
theorem finrank_dual_of_free {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    finrank ℤ (Dual ℤ M) = finrank ℤ M := by
  rw [Module.finrank_eq_card_basis (Module.finBasis ℤ M).dualBasis, Fintype.card_fin]

/-- **Lemma 11.51.2, part 1, the splitting** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank. Then `Γ = A ⊕ B` with `B ≅ ℤ^h(Γ)` and `h(A) = 0`. In Lean `A` is a subgroup of `Γ`. -/
theorem exists_split (hΓ : Module.rank ℤ Γ < ℵ₀) :
    ∃ A : Submodule ℤ Γ, freeRank A = 0 ∧ Nonempty (Γ ≃ₗ[ℤ] A × (Fin (freeRank Γ) → ℤ)) := by
  have := free_dual hΓ
  have := finite_dual hΓ
  set h := freeRank Γ with hh
  let b : Basis (Fin h) ℤ (Dual ℤ Γ) := Module.finBasis ℤ (Dual ℤ Γ)
  let Φ : Γ →ₗ[ℤ] (Fin h → ℤ) := LinearMap.pi fun i => b i
  let I := LinearMap.range Φ
  have hsurj : Function.Surjective Φ.rangeRestrict.dualMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨LinearMap.proj i ∘ₗ I.subtype, ?_⟩
    ext x
    rfl
  have hI : finrank ℤ I = h := by
    refine le_antisymm ?_ ?_
    · calc finrank ℤ I ≤ finrank ℤ (Fin h → ℤ) := Submodule.finrank_le I
        _ = h := by simp
    · calc h = finrank ℤ (Dual ℤ Γ) := rfl
        _ = finrank ℤ (LinearMap.range Φ.rangeRestrict.dualMap) := by
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
        _ ≤ finrank ℤ (Dual ℤ I) := LinearMap.finrank_range_le _
        _ = finrank ℤ I := finrank_dual_of_free
  let e : I ≃ₗ[ℤ] (Fin h → ℤ) := (Module.finBasisOfFinrankEq ℤ I hI).equivFun
  let Ψ : Γ →ₗ[ℤ] (Fin h → ℤ) := e.toLinearMap ∘ₗ Φ.rangeRestrict
  have hΨ : Function.Surjective Ψ := e.surjective.comp Φ.surjective_rangeRestrict
  let σ := LinearMap.splittingOfFunOnFintypeSurjective Ψ hΨ
  have hσ : ∀ v, Ψ (σ v) = v := fun v =>
    LinearMap.congr_fun (LinearMap.splittingOfFunOnFintypeSurjective_splits Ψ hΨ) v
  let A := LinearMap.ker Ψ
  let π : Γ →ₗ[ℤ] Γ := LinearMap.id - σ ∘ₗ Ψ
  have hπ : ∀ x, π x = x - σ (Ψ x) := fun x => rfl
  have hmem : ∀ x, π x ∈ A := fun x => by
    rw [hπ, LinearMap.mem_ker, map_sub, hσ, sub_self]
  let F : Γ →ₗ[ℤ] A × (Fin h → ℤ) := (LinearMap.codRestrict A π hmem).prod Ψ
  let G : A × (Fin h → ℤ) →ₗ[ℤ] Γ := A.subtype.coprod σ
  have hGF : G ∘ₗ F = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change (π x : Γ) + σ (Ψ x) = x
    rw [hπ, sub_add_cancel]
  have hFG : F ∘ₗ G = LinearMap.id := by
    refine LinearMap.ext fun av => ?_
    obtain ⟨a, v⟩ := av
    have ha : Ψ a = 0 := a.2
    have hG : G (a, v) = (a : Γ) + σ v := rfl
    have hΨG : Ψ (G (a, v)) = v := by rw [hG, map_add, ha, hσ, zero_add]
    refine Prod.ext (Subtype.ext ?_) hΨG
    change π (G (a, v)) = a
    rw [hπ, hΨG, hG, add_sub_cancel_right]
  let E : Γ ≃ₗ[ℤ] A × (Fin h → ℤ) := LinearEquiv.ofLinearMap F G hFG hGF
  refine ⟨A, ?_, ⟨E⟩⟩
  have hA : Module.rank ℤ A < ℵ₀ := (Submodule.rank_le A).trans_lt hΓ
  have h2 := freeRank_congr E
  rw [freeRank_prod_pi hA, ← hh] at h2
  omega

end Split

section PRank

variable {p : ℕ}

variable {Γ : Type u} [AddCommGroup Γ]

theorem intCast_smul_tmul (n : ℤ) (x : Γ) :
    (n : ZMod p) • ((1 : ZMod p) ⊗ₜ[ℤ] x) = (1 : ZMod p) ⊗ₜ[ℤ] (n • x) := by
  rw [smul_tmul', smul_eq_mul, mul_one, ← smul_tmul, zsmul_eq_mul, mul_one]

theorem span_one_tmul :
    Submodule.span (ZMod p) (Set.range fun x : Γ => (1 : ZMod p) ⊗ₜ[ℤ] x) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul z x =>
    have : z ⊗ₜ[ℤ] x = z • ((1 : ZMod p) ⊗ₜ[ℤ] x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add a b ha hb => exact add_mem ha hb

/-- `1 ⊗ x = 0` in `𝔽_p ⊗ Γ` if and only if `x ∈ pΓ`. So `𝔽_p ⊗ Γ` is `Γ/pΓ`. -/
theorem one_tmul_eq_zero_iff (x : Γ) :
    (1 : ZMod p) ⊗ₜ[ℤ] x = 0 ↔ ∃ y : Γ, (p : ℤ) • y = x := by
  constructor
  · intro h
    let f : ZMod p →ₗ[ℤ] ℤ ⧸ Ideal.span {(p : ℤ)} :=
      (Int.quotientSpanNatEquivZMod p).symm.toAddEquiv.toIntLinearEquiv.toLinearMap
    let ψ := (quotTensorEquivQuotSMul Γ (Ideal.span {(p : ℤ)})).toLinearMap ∘ₗ f.rTensor Γ
    have hf : f 1 = 1 := map_one (Int.quotientSpanNatEquivZMod p).symm
    have h1 : ψ ((1 : ZMod p) ⊗ₜ[ℤ] x) = Submodule.Quotient.mk x := by
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul, hf,
        LinearEquiv.coe_coe, quotTensorEquivQuotSMul_mk_one_tmul]
    rw [h, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨y, -, hy⟩ := h1
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    rw [← smul_tmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_tmul]

variable [Fact p.Prime]

/-- **Lemma 11.51.2, part 2, the key step** (Volume 9 of the handbook). If the classes of `δ_i` in `Γ/pΓ` are linearly independent over `𝔽_p`, then the `δ_i` are linearly independent over `ℤ`. -/
theorem linearIndependent_of_one_tmul [Module.IsTorsionFree ℤ Γ] {ι : Type*} {δ : ι → Γ}
    (h : LinearIndependent (ZMod p) fun i => (1 : ZMod p) ⊗ₜ[ℤ] δ i) : LinearIndependent ℤ δ := by
  rw [linearIndependent_iff'] at h ⊢
  intro s
  suffices H : ∀ n : ℕ, ∀ g : ι → ℤ, ∑ i ∈ s, (g i).natAbs ≤ n → ∑ i ∈ s, g i • δ i = 0 →
      ∀ i ∈ s, g i = 0 from fun g hg => H _ g le_rfl hg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hg
  have hdvd : ∀ i ∈ s, (p : ℤ) ∣ g i := by
    have h0 := h s (fun i => (g i : ZMod p)) (by
      simp_rw [intCast_smul_tmul]
      rw [← TensorProduct.tmul_sum, hg, TensorProduct.tmul_zero])
    intro i hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h0 i hi)
  set g' : ι → ℤ := fun i => g i / p
  have hgg : ∀ i ∈ s, g i = p * g' i := fun i hi => (Int.mul_ediv_cancel' (hdvd i hi)).symm
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hg' : ∑ i ∈ s, g' i • δ i = 0 := by
    apply (smul_eq_zero_iff_right hp0).mp
    rw [Finset.smul_sum, ← hg]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_smul, ← hgg i hi]
  by_cases hz : ∀ i ∈ s, g i = 0
  · exact hz
  push Not at hz
  obtain ⟨j, hj, hgj⟩ := hz
  have habs : ∀ i ∈ s, (g i).natAbs = p * (g' i).natAbs := fun i hi => by
    rw [hgg i hi, Int.natAbs_mul, Int.natAbs_natCast]
  have hlt : ∑ i ∈ s, (g' i).natAbs < n := by
    refine lt_of_lt_of_le (Finset.sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩) hn
    · rw [habs i hi]
      exact Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
    · rw [habs j hj]
      have hne : (g' j).natAbs ≠ 0 := by
        intro h0
        apply hgj
        rw [hgg j hj, Int.natAbs_eq_zero.mp h0, mul_zero]
      exact lt_mul_left (Nat.pos_of_ne_zero hne) (Fact.out : p.Prime).one_lt
  have h0 := ih _ hlt g' le_rfl hg'
  intro i hi
  rw [hgg i hi, h0 i hi, mul_zero]

/-- **Lemma 11.51.2, part 2, `ρ ≤ n`** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank `n`. Then `Γ/pΓ` is finite and `ρ(Γ) ≤ n`. -/
theorem finite_and_pRank_le [Module.IsTorsionFree ℤ Γ] (hΓ : Module.rank ℤ Γ < ℵ₀) :
    Module.Finite (ZMod p) (ZMod p ⊗[ℤ] Γ) ∧ pRank Γ p ≤ finrank ℤ Γ := by
  obtain ⟨b, hbS, hspan, hli⟩ :=
    exists_linearIndependent (ZMod p) (Set.range fun x : Γ => (1 : ZMod p) ⊗ₜ[ℤ] x)
  have hlift : ∀ y : b, ∃ x : Γ, (1 : ZMod p) ⊗ₜ[ℤ] x = y := fun y => hbS y.2
  choose δ hδ using hlift
  have hli' : LinearIndependent (ZMod p) fun y : b => (1 : ZMod p) ⊗ₜ[ℤ] δ y := by
    have : (fun y : b => (1 : ZMod p) ⊗ₜ[ℤ] δ y) = Subtype.val := funext hδ
    rw [this]
    exact hli
  have hZ := linearIndependent_of_one_tmul hli'
  have hcard := hZ.cardinal_lift_le_rank
  have hfin : b.Finite := by
    have h1 : Cardinal.lift.{u} #b < ℵ₀ :=
      hcard.trans_lt (Cardinal.lift_lt_aleph0.mpr hΓ)
    exact Cardinal.lt_aleph0_iff_set_finite.mp (Cardinal.lift_lt_aleph0.mp h1)
  have hspan' : Submodule.span (ZMod p) (Set.range ((↑) : b → ZMod p ⊗[ℤ] Γ)) = ⊤ := by
    rw [Subtype.range_coe, hspan, span_one_tmul]
  let B := Basis.mk hli hspan'.ge
  have := hfin.fintype
  have hF : Module.Finite (ZMod p) (ZMod p ⊗[ℤ] Γ) := Module.Finite.of_basis B
  refine ⟨hF, ?_⟩
  have h1 : pRank Γ p = Fintype.card b := Module.finrank_eq_card_basis B
  have h2 : Module.rank ℤ Γ = (finrank ℤ Γ : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hΓ).symm
  rw [h2, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast] at hcard
  rw [h1]
  exact_mod_cast hcard

theorem finite_tensor [Module.IsTorsionFree ℤ Γ] (hΓ : Module.rank ℤ Γ < ℵ₀) :
    Module.Finite (ZMod p) (ZMod p ⊗[ℤ] Γ) :=
  (finite_and_pRank_le hΓ).1

theorem pRank_le_finrank [Module.IsTorsionFree ℤ Γ] (hΓ : Module.rank ℤ Γ < ℵ₀) :
    pRank Γ p ≤ finrank ℤ Γ :=
  (finite_and_pRank_le hΓ).2

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

omit [Fact p.Prime] in
/-- The number `ρ` is a property of the group. -/
theorem pRank_congr (e : A ≃ₗ[ℤ] B) : pRank A p = pRank B p :=
  (AlgebraTensorModule.congr (LinearEquiv.refl (ZMod p) (ZMod p)) e).finrank_eq

/-- `ρ(ℤ^s) = s`. -/
@[simp]
theorem pRank_pi (s : ℕ) : pRank (Fin s → ℤ) p = s := by
  rw [pRank, (TensorProduct.piScalarRight ℤ (ZMod p) (ZMod p) (Fin s)).finrank_eq,
    Module.finrank_fin_fun]

/-- `ρ` is additive over a direct sum, when both quotients are finite. -/
theorem pRank_prod_of_finite [Module.Finite (ZMod p) (ZMod p ⊗[ℤ] A)]
    [Module.Finite (ZMod p) (ZMod p ⊗[ℤ] B)] : pRank (A × B) p = pRank A p + pRank B p := by
  rw [pRank, (TensorProduct.prodRight ℤ (ZMod p) (ZMod p) A B).finrank_eq, Module.finrank_prod]
  rfl

/-- **Lemma 11.51.2, part 3, for `ρ`** (Volume 9 of the handbook). `ρ(A ⊕ ℤ^s) = ρ(A) + s` for each torsion-free group `A` of finite rational rank. -/
theorem pRank_prod_pi [Module.IsTorsionFree ℤ A] (hA : Module.rank ℤ A < ℵ₀) (s : ℕ) :
    pRank (A × (Fin s → ℤ)) p = pRank A p + s := by
  have := finite_tensor (p := p) hA
  have : Module.Finite (ZMod p) (ZMod p ⊗[ℤ] (Fin s → ℤ)) :=
    Module.Finite.equiv (TensorProduct.piScalarRight ℤ (ZMod p) (ZMod p) (Fin s)).symm
  rw [pRank_prod_of_finite, pRank_pi]

/-- **Lemma 11.51.2, part 2, `h ≤ ρ`** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank `n`. Then `h(Γ) ≤ ρ(Γ) ≤ n`. -/
theorem freeRank_le_pRank [Module.IsTorsionFree ℤ Γ] (hΓ : Module.rank ℤ Γ < ℵ₀) :
    freeRank Γ ≤ pRank Γ p ∧ pRank Γ p ≤ finrank ℤ Γ := by
  refine ⟨?_, pRank_le_finrank hΓ⟩
  obtain ⟨A, -, ⟨e⟩⟩ := exists_split hΓ
  have hA : Module.rank ℤ A < ℵ₀ := (Submodule.rank_le A).trans_lt hΓ
  rw [pRank_congr e, pRank_prod_pi hA]
  omega

end PRank

end T7FreeRank

end Singularity
