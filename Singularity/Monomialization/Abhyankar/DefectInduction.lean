/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Relrank
import Mathlib.GroupTheory.Sylow

/-!
# An induction principle for defect like relations

Let `Ω` be an algebraically closed field of characteristic exponent `p`, let `k ⊆ Ω` be a subfield,
let `P` be a predicate on the subfields of `Ω` over `k` and let `D(B, E)` be a relation between
them ("`E/B` is defectless"). Suppose that `P` passes to finite extensions, that `D` is
transitive in towers and passes to subextensions, that `D(B, E)` holds when `[E : B]` is prime to
`p`, and that `D(B, E)` holds when `[E : B] = p`. Then `D(B, M)` holds for every finite extension
`M/B` with `P(B)` (`defect_induction`).

This is pure field theory. It is the Sylow reduction of the proof that a function field of corank
`0` over a perfect field is defectless.

## The proof

The proof is a strong induction on `[M : B]`. Let `S` be the separable closure of `B` in `M`.

* If `M/B` is not separable, then `M/S` is purely inseparable and not trivial, so there is
  `c ∈ M \ S` with `c^p ∈ S`. The field `E = S(c)` has `[E : S] = p`. The degrees of `S/B` and
  `M/E` are smaller than `[M : B]`, so the induction gives `D(B, S)` and `D(E, M)`, and `D(S, E)`
  holds by the axiom for degree `p`.
* If `M/B` is separable, let `N` be its normal closure in `Ω`, a finite Galois extension of `B`
  with group `G`. Let `Q` be a Sylow `p`-subgroup of `G` and `Z` its fixed field. Then `[Z : B]` is
  the index of `Q`, which is prime to `p`, so `D(B, Z)`. A chain of subgroups of `Q` of orders
  `p^j` gives a chain of fields from `Z` to `N` with steps of degree `p`, so `D(Z, N)`. Hence
  `D(B, N)` and then `D(B, M)`.

The Galois correspondence is read in `IntermediateField B Ω` and brought back to
`IntermediateField k Ω` with `IntermediateField.restrictScalars`.
-/

namespace Singularity.Monomialization

open IntermediateField Polynomial Module

namespace DefectInduction

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- The relative degree does not change when the scalars are restricted to `k`. -/
theorem relfinrank_restrictScalars {B : IntermediateField k Ω} (L L' : IntermediateField B Ω) :
    (L.restrictScalars k).relfinrank (L'.restrictScalars k) = L.relfinrank L' := by
  simp only [IntermediateField.relfinrank, restrictScalars_toSubfield]

/-- An intermediate field of `Ω/B`, read over `k`, contains `B`. -/
theorem le_restrictScalars (B : IntermediateField k Ω) (L : IntermediateField B Ω) :
    B ≤ L.restrictScalars k :=
  fun x hx ↦ L.algebraMap_mem ⟨x, hx⟩

/-- The degree of an intermediate field of `Ω/B` over `B`, read over `k`. -/
theorem relfinrank_restrictScalars_eq_finrank (B : IntermediateField k Ω)
    (L : IntermediateField B Ω) : B.relfinrank (L.restrictScalars k) = finrank B L := by
  have h := relfinrank_restrictScalars (⊥ : IntermediateField B Ω) L
  rwa [restrictScalars_bot_eq_self, relfinrank_bot_left] at h

/-- Lifting intermediate fields of an intermediate field keeps relative degrees. -/
theorem relfinrank_lift {F : Type*} [Field F] [Algebra F Ω] {N : IntermediateField F Ω}
    (A A' : IntermediateField F N) : (lift A).relfinrank (lift A') = A.relfinrank A' :=
  relfinrank_map_map A A' N.val

theorem lift_top' {F : Type*} [Field F] [Algebra F Ω] (N : IntermediateField F Ω) :
    lift (⊤ : IntermediateField F N) = N := by
  ext x
  exact ⟨fun h ↦ lift_le _ h, fun h ↦ (mem_lift ⟨x, h⟩).2 trivial⟩

/-- Restricting the scalars to `k` is monotone. -/
theorem restrictScalars_mono {B : IntermediateField k Ω} {L L' : IntermediateField B Ω}
    (h : L ≤ L') : L.restrictScalars k ≤ L'.restrictScalars k :=
  fun _ hx ↦ h hx

/-- The fixed field of a subgroup `H` of the Galois group of `N/B`, as a subfield of `Ω` over
`k`. -/
def fixedFieldK {B : IntermediateField k Ω} (N : IntermediateField B Ω)
    (H : Subgroup (N ≃ₐ[B] N)) : IntermediateField k Ω :=
  (lift (fixedField H)).restrictScalars k

theorem le_fixedFieldK {B : IntermediateField k Ω} (N : IntermediateField B Ω)
    (H : Subgroup (N ≃ₐ[B] N)) : B ≤ fixedFieldK N H :=
  le_restrictScalars B _

theorem fixedFieldK_le {B : IntermediateField k Ω} (N : IntermediateField B Ω)
    (H : Subgroup (N ≃ₐ[B] N)) : fixedFieldK N H ≤ N.restrictScalars k :=
  restrictScalars_mono (lift_le _)

theorem fixedFieldK_antitone {B : IntermediateField k Ω} (N : IntermediateField B Ω)
    {H H' : Subgroup (N ≃ₐ[B] N)} (h : H ≤ H') : fixedFieldK N H' ≤ fixedFieldK N H := by
  refine restrictScalars_mono fun x hx ↦ ?_
  have hxN : x ∈ N := lift_le _ hx
  exact (mem_lift ⟨x, hxN⟩).2 (fixedField_le h ((mem_lift ⟨x, hxN⟩).1 hx))

theorem relfinrank_fixedFieldK {B : IntermediateField k Ω} (N : IntermediateField B Ω)
    [FiniteDimensional B N] (H : Subgroup (N ≃ₐ[B] N)) :
    (fixedFieldK N H).relfinrank (N.restrictScalars k) = Nat.card H := by
  have h : N.restrictScalars k = (lift (⊤ : IntermediateField B N)).restrictScalars k := by
    rw [lift_top']
  rw [h, fixedFieldK, relfinrank_restrictScalars, relfinrank_lift, relfinrank_top_right,
    finrank_fixedField_eq_card]

/-- If `c^p ∈ S` and `c ∉ S`, there is an extension of `S` of degree `p` inside `M`. -/
theorem exists_relfinrank_eq_expChar (p : ℕ) [ExpChar Ω p] (hp : p.Prime)
    {S M : IntermediateField k Ω} (hSM : S ≤ M) (hpi : ∀ x ∈ M, ∃ n : ℕ, x ^ p ^ n ∈ S)
    (hMS : ¬ M ≤ S) : ∃ E : IntermediateField k Ω, S ≤ E ∧ E ≤ M ∧ S.relfinrank E = p := by
  classical
  obtain ⟨x, hxM, hxS⟩ := Set.not_subset.mp hMS
  have hex : ∃ n : ℕ, x ^ p ^ n ∈ S := hpi x hxM
  have hn : x ^ p ^ Nat.find hex ∈ S := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, pow_one] at hn
    exact hxS hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hcS : x ^ p ^ m ∉ S := Nat.find_min hex (by omega)
  have hcp : (x ^ p ^ m) ^ p ∈ S := by
    rw [← pow_mul, ← pow_succ]
    rw [hm] at hn
    exact hn
  have hcM : x ^ p ^ m ∈ M := pow_mem hxM _
  set c := x ^ p ^ m
  refine ⟨(adjoin S {c}).restrictScalars k, le_restrictScalars S _, ?_, ?_⟩
  · have h : adjoin S {c} ≤ extendScalars hSM := adjoin_simple_le_iff.mpr hcM
    exact fun y hy ↦ h hy
  rw [relfinrank_restrictScalars_eq_finrank]
  set a : S := ⟨c ^ p, hcp⟩
  have hirr : Irreducible (X ^ p - C a : S[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb ↦ hcS ?_
    have h1 : (b : Ω) ^ p = c ^ p := congrArg (fun z : S ↦ (z : Ω)) hb
    have h2 : ((b : Ω) - c) ^ p = 0 := by rw [sub_pow_expChar, h1, sub_self]
    have h3 : (b : Ω) = c := sub_eq_zero.mp (pow_eq_zero_iff hp.ne_zero |>.mp h2)
    exact h3 ▸ b.2
  have haeval : aeval c (X ^ p - C a : S[X]) = 0 := by
    simp [a]
  have hmonic : (X ^ p - C a : S[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
  have hint : IsIntegral S c := ⟨_, hmonic, by rw [← aeval_def]; exact haeval⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr haeval hmonic,
    natDegree_X_pow_sub_C]

end DefectInduction

open DefectInduction

/-- The Galois step of `defect_induction`: if `N/B` is a finite Galois extension inside `Ω`, then
`D(B, N)`. The fixed field of a Sylow `p`-subgroup has degree prime to `p` over `B`, and `N` is
reached from it by steps of degree `p`. -/
theorem defect_induction_galois {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ)
    [Fact p.Prime] (P : IntermediateField k Ω → Prop)
    (D : IntermediateField k Ω → IntermediateField k Ω → Prop)
    (hP : ∀ {B E}, P B → B ≤ E → B.relfinrank E ≠ 0 → P E)
    (hT : ∀ {B E M}, P B → B ≤ E → E ≤ M → B.relfinrank M ≠ 0 → D B E → D E M → D B M)
    (hQ : ∀ {B E}, P B → B ≤ E → B.relfinrank E ≠ 0 → (p = 1 ∨ ¬ p ∣ B.relfinrank E) → D B E)
    (hS : ∀ {B E}, P B → B ≤ E → B.relfinrank E = p → D B E)
    {B : IntermediateField k Ω} (hB : P B) (N : IntermediateField B Ω) [FiniteDimensional B N]
    [IsGalois B N] : D B (N.restrictScalars k) := by
  classical
  have hp : p.Prime := Fact.out
  let F : Subgroup (N ≃ₐ[B] N) → IntermediateField k Ω := fixedFieldK N
  have hBF : ∀ H, B ≤ F H := le_fixedFieldK N
  have hFN : ∀ H, F H ≤ N.restrictScalars k := fixedFieldK_le N
  have hFle : ∀ {H H' : Subgroup (N ≃ₐ[B] N)}, H ≤ H' → F H' ≤ F H :=
    fun h ↦ fixedFieldK_antitone N h
  have hFrank : ∀ H, (F H).relfinrank (N.restrictScalars k) = Nat.card H :=
    relfinrank_fixedFieldK N
  have hBN : B.relfinrank (N.restrictScalars k) = Nat.card (N ≃ₐ[B] N) := by
    rw [relfinrank_restrictScalars_eq_finrank, IsGalois.card_aut_eq_finrank]
  have hG : Nat.card (N ≃ₐ[B] N) ≠ 0 := Nat.card_pos.ne'
  have hBFrank : ∀ H, B.relfinrank (F H) * Nat.card H = Nat.card (N ≃ₐ[B] N) := by
    intro H
    rw [← hFrank H, relfinrank_mul_relfinrank (hBF H) (hFN H), hBN]
  have hBF0 : ∀ H, B.relfinrank (F H) ≠ 0 := by
    intro H h
    have h' := hBFrank H
    rw [h, zero_mul] at h'
    exact hG h'.symm
  have hPF : ∀ H, P (F H) := fun H ↦ hP hB (hBF H) (hBF0 H)
  have hpow : ∀ j : ℕ, p ^ j ≠ 0 := fun j ↦ pow_ne_zero _ hp.ne_zero
  -- A subgroup of order `p^j` has a fixed field `F` with `D(F, N)`.
  have chain : ∀ (j : ℕ) (H : Subgroup (N ≃ₐ[B] N)), Nat.card H = p ^ j →
      D (F H) (N.restrictScalars k) := by
    intro j
    induction j with
    | zero =>
      intro H hH
      refine hQ (hPF H) (hFN H) (by rw [hFrank, hH]; exact hpow 0) (Or.inr ?_)
      rw [hFrank, hH, pow_zero]
      exact hp.not_dvd_one
    | succ j ih =>
      intro H hH
      obtain ⟨Q, hQc⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) p (n := j)
        (by rw [hH, pow_succ]; exact dvd_mul_right _ _)
      have hQ'c : Nat.card (Q.map H.subtype) = p ^ j := by
        rw [Subgroup.card_map_of_injective H.subtype_injective, hQc]
      have hle := hFle (Subgroup.map_subtype_le Q)
      have hmul := relfinrank_mul_relfinrank hle (hFN (Q.map H.subtype))
      rw [hFrank, hFrank, hH, hQ'c, pow_succ, mul_comm (p ^ j)] at hmul
      have hdeg : (F H).relfinrank (F (Q.map H.subtype)) = p :=
        Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (hpow j)) hmul
      exact hT (hPF H) hle (hFN _) (by rw [hFrank, hH]; exact hpow _)
        (hS (hPF H) hle hdeg) (ih _ hQ'c)
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow p (N ≃ₐ[B] N)))
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp Q.isPGroup'
  have hidx : B.relfinrank (F Q) = (Q : Subgroup (N ≃ₐ[B] N)).index :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos ((hBFrank Q).trans (Subgroup.index_mul_card _).symm)
  exact hT hB (hBF _) (hFN _) (by rw [hBN]; exact hG)
    (hQ hB (hBF _) (hBF0 _) (Or.inr (by rw [hidx]; exact Q.not_dvd_index))) (chain m Q hm)

/-- **An induction principle for defect like relations.** Let `Ω` be algebraically closed of
characteristic exponent `p`, let `P` be a predicate on the subfields of `Ω` over `k` that passes
to finite extensions, and let `D` be a relation that is transitive in towers (`hT`), passes to
subextensions (`hC`), holds for finite extensions of degree prime to `p` (`hQ`) and holds for
extensions of degree `p` (`hS`). Then `D(B, M)` holds for every finite extension `M/B` with
`P(B)`. -/
theorem defect_induction {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (p : ℕ) [ExpChar Ω p]
    (P : IntermediateField k Ω → Prop)
    (D : IntermediateField k Ω → IntermediateField k Ω → Prop)
    (hP : ∀ {B E}, P B → B ≤ E → B.relfinrank E ≠ 0 → P E)
    (hT : ∀ {B E M}, P B → B ≤ E → E ≤ M → B.relfinrank M ≠ 0 → D B E → D E M → D B M)
    (hC : ∀ {B E M}, P B → B ≤ E → E ≤ M → B.relfinrank M ≠ 0 → D B M → D B E)
    (hQ : ∀ {B E}, P B → B ≤ E → B.relfinrank E ≠ 0 → (p = 1 ∨ ¬ p ∣ B.relfinrank E) → D B E)
    (hS : ∀ {B E}, P B → B ≤ E → B.relfinrank E = p → D B E)
    {B M : IntermediateField k Ω} (hB : P B) (hBM : B ≤ M) (hfin : B.relfinrank M ≠ 0) :
    D B M := by
  rcases expChar_is_prime_or_one (R := Ω) p with hp | rfl
  swap
  · exact hQ hB hBM hfin (Or.inl rfl)
  have := Fact.mk hp
  suffices h : ∀ n, ∀ B M : IntermediateField k Ω, P B → B ≤ M → B.relfinrank M = n → n ≠ 0 →
      D B M from h _ B M hB hBM rfl hfin
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B M hB hBM hn hn0
  obtain ⟨M₁, rfl⟩ : ∃ M₁ : IntermediateField B Ω, M₁.restrictScalars k = M :=
    ⟨extendScalars hBM, rfl⟩
  have hfinr : finrank B M₁ = n := by rw [← hn, relfinrank_restrictScalars_eq_finrank]
  have : FiniteDimensional B M₁ := Module.finite_of_finrank_pos (by omega)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : IntermediateField B Ω, S₁ = lift (separableClosure B M₁) := ⟨_, rfl⟩
  have hS₁M : S₁ ≤ M₁ := hS₁ ▸ lift_le _
  have hBS : B ≤ S₁.restrictScalars k := le_restrictScalars B _
  have hSM : S₁.restrictScalars k ≤ M₁.restrictScalars k := restrictScalars_mono hS₁M
  by_cases hMS : M₁.restrictScalars k ≤ S₁.restrictScalars k
  · -- `M/B` is separable: pass to the normal closure.
    have hsep : ∀ x : M₁, IsSeparable B x := by
      intro x
      have hx : (x : Ω) ∈ S₁ := hMS x.2
      rw [hS₁] at hx
      exact mem_separableClosure_iff.mp ((mem_lift x).mp hx)
    have : Algebra.IsSeparable B M₁ := ⟨hsep⟩
    have hnc : IsNormalClosure B M₁ (normalClosure B M₁ Ω) :=
      Algebra.IsAlgebraic.isNormalClosure_normalClosure fun x ↦ IsAlgClosed.splits _
    have : Normal B (normalClosure B M₁ Ω) := IsNormalClosure.normal (h := hnc)
    have : IsGalois B (normalClosure B M₁ Ω) := ⟨⟩
    have hMN : M₁.restrictScalars k ≤ (normalClosure B M₁ Ω).restrictScalars k :=
      restrictScalars_mono (le_normalClosure M₁)
    have hBN : B.relfinrank ((normalClosure B M₁ Ω).restrictScalars k) ≠ 0 := by
      rw [relfinrank_restrictScalars_eq_finrank]
      exact Module.finrank_pos.ne'
    exact hC hB hBM hMN hBN (defect_induction_galois p P D hP hT hQ hS hB _)
  · -- `M/B` is not separable: a step of degree `p` above the separable closure.
    have hpi : ∀ x ∈ M₁.restrictScalars k, ∃ m : ℕ, x ^ p ^ m ∈ S₁.restrictScalars k := by
      intro x hx
      rw [mem_restrictScalars] at hx
      simp only [mem_restrictScalars, hS₁]
      obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure B M₁) p (⟨x, hx⟩ : M₁)
      refine ⟨m, ?_⟩
      have h : x ^ p ^ m = ((y : M₁) : Ω) := (congrArg (fun z : M₁ ↦ (z : Ω)) hy).symm
      rw [h]
      exact (mem_lift (y : M₁)).mpr y.2
    obtain ⟨E, hSE, hEM, hdeg⟩ := exists_relfinrank_eq_expChar p hp hSM hpi hMS
    generalize S₁.restrictScalars k = S at *
    generalize M₁.restrictScalars k = M at *
    have h1 := relfinrank_mul_relfinrank hBS hSM
    have h2 := relfinrank_mul_relfinrank hSE hEM
    rw [hn] at h1
    rw [← h2, hdeg] at h1
    have ha0 : B.relfinrank S ≠ 0 := by
      intro h; rw [h, zero_mul] at h1; exact hn0 h1.symm
    have hb0 : E.relfinrank M ≠ 0 := by
      intro h; rw [h, mul_zero, mul_zero] at h1; exact hn0 h1.symm
    have hp2 := hp.two_le
    have ha : B.relfinrank S < n := by
      rw [← h1]
      have : 2 ≤ p * E.relfinrank M := le_trans hp2 (Nat.le_mul_of_pos_right p (by omega))
      nlinarith [Nat.pos_of_ne_zero ha0]
    have hb : E.relfinrank M < n := by
      rw [← h1]
      have : 2 ≤ B.relfinrank S * p := le_trans hp2 (Nat.le_mul_of_pos_left p (by omega))
      nlinarith [Nat.pos_of_ne_zero hb0]
    have hPS := hP hB hBS ha0
    have hPE := hP hPS hSE (by rw [hdeg]; exact hp.ne_zero)
    have hSM0 : S.relfinrank M ≠ 0 := by
      rw [← h2, hdeg]; exact mul_ne_zero hp.ne_zero hb0
    exact hT hB hBS hSM (by rw [hn]; exact hn0) (ih _ ha B S hB hBS rfl ha0)
      (hT hPS hSE hEM hSM0 (hS hPS hSE hdeg) (ih _ hb E M hPE hEM rfl hb0))

end Singularity.Monomialization
