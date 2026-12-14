/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Sylow
import Singularity.Valuation.T5ArtinSchreierStep

/-!
# Target T5, Part T5-R: the Sylow part of Proposition 9.21.12

This module is part of Target T5 (issue #678), Part T5-R. It proves the open statement
`Singularity.T5ArtinSchreierStep.QuadraticReduction k` (the Sylow part of Proposition 9.21.12 of
the handbook for the fields `C_Δ`) from one smaller open statement, Proposition 9.21.11 for
`C_{Γ₀}`.

Let `F = C_{Γ₀}` and let `b ∈ H \ F` be separable over `F`. Let `N` be a splitting field of the
minimal polynomial of `b` over `F`, let `P` be a Sylow `2`-subgroup of `Gal(N/F)`, and let
`E = N^P`. Then `[E : F]` is odd and `[N : E]` is a power of `2`. Proposition 9.21.11 gives a
group `Δ` of odd index and an isomorphism `E ≅ C_Δ` over `F`. We show that `b ∉ C_Δ`, by a
projection of the supports onto `Γ₀`. We embed `C_Δ(b)` into `N` over this isomorphism. Inside the
`2`-group `Gal(N/E)` the proper subgroup that fixes the image of `C_Δ(b)` lies in a subgroup of
index `2`. Its fixed field gives an element `z ∈ C_Δ(b)` that is separable of degree `2` over
`C_Δ`. Since `C_Δ(b) ⊆ H_Δ`, the element `z` has no best approximation in `C_Δ`. This is Lemma
9.21.3 in the form that `Singularity.T5AlgMaxSplit.noBestApprox_of_mem_HD` proves.

## Main results

* `mem_CD_gamma0_of_mem_CD`: `C_Δ ∩ H = C_{Γ₀}` for each `Δ` of odd index. An element of `C_Δ` is
  a limit of elements `a + r` with `a ∈ C_{Γ₀}` and the support of `r` outside `Γ₀`.
* `exists_natDegree_eq_two_of_finrank_eq_two_pow`: in a Galois extension `N/E` of degree `2^r`,
  each intermediate field `T ≠ E` contains an element of degree `2` over `E`.
* `exists_oddDegree_twoPower`: the Sylow step. For a finite Galois extension `N/F`, some
  intermediate field `E` has `[E : F]` odd and `[N : E]` a power of `2`.
* `quadraticReduction_of_oddDegreeExtension`: **the Sylow part of Proposition 9.21.12.**
  `QuadraticReduction k` from `OddDegreeExtension k`.
* `algMaxStatement_of_oddDegreeExtension`: Corollary 9.31.7 from the one open statement
  `OddDegreeExtension`.

The open statement is `OddDegreeExtension k`: Proposition 9.21.11 for `C_{Γ₀}`. Each finite
extension of `C_{Γ₀}` of odd degree is isomorphic over `C_{Γ₀}` to `C_Δ` for some `Δ` of odd
index. It is not proved here. `Singularity.T5OddDegreeExtension` proves it for each algebraically
closed `k` of characteristic `2`. Target T5 is not proved.
-/

namespace Singularity.T5QuadraticReduction

open HahnSeries Polynomial Module IntermediateField
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn Singularity.T5TestTwoAlgMax
  Singularity.T5HenselInClosure Singularity.T5AlgMaxSplit Singularity.T5ArtinSchreierStep

universe u

variable {k : Type u} [Field k]

/-! ### Monotonicity in `Δ` -/

theorem KD_mono {Δ Δ' : AddSubgroup ℝ} (h : Δ ≤ Δ') : KD k Δ ≤ KD k Δ' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (SetLike.coe_subset_coe.2 h)))

theorem BD_mono {Δ Δ' : AddSubgroup ℝ} (h : Δ ≤ Δ') : BD k Δ ≤ BD k Δ' :=
  Subfield.closure_mono (Set.insert_subset_insert (SetLike.coe_subset_coe.2 (KD_mono h)))

theorem closureField_mono {B B' : Subfield (HahnSeries ℝ k)} (h : B ≤ B') :
    closureField B ≤ closureField B' := fun _ hx => mem_closureField.2 fun R => by
  obtain ⟨b, hb, hR⟩ := mem_closureField.1 hx R
  exact ⟨b, h hb, hR⟩

theorem CD_mono {Δ Δ' : AddSubgroup ℝ} (h : Δ ≤ Δ') : CD k Δ ≤ CD k Δ' :=
  closureField_mono (BD_mono h)

theorem HD_mono {Δ Δ' : AddSubgroup ℝ} (h : Δ ≤ Δ') : HD k Δ ≤ HD k Δ' :=
  fun _ hx => mem_HD.2 ((mem_HD.1 hx).trans (SetLike.coe_subset_coe.2 h))

/-! ### `C_Δ ∩ H = C_{Γ₀}` -/

/-- If `u ∈ H` and the support of `r` has no point in `Γ₀`, then `ν(u - r) ≤ ν(u)`. -/
theorem orderTop_sub_le_of_disjoint {u r : HahnSeries ℝ k} (hu : u ∈ HD k Gamma0)
    (hr : ∀ g ∈ r.support, g ∉ Gamma0) : (u - r).orderTop ≤ u.orderTop := by
  by_cases hu0 : u = 0
  · rw [hu0, orderTop_zero]
    exact le_top
  have hmem : u.order ∈ Gamma0 := mem_HD.1 hu (order_mem_support hu0)
  have hr0 : r.coeff u.order = 0 := by
    by_contra h
    exact hr _ ((mem_support _ _).2 h) hmem
  have hne : (u - r).coeff u.order ≠ 0 := by
    rw [HahnSeries.coeff_sub, hr0, sub_zero]
    exact fun h => hu0 (coeff_order_eq_zero.1 h)
  rw [← order_eq_orderTop_of_ne_zero hu0]
  exact orderTop_le_of_coeff_ne_zero hne

/-- `x = a + r` with `a ∈ C_{Γ₀}` and the support of `r` outside `Γ₀`. -/
def IsSplit (x : HahnSeries ℝ k) : Prop :=
  ∃ a ∈ CD k Gamma0, ∃ r : HahnSeries ℝ k, x = a + r ∧ ∀ g ∈ r.support, g ∉ Gamma0

theorem isSplit_zero : IsSplit (0 : HahnSeries ℝ k) :=
  ⟨0, zero_mem _, 0, by rw [add_zero], by simp⟩

theorem isSplit_add {x y : HahnSeries ℝ k} (hx : IsSplit x) (hy : IsSplit y) :
    IsSplit (x + y) := by
  obtain ⟨a, ha, r, rfl, hr⟩ := hx
  obtain ⟨a', ha', r', rfl, hr'⟩ := hy
  refine ⟨a + a', add_mem ha ha', r + r', by abel, fun g hg => ?_⟩
  rcases HahnSeries.support_add_subset r r' hg with h | h
  · exact hr g h
  · exact hr' g h

theorem isSplit_mul {c x : HahnSeries ℝ k} (hc : c ∈ CD k Gamma0) (hx : IsSplit x) :
    IsSplit (c * x) := by
  obtain ⟨a, ha, r, rfl, hr⟩ := hx
  refine ⟨c * a, mul_mem hc ha, c * r, by ring, fun g hg => ?_⟩
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Set.mem_add.1 (support_mul_subset hg)
  have h1 : g₁ ∈ Gamma0 := mem_HD.1 (CD_le_HD le_rfl hc) hg₁
  intro h
  apply hr g₂ hg₂
  have h2 := Gamma0.sub_mem h h1
  rwa [add_sub_cancel_left] at h2

theorem isSplit_single (g : ℝ) : IsSplit (single g (1 : k)) := by
  by_cases hg : g ∈ Gamma0
  · exact ⟨single g 1, single_mem_CD hg 1, 0, by rw [add_zero], by simp⟩
  · refine ⟨0, zero_mem _, single g 1, by rw [zero_add], fun h hh => ?_⟩
    rw [Set.mem_singleton_iff.1 (support_single_subset hh)]
    exact hg

variable (k) in
/-- The monomials `u^g` with `g ∈ Δ`. -/
def monos (Δ : AddSubgroup ℝ) : Set (HahnSeries ℝ k) :=
  (fun g => single g (1 : k)) '' (Δ : Set ℝ)

theorem mem_closure_monos {Δ : AddSubgroup ℝ} {m : HahnSeries ℝ k}
    (hm : m ∈ Submonoid.closure (monos k Δ)) : ∃ g ∈ Δ, m = single g (1 : k) := by
  induction hm using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨g, hg, rfl⟩
  | one => exact ⟨0, Δ.zero_mem, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨g', hg', rfl⟩ := hy
    exact ⟨g + g', Δ.add_mem hg hg', by rw [single_mul_single, mul_one]⟩

/-- Each element of the `C_{Γ₀}`-algebra generated by the monomials `u^g` splits. -/
theorem isSplit_of_mem_adjoin {Δ : AddSubgroup ℝ} {x : HahnSeries ℝ k}
    (hx : x ∈ Algebra.adjoin (CD k Gamma0) (monos k Δ)) : IsSplit x := by
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin (CD k Gamma0) (monos k Δ)) := hx
  rw [Algebra.adjoin_eq_span] at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨g, -, rfl⟩ := mem_closure_monos hm
    exact isSplit_single g
  | zero => exact isSplit_zero
  | add x y _ _ hx hy => exact isSplit_add hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def]
    exact isSplit_mul c.2 hx

/-- For `Δ` of odd index, each monomial `u^g` with `g ∈ Δ` is integral over `C_{Γ₀}`: with
`n = [Δ : Γ₀]` we have `(u^g)^n = u^{ng} ∈ C_{Γ₀}`. -/
theorem isIntegral_single {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) {g : ℝ} (hg : g ∈ Δ) :
    IsIntegral (CD k Gamma0) (single g (1 : k)) := by
  refine IsIntegral.of_pow hΔ.2.pos ?_
  rw [single_pow, one_pow]
  have hmem : Gamma0.relIndex Δ • g ∈ Gamma0 := Gamma0.nsmul_relIndex_mem hg
  exact isIntegral_algebraMap (R := CD k Gamma0) (A := HahnSeries ℝ k)
    (x := ⟨_, single_mem_CD hmem 1⟩)

/-- **`C_Δ ∩ H = C_{Γ₀}`.** Let `Δ` have odd index. If `x ∈ C_Δ` has its support in `Γ₀`, then
`x ∈ C_{Γ₀}`. The field `C_{Γ₀}(u^Δ)` is the `C_{Γ₀}`-span of the monomials `u^g`, so it contains
`B_Δ`, and each of its elements is `a + r` with `a ∈ C_{Γ₀}` and the support of `r` outside `Γ₀`.
If `ν(x - (a + r)) > R`, then `ν(x - a) > R`. -/
theorem mem_CD_gamma0_of_mem_CD {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) {x : HahnSeries ℝ k}
    (hx : x ∈ CD k Δ) (hxH : x ∈ HD k Gamma0) : x ∈ CD k Gamma0 := by
  set A := IntermediateField.adjoin (CD k Gamma0) (monos k Δ)
  have hA : A.toSubalgebra = Algebra.adjoin (CD k Gamma0) (monos k Δ) :=
    adjoin_toSubalgebra_of_isAlgebraic (by
      rintro _ ⟨g, hg, rfl⟩
      exact (isIntegral_single hΔ hg).isAlgebraic)
  have hsplit : ∀ e ∈ A, IsSplit e := fun e he =>
    isSplit_of_mem_adjoin (by rw [← hA]; exact he)
  have hK : KD k Δ ≤ A.toSubfield := by
    rw [KD, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact A.algebraMap_mem ⟨C a, C_mem_CD Gamma0 a⟩
    · exact subset_adjoin _ _ ⟨g, hg, rfl⟩
  have hB : BD k Δ ≤ A.toSubfield := by
    rw [BD, Subfield.closure_le]
    rintro y (rfl | hy)
    · exact A.algebraMap_mem ⟨Y k, le_closureField _ (Y_mem_BD Gamma0)⟩
    · exact hK hy
  refine mem_closureField_of_isInClosure fun R => ?_
  obtain ⟨e, he, hR⟩ := (mem_closureField.1 hx) R
  obtain ⟨a, ha, r, rfl, hr⟩ := hsplit e (hB he)
  refine ⟨a, ha, lt_of_lt_of_le hR ?_⟩
  have h : x - (a + r) = (x - a) - r := by abel
  rw [h]
  exact orderTop_sub_le_of_disjoint (sub_mem hxH (CD_le_HD le_rfl ha)) hr

/-! ### Galois theory -/

/-- **A step of degree `2` in a `2`-extension.** Let `N/E` be a Galois extension of degree `2^r`,
and let `T ≠ E` be an intermediate field. The subgroup that fixes `T` is a proper subgroup of the
`2`-group `Gal(N/E)`, so it lies in a subgroup `M` of index `2`. The fixed field of `M` has degree
`2` over `E` and lies in `T`. Each element of it outside `E` has degree `2` over `E`. -/
theorem exists_natDegree_eq_two_of_finrank_eq_two_pow {E N : Type*} [Field E] [Field N]
    [Algebra E N] [FiniteDimensional E N] [IsGalois E N] {r : ℕ} (hr : finrank E N = 2 ^ r)
    (T : IntermediateField E N) (hT : T ≠ ⊥) :
    ∃ z ∈ T, z ∉ (⊥ : IntermediateField E N) ∧ (minpoly E z).natDegree = 2 := by
  have hG : Nat.card (N ≃ₐ[E] N) = 2 ^ r := (IsGalois.card_aut_eq_finrank E N).trans hr
  have hH : Nat.card T.fixingSubgroup = finrank T N := IsGalois.card_fixingSubgroup_eq_finrank T
  have hmul : finrank E T * finrank T N = 2 ^ r := (Module.finrank_mul_finrank E T N).trans hr
  have hT1 : finrank E T ≠ 1 := fun h => hT (IntermediateField.finrank_eq_one_iff.1 h)
  have hdvd : Nat.card T.fixingSubgroup ∣ 2 ^ r := by
    rw [hH, ← hmul]
    exact dvd_mul_left _ _
  obtain ⟨m, hm, hHm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hmr : m < r := by
    rcases lt_or_eq_of_le hm with h | h
    · exact h
    · exfalso
      apply hT1
      have hTN : finrank T N = 2 ^ r := by rw [← hH, hHm, h]
      rw [hTN] at hmul
      exact Nat.eq_of_mul_eq_mul_right (by positivity) (hmul.trans (one_mul _).symm)
  obtain ⟨M, hM, hHM⟩ := Sylow.exists_subgroup_card_pow_prime_le 2 (n := m) (m := r - 1)
    (hG ▸ pow_dvd_pow 2 (Nat.sub_le r 1)) T.fixingSubgroup hHm (by omega)
  set D := IntermediateField.fixedField M
  have hDN : finrank D N = 2 ^ (r - 1) := (IntermediateField.finrank_fixedField_eq_card M).trans hM
  have hD2 : finrank E D = 2 := by
    have h := Module.finrank_mul_finrank E D N
    have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hDN, hr, h2] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h
  have hDT : D ≤ T := by
    intro x hx
    rw [← IsGalois.fixedField_fixingSubgroup T]
    exact (mem_fixedField_iff _ _).2 fun σ hσ => (mem_fixedField_iff _ _).1 hx σ (hHM hσ)
  have hDbot : D ≠ ⊥ := by
    intro h
    rw [h, IntermediateField.finrank_bot] at hD2
    exact absurd hD2 (by norm_num)
  obtain ⟨z, hzD, hz⟩ : ∃ z ∈ D, z ∉ (⊥ : IntermediateField E N) := by
    by_contra hcon
    push Not at hcon
    exact hDbot (eq_bot_iff.2 hcon)
  refine ⟨z, hDT hzD, hz, ?_⟩
  have hint : IsIntegral E z := Algebra.IsIntegral.isIntegral z
  rw [← IntermediateField.adjoin.finrank hint]
  have hle : E⟮z⟯ ≤ D := adjoin_simple_le_iff.2 hzD
  have hdvd2 : finrank E E⟮z⟯ ∣ 2 := hD2 ▸ IntermediateField.finrank_dvd_of_le_right hle
  have h1 : finrank E E⟮z⟯ ≠ 1 := fun h =>
    hz (adjoin_simple_eq_bot_iff.1 (IntermediateField.finrank_eq_one_iff.1 h))
  rcases (Nat.dvd_prime Nat.prime_two).1 hdvd2 with h | h
  · exact absurd h h1
  · exact h

/-- **The Sylow step.** For a finite Galois extension `N/F`, the fixed field `E` of a Sylow
`2`-subgroup of `Gal(N/F)` has `[E : F]` odd and `[N : E] = 2^r`. -/
theorem exists_oddDegree_twoPower {F N : Type*} [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] :
    ∃ E : IntermediateField F N, Odd (finrank F E) ∧ ∃ r : ℕ, finrank E N = 2 ^ r := by
  obtain ⟨P⟩ : Nonempty (Sylow 2 (N ≃ₐ[F] N)) := inferInstance
  set S : Subgroup (N ≃ₐ[F] N) := P.toSubgroup
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 P.isPGroup'
  have hEN : finrank (fixedField S) N = Nat.card S := finrank_fixedField_eq_card S
  refine ⟨fixedField S, ?_, r, hEN.trans hr⟩
  have h1 := Module.finrank_mul_finrank F (fixedField S) N
  have h3 : Nat.card S * S.index = finrank F N :=
    (Subgroup.card_mul_index S).trans (IsGalois.card_aut_eq_finrank F N)
  rw [hEN, ← h3, mul_comm] at h1
  have hpos : 0 < Nat.card S := by
    rw [hr]
    positivity
  have h2 : finrank F (fixedField S) = S.index := Nat.eq_of_mul_eq_mul_left hpos h1
  rw [h2, Nat.odd_iff]
  have : ¬ 2 ∣ S.index := P.not_dvd_index
  omega

/-- In characteristic `2`, an element `x` that is separable of degree `2` over `A` is a root of
`X² + c₁ X + c₀` with `c₁ ≠ 0`. -/
theorem exists_coeff_of_natDegree_eq_two {A B : Type*} [Field A] [Field B] [Algebra A B]
    [CharP A 2] {x : B} (hs : IsSeparable A x) (h2 : (minpoly A x).natDegree = 2) :
    ∃ c₁ c₀ : A, c₁ ≠ 0 ∧ x ^ 2 + algebraMap A B c₁ * x + algebraMap A B c₀ = 0 := by
  have hint : IsIntegral A x := hs.isIntegral
  set f := minpoly A x with hfdef
  have hm : f.Monic := minpoly.monic hint
  have hf : f = X ^ 2 + Polynomial.C (f.coeff 1) * X + Polynomial.C (f.coeff 0) := by
    have h := hm.as_sum
    rw [h2] at h
    refine h.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
      zero_add]
    ring
  refine ⟨f.coeff 1, f.coeff 0, ?_, ?_⟩
  · intro h0
    have hd : derivative f ≠ 0 :=
      (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).1 hs
    apply hd
    rw [hf, h0, map_zero, zero_mul, add_zero, derivative_add, derivative_X_pow, derivative_C,
      add_zero, CharP.cast_eq_zero, map_zero, zero_mul]
  · have h := minpoly.aeval A x
    rw [← hfdef, hf] at h
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
    exact h

/-! ### Proposition 9.21.11 and the Sylow part of Proposition 9.21.12 -/

variable (k) in
/-- The field `C_Δ` as an intermediate field over `C_{Γ₀}`, for `Γ₀ ≤ Δ`. -/
noncomputable def CDI {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) :
    IntermediateField (CD k Gamma0) (HahnSeries ℝ k) :=
  (CD k Δ).toIntermediateField fun x => CD_mono hΔ x.2

variable (k) in
/-- **Proposition 9.21.11 for `C_{Γ₀}`.** Each finite extension `E` of `C_{Γ₀}` of odd
degree is isomorphic over `C_{Γ₀}` to `C_Δ` for some `Δ` of odd index. In the handbook `E` lies in
the algebraically closed field `𝕄`. The defect of `E/C_{Γ₀}` is a power of `2` that divides an odd
number, so `E/C_{Γ₀}` is tame and totally ramified, and Hensel's lemma gives `u^g ∈ E` for each
`g` in the value group `Δ` of `E`. So `E = C_{Γ₀}(u^Δ) = C_Δ`. This statement is not proved
here. `Singularity.T5OddDegreeExtension.oddDegreeExtension` proves it for each algebraically closed
`k` of characteristic `2`. -/
def OddDegreeExtension : Prop :=
  ∀ (E : Type u) [Field E] [Algebra (CD k Gamma0) E] [FiniteDimensional (CD k Gamma0) E],
    Odd (finrank (CD k Gamma0) E) →
      ∃ (Δ : AddSubgroup ℝ) (hΔ : IsOddIndex Δ), Nonempty (E ≃ₐ[CD k Gamma0] CDI k hΔ.1)

/-- **The Sylow part of Proposition 9.21.12 for `C_Δ`.** `QuadraticReduction k` follows from
Proposition 9.21.11 for `C_{Γ₀}` (`OddDegreeExtension k`). -/
theorem quadraticReduction_of_oddDegreeExtension [CharP k 2] (hodd : OddDegreeExtension k) :
    QuadraticReduction k := by
  intro b hb hs hbC
  have : CharP (HahnSeries ℝ k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective 2
  have : CharP (CD k Gamma0) 2 := (CD k Gamma0).subtype.charP Subtype.val_injective 2
  -- The splitting field `N` and the fixed field `E` of a Sylow `2`-subgroup.
  set f := minpoly (CD k Gamma0) b
  have : IsGalois (CD k Gamma0) (SplittingField f) := IsGalois.of_separable_splitting_field hs
  obtain ⟨E, hEodd, r, hEN⟩ := exists_oddDegree_twoPower (F := CD k Gamma0) (N := SplittingField f)
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (CD k Gamma0) E).injective 2
  -- Proposition 9.21.11 gives `E ≅ C_Δ`.
  obtain ⟨Δ, hΔ, ⟨e⟩⟩ := hodd E hEodd
  set L := CDI k hΔ.1
  have hbL : b ∉ CD k Δ := fun h => hbC (mem_CD_gamma0_of_mem_CD hΔ h hb)
  have hbint : IsIntegral L b := hs.isIntegral.tower_top
  -- The map `ψ : C_Δ → E → N`.
  obtain ⟨ψ, hψe, hcomp⟩ : ∃ ψ : L →+* SplittingField f,
      (∀ c : E, ψ (e c) = algebraMap E (SplittingField f) c) ∧
        ψ.comp (algebraMap (CD k Gamma0) L) = algebraMap (CD k Gamma0) (SplittingField f) := by
    refine ⟨(algebraMap E (SplittingField f)).comp (e.symm : L →+* E), fun c => ?_, ?_⟩
    · rw [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.symm_apply_apply]
    · ext c
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes]
      exact (IsScalarTower.algebraMap_apply _ _ _ c).symm
  -- A root `b'` in `N` of the image of the minimal polynomial of `b` over `C_Δ`.
  have hdvd : (minpoly L b).map ψ ∣ f.map (algebraMap (CD k Gamma0) (SplittingField f)) := by
    have h := Polynomial.map_dvd ψ (minpoly.dvd_map_of_isScalarTower (CD k Gamma0) L b)
    rwa [Polynomial.map_map, hcomp] at h
  have hg0 : ((minpoly L b).map ψ).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact (minpoly.degree_pos hbint).ne'
  obtain ⟨b', hb'⟩ := ((SplittingField.splits f).of_dvd
    (Polynomial.map_ne_zero (minpoly.ne_zero hs.isIntegral)) hdvd).exists_eval_eq_zero hg0
  rw [eval_map] at hb'
  -- The embedding `τ : C_Δ(b) → N` over `ψ`.
  obtain ⟨τ, hτL, hτb⟩ : ∃ τ : L⟮b⟯ →+* SplittingField f,
      (∀ l : L, τ (algebraMap L L⟮b⟯ l) = ψ l) ∧ τ (AdjoinSimple.gen L b) = b' := by
    refine ⟨(AdjoinRoot.lift ψ b' hb').comp
      ((adjoinRootEquivAdjoin L hbint).symm : L⟮b⟯ →+* AdjoinRoot (minpoly L b)), fun l => ?_, ?_⟩
    · rw [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes, AdjoinRoot.algebraMap_eq,
        AdjoinRoot.lift_of]
    · rw [RingHom.comp_apply, RingHom.coe_coe, adjoinRootEquivAdjoin_symm_apply_gen,
        AdjoinRoot.lift_root]
  have hτinj : Function.Injective τ := τ.injective
  -- Elements of `C_Δ(b)` that go into `E` lie in `C_Δ`.
  have hbot : ∀ w : L⟮b⟯, τ w ∈ (⊥ : IntermediateField E (SplittingField f)) →
      (w : HahnSeries ℝ k) ∈ CD k Δ := by
    intro w hw
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hw
    have h1 : τ w = τ (algebraMap L L⟮b⟯ (e c)) := by rw [hτL, hψe, hc]
    rw [hτinj h1]
    exact (e c).2
  -- The image of `τ` as an intermediate field over `E`.
  obtain ⟨T, hTmem⟩ : ∃ T : IntermediateField E (SplittingField f),
      ∀ x, x ∈ T ↔ ∃ w, τ w = x :=
    ⟨τ.fieldRange.toIntermediateField fun c =>
      RingHom.mem_fieldRange.2 ⟨algebraMap L L⟮b⟯ (e c), by rw [hτL, hψe]⟩,
      fun _ => RingHom.mem_fieldRange⟩
  have hT : T ≠ ⊥ := by
    intro h
    have hb'T : b' ∈ T := (hTmem b').2 ⟨AdjoinSimple.gen L b, hτb⟩
    rw [h, ← hτb] at hb'T
    exact hbL (hbot _ hb'T)
  -- A step of degree `2` inside the image of `τ`.
  obtain ⟨z', hz'T, hz'bot, hz'2⟩ := exists_natDegree_eq_two_of_finrank_eq_two_pow hEN T hT
  obtain ⟨w, rfl⟩ := (hTmem z').1 hz'T
  obtain ⟨c₁, c₀, hc₁, heq⟩ :=
    exists_coeff_of_natDegree_eq_two (Algebra.IsSeparable.isSeparable E (τ w)) hz'2
  have hwL : w ^ 2 + algebraMap L L⟮b⟯ (e c₁) * w + algebraMap L L⟮b⟯ (e c₀) = 0 := by
    apply hτinj
    rw [map_zero, ← heq, map_add, map_add, map_mul, map_pow, hτL, hτL, hψe, hψe]
  have hwK : (w : HahnSeries ℝ k) ^ 2 + (e c₁ : HahnSeries ℝ k) * w + (e c₀ : HahnSeries ℝ k) =
      0 := by
    have h := congrArg (fun y : L⟮b⟯ => (y : HahnSeries ℝ k)) hwL
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_pow,
      IntermediateField.coe_zero] at h
    exact h
  -- `w ∈ H_Δ \ C_Δ`, so `w` has no best approximation in `C_Δ`.
  have hwH : (w : HahnSeries ℝ k) ∈ HD k Δ := by
    have hle : L⟮b⟯ ≤ (HD k Δ).toIntermediateField fun x => CD_le_HD hΔ.1 x.2 :=
      adjoin_simple_le_iff.2 (HD_mono hΔ.1 hb)
    exact hle w.2
  have hwC : (w : HahnSeries ℝ k) ∉ CD k Δ := by
    intro h
    apply hz'bot
    have h1 : w = algebraMap L L⟮b⟯ ⟨w, h⟩ := Subtype.ext rfl
    rw [h1, hτL]
    have h2 : (⟨w, h⟩ : L) = e (e.symm ⟨w, h⟩) := (e.apply_symm_apply _).symm
    rw [h2, hψe]
    exact IntermediateField.algebraMap_mem _ _
  refine ⟨Δ, hΔ, w, e c₁, e c₀, (e c₁).2, (e c₀).2, ?_, hwK,
    noBestApprox_of_mem_HD hΔ.1 hwH hwC⟩
  intro h
  apply hc₁
  have h1 : e c₁ = 0 := Subtype.ext h
  simpa using h1

/-- **Corollary 9.31.7 from Proposition 9.21.11.** If `OddDegreeExtension k` holds for each
algebraically closed field `k` of characteristic `2`, then `AlgMaxStatement` holds. -/
theorem algMaxStatement_of_oddDegreeExtension
    (h : ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k], OddDegreeExtension k) :
    AlgMaxStatement :=
  algMaxStatement_of_quadraticReduction fun k _ _ _ =>
    quadraticReduction_of_oddDegreeExtension (h k)

end Singularity.T5QuadraticReduction
