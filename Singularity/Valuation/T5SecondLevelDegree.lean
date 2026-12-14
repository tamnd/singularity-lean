/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5AlgebraicPart

/-!
# The degrees of `A(U)` over `N(U)`, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Volume 9, Section 9.71 of the handbook. It proves the named statement `SecondLevelTowerDegree` (Theorem 9.71.9, part 2, with the elements `rₙ` of Step 8 of the proof of Theorem 9.71.8). With the named statements `AlgebraicPartSeparable` and `AlgebraicPartLinearDisjoint` of `Singularity.Valuation.T5AlgebraicPart`, it proves `ExchangeFailureFieldExists` from `CriterionPartThree` only.

Put `U = k(x, t₂)` and `N(U) = h(U)`. Step 8 of the proof of Theorem 9.71.8 uses the additive map `Dₙ(w) = ∑_{j < n} mⱼ Bₙ,ₙ₋₁₋ⱼ(w)` (the handbook writes `Dₙ = ∑_{j=1}^n m_{j-1}A^{(j,n)}`). In Lean, `Dₙ` is the local function `FexSetting.stepEightD`, and `rₙ = sₙ + vₙ` is the local element of the proof of `FexSetting.secondLevelTowerDegree_of`. These are not the objects `rₙ`, `Dₙ` and `Vₙ` of Sections 9.85 to 9.87 of the handbook.

## Main results

* `orderTop_eval_eq_of_kaplansky`: **the valued conjugation** (Kaplansky's lemma, [Kap42], as in the proof of Lemma 9.5.45). Let `y, y'` have `ν(y - γ) < ν(y - y')` for each `γ` algebraic over `K`, and let `T(y) = T(y') = t` for a polynomial `T` over `K`. Then `ν(P(y')) = ν(P(y))` for each polynomial `P` with coefficients in `K(t)`.
* `FexSetting.exists_stepEight_v`: Step 8 of the proof of Theorem 9.71.8. There is `vₙ` with `Dₙ(vₙ) = t₂ - aₙ` and `ν(vₙ) = θₙ + σₙ₊₁`.
* `FexSetting.stepEightD_ne_zero_of_kap_lt`: Step 8 of the proof of Theorem 9.71.8. If `ν(w) > κₙ`, then `Dₙ(w) ≠ 0`.
* `FexSetting.lt_orderTop_of_stepEightD_eq_zero`: **Theorem 9.71.9, part 1.** Each root `w` of `Dₙ` has `ν(w) > μₙ = 1/Qₙ`.
* `FexSetting.monic_GU` and `FexSetting.separable_GU`: the polynomial `Rₙ(X) - t₂` over `U` is monic and separable of degree `Qₙ/q₁`.
* `FexSetting.secondLevelTowerDegree_of` and `secondLevelTowerDegree_holds`: **Theorem 9.71.9, part 2.** For `n ≥ 2`, `rₙ ∈ F^h`, `rₙ` is algebraic over `U`, and `[N(U)(rₙ) : N(U)] = Qₙ/q₁`. So the named statement `SecondLevelTowerDegree` holds.
* `exchangeFailureFieldExists_of_criterionPartThree`: `ExchangeFailureFieldExists` from the named statement `CriterionPartThree` (Theorem 9.11.3, part 3) only.

## References

* The handbook, Volume 9, Section 9.71 (Step 8 of the proof of Theorem 9.71.8, and Theorem 9.71.9, parts 1 and 2), Lemmas 9.5.27, 9.5.44 and 9.5.45.
* [Kap42] I. Kaplansky, Maximal fields with valuations.
-/

universe u

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5CoefficientCriterion

/-! ### Two general lemmas -/

/-- A strict lower bound for the order of a finite sum. -/
theorem lt_orderTop_finset_sum {k : Type*} [Field k] {ι : Type*} (s : Finset ι)
    (f : ι → HahnSeries ℝ k) {a : WithTop ℝ} (ha : a ≠ ⊤) (h : ∀ i ∈ s, a < (f i).orderTop) :
    a < (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [lt_top_iff_ne_top] using ha
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) min_orderTop_le_orderTop_add

/-- **The valued conjugation** (Kaplansky's lemma, [Kap42], as in the proof of Lemma 9.5.45 of the handbook). Let `K` be a field in `𝕄 = HahnSeries ℝ k`, and let `y, y' ∈ 𝕄` have `ν(y - γ) < ν(y - y')` for each `γ` algebraic over `K`. Let `T` be a polynomial over `K` with `T(y) = T(y') = t`. Then `ν(P(y')) = ν(P(y))` for each polynomial `P` with coefficients in `K(t)`. The elements `y` and `y'` are transcendental over `K`, and the `K`-isomorphism `K(y) → K(y')` preserves the values and fixes `K(t)`. -/
theorem orderTop_eval_eq_of_kaplansky {k : Type*} [Field k] [IsAlgClosed (HahnSeries ℝ k)]
    (K : IntermediateField k (HahnSeries ℝ k)) {y y' : HahnSeries ℝ k} (t : HahnSeries ℝ k)
    (hkap : ∀ γ : HahnSeries ℝ k, IsAlgebraic K γ → (y - γ).orderTop < (y - y').orderTop)
    (T : Polynomial K) (hTy : aeval y T = t) (hTy' : aeval y' T = t)
    (P : Polynomial (HahnSeries ℝ k)) (hP : ∀ i, P.coeff i ∈ K⟮t⟯) :
    (P.eval y').orderTop = (P.eval y).orderTop := by
  have hty : Transcendental K y := fun h => by
    have := hkap y h
    rw [sub_self, orderTop_zero] at this
    exact not_top_lt this
  have hty' : Transcendental K y' := fun h => lt_irrefl _ (hkap y' h)
  let φ : K⟮y⟯ ≃ₐ[K] K⟮y'⟯ := (RatFunc.algEquivOfTranscendental y hty).symm.trans
    (RatFunc.algEquivOfTranscendental y' hty')
  have hφ : ∀ g : Polynomial K,
      φ (aeval (AdjoinSimple.gen K y) g) = aeval (AdjoinSimple.gen K y') g := by
    intro g
    simp [φ]
  have hφgen : φ (AdjoinSimple.gen K y) = AdjoinSimple.gen K y' := by
    simpa using hφ X
  -- The valuation of `𝕄`.
  let v := (vsAlong k (RingHom.id (HahnSeries ℝ k))).valuation
  have hv : ∀ a b : HahnSeries ℝ k, v a = v b ↔ a.orderTop = b.orderTop := by
    intro a b
    rw [le_antisymm_iff, le_antisymm_iff, vsAlong_le_iff, vsAlong_le_iff]
    simp only [RingHom.id_apply]
    exact and_comm
  -- Kaplansky's lemma for the polynomials over `K`.
  have hkap' : ∀ g : Polynomial K, v (aeval y' g) = v (aeval y g) := by
    intro g
    rw [aeval_def, aeval_def, ← eval_map, ← eval_map]
    refine valuation_eval_eq_of_lt_roots v _ fun γ hγ => ?_
    rw [vsAlong_lt_iff]
    simp only [RingHom.id_apply]
    have hg0 : g.map (algebraMap K (HahnSeries ℝ k)) ≠ 0 := ne_zero_of_mem_roots hγ
    have hγalg : IsAlgebraic K γ := by
      refine ⟨g, fun h => hg0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [aeval_def, ← eval_map]
      exact (mem_roots hg0).1 hγ
    exact hkap γ hγalg
  -- The isomorphism preserves the values.
  have hvalφ : ∀ a : K⟮y⟯, v (φ a : HahnSeries ℝ k) = v (a : HahnSeries ℝ k) := by
    intro a
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K _).1 a.2
    have ha : a = aeval (AdjoinSimple.gen K y) r / aeval (AdjoinSimple.gen K y) s := by
      apply Subtype.ext
      rw [hrs, IntermediateField.coe_div, AdjoinSimple.coe_aeval_gen_apply,
        AdjoinSimple.coe_aeval_gen_apply]
    rw [ha, map_div₀, hφ, hφ, IntermediateField.coe_div, IntermediateField.coe_div,
      AdjoinSimple.coe_aeval_gen_apply, AdjoinSimple.coe_aeval_gen_apply,
      AdjoinSimple.coe_aeval_gen_apply, AdjoinSimple.coe_aeval_gen_apply, map_div₀, map_div₀,
      hkap', hkap']
  -- `t = T(y) = T(y')`.
  obtain ⟨tY, htY⟩ : ∃ t', t' = aeval (AdjoinSimple.gen K y) T := ⟨_, rfl⟩
  have htYc : (tY : HahnSeries ℝ k) = t := by
    rw [htY, AdjoinSimple.coe_aeval_gen_apply, hTy]
  have hφt : (φ tY : HahnSeries ℝ k) = t := by
    rw [htY, hφ, AdjoinSimple.coe_aeval_gen_apply, hTy']
  have ht : t ∈ K⟮y⟯ := htYc ▸ tY.2
  -- The isomorphism fixes `K(t)`.
  have hfix : ∀ a : K⟮y⟯, (a : HahnSeries ℝ k) ∈ K⟮t⟯ → (φ a : HahnSeries ℝ k) = a := by
    intro a ha
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K _).1 ha
    have ha' : a = aeval tY r / aeval tY s := by
      apply Subtype.ext
      rw [hrs, IntermediateField.coe_div, FexSetting.coe_aeval_mem, FexSetting.coe_aeval_mem, htYc]
    have hφa : ∀ g : Polynomial K, φ (aeval tY g) = aeval (φ tY) g := fun g =>
      (aeval_algHom_apply (φ : K⟮y⟯ →ₐ[K] K⟮y'⟯) tY g).symm
    rw [ha', map_div₀, hφa, hφa]
    simp only [IntermediateField.coe_div, FexSetting.coe_aeval_mem, hφt, htYc]
  -- The lift of `P` to `K(y)`.
  have hle : K⟮t⟯ ≤ K⟮y⟯ := adjoin_simple_le_iff.2 ht
  have hlift : P ∈ lifts (algebraMap K⟮y⟯ (HahnSeries ℝ k)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨P.coeff i, hle (hP i)⟩, rfl⟩
  obtain ⟨P₁, hP₁⟩ := (mem_lifts P).1 hlift
  have hP₂ : (P₁.map (φ : K⟮y⟯ →+* K⟮y'⟯)).map (algebraMap K⟮y'⟯ (HahnSeries ℝ k)) = P := by
    refine Polynomial.ext fun i => ?_
    rw [coeff_map, coeff_map, ← hP₁, coeff_map]
    change ((φ (P₁.coeff i) : K⟮y'⟯) : HahnSeries ℝ k) = (P₁.coeff i : HahnSeries ℝ k)
    refine hfix _ ?_
    have : (P₁.coeff i : HahnSeries ℝ k) = P.coeff i := by
      rw [← hP₁, coeff_map]
      rfl
    rw [this]
    exact hP i
  have he : P.eval y = ((P₁.eval (AdjoinSimple.gen K y) : K⟮y⟯) : HahnSeries ℝ k) := by
    rw [← hP₁, ← FexSetting.eval_map_mem, AdjoinSimple.coe_gen]
  have he' : P.eval y' = ((φ (P₁.eval (AdjoinSimple.gen K y)) : K⟮y'⟯) : HahnSeries ℝ k) := by
    have h1 := FexSetting.eval_map_mem K⟮y'⟯ (AdjoinSimple.gen K y') (P₁.map (φ : K⟮y⟯ →+* K⟮y'⟯))
    rw [AdjoinSimple.coe_gen, hP₂, ← hφgen] at h1
    rw [h1]
    congr 1
    rw [eval_map]
    exact eval₂_at_apply (φ : K⟮y⟯ →+* K⟮y'⟯) _
  rw [← hv, he, he', hvalφ]

/-! ### The sums of tower polynomials -/

section SumTP

variable {R : Type*} [CommRing R]

/-- The polynomial `∑_{j < n} aⱼ T_{n,n-1-j}(X) - t` over a ring `R`. -/
noncomputable def sumTP (q : ℕ → ℕ) (z : R) (c a : ℕ → R) (t : R) (n : ℕ) : R[X] :=
  ∑ j ∈ Finset.range n, Polynomial.C (a j) * TP q z c n (n - 1 - j) - Polynomial.C t

theorem map_sumTP {R' : Type*} [CommRing R'] (f : R →+* R') (q : ℕ → ℕ) (z : R) (c a : ℕ → R)
    (t : R) (n : ℕ) :
    (sumTP q z c a t n).map f = sumTP q (f z) (fun i => f (c i)) (fun j => f (a j)) (f t) n := by
  rw [sumTP, sumTP, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_C]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_TP]

/-- In characteristic `p`, with each `q i` a multiple of `p`, the derivative of `∑_{j < n} aⱼ T_{n,n-1-j}(X) - t` is the constant `∑_{j < n} aⱼ(-z)^{n-1-j}`. -/
theorem derivative_sumTP (q : ℕ → ℕ) (z : R) (c a : ℕ → R) (t : R) (n : ℕ)
    (hq : ∀ i, (q i : R) = 0) :
    derivative (sumTP q z c a t n) =
      Polynomial.C (∑ j ∈ Finset.range n, a j * (-z) ^ (n - 1 - j)) := by
  rw [sumTP, derivative_sub, derivative_C, sub_zero, derivative_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul, derivative_TP _ _ _ _ hq, ← map_mul]

/-- Over a domain, with each `q i ≥ 2` and `a₀ = 1`, the polynomial `∑_{j < n} aⱼ T_{n,n-1-j}(X) - t` is monic of degree `∏_{i < n-1} q(n - i)`. -/
theorem monic_sumTP [IsDomain R] (q : ℕ → ℕ) (hq : ∀ i, 2 ≤ q i) (z : R) (c a : ℕ → R)
    (ha : a 0 = 1) (t : R) (n : ℕ) (hn : 1 ≤ n) :
    (sumTP q z c a t n).Monic ∧
      (sumTP q z c a t n).natDegree = ∏ i ∈ Finset.range (n - 1), q (n - i) := by
  set P : ℕ → ℕ := fun l => ∏ i ∈ Finset.range l, q (n - i) with hP
  have hPpos : ∀ l, 0 < P l := fun l =>
    Finset.prod_pos fun i _ => by have := hq (n - i); omega
  have hPmono : StrictMono P := strictMono_nat_of_lt_succ fun l => by
    have h1 : P (l + 1) = P l * q (n - l) := Finset.prod_range_succ _ _
    have h2 := hq (n - l)
    have h3 := hPpos l
    rw [h1]
    nlinarith
  have hTP : ∀ l, (TP q z c n l).Monic ∧ (TP q z c n l).natDegree = P l :=
    fun l => monic_TP q z c n hq l
  set Q := ∑ j ∈ Finset.range (n - 1), Polynomial.C (a (j + 1)) * TP q z c n (n - 1 - (j + 1))
    with hQ
  have hsplit : ∑ j ∈ Finset.range n, Polynomial.C (a j) * TP q z c n (n - 1 - j) =
      Q + TP q z c n (n - 1) := by
    rw [show Finset.range n = Finset.range (n - 1 + 1) by rw [Nat.sub_add_cancel hn],
      Finset.sum_range_succ', ha, map_one, one_mul, Nat.sub_zero]
  have hQdeg : Q.natDegree ≤ P (n - 1) - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(hTP _).2]
    have := hPmono (show n - 1 - (j + 1) < n - 1 by omega)
    omega
  have hQlt : Q.degree < (TP q z c n (n - 1)).degree := by
    refine degree_lt_degree ?_
    rw [(hTP _).2]
    have := hPpos (n - 1)
    omega
  have hmon : (Q + TP q z c n (n - 1)).Monic := (hTP _).1.add_of_right hQlt
  have hdeg : (Q + TP q z c n (n - 1)).natDegree = P (n - 1) := by
    rw [natDegree_add_eq_right_of_degree_lt hQlt, (hTP _).2]
  rw [sumTP, hsplit]
  refine ⟨hmon.sub_of_left (lt_of_le_of_lt degree_C_le ?_), by rw [natDegree_sub_C, hdeg]⟩
  rw [← natDegree_pos_iff_degree_pos, hdeg]
  exact hPpos _

/-- The image of `∑_{j < n} aⱼ(-z)^{n-1-j}` under a ring homomorphism. -/
theorem map_sum_mul_neg_pow {R' : Type*} [CommRing R'] (f : R →+* R') (z : R) (a : ℕ → R)
    (w : R') (b : ℕ → R') (hz : f z = w) (ha : ∀ j, f (a j) = b j) (n : ℕ) :
    f (∑ j ∈ Finset.range n, a j * (-z) ^ (n - 1 - j)) =
      ∑ j ∈ Finset.range n, b j * (-w) ^ (n - 1 - j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_neg, hz, ha]

end SumTP

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-! ### The field `U = k(x, t₂)` in `Ω` -/

theorem Qn_le_Qn {a b : ℕ} (h : a ≤ b) : (Qn S.q₁ a : ℝ) ≤ Qn S.q₁ b := by
  have : Qn S.q₁ a ≤ Qn S.q₁ b := Finset.prod_le_prod_of_subset_of_one_le
    (Finset.range_mono h) fun i _ _ => one_le_qn S.one_le_q₁ (i + 1)
  exact_mod_cast this

theorem Qn_one : (Qn S.q₁ 1 : ℝ) = S.q₁ := by simp [Qn, qn]

theorem θsum_mem (j : ℕ) : (∑ i ∈ Finset.range j, S.θ (i + 1)) ∈ gam :=
  AddSubgroup.sum_mem _ fun i _ => S.θ_mem (i + 1) (by omega)

/-- The field `U = k(x, t₂)` of `Ω`. -/
noncomputable abbrev Uom : IntermediateField k S.Om := baseIn k S.Om S.x S.u₂

theorem xM_mem_map_Uom (i : Fin 2) : xM k i ∈ S.Uom.map S.ψ :=
  (mem_map _).2 ⟨_, S.mem_baseIn S.u₂ (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)), rfl⟩

theorem exists_single_Uom {g : ℝ} (hg : g ∈ gam) : ∃ a ∈ S.Uom, S.ψ a = single g (1 : k) :=
  (mem_map _).1 (single_mem_of_mem_gam _ (S.xM_mem_map_Uom 0) (S.xM_mem_map_Uom 1) hg)

/-- The element `z = x₁` of `U`. -/
noncomputable def zU : S.Uom :=
  ⟨algebraMap S.F S.Om (S.x 0),
    S.mem_baseIn S.u₂ (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))⟩

/-- The element `t₂` of `U`. -/
noncomputable def tU : S.Uom :=
  ⟨algebraMap S.F S.Om S.u₂, S.mem_baseIn S.u₂ (subset_adjoin k _ (Set.mem_insert _ _))⟩

/-- The element `cᵢ` of `U`. -/
noncomputable def cU (i : ℕ) : S.Uom :=
  ⟨(S.exists_single_Uom (S.ε_div_mem (i - 1))).choose,
    (S.exists_single_Uom (S.ε_div_mem (i - 1))).choose_spec.1⟩

/-- The element `mⱼ` of `U`. -/
noncomputable def mU (j : ℕ) : S.Uom :=
  ⟨(S.exists_single_Uom (S.θsum_mem j)).choose, (S.exists_single_Uom (S.θsum_mem j)).choose_spec.1⟩

/-- The embedding of `U` in `𝕄`. -/
noncomputable abbrev fU : S.Uom →+* HahnSeries ℝ k :=
  (algebraMap S.Om (HahnSeries ℝ k)).comp (algebraMap S.Uom S.Om)

theorem fU_zU : S.fU S.zU = xM k 0 := rfl

theorem fU_tU : S.fU S.tU = S.t₂ := rfl

theorem fU_cU (i : ℕ) : S.fU (S.cU i) = cn k S.q₁ S.ε i :=
  (S.exists_single_Uom (S.ε_div_mem (i - 1))).choose_spec.2

theorem fU_mU (j : ℕ) : S.fU (S.mU j) = mn k S.θ j :=
  (S.exists_single_Uom (S.θsum_mem j)).choose_spec.2

theorem mU_zero : S.mU 0 = 1 := by
  refine S.fU.injective ?_
  rw [fU_mU, map_one, mn, Finset.sum_range_zero, single_zero_one]

/-- The value of a polynomial over `U` at an element of `Ω`, in `𝕄`. -/
theorem coe_aeval_Uom (g : Polynomial S.Uom) (a : S.Om) :
    ((aeval a g : S.Om) : HahnSeries ℝ k) = (g.map S.fU).eval (a : HahnSeries ℝ k) := by
  rw [eval_map, aeval_def]
  exact hom_eval₂ g _ (algebraMap S.Om (HahnSeries ℝ k)) a

theorem coe_mem_of_mem_Uom {a : S.Om} (ha : a ∈ S.Uom) :
    (a : HahnSeries ℝ k) ∈ (kx k)⟮S.t₂⟯ := by
  obtain ⟨c, hc, rfl⟩ := (mem_map _).1 ha
  set L : IntermediateField k (HahnSeries ℝ k) := ((kx k)⟮S.t₂⟯).restrictScalars k with hL
  have hle : (adjoin k (insert S.u₂ (Set.range S.x))).map S.F.val ≤ L := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | ⟨i, rfl⟩
    · have h : S.F.val S.u₂ = S.t₂ := rfl
      rw [h, SetLike.mem_coe, hL, mem_restrictScalars]
      exact mem_adjoin_simple_self (kx k) S.t₂
    · have h : S.F.val (S.x i) = xM k i := rfl
      rw [h, SetLike.mem_coe, hL, mem_restrictScalars]
      exact ((kx k)⟮S.t₂⟯).algebraMap_mem (⟨xM k i, xM_mem_kx i⟩ : kx k)
  have h : S.F.val c ∈ L := hle ((mem_map _).2 ⟨c, hc, rfl⟩)
  rw [hL, mem_restrictScalars] at h
  exact h

/-! ### The polynomial `Rₙ(X) - t₂` over `U` -/

/-- The polynomial `Rₙ(X) - t₂ = ∑_{j < n} mⱼ T_{n,n-1-j}(X) - t₂` over `U` of Step 8 of the proof of Theorem 9.71.8. -/
noncomputable def GU (n : ℕ) : Polynomial S.Uom :=
  sumTP (qn S.q₁) S.zU S.cU S.mU S.tU n

theorem map_GU (n : ℕ) : (S.GU n).map S.fU =
    ∑ j ∈ Finset.range n, Polynomial.C (mn k S.θ j) * S.TPM n (n - 1 - j) -
      Polynomial.C S.t₂ := by
  have hfc : (fun i => S.fU (S.cU i)) = cn k S.q₁ S.ε := funext S.fU_cU
  have hfm : (fun j => S.fU (S.mU j)) = mn k S.θ := funext S.fU_mU
  rw [GU, map_sumTP, hfc, hfm, fU_zU, fU_tU]
  rfl

/-- `Rₙ(X) - t₂` is monic of degree `Qₙ/q₁` over `U`. -/
theorem monic_GU (n : ℕ) (hn : 1 ≤ n) :
    (S.GU n).Monic ∧ (S.GU n).natDegree = Qn S.q₁ n / S.q₁ := by
  obtain ⟨h1, h2⟩ := monic_sumTP (qn S.q₁) S.two_le_qn S.zU S.cU S.mU S.mU_zero S.tU n hn
  refine ⟨h1, ?_⟩
  have hq : 0 < S.q₁ := lt_of_lt_of_le (by norm_num) S.le_q₁
  have h3 : Qn S.q₁ n = ∏ i ∈ Finset.range n, qn S.q₁ (n - i) := by
    rw [Qn, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    omega
  rw [GU, h2, h3, show Finset.range n = Finset.range (n - 1 + 1) by rw [Nat.sub_add_cancel hn],
    Finset.prod_range_succ, show n - (n - 1) = 1 by omega, show qn S.q₁ 1 = S.q₁ by simp [qn],
    Nat.mul_div_cancel _ hq]

variable [CharP k p]

/-! ### The map `Dₙ` of Step 8 -/

/-- The additive map `Dₙ(w) = ∑_{j < n} mⱼ Bₙ,ₙ₋₁₋ⱼ(w)` of Step 8 of the proof of Theorem 9.71.8. The handbook writes `Dₙ = ∑_{j=1}^n m_{j-1}A^{(j,n)}`. This local name is not the object `Dₙ` of Sections 9.85 to 9.87. -/
noncomputable def stepEightD (n : ℕ) (w : HahnSeries ℝ k) : HahnSeries ℝ k :=
  ∑ j ∈ Finset.range n, mn k S.θ j * S.toFexData.Bop n (n - 1 - j) w

theorem stepEightD_add (n : ℕ) (a b : HahnSeries ℝ k) :
    S.stepEightD n (a + b) = S.stepEightD n a + S.stepEightD n b := by
  simp only [stepEightD, map_add, mul_add, Finset.sum_add_distrib]

theorem stepEightD_zero (n : ℕ) : S.stepEightD n 0 = 0 := by
  simp [stepEightD]

theorem stepEightD_eq (n : ℕ) (hn : 1 ≤ n) (w : HahnSeries ℝ k) :
    S.stepEightD n w = S.toFexData.Nop n w + mn k S.θ (n - 1) * w := by
  rw [stepEightD, FexData.Nop_apply]
  have h := Finset.sum_range_succ (fun j => mn k S.θ j * S.toFexData.Bop n (n - 1 - j) w) (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  rw [h, Nat.sub_self, FexData.Bop_zero]

/-- The value of `Rₙ(X) - t₂` at `sₙ + w`: it is `aₙ + Dₙ(w) - t₂`. -/
theorem eval_map_GU (n : ℕ) (w : HahnSeries ℝ k) :
    ((S.GU n).map S.fU).eval (S.s n + w) = an k S.θ S.s n + S.stepEightD n w - S.t₂ := by
  rw [S.map_GU, eval_sub, eval_C, eval_finsetSum, an, stepEightD, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [eval_mul, eval_C, S.eval_TPM_add, S.eval_TPM_s n _ (by omega),
    show n - (n - 1 - j) = j + 1 by omega, mul_add]

theorem coe_aeval_GU (n : ℕ) (r : S.Om) :
    ((aeval r (S.GU n) : S.Om) : HahnSeries ℝ k) =
      an k S.θ S.s n + S.stepEightD n ((r : HahnSeries ℝ k) - S.s n) - S.t₂ := by
  rw [coe_aeval_Uom, ← S.eval_map_GU, add_sub_cancel]

/-- The polynomial `Rₙ = ∑_{j < n} mⱼ S_{n,j+1}` of Step 8 over a field `K` of `𝕄` that contains `z`, the `cᵢ` and the `mⱼ`. -/
noncomputable def RK (K : IntermediateField k (HahnSeries ℝ k)) (hz : xM k 0 ∈ K)
    (hc : ∀ i, cn k S.q₁ S.ε i ∈ K) (hm : ∀ j, mn k S.θ j ∈ K) (n : ℕ) : Polynomial K :=
  ∑ j ∈ Finset.range n,
    Polynomial.C (⟨mn k S.θ j, hm j⟩ : K) * S.toFexData.SP K hz hc n (n - 1 - j)

/-- `Rₙ(sₙ + w) = aₙ + Dₙ(w)`. -/
theorem aeval_RK (K : IntermediateField k (HahnSeries ℝ k)) (hz : xM k 0 ∈ K)
    (hc : ∀ i, cn k S.q₁ S.ε i ∈ K) (hm : ∀ j, mn k S.θ j ∈ K) (n : ℕ) (w : HahnSeries ℝ k) :
    aeval (S.s n + w) (S.RK K hz hc hm n) = an k S.θ S.s n + S.stepEightD n w := by
  simp only [RK, map_sum, map_mul, aeval_C, IntermediateField.algebraMap_apply,
    FexData.aeval_SP_add]
  rw [an, stepEightD, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [FexData.aeval_SP_s _ _ _ _ _ _ (by omega), show n - (n - 1 - j) = j + 1 by omega, mul_add]

/-- **The element `vₙ` of Step 8 of the proof of Theorem 9.71.8.** For `n ≥ 1` there is `v` with `Dₙ(v) = t₂ - aₙ` and `ν(v) = θₙ + σₙ₊₁`. -/
theorem exists_stepEight_v (n : ℕ) (hn : 1 ≤ n) :
    ∃ v : HahnSeries ℝ k, S.stepEightD n v = S.t₂ - an k S.θ S.s n ∧
      v.orderTop = ((S.θ n + sig S.q₁ S.ε (n + 1) : ℝ) : WithTop ℝ) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, ∑ i ∈ Finset.range (n - 1), S.θ (i + 1) = μ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, S.θ n + sig S.q₁ S.ε (n + 1) = β := ⟨_, rfl⟩
  have hq16 := S.sixteen_le_qn n
  have hκ := S.kap_lt_θ n hn
  have hσ := S.sig_pos (n + 1)
  have hβκ : 1 < ((qn S.q₁ n : ℝ) - 1) * β := by
    have hne : (qn S.q₁ n : ℝ) - 1 ≠ 0 := by linarith
    have h1 : ((qn S.q₁ n : ℝ) - 1) * kap S.q₁ n = 1 := by
      rw [kap]
      field_simp
    have h2 := mul_lt_mul_of_pos_left (show kap S.q₁ n < β by linarith)
      (show (0 : ℝ) < (qn S.q₁ n : ℝ) - 1 by linarith)
    linarith
  -- The value of `t₂ - aₙ` is `ρₙ = μ + β`.
  have hsplit := Finset.sum_range_succ (fun i => S.θ (i + 1)) (n - 1)
  rw [Nat.sub_add_cancel hn, hμ] at hsplit
  have hT : (S.t₂ - an k S.θ S.s n).orderTop = ((μ + β : ℝ) : WithTop ℝ) := by
    rw [S.t₂_lim, S.toFexData.orderTop_an_succ_sub n, hsplit, ← hβ]
    congr 1
    ring
  -- The map `L = m⁻¹ N`, with `m = mₙ₋₁ = t^μ`.
  have hm : mn k S.θ (n - 1) = single μ (1 : k) := by
    rw [mn, hμ]
  have hmm : mn k S.θ (n - 1) * single (-μ) (1 : k) = 1 := by
    rw [hm, single_mul_single, add_neg_cancel, mul_one, single_zero_one]
  let L : HahnSeries ℝ k →+ HahnSeries ℝ k :=
    (AddMonoidHom.mulLeft (single (-μ) (1 : k))).comp (S.toFexData.Nop n)
  have hL : ∀ (w : HahnSeries ℝ k) (c : ℝ), β ≤ c → (c : WithTop ℝ) ≤ w.orderTop →
      ((c + 1 / 2 : ℝ) : WithTop ℝ) ≤ (L w).orderTop := by
    intro w c hc hw
    have hc1 : 1 < ((qn S.q₁ n : ℝ) - 1) * c := by nlinarith
    have h := S.toFexData.le_orderTop_Nop n hc1 (by linarith [S.kap_pos n]) hw
    rw [hμ] at h
    change _ ≤ (single (-μ) (1 : k) * S.toFexData.Nop n w).orderTop
    rw [orderTop_mul, orderTop_single_one]
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl h)
    rw [← WithTop.coe_add, WithTop.coe_eq_coe]
    ring
  -- The solution `v` of `D v = t₂ - aₙ`.
  have hy₀ : (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop = (β : WithTop ℝ) := by
    rw [orderTop_mul, orderTop_single_one, hT, ← WithTop.coe_add, WithTop.coe_eq_coe]
    ring
  obtain ⟨v, hv, hvy⟩ := exists_add_map_eq L (by norm_num : (0 : ℝ) < 1 / 2) hL _ hy₀.ge
  have hvval : v.orderTop = (β : WithTop ℝ) := by
    have hlt : (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop <
        (v - single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop := by
      rw [hy₀]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) hvy
    rw [← add_sub_cancel (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)) v,
      orderTop_add_eq_left hlt, hy₀]
  refine ⟨v, ?_, by rw [hvval, hβ]⟩
  have h2 : v + single (-μ) (1 : k) * S.toFexData.Nop n v =
      single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n) := hv
  rw [S.stepEightD_eq n hn]
  calc S.toFexData.Nop n v + mn k S.θ (n - 1) * v
      = mn k S.θ (n - 1) * (v + single (-μ) (1 : k) * S.toFexData.Nop n v) := by
        rw [mul_add, ← mul_assoc, hmm, one_mul, add_comm]
    _ = S.t₂ - an k S.θ S.s n := by rw [h2, ← mul_assoc, hmm, one_mul]

/-- **The roots of `Dₙ` are far from `vₙ`** (Step 8 of the proof of Theorem 9.71.8). If `ν(w) = c > κₙ`, then `Dₙ(w) ≠ 0`. So each root `w ≠ 0` of `Dₙ` has `ν(w) ≤ κₙ < ν(vₙ)`. -/
theorem stepEightD_ne_zero_of_kap_lt (n : ℕ) (hn : 1 ≤ n) {w : HahnSeries ℝ k} {c : ℝ}
    (hc : 1 < ((qn S.q₁ n : ℝ) - 1) * c) (hc0 : 0 < c) (hw : w.orderTop = c) :
    S.stepEightD n w ≠ 0 := by
  have hN := S.toFexData.le_orderTop_Nop n hc hc0 hw.ge
  have hm : (mn k S.θ (n - 1) * w).orderTop =
      (((∑ i ∈ Finset.range (n - 1), S.θ (i + 1)) + c : ℝ) : WithTop ℝ) := by
    rw [orderTop_mul, FexData.orderTop_mn, hw, ← WithTop.coe_add]
  have hlt : (mn k S.θ (n - 1) * w).orderTop < (S.toFexData.Nop n w).orderTop := by
    rw [hm]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) hN
  rw [S.stepEightD_eq n hn, add_comm]
  intro h0
  have h1 := orderTop_add_eq_left hlt
  rw [h0, orderTop_zero, hm] at h1
  exact WithTop.top_ne_coe h1

/-- If `ν(u) = a` with `(qᵢ - 1)a < 1`, then `ν(Aᵢ(u)) = qᵢa`. -/
theorem orderTop_Aop_of (i : ℕ) {u : HahnSeries ℝ k} {a : ℝ} (hu : u.orderTop = a)
    (ha : ((qn S.q₁ i : ℝ) - 1) * a < 1) :
    (S.toFexData.Aop i u).orderTop = (((qn S.q₁ i : ℝ) * a : ℝ) : WithTop ℝ) := by
  rw [FexData.Aop_apply]
  have hpow := orderTop_pow_of_eq hu (qn S.q₁ i)
  have hzu : (xM k 0 * u).orderTop = ((1 + a : ℝ) : WithTop ℝ) := by
    rw [orderTop_mul, FexData.orderTop_xM_zero, hu, ← WithTop.coe_add]
  rw [orderTop_sub (by rw [hpow, hzu, WithTop.coe_lt_coe]; linarith), hpow]

/-- If `ν(w) = c ≤ 1/Qₙ`, then `ν(Bₙ,ⱼ(w)) = cQₙ/Qₙ₋ⱼ` for `j ≤ n`. -/
theorem orderTop_Bop_of_le (n : ℕ) {w : HahnSeries ℝ k} {c : ℝ} (hw : w.orderTop = c)
    (hc : c * Qn S.q₁ n ≤ 1) (j : ℕ) (hj : j ≤ n) :
    (S.toFexData.Bop n j w).orderTop = ((c * Qn S.q₁ n / Qn S.q₁ (n - j) : ℝ) : WithTop ℝ) := by
  induction j with
  | zero =>
    rw [FexData.Bop_zero, hw, Nat.sub_zero, mul_div_assoc, div_self (S.Qpos n).ne', mul_one]
  | succ j ih =>
    obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
    have hm' : n - (j + 1) = m := by omega
    have h := ih (by omega)
    rw [hm] at h
    have hQ := S.Qn_succ_eq m
    have hQm := S.Qpos m
    have hQm1 := S.one_le_Qn m
    have hq := S.sixteen_le_qn (m + 1)
    have hpos : (0 : ℝ) < Qn S.q₁ m * qn S.q₁ (m + 1) := by positivity
    rw [FexData.Bop_succ, hm, hm', S.orderTop_Aop_of (m + 1) h ?_]
    · rw [WithTop.coe_eq_coe, hQ]
      field_simp
    · rw [hQ]
      have ha : c * Qn S.q₁ n / (Qn S.q₁ m * qn S.q₁ (m + 1)) ≤
          1 / (Qn S.q₁ m * qn S.q₁ (m + 1)) := (div_le_div_iff_of_pos_right hpos).2 hc
      have h1 := mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℝ) ≤ (qn S.q₁ (m + 1) : ℝ) - 1)
      have h2 : ((qn S.q₁ (m + 1) : ℝ) - 1) * (1 / (Qn S.q₁ m * qn S.q₁ (m + 1))) < 1 := by
        rw [mul_one_div, div_lt_one hpos]
        nlinarith
      linarith

/-- **Theorem 9.71.9, part 1.** For `n ≥ 1`, each root `w` of `Dₙ` has `ν(w) > μₙ = 1/Qₙ`. The top term `B_{n,n-1}(w)` of `Dₙ(w)` has the strictly smallest value if `ν(w) ≤ 1/Qₙ`, because `θ₁ > κ₁ > 1/q₁`. -/
theorem lt_orderTop_of_stepEightD_eq_zero (n : ℕ) (hn : 1 ≤ n) {w : HahnSeries ℝ k}
    (hw : S.stepEightD n w = 0) : ((1 / (Qn S.q₁ n : ℝ) : ℝ) : WithTop ℝ) < w.orderTop := by
  by_contra hle
  rw [not_lt] at hle
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [orderTop_zero] at hle
    exact (WithTop.coe_lt_top _).not_ge hle
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hw0)
  rw [← hc, WithTop.coe_le_coe] at hle
  have hQn := S.Qpos n
  have hcQ : c * Qn S.q₁ n ≤ 1 := (le_div_iff₀ hQn).1 hle
  have hT : ∀ j, j < n → (mn k S.θ j * S.toFexData.Bop n (n - 1 - j) w).orderTop =
      (((∑ i ∈ Finset.range j, S.θ (i + 1)) + c * Qn S.q₁ n / Qn S.q₁ (j + 1) : ℝ) :
        WithTop ℝ) := by
    intro j hj
    rw [orderTop_mul, FexData.orderTop_mn, S.orderTop_Bop_of_le n hc.symm hcQ (n - 1 - j) (by omega),
      show n - (n - 1 - j) = j + 1 by omega, ← WithTop.coe_add]
  have hsplit := Finset.sum_range_succ'
    (fun j => mn k S.θ j * S.toFexData.Bop n (n - 1 - j) w) (n - 1)
  rw [Nat.sub_add_cancel hn] at hsplit
  have h0 := hT 0 (by omega)
  rw [Finset.sum_range_zero, zero_add, zero_add] at h0
  -- The numbers.
  have hq16 : (16 : ℝ) ≤ S.q₁ := by exact_mod_cast S.le_q₁
  have hA := S.Qn_one
  have hApos := S.Qpos 1
  have hθ1 : 1 / (Qn S.q₁ 1 : ℝ) < S.θ 1 := by
    have h1 := S.kap_lt_θ 1 le_rfl
    rw [kap, show qn S.q₁ 1 = S.q₁ by simp [qn]] at h1
    have h2 : 1 / (S.q₁ : ℝ) < 1 / ((S.q₁ : ℝ) - 1) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    rw [hA]
    linarith
  have hrest : (mn k S.θ 0 * S.toFexData.Bop n (n - 1 - 0) w).orderTop <
      (∑ j ∈ Finset.range (n - 1), mn k S.θ (j + 1) * S.toFexData.Bop n (n - 1 - (j + 1)) w).orderTop := by
    rw [h0]
    refine lt_orderTop_finset_sum _ _ WithTop.coe_ne_top fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hT (j + 1) (by omega), WithTop.coe_lt_coe]
    have hB := S.Qn_le_Qn (show 1 ≤ j + 1 + 1 by omega)
    have hBpos := S.Qpos (j + 1 + 1)
    have hd0 : 0 ≤ 1 / (Qn S.q₁ 1 : ℝ) - 1 / (Qn S.q₁ (j + 1 + 1) : ℝ) :=
      sub_nonneg.2 (one_div_le_one_div_of_le hApos hB)
    have hd1 : 1 / (Qn S.q₁ 1 : ℝ) - 1 / (Qn S.q₁ (j + 1 + 1) : ℝ) ≤ 1 / (Qn S.q₁ 1 : ℝ) := by
      have := one_div_pos.2 hBpos
      linarith
    have hkey := mul_le_of_le_one_left hd0 hcQ
    have hθs : S.θ 1 ≤ ∑ i ∈ Finset.range (j + 1), S.θ (i + 1) := by
      rw [Finset.sum_range_succ']
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range j) => (S.θ_pos (n := i + 1 + 1) (by omega)).le
      linarith
    have he : c * Qn S.q₁ n / Qn S.q₁ 1 - c * Qn S.q₁ n / Qn S.q₁ (j + 1 + 1) =
        c * Qn S.q₁ n * (1 / (Qn S.q₁ 1 : ℝ) - 1 / (Qn S.q₁ (j + 1 + 1) : ℝ)) := by ring
    linarith
  rw [stepEightD, hsplit, add_comm] at hw
  have h1 := orderTop_add_eq_left hrest
  rw [hw, orderTop_zero, h0] at h1
  exact WithTop.top_ne_coe h1

omit [CharP k p] in
/-- The linear coefficient `eₙ = ∑_{j < n} mⱼ(-z)^{n-1-j}` of `Dₙ` is not `0`: the term `mₙ₋₁` has the strictly smallest value. -/
theorem eM_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range n, mn k S.θ j * (-xM k 0) ^ (n - 1 - j)) ≠ 0 := by
  have h := Finset.sum_range_succ (fun j => mn k S.θ j * (-xM k 0) ^ (n - 1 - j)) (n - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_self, pow_zero, mul_one] at h
  have hlt : (mn k S.θ (n - 1)).orderTop <
      (∑ j ∈ Finset.range (n - 1), mn k S.θ j * (-xM k 0) ^ (n - 1 - j)).orderTop := by
    rw [FexData.orderTop_mn]
    refine lt_orderTop_finset_sum _ _ WithTop.coe_ne_top fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hsum : ∑ i ∈ Finset.range (n - 1), S.θ (i + 1) ≤
        (∑ i ∈ Finset.range j, S.θ (i + 1)) + ((n - 1 - j : ℕ) : ℝ) / 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ n - 1 by omega)]
      have h := Finset.sum_le_card_nsmul (Finset.Ico j (n - 1)) (fun i => S.θ (i + 1)) (1 / 2)
        (fun i _ => S.toFexData.θ_le_half (by omega))
      rw [Nat.card_Ico, nsmul_eq_mul] at h
      linarith
    have hl' : (1 : ℝ) ≤ ((n - 1 - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 - j by omega)
    rw [orderTop_mul, FexData.orderTop_mn, orderTop_pow_of_eq (FexData.orderTop_neg_z (k := k)),
      mul_one, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith
  rw [h, add_comm]
  intro h0
  have h1 := orderTop_add_eq_left hlt
  rw [h0, orderTop_zero, FexData.orderTop_mn] at h1
  exact WithTop.top_ne_coe h1

/-- `Rₙ(X) - t₂` is separable over `U`: its derivative is the constant `eₙ ≠ 0`. -/
theorem separable_GU (n : ℕ) (hn : 1 ≤ n) : (S.GU n).Separable := by
  have : CharP S.Uom p := charP_of_injective_algebraMap (algebraMap k S.Uom).injective p
  have hr0 : S.r ≠ 0 := by
    intro h
    have h16 := S.le_q₁
    rw [S.q₁_eq, h, pow_zero] at h16
    omega
  have hq0 : ∀ i, ((qn S.q₁ i : ℕ) : S.Uom) = 0 := by
    intro i
    rw [S.qn_eq_pow i]
    exact (CharP.cast_eq_zero_iff _ p _).2 (dvd_pow_self p (by positivity))
  have he : (∑ j ∈ Finset.range n, S.mU j * (-S.zU) ^ (n - 1 - j)) ≠ 0 := by
    intro h0
    have h1 := map_sum_mul_neg_pow S.fU S.zU S.mU (xM k 0) (mn k S.θ) S.fU_zU S.fU_mU n
    rw [h0, map_zero] at h1
    exact S.eM_ne_zero n hn h1.symm
  rw [separable_def, GU, derivative_sumTP _ _ _ _ _ _ hq0]
  exact isCoprime_one_right.of_isCoprime_of_dvd_right
    (Polynomial.isUnit_C.2 (Ne.isUnit he)).dvd

/-! ### Theorem 9.71.9, part 2 -/

/-- **Theorem 9.71.9, part 2, with the element `rₙ` of Step 8 of the proof of Theorem 9.71.8.** For `n ≥ 2` there is `r ∈ F^h` algebraic over `U = k(x, t₂)` with `[N(U)(r) : N(U)] = Qₙ/q₁`. The element is `r = sₙ + vₙ`, a root of the monic separable polynomial `Rₙ(X) - t₂` over `U` of degree `Qₙ/q₁`. Its other roots are `r + w` with `Dₙ(w) = 0`. Krasner's lemma (Lemma 9.5.27) with the approximation `sₙ ∈ F^h` gives `r ∈ F^h`, since `ν(w) ≤ κₙ < ν(vₙ)` for `w ≠ 0`. The valued conjugation over `K₀(t₂)` (Kaplansky's lemma, with Theorem 9.71.9, part 1) shows that each root is a conjugate of `r` over `N(U)`. -/
theorem secondLevelTowerDegree_of [IsAlgClosed k] [IsAlgClosed (HahnSeries ℝ k)] (n : ℕ)
    (hn : 2 ≤ n) :
    ∃ r ∈ henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange,
      IsAlgebraic (baseIn k S.Om S.x S.u₂) r ∧
        Module.finrank (henselization S.W.valuation (baseIn k S.Om S.x S.u₂))
          (adjoin (henselization S.W.valuation (baseIn k S.Om S.x S.u₂)) {r}) =
            Qn S.q₁ n / S.q₁ := by
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  have hn1 : 1 ≤ n := by omega
  have hfar := S.isFar
  obtain ⟨v, hDv, hvval⟩ := S.exists_stepEight_v n hn1
  set β := S.θ n + sig S.q₁ S.ε (n + 1) with hβ
  -- The numbers.
  have hq16 := S.sixteen_le_qn n
  have hκ := S.kap_lt_θ n hn1
  have hσ := S.sig_pos (n + 1)
  have hβκ : 1 < ((qn S.q₁ n : ℝ) - 1) * β := by
    have hne : (qn S.q₁ n : ℝ) - 1 ≠ 0 := by linarith
    have h1 : ((qn S.q₁ n : ℝ) - 1) * kap S.q₁ n = 1 := by
      rw [kap]
      field_simp
    have h2 := mul_lt_mul_of_pos_left (show kap S.q₁ n < β by linarith)
      (show (0 : ℝ) < (qn S.q₁ n : ℝ) - 1 by linarith)
    linarith
  have hβQ : ((1 / (Qn S.q₁ n : ℝ) : ℝ) : WithTop ℝ) < (β : WithTop ℝ) := by
    rw [WithTop.coe_lt_coe]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hQ := S.Qn_succ_eq m
    have hQm1 := S.one_le_Qn m
    have hqQ : (qn S.q₁ (m + 1) : ℝ) ≤ Qn S.q₁ (m + 1) := by
      rw [hQ]
      nlinarith
    have h1 : 1 / (Qn S.q₁ (m + 1) : ℝ) ≤ 1 / (qn S.q₁ (m + 1) : ℝ) :=
      one_div_le_one_div_of_le (by linarith) hqQ
    have h2 : 1 / (qn S.q₁ (m + 1) : ℝ) < kap S.q₁ (m + 1) := by
      rw [kap]
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  -- The element `r = sₙ + vₙ` of `Ω`.
  have hne : S.t₂ - an k S.θ S.s n ≠ 0 := by
    intro h0
    have h1 := S.t₂_lim n
    rw [h0, orderTop_zero, S.toFexData.orderTop_an_succ_sub n] at h1
    exact WithTop.top_ne_coe h1
  have hRU := S.aeval_RK S.U (S.xM_mem_U 0) S.cn_mem_U S.mn_mem_U n
  have halg : IsAlgebraic S.U (S.s n + v) := by
    refine ⟨S.RK S.U (S.xM_mem_U 0) S.cn_mem_U S.mn_mem_U n -
      Polynomial.C (⟨S.t₂, S.t₂_mem_U⟩ : S.U), fun h => ?_, ?_⟩
    · have h0 := congrArg (aeval (S.s n + 0)) h
      rw [map_sub, hRU, aeval_C, map_zero, S.stepEightD_zero,
        IntermediateField.algebraMap_apply] at h0
      exact hne (by linear_combination -h0)
    · rw [map_sub, hRU, hDv, aeval_C, IntermediateField.algebraMap_apply]
      ring
  obtain ⟨r, hr, hralg⟩ := S.exists_isAlgebraic_baseIn halg
  -- `r` is a root of `Rₙ(X) - t₂`, and the roots are `r + w` with `Dₙ(w) = 0`.
  have hrG : aeval r (S.GU n) = 0 := by
    refine Subtype.ext ?_
    rw [S.coe_aeval_GU, hr, add_sub_cancel_left, hDv]
    change _ = (0 : HahnSeries ℝ k)
    ring
  have hroot : ∀ r' : S.Om, aeval r' (S.GU n) = 0 →
      S.stepEightD n ((r' : HahnSeries ℝ k) - r) = 0 := by
    intro r' h'
    have h1 : (0 : HahnSeries ℝ k) =
        an k S.θ S.s n + S.stepEightD n ((r' : HahnSeries ℝ k) - S.s n) - S.t₂ := by
      rw [← S.coe_aeval_GU n r', h']
      rfl
    have h2 : (r' : HahnSeries ℝ k) - S.s n = ((r' : HahnSeries ℝ k) - r) + v := by
      rw [hr]
      ring
    rw [h2, S.stepEightD_add, hDv] at h1
    linear_combination -h1
  -- Krasner's lemma: `r ∈ F^h`.
  have hH := isHenselizationIn_henselization S.W.valuation
    (IsScalarTower.toAlgHom k S.F S.Om).fieldRange
  have hle : ∀ u : S.F, baseIn k S.Om S.x u ≤ (IsScalarTower.toAlgHom k S.F S.Om).fieldRange := by
    intro u _ hc
    obtain ⟨c, -, rfl⟩ := (mem_map _).1 hc
    exact ⟨c, rfl⟩
  have hy := S.s_mem_henselization (hle S.u₁) ⟨S.u₂, rfl⟩ (fun m => (S.t₂_lim m).ge) n
  have hrH : r ∈ henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange := by
    refine T5OneStep.mem_of_krasner_of_isHenselianIn S.W.valuation hH.isHenselianIn
      ((hle S.u₂).trans hH.le) (S.separable_GU n hn1) hrG hy fun η' hη' hne' => ?_
    rw [S.W_lt_iff]
    have e1 : ((S.sO n - r : S.Om) : HahnSeries ℝ k) = -v := by
      change S.s n - (r : HahnSeries ℝ k) = -v
      rw [hr]
      ring
    change ((η' : HahnSeries ℝ k) - r).orderTop < ((S.sO n - r : S.Om) : HahnSeries ℝ k).orderTop
    rw [e1, orderTop_neg, hvval]
    by_contra hge
    rw [not_lt] at hge
    have hw0 : (η' : HahnSeries ℝ k) - r ≠ 0 := fun h => hne' (Subtype.ext (sub_eq_zero.1 h))
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hw0)
    rw [← hc, WithTop.coe_le_coe] at hge
    have h1 := mul_le_mul_of_nonneg_left hge (by linarith : (0 : ℝ) ≤ (qn S.q₁ n : ℝ) - 1)
    exact S.stepEightD_ne_zero_of_kap_lt n hn1 (by linarith) (by linarith [S.kap_pos n])
      hc.symm (hroot η' hη')
  -- The degree.
  refine ⟨r, hrH, hralg, ?_⟩
  rw [← (S.monic_GU n hn1).2]
  refine finrank_henselization_adjoin_eq S.W _ (S.monic_GU n hn1).1 (S.separable_GU n hn1) hrG
    fun r' hr' g => ?_
  have hw' := hroot r' hr'
  have hQ := S.lt_orderTop_of_stepEightD_eq_zero n hn1 hw'
  have h : ((aeval r' g : S.Om) : HahnSeries ℝ k).orderTop =
      ((aeval r g : S.Om) : HahnSeries ℝ k).orderTop := by
    rw [S.coe_aeval_Uom, S.coe_aeval_Uom]
    refine orderTop_eval_eq_of_kaplansky (kx k) S.t₂ (fun γ hγ => ?_)
      (S.RK (kx k) (xM_mem_kx 0) S.cn_mem_kx S.mn_mem_kx n) ?_ ?_ _ fun i => ?_
    · rw [show (r : HahnSeries ℝ k) - r' = -((r' : HahnSeries ℝ k) - r) by ring, orderTop_neg]
      refine lt_trans ?_ hQ
      have h1 := S.orderTop_s_sub_lt hfar n γ hγ
      rw [hr, show S.s n + v - γ = (S.s n - γ) + v by ring,
        orderTop_add_eq_left (lt_trans h1 (by rw [hvval]; exact hβQ))]
      exact h1
    · rw [hr, S.aeval_RK, hDv]
      ring
    · rw [show (r' : HahnSeries ℝ k) = S.s n + (v + ((r' : HahnSeries ℝ k) - r)) by rw [hr]; ring,
        S.aeval_RK, S.stepEightD_add, hDv, hw']
      ring
    · rw [coeff_map]
      exact S.coe_mem_of_mem_Uom (g.coeff i).2
  have hz : ∀ a : S.Om, a = 0 ↔ (a : HahnSeries ℝ k).orderTop = ⊤ := fun a => by
    rw [orderTop_eq_top]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  refine ⟨?_, by rw [hz, hz, h]⟩
  change aeval r' g ∈ vsAlong k (algebraMap S.Om (HahnSeries ℝ k)) ↔
    aeval r g ∈ vsAlong k (algebraMap S.Om (HahnSeries ℝ k))
  rw [mem_vsAlong, mem_vsAlong]
  change 0 ≤ ((aeval r' g : S.Om) : HahnSeries ℝ k).orderTop ↔
    0 ≤ ((aeval r g : S.Om) : HahnSeries ℝ k).orderTop
  rw [h]

end FexSetting

/-- **Theorem 9.71.9, part 2.** The named statement `SecondLevelTowerDegree` holds. -/
theorem secondLevelTowerDegree_holds (p : ℕ) : SecondLevelTowerDegree.{u} p := by
  intro k _ _ _ _ S n hn
  exact S.secondLevelTowerDegree_of n hn

/-- **The field `F_ex` exists**, from the named statement `CriterionPartThree` (Theorem 9.11.3, part 3) only. The named statements `AlgebraicPartSeparable` (Theorem 9.16.2, part 1), `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim) and `SecondLevelTowerDegree` (Theorem 9.71.9, part 2) are proved. -/
theorem exchangeFailureFieldExists_of_criterionPartThree {p : ℕ} (hp : p.Prime)
    (h3 : CriterionPartThree.{u} p) : ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_leaves hp h3 (algebraicPartSeparable_holds p)
    (algebraicPartLinearDisjoint_holds p) (secondLevelTowerDegree_holds p)

end T5ExchangeFailureHahn

end Singularity
