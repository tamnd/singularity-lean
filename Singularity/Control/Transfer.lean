/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Singularity.Control.BoundarySection
import Singularity.Control.Lifting
import Singularity.Control.TaylorCoeff
import Singularity.Link.IdealNorm

/-!
# Transfer of Taylor coefficient ideals

This file proves Lemma 9.3.6 of Volume 10 of the handbook, the comparison of log Taylor maps along a ring map `φ : R → R'` of log regular local rings, and Lemma 9.1.6(1), the independence of the Taylor coefficient ideal from the choices, as its case `φ = id`.

The proof is the book's. Every `φ(e^a)` is a boundary section `u_a e'^(c_a)` of `R'`, so `τ'(φ(e^a)) = φ(e^a) W_a` with `W_a ∈ 1 + (N')` and `W` multiplicative. Since `Q` generates `ℤ^r`, `W` extends to a group map on `ℤ^r`. The substitution `σ : R[[N]] → R'[[N']]` that is `φ` on coefficients and sends `X_i`, `Y_l`, `Z_m` to `W_(ε_i) - 1`, `τ'(φ(y_l)) - φ(y_l)` and `τ'(φ(b_m)) - φ(b_m)` satisfies `σ ∘ τ = τ' ∘ φ` by the lifting property of `R`, and the coefficients of `σ(g)` are `R'`-linear combinations of the `φ` of the coefficients of `g`.

The lifting property of `R` is the hypothesis `C.HasLogLifting p b`, given for normal schemes of finite type over an F-finite field by `hasLogLifting_of_logPBasisAt` from `LogPBasisAt p`. The description of the boundary sections of `R'` (Lemma 9.1.8) is `KatoBoundarySections`. The book's hypothesis that `V(φ(m) R') ⊆ V(π' R')` for every boundary section `m = u e^a` of `R` is stated as `P' ⊆ √(φ(e^a) R')` for every `a ∈ Q`, which is the same because `u` is a unit.

## Main results

* `exists_eq_prod_zpow`: a multiplicative map from a monoid `Q` that generates `ℤ^r` to a commutative group is `a ↦ ∏ w_i^(a_i)`.
* `coeff_mem_map_taylorCoeffIdeal`: the core of Lemma 9.3.6 and Proposition 9.3.3, for a ring map `ψ : R → T[[M]]` that lifts `φ : R → T` and sends `e^a` to `φ(e^a)` times a multiplicative unit.
* `taylorCoeffIdeal_map_le`: Lemma 9.3.6, `Tc_{R'}(φ(J) R') ⊆ φ(Tc_R(J)) R'`.
* `seminormIdeal_taylorCoeffIdeal_map_le`: its consequence for seminorms bounded by `1`.
* `taylorCoeffIdeal_eq_of_isLogTaylorMap`: Lemma 9.1.6(1), `Tc_R(J)` does not depend on the chart, the lifts of the `p`-basis and the log Taylor map.
-/

open MvPowerSeries

universe u

namespace Singularity

/-- Every element of `ℤ^r` is a difference of two elements of a submonoid `Q` that generates `ℤ^r` as a group. -/
theorem exists_sub_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (x : Fin r → ℤ) :
    ∃ q₁ q₂ : Q, x = q₁ - q₂ := by
  let H : AddSubgroup (Fin r → ℤ) :=
    { carrier := {x | ∃ q₁ q₂ : Q, x = q₁ - q₂}
      add_mem' := by
        rintro _ _ ⟨q₁, q₂, rfl⟩ ⟨q₃, q₄, rfl⟩
        exact ⟨q₁ + q₃, q₂ + q₄, by push_cast; abel⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨q₁, q₂, rfl⟩
        exact ⟨q₂, q₁, by abel⟩ }
  have hle : AddSubgroup.closure (Q : Set (Fin r → ℤ)) ≤ H :=
    (AddSubgroup.closure_le H).mpr fun q hq => ⟨⟨q, hq⟩, 0, by simp⟩
  rw [hQ] at hle
  exact hle (AddSubgroup.mem_top x)

/-- A multiplicative map `W` from a submonoid `Q` that generates `ℤ^r` to a commutative group is `a ↦ ∏ w_i^(a_i)` for some `w_1, …, w_r`. -/
theorem exists_eq_prod_zpow {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) {G : Type*} [CommGroup G]
    (W : Q → G)
    (h0 : W 0 = 1) (hadd : ∀ a a', W (a + a') = W a * W a') :
    ∃ w : Fin r → G, ∀ a : Q, W a = ∏ i, w i ^ ((a : Fin r → ℤ) i) := by
  choose q₁ q₂ hq using exists_sub_eq_of_closure_eq_top hQ
  let F : (Fin r → ℤ) → G := fun x => W (q₁ x) / W (q₂ x)
  have hF : ∀ (x : Fin r → ℤ) (a b : Q), x = a - b → F x = W a / W b := by
    intro x a b hx
    rw [div_eq_div_iff_mul_eq_mul, ← hadd, ← hadd]
    congr 1
    apply Subtype.ext
    push_cast
    have := (hq x).symm.trans hx
    linear_combination this
  let Fh : (Fin r → ℤ) →+ Additive G :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (F x)) fun x y => by
      rw [← ofMul_mul, hF (x + y) (q₁ x + q₁ y) (q₂ x + q₂ y)
        (by push_cast; linear_combination hq x + hq y), hadd, hadd, hF x (q₁ x) (q₂ x) (hq x),
        hF y (q₁ y) (q₂ y) (hq y)]
      congr 1
      rw [mul_div_mul_comm]
  refine ⟨fun i => F (Pi.single i 1), fun a => ?_⟩
  have ha : (a : Fin r → ℤ) = ∑ i, (a : Fin r → ℤ) i • Pi.single i (1 : ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : W a = Additive.toMul (Fh a) := by
    show W a = F a
    rw [hF a a 0 (by simp), h0, div_one]
  rw [h1]
  conv_lhs => rw [ha]
  rw [map_sum, toMul_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, toMul_zsmul]
  rfl

variable {p : ℕ} {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} {C : LogChart R P}
  {s : ℕ} {b : Fin s → R} {τ : R →+* MvPowerSeries (C.TaylorVars s) R}
  {R' : Type u} [CommRing R'] [IsLocalRing R'] [IsNoetherianRing R'] {P' : Ideal R'}
  {C' : LogChart R' P'} {s' : ℕ} {b' : Fin s' → R'}
  {τ' : R' →+* MvPowerSeries (C'.TaylorVars s') R'}

/-- An element `g` with `P ⊆ √(g R)` is not zero, for a log chart of `R` for `P`. -/
theorem LogChart.ne_zero_of_le_radical (C : LogChart R P) {g : R}
    (hg : P ≤ (Ideal.span {g}).radical) : g ≠ 0 := by
  rintro rfl
  obtain ⟨a₀, h₀, he⟩ := C.radical_eq
  have hmem : C.mono ⟨a₀, h₀.1⟩ ∈ (⊥ : Ideal R).radical := by
    have h1 : C.mono ⟨a₀, h₀.1⟩ ∈ P.radical :=
      he ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _)
    have h2 : P.radical ≤ (⊥ : Ideal R).radical := by
      rw [Ideal.radical_le_radical_iff]
      simpa using hg
    exact h2 h1
  obtain ⟨n, hn⟩ := hmem
  have hnz := pow_mem (C.mono_mem ⟨a₀, h₀.1⟩) n
  rw [Ideal.mem_bot.mp hn] at hnz
  exact zero_notMem_nonZeroDivisors hnz

/-- `C r` cancels in `R[[N]]` when `r` is a nonzerodivisor of `R`. -/
theorem C_mul_cancel {σ T : Type*} [CommRing T] {r : T} (hr : r ∈ nonZeroDivisors T)
    {f g : MvPowerSeries σ T} (h : MvPowerSeries.C r * f = MvPowerSeries.C r * g) : f = g := by
  ext d
  have := congrArg (coeff d) h
  rw [coeff_C_mul, coeff_C_mul] at this
  exact (mul_cancel_left_mem_nonZeroDivisors hr).mp this

/-- The units of `R'[[N']]` with constant coefficient `1`. -/
noncomputable abbrev oneUnits (σ R' : Type*) [CommRing R'] : Subgroup (MvPowerSeries σ R')ˣ :=
  (Units.map (constantCoeff (σ := σ) (R := R') : MvPowerSeries σ R' →* R')).ker

/-- The first step of the proof of Lemma 9.3.6: `τ'(φ(e^a)) = φ(e^a) W_a` with `W_a` a unit of constant coefficient `1`, and `W` is multiplicative. -/
theorem exists_transferUnit (hK : KatoBoundarySections.{u}) (hτ' : IsLogTaylorMap C' b' τ')
    (φ : R →+* R') (hφ : ∀ a : C.monoid, P' ≤ (Ideal.span {φ (C.mono a)}).radical) :
    ∃ W : C.monoid → oneUnits (C'.TaylorVars s') R',
      (∀ a, τ' (φ (C.mono a)) = MvPowerSeries.C (φ (C.mono a)) *
        (((W a : oneUnits (C'.TaylorVars s') R') : (MvPowerSeries (C'.TaylorVars s') R')ˣ) :
          MvPowerSeries (C'.TaylorVars s') R')) ∧
        W 0 = 1 ∧ ∀ a a', W (a + a') = W a * W a' := by
  have key : ∀ a : C.monoid, φ (C.mono a) ∈ nonZeroDivisors R' ∧
      ∃ W : oneUnits (C'.TaylorVars s') R',
        τ' (φ (C.mono a)) = MvPowerSeries.C (φ (C.mono a)) *
          (((W : oneUnits (C'.TaylorVars s') R') : (MvPowerSeries (C'.TaylorVars s') R')ˣ) :
            MvPowerSeries (C'.TaylorVars s') R') := by
    intro a
    obtain ⟨v, c, hvc⟩ :=
      C'.exists_eq_unit_mul_mono hK (C'.ne_zero_of_le_radical (hφ a)) (hφ a)
    refine ⟨hvc ▸ mul_mem_nonZeroDivisors.mpr
      ⟨v.isUnit.mem_nonZeroDivisors, C'.mono_mem c⟩, ?_⟩
    let W : (MvPowerSeries (C'.TaylorVars s') R')ˣ :=
      Units.map τ'.toMonoidHom v *
        Units.map (MvPowerSeries.C (σ := C'.TaylorVars s') (R := R')).toMonoidHom v⁻¹ *
        monoUnit Sum.inl (c : Fin C'.rank → ℤ)
    have hW : W ∈ oneUnits (C'.TaylorVars s') R' := by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      simp only [W, map_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
        RingHom.toMonoidHom_eq_coe, Units.val_one]
      rw [constantCoeff_monoUnit, mul_one, hτ'.constantCoeff_eq, constantCoeff_C, Units.mul_inv]
    refine ⟨⟨W, hW⟩, ?_⟩
    simp only [W, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
    rw [hvc, map_mul, hτ'.map_mono_eq, map_mul]
    have hC : MvPowerSeries.C (σ := Fin C'.rank ⊕ Fin C'.dim ⊕ Fin s') (v : R') *
        MvPowerSeries.C ((v⁻¹ : R'ˣ) : R') = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    linear_combination (-τ' v * MvPowerSeries.C (C'.mono c) *
      ((monoUnit Sum.inl (c : Fin C'.rank → ℤ) : (MvPowerSeries (C'.TaylorVars s') R')ˣ) :
        MvPowerSeries (C'.TaylorVars s') R')) * hC
  choose hnzd W hW using key
  have hmul : ∀ a a', W (a + a') = W a * W a' := by
    intro a a'
    apply Subtype.ext
    apply Units.ext
    apply C_mul_cancel (hnzd (a + a'))
    rw [← hW, C.mono_add, map_mul, map_mul, hW, hW, Subgroup.coe_mul, Units.val_mul, map_mul]
    ring
  refine ⟨W, hW, ?_, hmul⟩
  apply Subtype.ext
  apply Units.ext
  have h := hW 0
  rw [C.mono_zero, map_one, map_one, map_one, one_mul] at h
  exact h.symm

/-- The core of Lemma 9.3.6 and of Proposition 9.3.3. Let `R` have a log chart `C`, lifts `b` of a `p`-basis, a log Taylor map `τ` and the lifting property. Let `φ : R → T` be a ring map and `ψ : R → T[[M]]` a ring map with `ψ(f) ≡ φ(f)` modulo `(M)`, such that `ψ(e^a) = φ(e^a) W_a` with `W_a` a unit of constant coefficient `1` that is multiplicative in `a`. Then `ψ = σ ∘ τ` for a substitution `σ`, so every coefficient of `ψ(f)` with `f ∈ J` lies in `φ(Tc_R(J)) T`. -/
theorem coeff_mem_map_taylorCoeffIdeal (hL : C.HasLogLifting p b) (hp : (p : R) = 0)
    (hτ : IsLogTaylorMap C b τ) {T : Type u} [CommRing T] {M : Type} [Finite M]
    (φ : R →+* T) (ψ : R →+* MvPowerSeries M T) (hψ : ∀ x, constantCoeff (ψ x) = φ x)
    (W : C.monoid → oneUnits M T)
    (hW : ∀ a, ψ (C.mono a) = MvPowerSeries.C (φ (C.mono a)) *
      (((W a : oneUnits M T) : (MvPowerSeries M T)ˣ) : MvPowerSeries M T))
    (hW0 : W 0 = 1) (hWadd : ∀ a a', W (a + a') = W a * W a') {J : Ideal R} {f : R}
    (hf : f ∈ J) (n : M →₀ ℕ) : coeff n (ψ f) ∈ (taylorCoeffIdeal τ J).map φ := by
  obtain ⟨w, hw⟩ := exists_eq_prod_zpow C.isToric.closure_eq_top W hW0 hWadd
  -- the substitution
  let a : Fin C.rank ⊕ Fin C.dim ⊕ Fin s → MvPowerSeries M T :=
    Sum.elim (fun i => (((w i : oneUnits M T) :
        (MvPowerSeries M T)ˣ) : MvPowerSeries M T) - 1)
      (Sum.elim (fun l => ψ (C.param l) - MvPowerSeries.C (φ (C.param l)))
        (fun m => ψ (b m) - MvPowerSeries.C (φ (b m))))
  have hw1 : ∀ i, constantCoeff (((w i : oneUnits M T) :
      (MvPowerSeries M T)ˣ) :
      MvPowerSeries M T) = 1 := fun i => by
    have := congrArg Units.val (MonoidHom.mem_ker.mp (w i).2)
    simpa using this
  have ha0 : ∀ j, constantCoeff (a j) = 0 := by
    rintro (i | l | m)
    · simp [a, hw1]
    · simp [a, hψ]
    · simp [a, hψ]
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  let σ : MvPowerSeries (C.TaylorVars s) R →+*
      MvPowerSeries M T :=
    (substAlgHom (R := T) ha).toRingHom.comp (MvPowerSeries.map φ)
  have hσ : ∀ g, σ g = subst a (MvPowerSeries.map φ g) := fun g => by
    simp [σ, coe_substAlgHom]
  have hσC : ∀ r, σ (MvPowerSeries.C r) = MvPowerSeries.C (φ r) := fun r => by
    rw [hσ, map_C, subst_C]
  have hσX : ∀ j, σ (X j) = a j := fun j => by
    rw [hσ, map_X, subst_X ha]
  have hσ0 : ∀ g, constantCoeff g = 0 → constantCoeff (σ g) = 0 := fun g hg => by
    rw [hσ]
    exact constantCoeff_subst_eq_zero ha ha0 (by rw [constantCoeff_map, hg, map_zero])
  -- `σ ∘ τ = ψ` by the lifting property of `R`
  have hS : (p : MvPowerSeries M T) = 0 := by
    rw [← map_natCast (MvPowerSeries.C.comp φ), hp, map_zero]
  have hred : ∀ x : R, Ideal.Quotient.mk (varIdeal _ T) (ψ x) =
      Ideal.Quotient.mk (varIdeal _ T) (MvPowerSeries.C (φ x)) := fun x =>
    Ideal.Quotient.eq.mpr
      (sub_mem_varIdeal_iff.mpr (by rw [constantCoeff_C, hψ]))
  have huniq := hL _ (varIdeal _ T) isAdicComplete_varIdeal hS
    ((Ideal.Quotient.mk _).comp (MvPowerSeries.C.comp φ)) (fun a => ψ (C.mono a))
    (fun l => ψ (C.param l)) (fun m => ψ (b m))
    (by simp [C.mono_zero]) (fun a a' => by simp [C.mono_add])
    (fun a => hred _) (fun l => hred _) (fun m => hred _)
  have hcomp : σ.comp τ = ψ := by
    refine huniq.unique ⟨?_, fun c => ?_, fun l => ?_, fun m => ?_⟩
      ⟨RingHom.ext fun x => hred _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · refine RingHom.ext fun x => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr ?_)
      have h1 : τ x = MvPowerSeries.C x + (τ x - MvPowerSeries.C x) := by ring
      simp only [RingHom.comp_apply]
      rw [h1, map_add, hσC, map_add, hσ0 _ (by rw [map_sub, constantCoeff_C,
        hτ.constantCoeff_eq, sub_self]), add_zero, constantCoeff_C]
    · rw [RingHom.comp_apply, hτ.map_mono_eq, map_mul, hσC, hW c, hw c]
      congr 1
      have hU : Units.map σ.toMonoidHom (monoUnit Sum.inl (c : Fin C.rank → ℤ)) =
          ∏ i, ((w i : oneUnits M T) :
            (MvPowerSeries M T)ˣ) ^ ((c : Fin C.rank → ℤ) i) := by
        simp only [monoUnit, map_prod, map_zpow]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        apply Units.ext
        simp [hσX, a]
      have := congrArg Units.val hU
      simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe] at this
      rw [this]
      simp only [SubmonoidClass.coe_finsetProd, SubgroupClass.coe_zpow]
    · rw [RingHom.comp_apply, hτ.map_param, map_add, hσC, hσX]
      simp [a]
    · rw [RingHom.comp_apply, hτ.map_pBasis, map_add, hσC, hσX]
      simp [a]
  -- the coefficients
  have h := congrArg (fun g => coeff n (g f)) hcomp
  simp only [RingHom.comp_apply] at h
  rw [← h, hσ, coeff_subst ha]
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun d => ?_
  rw [coeff_map, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨f, hf, d, rfl⟩))

/-- Lemma 9.3.6, the transfer of Taylor coefficient ideals. Let `φ : R → R'` be a ring map of local rings with log charts `C` and `C'`, log Taylor maps `τ` and `τ'` for lifts `b` and `b'` of `p`-bases, such that `P' ⊆ √(φ(e^a) R')` for every `a ∈ Q`. If `R` has the lifting property and the boundary sections of `R'` are as in Lemma 9.1.8, then `Tc_{R'}(φ(J) R') ⊆ φ(Tc_R(J)) R'` for every ideal `J` of `R`. -/
theorem taylorCoeffIdeal_map_le (hK : KatoBoundarySections.{u}) (hL : C.HasLogLifting p b)
    (hp : (p : R) = 0) (hτ : IsLogTaylorMap C b τ) (hτ' : IsLogTaylorMap C' b' τ')
    (φ : R →+* R') (hφ : ∀ a : C.monoid, P' ≤ (Ideal.span {φ (C.mono a)}).radical)
    (J : Ideal R) : taylorCoeffIdeal τ' (J.map φ) ≤ (taylorCoeffIdeal τ J).map φ := by
  obtain ⟨W, hW, hW0, hWadd⟩ := exists_transferUnit hK hτ' φ hφ
  rw [Ideal.map, taylorCoeffIdeal_eq_span_generators, Ideal.span_le]
  rintro _ ⟨_, ⟨f, hf, rfl⟩, n, rfl⟩
  exact coeff_mem_map_taylorCoeffIdeal hL hp hτ φ (τ'.comp φ)
    (fun x => hτ'.constantCoeff_eq _) W hW hW0 hWadd hf n

/-- Lemma 9.3.6, the inequality of values: for a seminorm `v` on `R'` bounded by `1`, `|Tc_{R'}(φ(J) R')|_v ≤ |φ(Tc_R(J)) R'|_v`. -/
theorem seminormIdeal_taylorCoeffIdeal_map_le (hK : KatoBoundarySections.{u})
    (hL : C.HasLogLifting p b) (hp : (p : R) = 0) (hτ : IsLogTaylorMap C b τ)
    (hτ' : IsLogTaylorMap C' b' τ') (φ : R →+* R')
    (hφ : ∀ a : C.monoid, P' ≤ (Ideal.span {φ (C.mono a)}).radical) (J : Ideal R)
    {v : MulRingSeminorm R'} (hv : ∀ x, v x ≤ 1) :
    seminormIdeal v (taylorCoeffIdeal τ' (J.map φ)) ≤
      seminormIdeal v ((taylorCoeffIdeal τ J).map φ) :=
  seminormIdeal_mono hv (taylorCoeffIdeal_map_le hK hL hp hτ hτ' φ hφ J)

/-- Lemma 9.1.6(1): the Taylor coefficient ideal does not depend on the choices. For two log charts of a Noetherian local ring `R` for the same ideal `P`, lifts `b₁`, `b₂` of `p`-bases and log Taylor maps `τ₁`, `τ₂`, if `R` has the lifting property for both data and the boundary sections of `R` are as in Lemma 9.1.8, then `Tc_{τ₁}(J) = Tc_{τ₂}(J)`. -/
theorem taylorCoeffIdeal_eq_of_isLogTaylorMap (hK : KatoBoundarySections.{u})
    {C₁ C₂ : LogChart R' P'} {s₁ s₂ : ℕ} {b₁ : Fin s₁ → R'} {b₂ : Fin s₂ → R'}
    {τ₁ : R' →+* MvPowerSeries (Fin C₁.rank ⊕ Fin C₁.dim ⊕ Fin s₁) R'}
    {τ₂ : R' →+* MvPowerSeries (Fin C₂.rank ⊕ Fin C₂.dim ⊕ Fin s₂) R'}
    (hL₁ : C₁.HasLogLifting p b₁) (hL₂ : C₂.HasLogLifting p b₂) (hp : (p : R') = 0)
    (hτ₁ : IsLogTaylorMap C₁ b₁ τ₁) (hτ₂ : IsLogTaylorMap C₂ b₂ τ₂) (J : Ideal R') :
    taylorCoeffIdeal τ₁ J = taylorCoeffIdeal τ₂ J := by
  refine le_antisymm ?_ ?_
  · have h := taylorCoeffIdeal_map_le hK hL₂ hp hτ₂ hτ₁ (RingHom.id R')
      (fun a => C₂.le_radical_span_mono a) J
    rwa [Ideal.map_id, Ideal.map_id] at h
  · have h := taylorCoeffIdeal_map_le hK hL₁ hp hτ₁ hτ₂ (RingHom.id R')
      (fun a => C₁.le_radical_span_mono a) J
    rwa [Ideal.map_id, Ideal.map_id] at h

end Singularity
