/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.TaylorData
import Singularity.Link.IdealNorm

/-!
# Transfer of Taylor coefficient ideals

This file proves Lemma 9.3.6 of Volume 10 of the handbook, the comparison of log Taylor maps along a ring map `φ : R → R'` of log regular local rings, and Lemma 9.1.6(1), the independence of the Taylor coefficient ideal from the choices, as its case `φ = id`.

The proof is the book's. Every `φ(e^a)` is a boundary section `u_a e'^(c_a)` of `R'`, so `τ'(φ(e^a)) = φ(e^a) W_a` with `W_a ∈ 1 + (N')` and `W` multiplicative. Since `Q` generates `ℤ^r`, `W` extends to a group map on `ℤ^r`. The substitution `σ : R[[N]] → R'[[N']]` that is `φ` on coefficients and sends `X_i`, `Y_l`, `Z_m` to `W_(ε_i) - 1`, `τ'(φ(y_l)) - φ(y_l)` and `τ'(φ(b_m)) - φ(b_m)` satisfies `σ ∘ τ = τ' ∘ φ` by the lifting property of `R`, and the coefficients of `σ(g)` are `R'`-linear combinations of the `φ` of the coefficients of `g`. The two steps are proved for Taylor data in `Singularity.Control.TaylorData`, and this file applies them to log charts.

The lifting property of `R` is the hypothesis `C.HasLogLifting p b`, given for normal schemes of finite type over an F-finite field by `hasLogLifting_stalk`. The boundary sections of `R'` are described by Lemma 9.1.8 (`LogChart.exists_eq_unit_mul_mono`), proved for local rings of characteristic `p`; `p = 0` in `R'` because it is zero in `R`. The book's hypothesis that `V(φ(m) R') ⊆ V(π' R')` for every boundary section `m = u e^a` of `R` is stated as `P' ⊆ √(φ(e^a) R')` for every `a ∈ Q`, which is the same because `u` is a unit.

## Main results

* `exists_transferUnit`: the first step of the proof, `τ'(φ(e^a)) = φ(e^a) W_a` with `W` multiplicative.
* `coeff_mem_map_taylorCoeffIdeal`: the core of Lemma 9.3.6 and Proposition 9.3.3, for a ring map `ψ : R → T[[M]]` that lifts `φ : R → T` and sends `e^a` to `φ(e^a)` times a multiplicative unit. It is the case of a log chart of `TaylorData.coeff_mem_map_taylorCoeffIdeal`.
* `taylorCoeffIdeal_map_le`: Lemma 9.3.6, `Tc_{R'}(φ(J) R') ⊆ φ(Tc_R(J)) R'`.
* `seminormIdeal_taylorCoeffIdeal_map_le`: its consequence for seminorms bounded by `1`.
* `exists_substAlgHom_comp_eq_of_isLogTaylorMap`: Lemma 9.1.6(1), the substitution `σ` with `τ₂ = σ ∘ τ₁`.
* `taylorCoeffIdeal_eq_of_isLogTaylorMap`: Lemma 9.1.6(1), `Tc_R(J)` does not depend on the chart, the lifts of the `p`-basis and the log Taylor map.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

universe u

namespace Singularity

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

/-- The first step of the proof of Lemma 9.3.6: `τ'(φ(e^a)) = φ(e^a) W_a` with `W_a` a unit of constant coefficient `1`, and `W` is multiplicative. -/
theorem exists_transferUnit [Fact p.Prime] (hp : (p : R) = 0) (hτ' : IsLogTaylorMap C' b' τ')
    (φ : R →+* R') (hφ : ∀ a : C.monoid, P' ≤ (Ideal.span {φ (C.mono a)}).radical) :
    ∃ W : C.monoid → oneUnits (C'.TaylorVars s') R',
      (∀ a, τ' (φ (C.mono a)) = MvPowerSeries.C (φ (C.mono a)) *
        (((W a : oneUnits (C'.TaylorVars s') R') : (MvPowerSeries (C'.TaylorVars s') R')ˣ) :
          MvPowerSeries (C'.TaylorVars s') R')) ∧
        W 0 = 1 ∧ ∀ a a', W (a + a') = W a * W a' :=
  exists_oneUnits_of_eq_unit_mul τ' hτ'.constantCoeff_eq (fun a => φ (C.mono a))
    (by simp only [C.mono_zero, map_one]) (fun a a' => by simp only [C.mono_add, map_mul])
    fun a => by
      obtain ⟨v, c, hvc⟩ :=
        C'.exists_eq_unit_mul_mono (by rw [← map_natCast φ, hp, map_zero]) (hφ a)
      exact ⟨v, C'.mono c, C'.mono_mem c, hvc,
        ⟨monoUnit Sum.inl (c : Fin C'.rank → ℤ), monoUnit_mem_oneUnits _ _⟩, hτ'.map_mono_eq c⟩

/-- The core of Lemma 9.3.6 and of Proposition 9.3.3. Let `R` have a log chart `C`, lifts `b` of a `p`-basis, a log Taylor map `τ` and the lifting property. Let `φ : R → T` be a ring map and `ψ : R → T[[M]]` a ring map with `ψ(f) ≡ φ(f)` modulo `(M)`, such that `ψ(e^a) = φ(e^a) W_a` with `W_a` a unit of constant coefficient `1` that is multiplicative in `a`. Then `ψ = σ ∘ τ` for a substitution `σ`, so every coefficient of `ψ(f)` with `f ∈ J` lies in `φ(Tc_R(J)) T`. -/
theorem coeff_mem_map_taylorCoeffIdeal (hL : C.HasLogLifting p b) (hp : (p : R) = 0)
    (hτ : IsLogTaylorMap C b τ) {T : Type u} [CommRing T] {M : Type} [Finite M]
    (φ : R →+* T) (ψ : R →+* MvPowerSeries M T) (hψ : ∀ x, constantCoeff (ψ x) = φ x)
    (W : C.monoid → oneUnits M T)
    (hW : ∀ a, ψ (C.mono a) = MvPowerSeries.C (φ (C.mono a)) *
      (((W a : oneUnits M T) : (MvPowerSeries M T)ˣ) : MvPowerSeries M T))
    (hW0 : W 0 = 1) (hWadd : ∀ a a', W (a + a') = W a * W a') {J : Ideal R} {f : R}
    (hf : f ∈ J) (n : M →₀ ℕ) : coeff n (ψ f) ∈ (taylorCoeffIdeal τ J).map φ :=
  TaylorData.coeff_mem_map_taylorCoeffIdeal (D := C.toTaylorData b) hL hp hτ.isTaylorMap φ ψ hψ W
    hW hW0 hWadd hf n

/-- Lemma 9.3.6, the transfer of Taylor coefficient ideals. Let `φ : R → R'` be a ring map of local rings with log charts `C` and `C'`, log Taylor maps `τ` and `τ'` for lifts `b` and `b'` of `p`-bases, such that `P' ⊆ √(φ(e^a) R')` for every `a ∈ Q`. If `R` has characteristic `p` and the lifting property, then `Tc_{R'}(φ(J) R') ⊆ φ(Tc_R(J)) R'` for every ideal `J` of `R`. -/
theorem taylorCoeffIdeal_map_le [Fact p.Prime] (hL : C.HasLogLifting p b)
    (hp : (p : R) = 0) (hτ : IsLogTaylorMap C b τ) (hτ' : IsLogTaylorMap C' b' τ')
    (φ : R →+* R') (hφ : ∀ a : C.monoid, P' ≤ (Ideal.span {φ (C.mono a)}).radical)
    (J : Ideal R) : taylorCoeffIdeal τ' (J.map φ) ≤ (taylorCoeffIdeal τ J).map φ := by
  obtain ⟨W, hW, hW0, hWadd⟩ := exists_transferUnit hp hτ' φ hφ
  rw [Ideal.map, taylorCoeffIdeal_eq_span_generators, Ideal.span_le]
  rintro _ ⟨_, ⟨f, hf, rfl⟩, n, rfl⟩
  exact coeff_mem_map_taylorCoeffIdeal hL hp hτ φ (τ'.comp φ)
    (fun x => hτ'.constantCoeff_eq _) W hW hW0 hWadd hf n

/-- Lemma 9.3.6, the inequality of values: for a seminorm `v` on `R'` bounded by `1`, `|Tc_{R'}(φ(J) R')|_v ≤ |φ(Tc_R(J)) R'|_v`. -/
theorem seminormIdeal_taylorCoeffIdeal_map_le [Fact p.Prime] (hL : C.HasLogLifting p b)
    (hp : (p : R) = 0) (hτ : IsLogTaylorMap C b τ) (hτ' : IsLogTaylorMap C' b' τ') (φ : R →+* R')
    (hφ : ∀ a : C.monoid, P' ≤ (Ideal.span {φ (C.mono a)}).radical) (J : Ideal R)
    {v : MulRingSeminorm R'} (hv : ∀ x, v x ≤ 1) :
    seminormIdeal v (taylorCoeffIdeal τ' (J.map φ)) ≤
      seminormIdeal v ((taylorCoeffIdeal τ J).map φ) :=
  seminormIdeal_mono hv (taylorCoeffIdeal_map_le hL hp hτ hτ' φ hφ J)

/-- Lemma 9.1.6(1), the substitution. For two log charts of a Noetherian local ring `R` for the same ideal `P`, lifts `b₁`, `b₂` of `p`-bases and log Taylor maps `τ₁`, `τ₂`, if `R` has characteristic `p` and the lifting property for the first choice, there are power series `a_j` with constant coefficient `0` in the variables `N₂` of `τ₂` such that `τ₂ = σ ∘ τ₁` for the continuous `R`-algebra map `σ : R[[N₁]] → R[[N₂]]` that substitutes `a_j` for the variable `N₁_j`; so `σ(N₁) ⊆ (N₂)`. The `a_j` are those of the book: `e^a = u_a e₂^(a')` by Lemma 9.1.8, and `σ` sends `X_i`, `Y_l`, `Z_m` to `U_(ε_i) - 1`, `τ₂(y_l) - y_l` and `τ₂(b_m) - b_m` (`TaylorData.exists_subst_eq`). -/
theorem exists_substAlgHom_comp_eq_of_isLogTaylorMap [Fact p.Prime]
    {C₁ C₂ : LogChart R' P'} {s₁ s₂ : ℕ} {b₁ : Fin s₁ → R'} {b₂ : Fin s₂ → R'}
    {τ₁ : R' →+* MvPowerSeries (Fin C₁.rank ⊕ Fin C₁.dim ⊕ Fin s₁) R'}
    {τ₂ : R' →+* MvPowerSeries (Fin C₂.rank ⊕ Fin C₂.dim ⊕ Fin s₂) R'}
    (hL₁ : C₁.HasLogLifting p b₁) (hp : (p : R') = 0) (hτ₁ : IsLogTaylorMap C₁ b₁ τ₁)
    (hτ₂ : IsLogTaylorMap C₂ b₂ τ₂) :
    ∃ (a : Fin C₁.rank ⊕ Fin C₁.dim ⊕ Fin s₁ →
        MvPowerSeries (Fin C₂.rank ⊕ Fin C₂.dim ⊕ Fin s₂) R') (ha : HasSubst a),
      (∀ j, constantCoeff (a j) = 0) ∧ τ₂ = (substAlgHom ha).toRingHom.comp τ₁ := by
  obtain ⟨W, hW, hW0, hWadd⟩ := exists_transferUnit (C := C₁) hp hτ₂ (RingHom.id R')
    fun a => C₁.le_radical_span_mono a
  obtain ⟨a, ha0, h⟩ := TaylorData.exists_subst_eq (D := C₁.toTaylorData b₁) hL₁ hp
    hτ₁.isTaylorMap (RingHom.id R') (τ₂.comp (RingHom.id R')) (fun x => hτ₂.constantCoeff_eq _) W
    hW hW0 hWadd
  refine ⟨a, hasSubst_of_constantCoeff_zero ha0, ha0, RingHom.ext fun f => ?_⟩
  have h1 := h f
  simp only [RingHom.comp_apply, RingHom.id_apply, map_id] at h1
  exact h1.trans (congrFun (coe_substAlgHom (hasSubst_of_constantCoeff_zero ha0)) (τ₁ f)).symm

/-- Lemma 9.1.6(1): the Taylor coefficient ideal does not depend on the choices. For two log charts of a Noetherian local ring `R` for the same ideal `P`, lifts `b₁`, `b₂` of `p`-bases and log Taylor maps `τ₁`, `τ₂`, if `R` has characteristic `p` and the lifting property for both data, then `Tc_{τ₁}(J) = Tc_{τ₂}(J)`. -/
theorem taylorCoeffIdeal_eq_of_isLogTaylorMap [Fact p.Prime]
    {C₁ C₂ : LogChart R' P'} {s₁ s₂ : ℕ} {b₁ : Fin s₁ → R'} {b₂ : Fin s₂ → R'}
    {τ₁ : R' →+* MvPowerSeries (Fin C₁.rank ⊕ Fin C₁.dim ⊕ Fin s₁) R'}
    {τ₂ : R' →+* MvPowerSeries (Fin C₂.rank ⊕ Fin C₂.dim ⊕ Fin s₂) R'}
    (hL₁ : C₁.HasLogLifting p b₁) (hL₂ : C₂.HasLogLifting p b₂) (hp : (p : R') = 0)
    (hτ₁ : IsLogTaylorMap C₁ b₁ τ₁) (hτ₂ : IsLogTaylorMap C₂ b₂ τ₂) (J : Ideal R') :
    taylorCoeffIdeal τ₁ J = taylorCoeffIdeal τ₂ J := by
  refine le_antisymm ?_ ?_
  · have h := taylorCoeffIdeal_map_le hL₂ hp hτ₂ hτ₁ (RingHom.id R')
      (fun a => C₂.le_radical_span_mono a) J
    rwa [Ideal.map_id, Ideal.map_id] at h
  · have h := taylorCoeffIdeal_map_le hL₁ hp hτ₁ hτ₂ (RingHom.id R')
      (fun a => C₁.le_radical_span_mono a) J
    rwa [Ideal.map_id, Ideal.map_id] at h

end Singularity
