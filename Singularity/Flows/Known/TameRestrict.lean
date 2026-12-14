/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorLocus
import Singularity.Flows.Known.Tame
import Singularity.Flows.Known.TameClosure
import Singularity.Monomialization.PBasis.Degree
import Singularity.Monomialization.PBasis.RelativeFrobenius

/-!
# The tame coordinate theorem for a field inside the closure of `C(y)`

This file proves Theorem 19.2.6 of Volume 10 in the abstract form of `Known/TameClosure.lean`. Let `L` be a complete nonarchimedean normed field of characteristic `p` that is algebraically closed, `φ : F → L` a ring map and `y ∈ L` transcendental over `F`, such that every root `α` of every nonzero `P^φ` has `|y - α| > ρ`. In the book `L = Ω̂` and `F = C` is the closure of `M̄`. Let `E` be the closure of `F(y)` in `L`, with the translation `Θ` of `Known/TameClosure.lean`.

Let `K ⊆ E` be a subfield with a finite `p`-basis `B` whose members are `y` or lie in the image of `F`. In the book `K` is finite separable over `M(y)`, and `B = B_k ∪ {x_1, …, x_{n-1}, y}` is a `p`-basis of `K` by Theorem 3.2.4(a) and Lemma 3.2.6 (`Singularity.RatFuncTranslation.exists_pBasisSet_of_isSeparable`). Step 0: there is exactly one Hasse-Schmidt map `θ` of `K` with `θ(b) = b` for `b ∈ B`, `b ≠ y`, and `θ(y) = y + t` (Theorem 18.2.4), and its first coefficient is `0` on `B` away from `y` and `1` at `y`, which is `θ_1 = ∂_y`. Step 3: two ring maps `K → E[[t]]` with constant term the inclusion that agree on a `p`-basis are equal (`Singularity.IsPBasisSet.ringHom_ext_mvPowerSeries`), so `Θ` restricts to `θ`. Step 4 then carries (F1), (F2) and (F4) from `E` to `K`, and Step 5 gives (F3) from a polynomial `P` with `P(y) ∈ K` and a root near `y`.

## Main definitions

* `Singularity.RatFuncTranslation.tameTranslation`: the Hasse-Schmidt map `θ` of `K` of Step 0.

## Main results

* `Singularity.IsPBasisSet.ringHom_ext_mvPowerSeries`: the uniqueness of Step 3.
* `Singularity.RatFuncTranslation.eq_tameTranslation`: the uniqueness of Step 0.
* `Singularity.RatFuncTranslation.derivation_tameTranslation`: `θ_1 = ∂_y` on the `p`-basis.
* `Singularity.RatFuncTranslation.map_tameTranslation`: Step 3, `Θ` restricts to `θ`.
* `Singularity.RatFuncTranslation.tameTranslation_isIterative`: `θ` is iterative.
* `Singularity.RatFuncTranslation.exists_pBasisSet_of_isSeparable`: a finite `p`-basis of `M(y)` is one of `K`.
* `Singularity.RatFuncTranslation.tameTranslation_isApproximateAdditiveFlow`: **Theorem 19.2.6**, `θ` is an approximate additive flow of radius `ρ`.
-/

open Polynomial Filter Topology NNReal
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace Singularity

section Ext

attribute [local instance] pBasisAlgebra

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {B : Set K}

/-- **Theorem 19.2.6, Step 3 (uniqueness on a `p`-basis).** Let `B` be a `p`-basis of `K` and `ι : K → S` a ring map. Two ring maps `w₁, w₂ : K → S[[X_1, …, X_r]]` with constant term `ι` that agree on `B` are equal. This is the uniqueness in the lifting theorem `Singularity.Algebra.existsUnique_lift_of_bijective_relativeFrobenius`, over `A = 𝔽_p[X_b : b ∈ B]` acting on `S[[X]]` through `w₁`. -/
theorem IsPBasisSet.ringHom_ext_mvPowerSeries (hB : IsPBasisSet (⊥ : Subfield K) p B)
    {σ : Type*} [Finite σ] {S : Type*} [CommRing S] (ι : K →+* S)
    {w₁ w₂ : K →+* MvPowerSeries σ S} (h₁ : ∀ g, MvPowerSeries.constantCoeff (w₁ g) = ι g)
    (h₂ : ∀ g, MvPowerSeries.constantCoeff (w₂ g) = ι g) (h : ∀ b : B, w₁ b = w₂ b) :
    w₁ = w₂ := by
  let ψ : MvPolynomial B (ZMod p) →+* MvPowerSeries σ S := w₁.comp (pBasisEval p B)
  let _ : Algebra (MvPolynomial B (ZMod p)) (MvPowerSeries σ S) := ψ.toAlgebra
  have := isAdicComplete_varIdeal (σ := σ) (R := S)
  let 𝔫 := varIdeal σ S
  have hmk : ∀ x y : MvPowerSeries σ S, Ideal.Quotient.mk 𝔫 x = Ideal.Quotient.mk 𝔫 y ↔
      MvPowerSeries.constantCoeff x = MvPowerSeries.constantCoeff y := fun x y => by
    rw [Ideal.Quotient.eq, sub_mem_varIdeal_iff]
  have hA : w₂.comp (pBasisEval p B) = ψ := ringHom_ext_mvPolynomial_zmod fun b => by
    change w₂ (pBasisEval p B (MvPolynomial.X b)) = w₁ (pBasisEval p B (MvPolynomial.X b))
    rw [pBasisEval_X]
    exact (h b).symm
  let u : K →ₐ[MvPolynomial B (ZMod p)] MvPowerSeries σ S ⧸ 𝔫 :=
    { (Ideal.Quotient.mk 𝔫).comp (MvPowerSeries.C.comp ι) with
      commutes' := fun a => by
        change Ideal.Quotient.mk 𝔫 (MvPowerSeries.C (ι (pBasisEval p B a))) =
          Ideal.Quotient.mk 𝔫 (w₁ (pBasisEval p B a))
        rw [hmk, MvPowerSeries.constantCoeff_C, h₁] }
  obtain ⟨v, -, hvu⟩ := Algebra.existsUnique_lift_of_bijective_relativeFrobenius
    hB.bijective_relativeFrobenius 𝔫 u
  let w₁' : K →ₐ[MvPolynomial B (ZMod p)] MvPowerSeries σ S :=
    { w₁ with commutes' := fun _ => rfl }
  let w₂' : K →ₐ[MvPolynomial B (ZMod p)] MvPowerSeries σ S :=
    { w₂ with commutes' := fun a => RingHom.congr_fun hA a }
  have e₁ := hvu w₁' (AlgHom.ext fun g => by
    change Ideal.Quotient.mk 𝔫 (w₁ g) = Ideal.Quotient.mk 𝔫 (MvPowerSeries.C (ι g))
    rw [hmk, h₁, MvPowerSeries.constantCoeff_C])
  have e₂ := hvu w₂' (AlgHom.ext fun g => by
    change Ideal.Quotient.mk 𝔫 (w₂ g) = Ideal.Quotient.mk 𝔫 (MvPowerSeries.C (ι g))
    rw [hmk, h₂, MvPowerSeries.constantCoeff_C])
  exact congrArg AlgHom.toRingHom (e₁.trans e₂.symm)

end Ext

namespace RatFuncTranslation

variable {F : Type*} [Field F] {L : Type*} [NormedField L]
  {φ : F →+* L} {y : L} (hy : ∀ P : F[X], P ≠ 0 → eval₂ φ y P ≠ 0)
  [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] {ρ : ℝ≥0} (hρ : 0 < ρ)
  (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < NormedField.valuation (y - α))

omit [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] in
include hy in
theorem ne_of_transcendental (c : F) : y ≠ φ c := fun h => by
  have := hy (X - C c) (X_sub_C_ne_zero c)
  rw [eval₂_sub, eval₂_X, eval₂_C, h, sub_self] at this
  exact this rfl

/-- `Θ` fixes `φ(F)`: `Θ(φ(c)) = φ(c)`. -/
theorem closureTranslate_eq_C (c : F) (g : closureField hy) (hg : (g : L) = φ c) :
    closureTranslate hy hρ hdist g = PowerSeries.C g := by
  have h : g = evClosure hy (algebraMap F[X] (RatFunc F) (C c)) :=
    Subtype.ext (by rw [coe_evClosure, ev_algebraMap, eval₂_C, hg])
  rw [h, closureTranslate_evClosure, translate_algebraMap_C, PowerSeries.map_C]

/-- `Θ(y) = y + t`. -/
theorem closureTranslate_eq_C_add_X (g : closureField hy) (hg : (g : L) = y) :
    closureTranslate hy hρ hdist g = PowerSeries.C g + PowerSeries.X := by
  have h : g = evClosure hy (algebraMap F[X] (RatFunc F) X) :=
    Subtype.ext (by rw [coe_evClosure, ev_algebraMap, eval₂_X, hg])
  rw [h, closureTranslate_evClosure, translate_algebraMap_X, map_add, PowerSeries.map_C,
    PowerSeries.map_X]

variable {p : ℕ} [Fact p.Prime] [CharP L p] (K : Subfield L) (hK : K ≤ closureField hy)
  {B : Set K} (hB : IsPBasisSet (⊥ : Subfield K) p B)
  (hBy : ∀ b ∈ B, (b : L) = y ∨ ∃ c : F, (b : L) = φ c)

omit [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] in
open Classical in
/-- The prescribed value of `θ` on the `p`-basis: `θ(y) = y + t`, and `θ(b) = b` for the other members. -/
def basisValue (b : K) : PowerSeries K :=
  PowerSeries.C b + if (b : L) = y then PowerSeries.X else 0

omit [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] in
theorem constantCoeff_basisValue (b : K) :
    PowerSeries.constantCoeff (basisValue K (y := y) b) = b := by
  unfold basisValue
  split_ifs <;> simp

include hB in
/-- **Theorem 19.2.6, Step 0.** The Hasse-Schmidt map `θ` of `K` with `θ(y) = y + t` and `θ(b) = b` for the other members `b` of the `p`-basis `B`, by Theorem 18.2.4. -/
def tameTranslation : HasseSchmidtMap K where
  toRingHom := (hB.existsUnique_ringHom_mvPowerSeries (σ := Unit)
    (fun b => basisValue K (y := y) b) fun b => constantCoeff_basisValue K b).exists.choose
  constantCoeff_apply' := (hB.existsUnique_ringHom_mvPowerSeries (σ := Unit)
    (fun b => basisValue K (y := y) b) fun b => constantCoeff_basisValue K b).exists.choose_spec.1

omit [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] in
theorem tameTranslation_basis (b : B) :
    (tameTranslation (y := y) K hB).toRingHom b = basisValue K (y := y) b :=
  (hB.existsUnique_ringHom_mvPowerSeries (σ := Unit)
    (fun b => basisValue K (y := y) b) fun b => constantCoeff_basisValue K b).exists.choose_spec.2 b

omit [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] in
/-- **Theorem 19.2.6, Step 0 (uniqueness).** A Hasse-Schmidt map of `K` with `θ(y) = y + t` and `θ(b) = b` for the other members of `B` is `tameTranslation`. -/
theorem eq_tameTranslation (θ : HasseSchmidtMap K)
    (hθ : ∀ b : B, θ.toRingHom b = basisValue K (y := y) b) :
    θ.toRingHom = (tameTranslation (y := y) K hB).toRingHom :=
  (hB.existsUnique_ringHom_mvPowerSeries (σ := Unit)
    (fun b => basisValue K (y := y) b) fun b => constantCoeff_basisValue K b).unique
    ⟨θ.constantCoeff_apply', hθ⟩ ⟨(tameTranslation K hB).constantCoeff_apply',
      tameTranslation_basis K hB⟩

omit [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] in
open Classical in
/-- **Theorem 19.2.6, Step 0.** `θ_1 = ∂_y`: the derivation `θ_1` is `1` at `y` and `0` at the other members of the `p`-basis. -/
theorem derivation_tameTranslation (b : B) :
    (tameTranslation (y := y) K hB).derivation b = if ((b : K) : L) = y then 1 else 0 := by
  change (tameTranslation K hB).coeff 1 b = _
  rw [HasseSchmidtMap.coeff_apply, tameTranslation_basis, basisValue]
  split_ifs <;> simp

include hBy in
/-- On the `p`-basis, `Θ` takes the prescribed values. -/
theorem closureTranslate_inclusion (b : B) :
    closureTranslate hy hρ hdist (Subfield.inclusion hK b) =
      PowerSeries.map (Subfield.inclusion hK) (basisValue K (y := y) b) := by
  have hc : ((Subfield.inclusion hK (b : K) : closureField hy) : L) = ((b : K) : L) := rfl
  rcases hBy b b.2 with h | ⟨c, h⟩
  · rw [closureTranslate_eq_C_add_X hy hρ hdist _ (hc.trans h), basisValue]
    simp [h]
  · rw [closureTranslate_eq_C hy hρ hdist c _ (hc.trans h), basisValue]
    simp [h, (ne_of_transcendental hy c).symm]

include hBy in
/-- **Theorem 19.2.6, Step 3.** `Θ` restricts to `θ` on `K`: `Θ(g) = θ(g)` for `g ∈ K`. -/
theorem map_tameTranslation :
    (PowerSeries.map (Subfield.inclusion hK)).comp (tameTranslation (y := y) K hB).toRingHom =
      (closureTranslate hy hρ hdist).comp (Subfield.inclusion hK) :=
  hB.ringHom_ext_mvPowerSeries (σ := Unit) (Subfield.inclusion hK)
    (fun g => by
      show PowerSeries.constantCoeff (PowerSeries.map (Subfield.inclusion hK)
        ((tameTranslation (y := y) K hB).toRingHom g)) = Subfield.inclusion hK g
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, (tameTranslation K hB).constantCoeff_apply'])
    (fun g => (closureTranslation hy hρ hdist).constantCoeff_apply' _)
    fun b => by
      rw [RingHom.comp_apply, RingHom.comp_apply, tameTranslation_basis,
        closureTranslate_inclusion hy hρ hdist K hK hBy]

include hBy in
/-- `θ_m g = Θ_m g` in `L`. -/
theorem coe_coeff_tameTranslation (m : ℕ) (g : K) :
    (((tameTranslation (y := y) K hB).coeff m g : K) : L) =
      ((closureTranslation hy hρ hdist).coeff m (Subfield.inclusion hK g) : L) := by
  have h := congrArg (PowerSeries.coeff m)
    (RingHom.congr_fun (map_tameTranslation hy hρ hdist K hK hB hBy) g)
  rw [RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coeff_map] at h
  rw [HasseSchmidtMap.coeff_apply, HasseSchmidtMap.coeff_apply, closureTranslation_toRingHom, ← h]
  rfl

include hy hρ hdist hK hBy in
/-- **Theorem 19.2.6, Step 4.** `θ` is iterative, since `Θ` is. -/
theorem tameTranslation_isIterative : (tameTranslation (y := y) K hB).IsIterative := by
  intro m l g
  have hl : Subfield.inclusion hK ((tameTranslation K hB).coeff l g) =
      (closureTranslation hy hρ hdist).coeff l (Subfield.inclusion hK g) :=
    Subtype.ext (coe_coeff_tameTranslation hy hρ hdist K hK hB hBy l g)
  apply Subtype.ext
  rw [coe_coeff_tameTranslation hy hρ hdist K hK hB hBy, hl,
    closureTranslation_isIterative hy hρ hdist, Subfield.coe_mul, Subfield.coe_mul,
    coe_coeff_tameTranslation hy hρ hdist K hK hB hBy]
  simp

omit [IsAlgClosed L] [CompleteSpace L] in
/-- The absolute value of `K`, restricted from `L`. -/
abbrev subfieldValuation : Valuation K ℝ≥0 :=
  NormedField.valuation.comap K.subtype

omit [IsAlgClosed L] [CompleteSpace L] in
theorem subfieldValuation_apply (g : K) : subfieldValuation K g = NormedField.valuation (g : L) :=
  rfl

include hy hρ hdist hK hBy in
/-- **Theorem 19.2.6, Step 4**, (F1): `|θ_m g| ρ^m < |g|` for `g ≠ 0` and `m > 0`. -/
theorem tameTranslation_lt {g : K} (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) :
    subfieldValuation K ((tameTranslation (y := y) K hB).coeff m g) * ρ ^ m <
      subfieldValuation K g := by
  rw [subfieldValuation_apply, subfieldValuation_apply,
    coe_coeff_tameTranslation hy hρ hdist K hK hB hBy]
  exact valuation_coeff_closureTranslation_lt hy hρ hdist
    ((map_ne_zero (Subfield.inclusion hK)).2 hg) hm

include hy hρ hdist hK hBy in
/-- **Theorem 19.2.6, Step 4**, (F4): `|θ_m g| ρ^m → 0`. -/
theorem tameTranslation_tendsto (g : K) :
    Tendsto (fun m => subfieldValuation K ((tameTranslation (y := y) K hB).coeff m g) * ρ ^ m)
      atTop (𝓝 0) := by
  simp only [subfieldValuation_apply,
    coe_coeff_tameTranslation hy hρ hdist K hK hB hBy]
  exact closureTranslation_tendsto hy hρ hdist _

include hy hρ hdist hK hBy in
/-- **Theorem 19.2.6, Step 5**, (F3): if `P(y) ∈ K` for a nonzero `P` with a root `α` of `P^φ`, there is `m > 0` with `|P(y)| ≤ |θ_m P(y)| |y - α|^m`. -/
theorem exists_le_tameTranslation_coeff {P : F[X]} (hP : P ≠ 0) (hPK : eval₂ φ y P ∈ K)
    {α : L} (hα : α ∈ (P.map φ).roots) :
    ∃ m, 0 < m ∧ subfieldValuation K ⟨eval₂ φ y P, hPK⟩ ≤
      subfieldValuation K ((tameTranslation (y := y) K hB).coeff m ⟨eval₂ φ y P, hPK⟩) *
        NormedField.valuation (y - α) ^ m := by
  obtain ⟨m, hm, h⟩ := exists_le_translation_coeff (v := NormedField.valuation) hy hP hα
  refine ⟨m, hm, ?_⟩
  have hg : Subfield.inclusion hK ⟨eval₂ φ y P, hPK⟩ =
      evClosure hy (algebraMap F[X] (RatFunc F) P) :=
    Subtype.ext (by rw [coe_evClosure, ev_algebraMap]; rfl)
  rw [subfieldValuation_apply, subfieldValuation_apply,
    coe_coeff_tameTranslation hy hρ hdist K hK hB hBy, hg, closureTranslation_evClosure,
    coe_evClosure]
  rwa [ev_algebraMap] at h

include hy hρ hdist hK hBy in
/-- **Theorem 19.2.6** for a field `K` inside the closure `E` of `F(y)`, the approximate flow. If `K` has a `p`-basis `B` of elements `y` and `φ(c)`, and for every `Λ₁ > ρ` some nonzero `P` has `P(y) ∈ K` and a root with `|y - α| ≤ Λ₁`, then `θ` is an approximate flow of radius `ρ` with `c₀ = 0`. -/
theorem tameTranslation_isApproximateFlow
    (hnear : ∀ Λ₁, ρ < Λ₁ → ∃ P : F[X], P ≠ 0 ∧ eval₂ φ y P ∈ K ∧
      ∃ α ∈ (P.map φ).roots, NormedField.valuation (y - α) ≤ Λ₁) :
    IsApproximateFlow (subfieldValuation K) (tameTranslation (y := y) K hB).toRingHom ρ where
  pos := hρ
  constantCoeff_eq := (tameTranslation K hB).constantCoeff_apply'
  lt _ hg _ hm := tameTranslation_lt hy hρ hdist K hK hB hBy hg hm
  almostAdditive := ⟨0, zero_lt_one, fun g l m => by
    have h := tameTranslation_isIterative hy hρ hdist K hK hB hBy m l g
    rw [HasseSchmidtMap.coeff_apply, HasseSchmidtMap.coeff_apply,
      HasseSchmidtMap.coeff_apply] at h
    rw [h, sub_self, map_zero, zero_mul, zero_mul]⟩
  sharp Λ₁ hΛ := by
    obtain ⟨P, hP, hPK, α, hα, hle⟩ := hnear Λ₁ hΛ
    obtain ⟨m, hm, h⟩ := exists_le_tameTranslation_coeff hy hρ hdist K hK hB hBy hP hPK hα
    refine ⟨⟨eval₂ φ y P, hPK⟩, fun h0 => hy P hP (congrArg Subtype.val h0), m, hm, ?_⟩
    exact h.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le hle m) _)

include hy hρ hdist hK hBy in
/-- **Theorem 19.2.6.** Under the hypotheses of `tameTranslation_isApproximateFlow`, with `B` finite, `θ` is an approximate additive flow of radius `ρ`. -/
theorem tameTranslation_isApproximateAdditiveFlow (hBf : B.Finite)
    (hnear : ∀ Λ₁, ρ < Λ₁ → ∃ P : F[X], P ≠ 0 ∧ eval₂ φ y P ∈ K ∧
      ∃ α ∈ (P.map φ).roots, NormedField.valuation (y - α) ≤ Λ₁) :
    IsApproximateAdditiveFlow p (subfieldValuation K) (tameTranslation (y := y) K hB).toRingHom
      ρ where
  toIsApproximateFlow := tameTranslation_isApproximateFlow hy hρ hdist K hK hB hBy hnear
  tendsto g := tameTranslation_tendsto hy hρ hdist K hK hB hBy g
  polynomial := by
    classical
    set S := hBf.toFinset
    have hS : IsAbsolutePBasis p ((↑) : S → K) :=
      (isAbsolutePBasis_iff_isPBasis p S).2
        ((isPBasisSet_coe_iff S).1 (by rwa [Set.Finite.coe_toFinset]))
    refine ⟨S.card, _, hS.comp_equiv S.equivFin.symm, fun i => ?_⟩
    have hb : ((S.equivFin.symm i : S) : K) ∈ B := hBf.mem_toFinset.1 (S.equivFin.symm i).2
    refine ⟨C ((S.equivFin.symm i : S) : K) +
      if (((S.equivFin.symm i : S) : K) : L) = y then X else 0, ?_⟩
    rw [Function.comp_apply, tameTranslation_basis K hB ⟨_, hb⟩, basisValue]
    split_ifs <;> simp

omit [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] in
/-- **Theorem 19.2.6**, the `p`-basis of `K`. If `K` is separable algebraic over a subfield `K₀`, such as `M(y)`, with a finite `p`-basis `B₀` of elements `y` and `φ(c)`, then `B₀` is a finite `p`-basis of `K` (Lemma 3.2.6), as `tameTranslation_isApproximateAdditiveFlow` needs. -/
theorem exists_pBasisSet_of_isSeparable (K₀ : Subfield K) [Algebra.IsSeparable K₀ K]
    {B₀ : Finset K₀} (hB₀ : Singularity.Algebra.IsPBasis (⊥ : Subfield K₀) p B₀)
    (hB₀y : ∀ b ∈ B₀, (((b : K₀) : K) : L) = y ∨ ∃ c : F, (((b : K₀) : K) : L) = φ c) :
    ∃ B : Set K, IsPBasisSet (⊥ : Subfield K) p B ∧ B.Finite ∧
      ∀ b ∈ B, (b : L) = y ∨ ∃ c : F, (b : L) = φ c := by
  classical
  refine ⟨↑(B₀.image (algebraMap K₀ K)), (isPBasisSet_coe_iff _).2 (IsPBasis.image_of_isSeparable_bot hB₀),
    Finset.finite_toSet _, fun b hb => ?_⟩
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
  exact hB₀y b₀ hb₀

end RatFuncTranslation

end Singularity
