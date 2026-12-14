/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TestTwoAlgMax
import Singularity.Valuation.T5HenselInClosure

/-!
# Target T5, Part T5-R: the open step of Corollary 9.31.7 split into two statements

This module is part of Target T5 (issue #678), Part T5-R. It splits the open statement
`Singularity.T5TestTwoAlgMax.AlgMaxReduction` (Proposition 9.22.7, part 6, with Theorem 9.21.16)
into two smaller open statements, and it proves all the other steps of the route of Section 9.21
of the handbook.

We work in `HahnSeries ℝ k` with the valuation `ν = HahnSeries.orderTop`. For a subgroup `Δ` the
field `C_Δ = CD k Δ` is the closure of `B_Δ`. It is a closed subfield
(`Singularity.T5HenselInClosure.closureField`). `NoBestApprox F y` says that the set
`ν(y - F)` has no largest element. By Lemma 9.21.3 of the handbook, for `y ∉ F` with `[F(y) : F] = 2`
this is the same as: `F(y)/F` is immediate.

The two open statements are these.

* `NoImmediateSqrt k Δ`: no `η` with `η² ∈ C_Δ` has `NoBestApprox C_Δ η`. This is Theorem 9.21.9
  (no immediate purely inseparable extension) for `C_Δ`. Since `C_Δ` is the completion of `L_Δ`,
  it follows from Theorem 9.21.9 for `L_Δ` by a small change of `η²` inside `C_Δ`.
* `ArtinSchreierReduction k`: if `b ∈ H \ C_{Γ₀}` is separable over `C_{Γ₀}`, then for some `Δ`
  of odd index there is `y` with `φ(y) ∈ C_Δ` and `NoBestApprox C_Δ y`. This is Proposition 9.21.12
  with Proposition 9.21.11 and Lemma 9.21.3 (the Sylow argument and the tame extensions of odd
  degree).

## Main results

* `sqrtHahn_sq`: each Hahn series over a perfect field of characteristic `2` is a square.
* `noBestApprox_of_mem_HD`: an element of `H_Δ` outside `C_Δ` has no best approximation in `C_Δ`
  (subtract the leading term).
* `mem_HD_of_dist_nonneg`: **Proposition 9.21.14.** If `φ(y) ∈ C_Δ` and `dist(y, C_Δ) ≥ 0`, then
  `y ∈ H_Δ`.
* `dist_nonneg_of_noImmediateSqrt`: **Proposition 9.21.13.** Under `NoImmediateSqrt k Δ`, each
  Artin-Schreier root `y` over `C_Δ` with no best approximation has `dist(y, C_Δ) ≥ 0`.
* `not_noBestApprox_of_phi_mem`: under `NoImmediateSqrt k Δ`, with Theorem 9.31.6 for `Δ` of odd
  index (`Singularity.T5TestTwoAlgMax.artinSchreierClosed`), `C_Δ` has no immediate Artin-Schreier
  extension.
* `mem_CD_of_pow_mem`: **Corollary 9.21.10, part 1**, from `NoImmediateSqrt k Γ₀`.
* `algMaxItemFive_of_open`, `algMaxReduction_of_open` and `algMaxStatement_of_open`:
  **Corollary 9.31.7** from the two open statements.

Target T5 is not proved.
-/

namespace Singularity.T5AlgMaxSplit

open Set HahnSeries
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn Singularity.T5TestTwoAlgMax
  Singularity.T5HenselInClosure

variable {k : Type*} [Field k]

/-! ### Square roots in characteristic `2` -/

section Sqrt

variable [CharP k 2] [PerfectRing k 2]

/-- The square root of a Hahn series over a perfect field of characteristic `2`. Its coefficient
at `h` is the square root of the coefficient of `x` at `2h`. -/
noncomputable def sqrtHahn (x : HahnSeries ℝ k) : HahnSeries ℝ k where
  coeff h := (frobeniusEquiv k 2).symm (x.coeff (2 * h))
  isPWO_support' := by
    refine (x.isPWO_support.image_of_monotone (f := fun g : ℝ => g / 2) ?_).mono ?_
    · intro a b hab
      dsimp only
      linarith
    · intro h hh
      refine ⟨2 * h, ?_, by ring⟩
      rw [HahnSeries.mem_support]
      intro h0
      rw [Function.mem_support] at hh
      exact hh (by rw [h0, map_zero])

theorem coeff_sqrtHahn (x : HahnSeries ℝ k) (h : ℝ) :
    (sqrtHahn x).coeff h = (frobeniusEquiv k 2).symm (x.coeff (2 * h)) :=
  rfl

/-- `sqrtHahn x` is a square root of `x`. -/
theorem sqrtHahn_sq (x : HahnSeries ℝ k) : sqrtHahn x ^ 2 = x := by
  ext g
  rw [coeff_sq, coeff_sqrtHahn, show 2 * (g / 2) = g by ring, frobeniusEquiv_symm_pow_p]

end Sqrt

/-! ### The closure `C_Δ` of `B_Δ` -/

variable (k) in
/-- The closure `C_Δ` of `B_Δ` in `HahnSeries ℝ k`, as a subfield. -/
noncomputable abbrev CD (Δ : AddSubgroup ℝ) : Subfield (HahnSeries ℝ k) :=
  closureField (BD k Δ)

theorem CD_le_HD {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : CD k Δ ≤ HD k Δ :=
  fun _ he => mem_HD.2 ((isSupportClass_subset Δ).of_isInClosure (BD_le_HD hΔ) he)

theorem single_mem_CD {Δ : AddSubgroup ℝ} {g : ℝ} (hg : g ∈ Δ) (a : k) : single g a ∈ CD k Δ :=
  le_closureField _ (KD_le_BD Δ (single_mem_KD hg a))

theorem C_mem_CD (Δ : AddSubgroup ℝ) (a : k) : C a ∈ CD k Δ :=
  le_closureField _ (KD_le_BD Δ (C_mem_KD a))

/-! ### Elements with no best approximation -/

/-- The set `ν(y - F)` has no largest element. For `y ∉ F` with `[F(y) : F] = 2` this means that
`F(y)/F` is immediate (Lemma 9.21.3 of the handbook). -/
def NoBestApprox (F : Subfield (HahnSeries ℝ k)) (y : HahnSeries ℝ k) : Prop :=
  ∀ e ∈ F, ∃ e' ∈ F, (y - e).orderTop < (y - e').orderTop

theorem not_mem_of_noBestApprox {F : Subfield (HahnSeries ℝ k)} {y : HahnSeries ℝ k}
    (h : NoBestApprox F y) : y ∉ F := by
  intro hy
  obtain ⟨e', _, he'⟩ := h y hy
  rw [sub_self, orderTop_zero] at he'
  exact not_top_lt he'

/-- Subtracting the leading term raises the value. -/
theorem lt_orderTop_sub_single {x : HahnSeries ℝ k} (hx : x ≠ 0) :
    (x.order : WithTop ℝ) < (x - single x.order (x.coeff x.order)).orderTop := by
  by_contra hle
  push Not at hle
  obtain ⟨z, hz⟩ : ∃ z, z = x - single x.order (x.coeff x.order) := ⟨_, rfl⟩
  rw [← hz] at hle
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [orderTop_zero] at hle
    exact absurd hle (by simp)
  rw [← order_eq_orderTop_of_ne_zero hz0, WithTop.coe_le_coe] at hle
  have hc : z.coeff z.order ≠ 0 := fun h0 => hz0 (coeff_order_eq_zero.1 h0)
  generalize z.order = g at hle hc
  rw [hz, coeff_sub, coeff_single] at hc
  rcases hle.lt_or_eq with hlt | heq
  · have hx0 : x.coeff g = 0 := coeff_eq_zero_of_lt_orderTop (by
      rw [← order_eq_orderTop_of_ne_zero hx]
      exact_mod_cast hlt)
    rw [ite_eq_right hlt.ne, hx0, sub_zero] at hc
    exact hc rfl
  · rw [ite_eq_left heq, heq, sub_self] at hc
    exact hc rfl

/-- An element of `H_Δ` outside `C_Δ` has no best approximation in `C_Δ`: if `y - e` has the
leading term `a u^g`, then `g ∈ Δ` and `e + a u^g ∈ C_Δ` is closer to `y`. So each extension of
`C_Δ` inside `H_Δ` is immediate. -/
theorem noBestApprox_of_mem_HD {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {y : HahnSeries ℝ k}
    (hy : y ∈ HD k Δ) (hyC : y ∉ CD k Δ) : NoBestApprox (CD k Δ) y := by
  intro e he
  have hne : y - e ≠ 0 := fun h => hyC (by rw [sub_eq_zero.1 h]; exact he)
  have hmem : (y - e).order ∈ Δ :=
    mem_HD.1 (sub_mem hy (CD_le_HD hΔ he)) (order_mem_support hne)
  refine ⟨e + single (y - e).order ((y - e).coeff (y - e).order),
    add_mem he (single_mem_CD hmem _), ?_⟩
  rw [← order_eq_orderTop_of_ne_zero hne, sub_add_eq_sub_sub]
  exact lt_orderTop_sub_single hne

/-! ### Proposition 9.21.14: the root lies in the Hahn field -/

/-- If `ν(x) ≥ 0` and `φ(x) ∈ H_Δ`, then `x ∈ H_Δ`. The roots of `φ(X) = φ(x)` are `z` and `z + 1`
for the root `z ∈ H_Δ` of `exists_phi_eq_of_orderTop_nonneg`. -/
theorem mem_HD_of_phi_mem_of_nonneg [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ}
    {x : HahnSeries ℝ k} (hx : 0 ≤ x.orderTop) (hφ : phi x ∈ HD k Δ) : x ∈ HD k Δ := by
  obtain ⟨z, hz, hzx⟩ := exists_phi_eq_of_orderTop_nonneg hφ (orderTop_phi_nonneg hx)
  have h1 : phi (x - z) = 0 := by rw [phi_sub, hzx, sub_self]
  have h0 : (x - z) * (x - z + 1) = 0 := by
    rw [← h1, phi]
    ring
  rcases mul_eq_zero.1 h0 with h | h
  · rw [sub_eq_zero.1 h]
    exact hz
  · have hx' : x = z - 1 := by linear_combination h
    rw [hx']
    exact sub_mem hz (one_mem _)

/-- **Proposition 9.21.14.** Let `φ(y) ∈ C_Δ`, and let `dist(y, C_Δ) ≥ 0`: for each `R < 0` some
`e ∈ C_Δ` has `ν(y - e) > R`. Then `y ∈ H_Δ`. Each negative support point `g` of `y` is a support
point of some `e ∈ C_Δ ⊆ H_Δ`, so lies in `Δ`. The rest has value at least `0`. -/
theorem mem_HD_of_dist_nonneg [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ)
    {y : HahnSeries ℝ k} (hφ : phi y ∈ CD k Δ)
    (hd : ∀ R : ℝ, R < 0 → ∃ e ∈ CD k Δ, (R : WithTop ℝ) < (y - e).orderTop) :
    y ∈ HD k Δ := by
  have hneg : truncLT 0 y ∈ HD k Δ := by
    rw [mem_HD]
    intro g hg
    rw [support_truncLT] at hg
    obtain ⟨hgy, hg0⟩ := hg
    obtain ⟨e, he, hR⟩ := hd g hg0
    have h0 : (y - e).coeff g = 0 := coeff_eq_zero_of_lt_orderTop hR
    rw [coeff_sub, sub_eq_zero] at h0
    have hge : g ∈ e.support := by
      rw [HahnSeries.mem_support, ← h0]
      exact hgy
    exact mem_HD.1 (CD_le_HD hΔ he) hge
  have hx0 : 0 ≤ (y - truncLT 0 y).orderTop := by
    rw [le_orderTop_iff_forall]
    intro j hj
    have hj' : j < 0 := by exact_mod_cast hj
    rw [coeff_sub, coeff_truncLT_of_lt hj', sub_self]
  have hφx : phi (y - truncLT 0 y) ∈ HD k Δ := by
    rw [phi_sub]
    exact sub_mem (CD_le_HD hΔ hφ) (phi_mem hneg)
  have h := add_mem (mem_HD_of_phi_mem_of_nonneg hx0 hφx) hneg
  rwa [sub_add_cancel] at h

/-- Proposition 9.21.14 with Theorem 9.31.6: for `Δ` of odd index, if `φ(y) ∈ C_Δ` and
`dist(y, C_Δ) ≥ 0`, then `y ∈ C_Δ`. -/
theorem mem_CD_of_dist_nonneg [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ}
    (hΔ : IsOddIndex Δ) {y : HahnSeries ℝ k} (hφ : phi y ∈ CD k Δ)
    (hd : ∀ R : ℝ, R < 0 → ∃ e ∈ CD k Δ, (R : WithTop ℝ) < (y - e).orderTop) :
    y ∈ CD k Δ :=
  mem_closureField.2 (artinSchreierClosed hΔ y (mem_HD_of_dist_nonneg hΔ.1 hφ hd)
    (mem_closureField.1 hφ))

/-! ### Proposition 9.21.13: every Artin-Schreier defect is independent -/

variable (k) in
/-- **Theorem 9.21.9 for `C_Δ` (open).** `C_Δ` has no immediate purely inseparable extension of
degree `2`: if `η² ∈ C_Δ`, then the set `ν(η - C_Δ)` has a largest element. In the handbook this
is Theorem 9.21.9, part 2, for `L_Δ = h(B_Δ)`. Since `C_Δ` is the completion of `L_Δ`, it follows
from that theorem: replace `η²` by a close element of `L_Δ`. This statement is not proved here. -/
def NoImmediateSqrt (Δ : AddSubgroup ℝ) : Prop :=
  ∀ η : HahnSeries ℝ k, η ^ 2 ∈ CD k Δ → ¬NoBestApprox (CD k Δ) η

variable (k) in
/-- `NoImmediateSqrt k Δ` for each `Δ` of odd index. This statement is not proved here. -/
def NoImmediateSqrtAllOdd : Prop :=
  ∀ Δ : AddSubgroup ℝ, IsOddIndex Δ → NoImmediateSqrt k Δ

/-- **Proposition 9.21.13.** Assume `NoImmediateSqrt k Δ`. Let `φ(y) ∈ C_Δ`, and let `ν(y - C_Δ)`
have no largest element. Then `dist(y, C_Δ) ≥ 0`. If the distance `δ` were negative, take `d ∈ C_Δ`
with `ν(y - d) = γ ∈ (2δ, δ)`, and put `y₁ = y - d` and `η = y₁ + y₁^{1/2}`. Then
`η² = φ(y₁) ∈ C_Δ`, and `ν(η - e) = ν(y - (d + e))` for each `e ∈ C_Δ`, since
`ν(y₁^{1/2}) = γ/2 > δ`. So `ν(η - C_Δ)` has no largest element, against `NoImmediateSqrt k Δ`. -/
theorem dist_nonneg_of_noImmediateSqrt [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ}
    (hsq : NoImmediateSqrt k Δ) {y : HahnSeries ℝ k} (hφ : phi y ∈ CD k Δ)
    (hy : NoBestApprox (CD k Δ) y) :
    ∀ R : ℝ, R < 0 → ∃ e ∈ CD k Δ, (R : WithTop ℝ) < (y - e).orderTop := by
  by_contra hcon
  push Not at hcon
  obtain ⟨R, hR0, hle⟩ := hcon
  have hfin : ∀ e ∈ CD k Δ, ∃ r : ℝ, (y - e).orderTop = r := by
    intro e he
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hle e he))
    exact ⟨r, hr.symm⟩
  set S : Set ℝ := {r | ∃ e ∈ CD k Δ, (y - e).orderTop = (r : WithTop ℝ)}
  have hSle : ∀ r ∈ S, r ≤ R := by
    rintro r ⟨e, he, hr⟩
    have := hle e he
    rw [hr] at this
    exact_mod_cast this
  have hSne : S.Nonempty := by
    obtain ⟨r, hr⟩ := hfin 0 (zero_mem _)
    exact ⟨r, 0, zero_mem _, hr⟩
  have hSbdd : BddAbove S := ⟨R, hSle⟩
  set δ := sSup S
  have hδR : δ ≤ R := csSup_le hSne hSle
  have hltδ : ∀ e ∈ CD k Δ, (y - e).orderTop < (δ : WithTop ℝ) := by
    intro e he
    obtain ⟨e', he', hlt⟩ := hy e he
    obtain ⟨r', hr'⟩ := hfin e' he'
    rw [hr'] at hlt
    exact hlt.trans_le (by exact_mod_cast le_csSup hSbdd ⟨e', he', hr'⟩)
  obtain ⟨r, ⟨d, hd, hdr⟩, hr⟩ := exists_lt_of_lt_csSup hSne (show 2 * δ < δ by linarith)
  have hy1 : y - d ≠ 0 := by
    intro h
    rw [h, orderTop_zero] at hdr
    exact WithTop.top_ne_coe hdr
  obtain ⟨s, hs⟩ : ∃ s, s = sqrtHahn (y - d) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = y - d := by rw [hs]; exact sqrtHahn_sq _
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hy1
    simpa using hs2.symm
  have hst : s.orderTop = ((r / 2 : ℝ) : WithTop ℝ) := by
    have h1 : (s ^ 2).orderTop = s.orderTop + s.orderTop := by rw [sq, orderTop_mul]
    rw [hs2, hdr, ← order_eq_orderTop_of_ne_zero hs0] at h1
    rw [← order_eq_orderTop_of_ne_zero hs0]
    have h2 : r = s.order + s.order := by exact_mod_cast h1
    exact_mod_cast (by linarith : s.order = r / 2)
  obtain ⟨η, hη⟩ : ∃ η, η = y - d + s := ⟨_, rfl⟩
  have hkey : ∀ e ∈ CD k Δ, (η - e).orderTop = (y - (d + e)).orderTop := by
    intro e he
    have h1 : η - e = (y - (d + e)) + s := by rw [hη]; abel
    rw [h1]
    refine orderTop_add_eq_left ((hltδ _ (add_mem hd he)).trans ?_)
    rw [hst]
    exact_mod_cast (by linarith : δ < r / 2)
  have hη2 : η ^ 2 ∈ CD k Δ := by
    have h1 : η ^ 2 = phi y - phi d := by
      rw [← phi_sub, phi, hη]
      linear_combination hs2 + ((y - d) * s) * two_eq_zero_hahn (k := k)
    rw [h1]
    exact sub_mem hφ (phi_mem hd)
  refine hsq η hη2 fun e he => ?_
  obtain ⟨e', he', hlt⟩ := hy (d + e) (add_mem hd he)
  refine ⟨e' - d, sub_mem he' hd, ?_⟩
  have h1 : d + (e' - d) = e' := by abel
  rw [hkey e he, hkey (e' - d) (sub_mem he' hd), h1]
  exact hlt

/-- **No immediate Artin-Schreier extension of `C_Δ`.** For `Δ` of odd index, under
`NoImmediateSqrt k Δ`, no `y` with `φ(y) ∈ C_Δ` has `NoBestApprox C_Δ y`. This uses
Proposition 9.21.13, Proposition 9.21.14 and Theorem 9.31.6 (`artinSchreierClosed`). -/
theorem not_noBestApprox_of_phi_mem [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ}
    (hΔ : IsOddIndex Δ) (hsq : NoImmediateSqrt k Δ) {y : HahnSeries ℝ k} (hφ : phi y ∈ CD k Δ) :
    ¬NoBestApprox (CD k Δ) y := fun hy =>
  not_mem_of_noBestApprox hy
    (mem_CD_of_dist_nonneg hΔ hφ (dist_nonneg_of_noImmediateSqrt hsq hφ hy))

/-! ### Corollary 9.21.10, part 1: purely inseparable elements -/

/-- Under `NoImmediateSqrt k Γ₀`, if `b ∈ H` and `b² ∈ C_{Γ₀}`, then `b ∈ C_{Γ₀}`. -/
theorem mem_CD_of_sq_mem (hsq : NoImmediateSqrt k Gamma0) {b : HahnSeries ℝ k}
    (hb : b ∈ HD k Gamma0) (h2 : b ^ 2 ∈ CD k Gamma0) : b ∈ CD k Gamma0 := by
  by_contra hbC
  exact hsq b h2 (noBestApprox_of_mem_HD le_rfl hb hbC)

/-- **Corollary 9.21.10, part 1, for `C_{Γ₀}`.** Under `NoImmediateSqrt k Γ₀`, if `b ∈ H` and
`b^{2^n} ∈ C_{Γ₀}`, then `b ∈ C_{Γ₀}`. -/
theorem mem_CD_of_pow_mem (hsq : NoImmediateSqrt k Gamma0) (n : ℕ) {b : HahnSeries ℝ k}
    (hb : b ∈ HD k Gamma0) (h : b ^ (2 ^ n) ∈ CD k Gamma0) : b ∈ CD k Gamma0 := by
  induction n generalizing b with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul] at h
    exact ih hb (mem_CD_of_sq_mem hsq (pow_mem hb _) h)

/-! ### Proposition 9.21.12 and the end of the proof -/

variable (k) in
/-- **Proposition 9.21.12 for `C_{Γ₀}` (open).** If `b ∈ H` is separable over `C_{Γ₀}` and
`b ∉ C_{Γ₀}`, then for some `Δ` of odd index some `y` with `φ(y) ∈ C_Δ` has no best approximation
in `C_Δ`: `C_Δ(y)/C_Δ` is an immediate Artin-Schreier extension. In the handbook the proof takes
the normal closure `N` of `C_{Γ₀}(b)` in `k((u^{ℚΓ₀}))`, the fixed field `C_Δ` of a Sylow
`2`-subgroup of its Galois group (Proposition 9.21.11: an extension of odd degree is tame and is
`C_{Γ₀}(u^Δ)`), and a step of degree `2` of `N/C_Δ` inside the immediate extension
`C_Δ(b)/C_Δ`. Lemma 9.21.3 turns immediate into `NoBestApprox`. This statement is not proved here:
it needs Galois theory over `C_{Γ₀}` with the valuation and the fundamental equality.
`Singularity.T5OddDegreeExtension.artinSchreierReduction` proves it for each algebraically closed
`k` of characteristic `2`. -/
def ArtinSchreierReduction : Prop :=
  ∀ b ∈ HD k Gamma0, IsSeparable (CD k Gamma0) b → b ∉ CD k Gamma0 →
    ∃ Δ : AddSubgroup ℝ, IsOddIndex Δ ∧
      ∃ y : HahnSeries ℝ k, phi y ∈ CD k Δ ∧ NoBestApprox (CD k Δ) y

/-- Each element of `H` that is separable over `C_{Γ₀}` lies in `C_{Γ₀}`, from the two open
statements. -/
theorem mem_CD_of_isSeparable [CharP k 2] [IsAlgClosed k] (hred : ArtinSchreierReduction k)
    (hsq : NoImmediateSqrtAllOdd k) {b : HahnSeries ℝ k} (hb : b ∈ HD k Gamma0)
    (hs : IsSeparable (CD k Gamma0) b) : b ∈ CD k Gamma0 := by
  by_contra hbC
  obtain ⟨Δ, hΔ, y, hφ, hy⟩ := hred b hb hs hbC
  exact not_noBestApprox_of_phi_mem hΔ (hsq Δ hΔ) hφ hy

/-- An element algebraic over `B` is algebraic over its closure `C_{Γ₀}`. -/
theorem isAlgebraic_CD {b : HahnSeries ℝ k} (h : IsAlgebraic (BD k Gamma0) b) :
    IsAlgebraic (CD k Gamma0) b := by
  obtain ⟨p, hp0, hpb⟩ := h
  let f : BD k Gamma0 →+* CD k Gamma0 := Subfield.inclusion (le_closureField _)
  refine ⟨p.map f, fun h0 => hp0 (Polynomial.map_injective f f.injective (by
    rw [h0, Polynomial.map_zero])), ?_⟩
  have hf : (algebraMap (CD k Gamma0) (HahnSeries ℝ k)).comp f =
      algebraMap (BD k Gamma0) (HahnSeries ℝ k) := RingHom.ext fun _ => rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hf]
  rw [Polynomial.aeval_def] at hpb
  exact hpb

/-- In characteristic `2`, some power `b^{2^n}` of an element algebraic over `C_{Γ₀}` is separable
over `C_{Γ₀}`. -/
theorem exists_isSeparable_pow [CharP k 2] {b : HahnSeries ℝ k}
    (h : IsAlgebraic (CD k Gamma0) b) : ∃ n : ℕ, IsSeparable (CD k Gamma0) (b ^ (2 ^ n)) := by
  have : CharP (CD k Gamma0) 2 :=
    charP_of_injective_ringHom
      (f := (HahnSeries.C : k →+* HahnSeries ℝ k).codRestrict (CD k Gamma0) (C_mem_CD Gamma0))
      (RingHom.injective _) 2
  obtain ⟨n, g, hg, hgf⟩ := Polynomial.exists_separable_of_irreducible 2
    (minpoly.irreducible h.isIntegral) two_ne_zero
  refine ⟨n, Polynomial.Separable.of_dvd hg (minpoly.dvd _ _ ?_)⟩
  rw [← Polynomial.expand_aeval, hgf, minpoly.aeval]

/-- **Item 5 of Theorem 9.21.16 from the two open statements.** Let `b ∈ H` be algebraic over `B`.
Some `b^{2^n}` is separable over `C_{Γ₀}`, so it lies in `C_{Γ₀}` (`mem_CD_of_isSeparable`), and
then `b ∈ C_{Γ₀}` (`mem_CD_of_pow_mem`). -/
theorem algMaxItemFive_of_open [CharP k 2] [IsAlgClosed k] (hred : ArtinSchreierReduction k)
    (hsq : NoImmediateSqrtAllOdd k) : AlgMaxItemFive k := by
  intro b hb halg
  obtain ⟨n, hn⟩ := exists_isSeparable_pow (isAlgebraic_CD halg)
  exact mem_closureField.1 (mem_CD_of_pow_mem (hsq Gamma0 isOddIndex_gamma0) n hb
    (mem_CD_of_isSeparable hred hsq (pow_mem hb _) hn))

/-- `AlgMaxReduction k` from the two open statements. -/
theorem algMaxReduction_of_open [CharP k 2] [IsAlgClosed k] (hred : ArtinSchreierReduction k)
    (hsq : NoImmediateSqrtAllOdd k) : AlgMaxReduction k :=
  fun _ => algMaxItemFive_of_open hred hsq

/-- **The two open steps of Corollary 9.31.7.** `ArtinSchreierReduction k` (Proposition 9.21.12) and
`NoImmediateSqrtAllOdd k` (Theorem 9.21.9) for each algebraically closed field `k` of
characteristic `2`. This statement is not proved here. -/
def AlgMaxOpenSteps : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
    ArtinSchreierReduction k ∧ NoImmediateSqrtAllOdd k

/-- `AlgMaxReductionStatement` from the two open steps. -/
theorem algMaxReductionStatement_of_open (h : AlgMaxOpenSteps) : AlgMaxReductionStatement := by
  intro k _ _ _
  exact algMaxReduction_of_open (h k).1 (h k).2

/-- **Corollary 9.31.7 from the two open steps.** -/
theorem algMaxStatement_of_open (h : AlgMaxOpenSteps) : AlgMaxStatement :=
  algMaxStatement_of_reduction (algMaxReductionStatement_of_open h)

end Singularity.T5AlgMaxSplit
