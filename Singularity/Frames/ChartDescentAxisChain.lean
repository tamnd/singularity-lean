/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Singularity.Frames.ChartDescentAxisStep
import Singularity.Frames.ChartDescentCentre
import Mathlib.Algebra.CharP.Subring

/-!
# Chart descent: all axes

Let `z` be a local subring of a field `L`, kept by `d` flows `ψ_i` in one variable, and let `φ` be a flow in `d` variables whose coefficients are the nested coefficients of the `ψ_i`. This file shows that the generic `φ`-translate of `z` is reached by taking the one-axis translates along `ψ_{d-1}, ..., ψ_0` in turn, and so snc of the radical of `(a)` descends from the generic translate to `z` when every `ψ_i` maps `a` to `a` times a series over `z`. It is step G18c′-3 of the chart descent of Statement P (item PC.7g).

## Main results

* `isSncAt_radical_of_genericTranslate_axes`: snc descends from the generic translate along the axes.
-/

open PowerSeries IsLocalRing Ideal Singularity.Hartogs

universe u

namespace Singularity.Charts.ValuedField

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

private theorem mul_not_mem_maxSet {W : LocalSubring L} {f g : L} (hf : f ∈ W.toSubring)
    (hg : g ∈ W.toSubring) (hf' : f ∉ maxSet W) (hg' : g ∉ maxSet W) : f * g ∉ maxSet W := by
  rw [show f = ((⟨f, hf⟩ : W.toSubring) : L) from rfl, coe_mem_maxSet_iff] at hf'
  rw [show g = ((⟨g, hg⟩ : W.toSubring) : L) from rfl, coe_mem_maxSet_iff] at hg'
  rw [show f * g = ((⟨f, hf⟩ * ⟨g, hg⟩ : W.toSubring) : L) from rfl, coe_mem_maxSet_iff]
  exact fun h => ((maximalIdeal.isMaximal _).isPrime.mem_or_mem h).elim hf' hg'

private theorem exists_mul_eq_one {W : LocalSubring L} {f : L} (hf : f ∈ W.toSubring)
    (hf' : f ∉ maxSet W) : ∃ v ∈ W.toSubring, f * v = 1 := by
  rw [show f = ((⟨f, hf⟩ : W.toSubring) : L) from rfl, coe_mem_maxSet_iff, mem_maximalIdeal,
    mem_nonunits_iff, not_not] at hf'
  obtain ⟨v, hv⟩ := hf'.exists_right_inv
  exact ⟨v, v.2, congrArg Subtype.val hv⟩

variable {χ : L →ₐ[k] PowerSeries L} {W : LocalSubring L}
  {hχW : ∀ f ∈ W.toSubring, ∀ n, coeff n (χ f) ∈ W.toSubring}

private theorem not_mem_maxSet_axisTranslate (hχ0 : ∀ f, constantCoeff (χ f) = f) {f : L}
    (hf : f ∈ W.toSubring) (h : f ∉ maxSet W) : f ∉ maxSet (axisTranslate χ W hχW) := fun h' => by
  have := (coe_mem_maxSet_axisTranslate_iff ⟨f, hf⟩).1 h' 0
  rw [coeff_zero_eq_constantCoeff_apply, hχ0] at this
  exact h this

private theorem mem_translatePrime_iff' (b : W.toSubring) :
    b ∈ Algebra.translatePrime (axisFlow χ hχW) ↔ (b : L) ∈ maxSet (axisTranslate χ W hχW) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ b).symm.trans
    (coe_mem_maxSet_iff (⟨b, le_axisTranslate b.2⟩ : (axisTranslate χ W hχW).toSubring)).symm

variable {d : ℕ} {ψ : Fin d → (L →ₐ[k] PowerSeries L)} {z : LocalSubring L}
  (hψ0 : ∀ i f, constantCoeff (ψ i f) = f)
  (hz : ∀ i, ∀ f ∈ z.toSubring, ∀ n, coeff n (ψ i f) ∈ z.toSubring)

/-- The one-axis translates of `z` along the list `l`, the head of `l` taken last. -/
private noncomputable def chain : List (Fin d) →
    {W : LocalSubring L // ∀ i, ∀ f ∈ W.toSubring, ∀ n, coeff n (ψ i f) ∈ W.toSubring}
  | [] => ⟨z, hz⟩
  | i :: l => ⟨axisTranslate (ψ i) (chain l).1 ((chain l).2 i),
      fun j => preserves_axisTranslate (hψ0 j) ((chain l).2 j)⟩

private theorem le_chain : ∀ l, z.toSubring ≤ (chain hψ0 hz l).1.toSubring
  | [] => le_rfl
  | _ :: l => (le_chain l).trans le_axisTranslate

private theorem foldl_update {l : List (Fin d)} {i : Fin d} (hi : i ∉ l) (e : Fin d →₀ ℕ) (n : ℕ)
    (s : L) : l.foldl (fun g j => coeff (Finsupp.update e i n j) (ψ j g)) s =
      l.foldl (fun g j => coeff (e j) (ψ j g)) s := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hi
    rw [List.foldl_cons, List.foldl_cons, Finsupp.update_apply, ite_eq_right (Ne.symm hi.1),
      ih hi.2]

/-- An element of `z` is in the maximal ideal of the chain along `l` exactly when its nested
coefficients along `l` are all in the maximal ideal of `z`. -/
private theorem mem_maxSet_chain : ∀ l : List (Fin d), l.Nodup → ∀ s ∈ z.toSubring,
    (s ∈ maxSet (chain hψ0 hz l).1 ↔
      ∀ e : Fin d →₀ ℕ, l.foldl (fun g i => coeff (e i) (ψ i g)) s ∈ maxSet z)
  | [], _, _, _ => ⟨fun h _ => h, fun h => h 0⟩
  | i :: l, hl, s, hs => by
    rw [List.nodup_cons] at hl
    refine (coe_mem_maxSet_axisTranslate_iff ⟨s, le_chain hψ0 hz l hs⟩).trans
      ⟨fun h e => (mem_maxSet_chain l hl.2 _ (hz i s hs (e i))).1 (h (e i)) e,
        fun h n => (mem_maxSet_chain l hl.2 _ (hz i s hs n)).2 fun e => ?_⟩
    have := h (Finsupp.update e i n)
    rwa [List.foldl_cons, Finsupp.update_apply, ite_eq_left rfl, foldl_update hl.1] at this

/-- The elements of the chain along `l` are fractions `a / b` with `a, b ∈ z` and `b` outside the
maximal ideal of the chain. -/
private theorem mem_chain : ∀ l : List (Fin d), ∀ x ∈ (chain hψ0 hz l).1.toSubring,
    ∃ a ∈ z.toSubring, ∃ b ∈ z.toSubring, b ∉ maxSet (chain hψ0 hz l).1 ∧ a = b * x
  | [], x, hx => ⟨x, hx, 1, z.toSubring.one_mem,
      fun h => (mem_maximalIdeal _).1 ((coe_mem_maxSet_iff 1).1 h) isUnit_one, (one_mul x).symm⟩
  | i :: l, x, hx => by
    obtain ⟨a', b', hb', hab'⟩ := mem_axisTranslate_iff.1 hx
    obtain ⟨a₁, ha₁, b₁, hb₁, hb₁m, h₁⟩ := mem_chain l a' a'.2
    obtain ⟨a₂, ha₂, b₂, hb₂, hb₂m, h₂⟩ := mem_chain l b' b'.2
    have hle := le_chain hψ0 hz (i :: l)
    refine ⟨b₂ * a₁, mul_mem hb₂ ha₁, b₁ * a₂, mul_mem hb₁ ha₂, mul_not_mem_maxSet (hle hb₁)
      (hle ha₂) (not_mem_maxSet_axisTranslate (hψ0 i) (le_chain hψ0 hz l hb₁) hb₁m) ?_,
      by linear_combination b₂ * h₁ - b₁ * x * h₂ + b₁ * b₂ * hab'⟩
    rw [h₂]
    exact mul_not_mem_maxSet (hle hb₂) (le_axisTranslate b'.2)
      (not_mem_maxSet_axisTranslate (hψ0 i) (le_chain hψ0 hz l hb₂) hb₂m)
      fun h => hb' ((mem_translatePrime_iff' b').2 h)

/-- Noetherian and F-finite pass along the chain, and snc of the radical of `(a)` descends. -/
private theorem descent [IsNoetherianRing z.toSubring] {p : ℕ} [Fact p.Prime] [CharP L p]
    (hF : IsFFinite z.toSubring p) {a : z.toSubring} (ha : a ≠ 0)
    (hψa : ∀ i, ∃ U : PowerSeries L, (∀ n, coeff n U ∈ z.toSubring) ∧ ψ i a = C (a : L) * U) :
    ∀ l, IsNoetherianRing (chain hψ0 hz l).1.toSubring ∧ IsFFinite (chain hψ0 hz l).1.toSubring p ∧
      (IsSncAt (span {(⟨a, le_chain hψ0 hz l a.2⟩ : (chain hψ0 hz l).1.toSubring)}).radical →
        IsSncAt (span {a}).radical)
  | [] => ⟨‹_›, hF, id⟩
  | i :: l => by
    obtain ⟨hN, hFl, hd⟩ := descent hF ha hψa l
    obtain ⟨U, hU, hUa⟩ := hψa i
    let T := axisTranslate (ψ i) (chain hψ0 hz l).1 ((chain hψ0 hz l).2 i)
    let P := (Algebra.translatePrime (axisFlow (ψ i) ((chain hψ0 hz l).2 i))).primeCompl
    have hN' : IsNoetherianRing T.toSubring := IsLocalization.isNoetherianRing P _ hN
    refine ⟨hN', hFl.localization P T.toSubring, fun h => hd ?_⟩
    exact isSncAt_radical_of_axisTranslate hFl (hψ0 i) (fun h0 => ha (Subtype.ext
      (show (a : L) = 0 from congrArg Subtype.val h0)))
      ⟨U, fun n => le_chain hψ0 hz l (hU n), hUa⟩ h

include hψ0 hz in
/-- **Snc descends along the axes** (step G18c′ of item PC.7g). Let `z` be an F-finite Noetherian
local subring of a field of characteristic `p`, kept by flows `ψ_i` in one variable, and let `φ` be
a flow whose coefficients are the nested coefficients of the `ψ_i`. If `ψ_i a = a U_i` with `U_i` a
series over `z` for every `i`, and the radical of `(a)` is snc in the generic `φ`-translate of
`z`, then it is snc in `z`. -/
theorem isSncAt_radical_of_genericTranslate_axes (φ : L →ₐ[k] MvPowerSeries (Fin d) L)
    (hfac : ∀ f e, MvPowerSeries.coeff e (φ f) = nestCoeff ψ e f)
    (hφz : PreservesSubring φ z.toSubring) [IsNoetherianRing z.toSubring] {p : ℕ} [Fact p.Prime]
    [CharP L p] (hF : IsFFinite z.toSubring p) {a : z.toSubring} (ha : a ≠ 0)
    (hψa : ∀ i, ∃ U : PowerSeries L, (∀ n, coeff n U ∈ z.toSubring) ∧ ψ i a = C (a : L) * U)
    (h : IsSncAt (span {(⟨a, le_genericTranslate a.2⟩ :
      (genericTranslate φ z hφz).toSubring)}).radical) :
    IsSncAt (span {a}).radical := by
  set l := List.finRange d
  have hP : ∀ s : z.toSubring, s ∈ translateIdeal φ z hφz ↔ (s : L) ∈ maxSet (chain hψ0 hz l).1 :=
    fun s => by
      rw [mem_translateIdeal, mem_maxSet_chain hψ0 hz l (List.nodup_finRange d) s s.2]
      exact forall_congr' fun e => by rw [hfac]; rfl
  have heq : (chain hψ0 hz l).1 = genericTranslate φ z hφz := by
    refine LocalSubring.toSubring_injective (Subring.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · obtain ⟨a, ha, b, hb, hbm, hab⟩ := mem_chain hψ0 hz l x hx
      exact mem_genericTranslate.2 ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hbm ((hP _).1 h), hab⟩
    · obtain ⟨a, b, hb, hab⟩ := mem_genericTranslate.1 hx
      obtain ⟨v, hv, hbv⟩ := exists_mul_eq_one (le_chain hψ0 hz l b.2) fun h => hb ((hP b).2 h)
      rw [show x = v * a by rw [hab, ← mul_assoc, mul_comm v, hbv, one_mul]]
      exact mul_mem hv (le_chain hψ0 hz l a.2)
  have key : ∀ W : LocalSubring L, (chain hψ0 hz l).1 = W → ∀ hzW : z.toSubring ≤ W.toSubring,
      IsSncAt (span {(⟨a, hzW a.2⟩ : W.toSubring)}).radical → IsSncAt (span {a}).radical := by
    rintro W rfl hzW
    exact (descent hψ0 hz hF ha hψa l).2.2
  exact key _ heq le_genericTranslate h

end Singularity.Charts.ValuedField
