/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.LogRegular

/-!
# Monomials go to monomials

This file proves (G.1) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue
#1432), Step 1 of the proof of (G). Let `φ : A → B` be a local map of Noetherian local rings of
characteristic `p`, log regular for `P_A` and `P_B` with charts `C_A` and `C_B`, such that the
boundary of `B` is the inverse image of the boundary of `A`: `P_B ⊆ √(P_A B)`. Then `φ` sends
monomials to units times monomials: `φ(x^a) = ε_a y^{h(a)}` for a monoid map `h : Q_A → Q_B` and
units `ε_a` of `B`, and `h(a) ≠ 0` for `a ≠ 0`.

## Main results

* `Singularity.LogChart.exists_map_mono_eq`: the monoid map `h` and the units `ε_a`.

## The proof

Every monomial satisfies `P_A ⊆ √(x^a)` (`LogChart.le_radical_span_mono`). Hence
`P_B ⊆ √(φ(x^a))`, and Lemma 9.1.8 of Volume 10 of the handbook
(`LogChart.exists_eq_unit_mul_mono`) writes `φ(x^a)` as a unit times a monomial. The exponent is
unique (`LogChart.eq_of_unit_mul_mono_eq`), which makes `h` additive. If `h(a) = 0`, then
`φ(x^a)` is a unit, so `x^a` is a unit since `φ` is local, which is false for `a ≠ 0`.
-/

universe u

namespace Singularity

namespace LogChart

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing B] {P_A : Ideal A} {P_B : Ideal B}

variable {p : ℕ} [Fact p.Prime] (hp : (p : B) = 0)
include hp

/-- **(G.1), monomials go to monomials.** Let `φ : A → B` be a local map of local rings with log
charts `C_A` for `P_A` and `C_B` for `P_B`, with `B` Noetherian of characteristic `p`, such that
`P_B ⊆ √(P_A B)`. Then there are a monoid map `h : Q_A → Q_B` and units `ε_a` of `B` with
`φ(x^a) = ε_a y^{h(a)}`, and `h(a) ≠ 0` for `a ≠ 0`. This is Step 1 of the proof of (G) on issue
#1432, from Lemma 9.1.8 of Volume 10 of the handbook. -/
theorem exists_map_mono_eq (C_A : LogChart A P_A) (C_B : LogChart B P_B) (φ : A →+* B)
    [IsLocalHom φ] (hP : P_B ≤ (P_A.map φ).radical) :
    ∃ (h : C_A.monoid →+ C_B.monoid) (ε : C_A.monoid → Bˣ),
      (∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a)) ∧ ∀ a, a ≠ 0 → h a ≠ 0 := by
  have hrad : ∀ a : C_A.monoid, P_B ≤ (Ideal.span {φ (C_A.mono a)}).radical := fun a => by
    have h1 : P_A.map φ ≤ (Ideal.span {φ (C_A.mono a)}).radical := by
      calc P_A.map φ ≤ ((Ideal.span {C_A.mono a}).radical).map φ :=
            Ideal.map_mono (C_A.le_radical_span_mono a)
        _ ≤ ((Ideal.span {C_A.mono a}).map φ).radical := Ideal.map_radical_le φ
        _ = (Ideal.span {φ (C_A.mono a)}).radical := by
            rw [Ideal.map_span, Set.image_singleton]
    exact hP.trans (Ideal.radical_le_radical_iff.mpr h1)
  choose ε f hf using fun a => C_B.exists_eq_unit_mul_mono hp (hrad a)
  have hf0 : f 0 = 0 := by
    refine (C_B.eq_of_unit_mul_mono_eq hp (u := ε 0) (u' := 1) ?_)
    rw [← hf 0, C_A.mono_zero, map_one, Units.val_one, one_mul, C_B.mono_zero]
  have hfadd : ∀ a b, f (a + b) = f a + f b := fun a b => by
    refine (C_B.eq_of_unit_mul_mono_eq hp (u := ε (a + b)) (u' := ε a * ε b) ?_)
    rw [← hf, C_A.mono_add, map_mul, hf a, hf b, C_B.mono_add, Units.val_mul]
    ring
  refine ⟨⟨⟨f, hf0⟩, hfadd⟩, ε, hf, fun a ha h0 => C_A.not_isUnit a ha ?_⟩
  have h0' : f a = 0 := h0
  have hu : IsUnit (φ (C_A.mono a)) := by
    rw [hf a, h0', C_B.mono_zero, mul_one]
    exact (ε a).isUnit
  exact (isUnit_map_iff φ _).mp hu

end LogChart

namespace LogChart

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {P_A : Ideal A} {P_B : Ideal B}

/-- **The comparison condition** of Step 2 of the proof of (G). For monomials `a_i` of `A` with the
same image `h(a_i)` and coefficients `r_i`, not all in the boundary ideal `I_{Q_A}`, the sum
`∑ ε_{a_i} φ(r_i)` is not in the boundary ideal `I_{Q_B}`. In the graded rings it says that `φ` is
injective on the leading terms of a given image monomial. -/
def IsLeadingInjective (C_A : LogChart A P_A) (C_B : LogChart B P_B) (φ : A →+* B)
    (h : C_A.monoid →+ C_B.monoid) (ε : C_A.monoid → Bˣ) : Prop :=
  ∀ (s : Finset C_A.monoid) (r : C_A.monoid → A), (∀ a ∈ s, ∀ b ∈ s, h a = h b) →
    (∃ a ∈ s, r a ∉ C_A.boundaryIdeal) → ∑ a ∈ s, (ε a : B) * φ (r a) ∉ C_B.boundaryIdeal

variable {C_A : LogChart A P_A} {C_B : LogChart B P_B} {φ : A →+* B}
  {h : C_A.monoid →+ C_B.monoid} {ε : C_A.monoid → Bˣ}

/-- `φ` maps `J_μ(t)` into `J_ℓ(t)` when `φ(x^a) = ε_a y^{h(a)}` and `μ = ℓ ∘ h` on `Q_A`. -/
theorem map_mem_formIdeal (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a))
    {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    {t : ℤ} {f : A} (hf : f ∈ C_A.formIdeal μ t) : φ f ∈ C_B.formIdeal ℓ t := by
  have hle : (C_A.formIdeal μ t).map φ ≤ C_B.formIdeal ℓ t := by
    change (Ideal.span (C_A.mono '' C_A.formSet μ t)).map φ ≤ _
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, hφ]
    refine Ideal.mul_mem_left _ _ (mono_mem_formIdeal ?_)
    rw [← hμ a]
    exact ha
  exact hle (Ideal.mem_map_of_mem φ hf)

/-- `μ = ℓ ∘ h` is positive on `Q_A ∖ 0` when `ℓ` is positive on `Q_B ∖ 0` and `h(a) ≠ 0` for
`a ≠ 0`. -/
theorem pos_of_dotProduct_eq {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ ⬝ᵥ b) (hh : ∀ a, a ≠ 0 → h a ≠ 0) :
    ∀ a ∈ C_A.monoid, a ≠ 0 → 0 < μ ⬝ᵥ a := by
  intro a ha ha0
  rw [show μ ⬝ᵥ a = _ from hμ ⟨a, ha⟩]
  exact hℓ _ (h ⟨a, ha⟩).2 fun h0 =>
    hh ⟨a, ha⟩ (fun h1 => ha0 (congrArg Subtype.val h1)) (Subtype.ext h0)

variable [IsNoetherianRing A] [IsNoetherianRing B] {p : ℕ} [Fact p.Prime] (hp : (p : A) = 0)
include hp

omit [IsNoetherianRing A] in
/-- The leading part of `φ f` along `ℓ` is the image of the leading part of `f` along `μ = ℓ ∘ h`:
if `f ∈ J_μ(t)` and `f ∉ J_μ(t + 1)`, then `φ f ∉ J_ℓ(t + 1)`, under the comparison condition. -/
theorem map_notMem_formIdeal (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a))
    (hh : ∀ a, a ≠ 0 → h a ≠ 0) (hInj : IsLeadingInjective C_A C_B φ h ε)
    {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ ⬝ᵥ b) {t : ℤ} {f : A} (hf : f ∈ C_A.formIdeal μ t)
    (hf' : f ∉ C_A.formIdeal μ (t + 1)) : φ f ∉ C_B.formIdeal ℓ (t + 1) := by
  classical
  have hpB : (p : B) = 0 := by rw [← map_natCast φ, hp, map_zero]
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpB
  let _ : Algebra (ZMod p) B := ZMod.algebra B p
  have hμpos := pos_of_dotProduct_eq hμ hℓ hh
  obtain ⟨F, c, hF, hfF⟩ := exists_sub_mem_formIdeal hf
  obtain ⟨a₀, ha₀F, ha₀⟩ : ∃ a ∈ F, c a ∉ C_A.boundaryIdeal := by
    by_contra hall
    push Not at hall
    refine hf' ?_
    have hsum : ∑ a ∈ F, C_A.mono a * c a ∈ C_A.formIdeal μ (t + 1) :=
      sum_mem fun a ha => mul_mem_formIdeal (mono_mem_formIdeal (hF a ha).ge)
        (boundaryIdeal_le_formIdeal hμpos (hall a ha))
    have := add_mem hfF hsum
    rwa [sub_add_cancel] at this
  intro hφf
  have hφF := map_mem_formIdeal hφ hμ hfF
  rw [map_sub] at hφF
  have e : φ (∑ a ∈ F, C_A.mono a * c a) =
      ∑ a ∈ F, C_B.mono (h a) * ((ε a : B) * φ (c a)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hφ]
    ring
  have hS : ∑ a ∈ F, C_B.mono (h a) * ((ε a : B) * φ (c a)) ∈ C_B.formIdeal ℓ (t + 1) := by
    rw [← e]
    have := sub_mem hφf hφF
    rwa [sub_sub_cancel] at this
  have hbd := sum_mem_boundaryIdeal hℓ (ZMod p) F (fun a => h a)
    (fun a => (ε a : B) * φ (c a)) (t := t) (fun a ha => by rw [← hμ a]; exact hF a ha) hS (h a₀)
  exact hInj (F.filter fun a => h a = h a₀) c
    (fun a ha b hb => (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    ⟨a₀, Finset.mem_filter.mpr ⟨ha₀F, rfl⟩, ha₀⟩ hbd

/-- **Lemma V at one weight.** Under the comparison condition, `v_ℓ(φ f) = v_μ(f)` for every
positive form `ℓ` of `Q_B` and `μ = ℓ ∘ h` on `Q_A`. -/
theorem level_map_eq_of_isLeadingInjective (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a))
    (hh : ∀ a, a ≠ 0 → h a ≠ 0) (hInj : IsLeadingInjective C_A C_B φ h ε)
    {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ ⬝ᵥ b) {f : A} (hf : f ≠ 0) :
    C_B.level ℓ (φ f) = C_A.level μ f := by
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  have hpB : (p : B) = 0 := by rw [← map_natCast φ, hp, map_zero]
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpB
  let _ : Algebra (ZMod p) B := ZMod.algebra B p
  obtain ⟨h1, h2⟩ := level_spec (pos_of_dotProduct_eq hμ hℓ hh) (ZMod p) hf
  exact level_eq hℓ (ZMod p) (map_mem_formIdeal hφ hμ h1)
    (map_notMem_formIdeal hp hφ hh hInj hμ hℓ h1 h2)

/-- Equal levels at one weight give the comparison condition: the paper argument with
`f_q = ∑ r_a x^a`, all `h(a) = q`, whose leading form is `∑ r̄_a x^a ≠ 0`. -/
theorem isLeadingInjective_of_level_map_eq (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a))
    (hinj : Function.Injective φ) (hh : ∀ a, a ≠ 0 → h a ≠ 0)
    {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ ⬝ᵥ b)
    (hlev : ∀ f : A, f ≠ 0 → C_B.level ℓ (φ f) = C_A.level μ f) :
    IsLeadingInjective C_A C_B φ h ε := by
  classical
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  have hpB : (p : B) = 0 := by rw [← map_natCast φ, hp, map_zero]
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpB
  let _ : Algebra (ZMod p) B := ZMod.algebra B p
  have hμpos := pos_of_dotProduct_eq hμ hℓ hh
  rintro s r hs ⟨a₀, ha₀s, ha₀⟩ hS
  obtain ⟨t, ht⟩ : ∃ t, μ ⬝ᵥ (a₀ : Fin C_A.rank → ℤ) = t := ⟨_, rfl⟩
  have hst : ∀ a ∈ s, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = t := fun a ha => by
    rw [hμ a, hs a ha a₀ ha₀s, ← hμ a₀, ht]
  have hfmem : ∑ a ∈ s, C_A.mono a * r a ∈ C_A.formIdeal μ t :=
    sum_mem fun a ha => Ideal.mul_mem_right _ _ (mono_mem_formIdeal (hst a ha).ge)
  have hfnot : ∑ a ∈ s, C_A.mono a * r a ∉ C_A.formIdeal μ (t + 1) := by
    intro H
    have := sum_mem_boundaryIdeal hμpos (ZMod p) s (fun a => a) r hst H a₀
    simp only [Finset.filter_eq', ha₀s, ↓reduceIte, Finset.sum_singleton] at this
    exact ha₀ this
  have hf0 : ∑ a ∈ s, C_A.mono a * r a ≠ 0 := fun h0 => hfnot (h0 ▸ zero_mem _)
  have hlevA := level_eq hμpos (ZMod p) hfmem hfnot
  have e : φ (∑ a ∈ s, C_A.mono a * r a) =
      C_B.mono (h a₀) * ∑ a ∈ s, (ε a : B) * φ (r a) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_mul, hφ, hs a ha a₀ ha₀s]
    ring
  have hmemB : φ (∑ a ∈ s, C_A.mono a * r a) ∈ C_B.formIdeal ℓ (t + 1) := by
    rw [e]
    refine mul_mem_formIdeal (mono_mem_formIdeal ((hμ a₀).symm.trans ht).ge)
      (boundaryIdeal_le_formIdeal hℓ hS)
  have hφ0 : φ (∑ a ∈ s, C_A.mono a * r a) ≠ 0 := fun h0 =>
    hf0 (hinj (h0.trans (map_zero φ).symm))
  have := le_level hℓ (ZMod p) hφ0 hmemB
  rw [hlev _ hf0, hlevA] at this
  omega

/-- **(G.2), Lemma V.** Let `φ : A → B` be an injective map of Noetherian local rings of
characteristic `p` with log charts, with `φ(x^a) = ε_a y^{h(a)}` for a monoid map `h` with
`h(a) ≠ 0` for `a ≠ 0` (as given by `exists_map_mono_eq`). If the monomial points agree at one
weight, `v_{ℓ₀}(φ f) = v_{μ₀}(f)` for all `f ≠ 0` with `μ₀ = ℓ₀ ∘ h` on `Q_A`, then they agree at
every weight: `v_ℓ(φ f) = v_μ(f)` for every positive form `ℓ` of `Q_B` and `μ = ℓ ∘ h`. This is
Step 2 of the proof of (G) on issue #1432, for integral weights. -/
theorem level_map_eq_of_level_map_eq (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a))
    (hinj : Function.Injective φ) (hh : ∀ a, a ≠ 0 → h a ≠ 0)
    {ℓ₀ : Fin C_B.rank → ℤ} {μ₀ : Fin C_A.rank → ℤ}
    (hμ₀ : ∀ a : C_A.monoid, μ₀ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ₀ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ₀ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ₀ ⬝ᵥ b)
    (hlev₀ : ∀ f : A, f ≠ 0 → C_B.level ℓ₀ (φ f) = C_A.level μ₀ f)
    {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ ⬝ᵥ b) {f : A} (hf : f ≠ 0) :
    C_B.level ℓ (φ f) = C_A.level μ f :=
  level_map_eq_of_isLeadingInjective hp hφ hh
    (isLeadingInjective_of_level_map_eq hp hφ hinj hh hμ₀ hℓ₀ hlev₀) hμ hℓ hf

end LogChart

end Singularity
