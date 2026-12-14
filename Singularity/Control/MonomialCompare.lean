/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.BoundaryTaylor
import Singularity.Control.GaussPoint
import Singularity.Control.LogRegular
import Singularity.Control.TaylorMonomial

/-!
# Monomials go to monomials

This file proves (G.1) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue
#1432), Step 1 of the proof of (G). Let `φ : A → B` be a local map of Noetherian local rings of
characteristic `p`, log regular for `P_A` and `P_B` with charts `C_A` and `C_B`, such that the
boundary of `B` is the inverse image of the boundary of `A`: `P_B ⊆ √(P_A B)`. Then `φ` sends
monomials to units times monomials: `φ(x^a) = ε_a y^{h(a)}` for a monoid map `h : Q_A → Q_B` and
units `ε_a` of `B`, and `h(a) ≠ 0` for `a ≠ 0`.

It also proves (G.2), Lemma V at ring level (Step 2 of the proof of (G) for integral weights),
(G.3a), which gives the hypothesis of Lemma V from an equality of Gauss points, and (G.3b), the
degree step (Step 3 of the proof of (G)) at ring level.

## Main results

* `Singularity.LogChart.exists_map_mono_eq`: the monoid map `h` and the units `ε_a` (G.1).
* `Singularity.LogChart.IsLeadingInjective`: the comparison condition, `φ` is injective on
  leading forms.
* `Singularity.LogChart.level_map_eq_of_level_map_eq`: (G.2), equal monomial points at one
  positive integral weight give equal monomial points at every positive integral weight.
* `Singularity.LogChart.sum_mem_boundaryIdeal_of_weight`: independence of the leading terms for
  a real multiplicative weight.
* `Singularity.LogChart.mem_monoIdeal_of_taylorGaussSeminorm_lt`: the monomial property of the
  Gauss point, from Lemma 9.1.6(3).
* `Singularity.LogChart.isLeadingInjective_of_taylorGaussSeminorm_eq`: (G.3a), an equality
  `η_B ∘ φ = η_A` of Gauss points gives the comparison condition, and
  `Singularity.LogChart.level_map_eq_of_taylorGaussSeminorm_eq` combines it with (G.2).
* `Singularity.LogChart.param_notMem_boundaryIdeal`: the free parameters are not in `I_Q`.
* `Singularity.LogChart.exists_map_mono_eq_unit_mul`: (G.3b), if `z ∉ I_{Q_B}` and
  `z φ(g) = φ(f)`, monomials `a` and `b` of the leading parts of `f` and `g` have
  `φ(x^a) = u φ(x^b)` for a unit `u`.

## The proof

Every monomial satisfies `P_A ⊆ √(x^a)` (`LogChart.le_radical_span_mono`). Hence
`P_B ⊆ √(φ(x^a))`, and Lemma 9.1.8 of Volume 10 of the handbook
(`LogChart.exists_eq_unit_mul_mono`) writes `φ(x^a)` as a unit times a monomial. The exponent is
unique (`LogChart.eq_of_unit_mul_mono_eq`), which makes `h` additive. If `h(a) = 0`, then
`φ(x^a)` is a unit, so `x^a` is a unit since `φ` is local, which is false for `a ≠ 0`.
-/

open IsLocalRing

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

namespace LogChart

section Weight

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} {C : LogChart R P}

open AddMonoidAlgebra in
/-- **Independence of the leading terms for a real weight**, the analogue of
`LogChart.sum_mem_boundaryIdeal` for a multiplicative weight `w : Q → (0, 1]` with `w(a) < 1` for
`a ≠ 0`. Let `w(a_i) = c₀` for `i ∈ s`. If `∑ e^(a_i) r_i` lies in the ideal generated by the
monomials of weight `< c₀`, then for each `c ∈ Q` the sum of the `r_i` with `a_i = c` lies in
`I_Q`. -/
theorem sum_mem_boundaryIdeal_of_weight (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R]
    {wt : C.monoid → ℝ} (hadd : ∀ a b, wt (a + b) = wt a * wt b) (hpos : ∀ a, 0 < wt a)
    (hle : ∀ a, wt a ≤ 1) (hlt : ∀ a, a ≠ 0 → wt a < 1)
    {ι : Type*} (s : Finset ι) (q : ι → C.monoid) (r : ι → R) {c₀ : ℝ}
    (hq : ∀ i ∈ s, wt (q i) = c₀)
    (h : ∑ i ∈ s, C.mono (q i) * r i ∈ C.monoIdeal {b | wt b < c₀}) (c : C.monoid) :
    ∑ i ∈ s with q i = c, r i ∈ C.boundaryIdeal := by
  classical
  have hS : ∀ a ∈ {b | wt b < c₀}, ∀ m, a + m ∈ {b | wt b < c₀} := fun a ha m => by
    have ha' : wt a < c₀ := ha
    show wt (a + m) < c₀
    rw [hadd]
    exact (mul_le_of_le_one_right (hpos a).le (hle m)).trans_lt ha'
  have e : ∑ i ∈ s, C.monoMap 𝕜 (single (q i) 1) * r i = ∑ i ∈ s, C.mono (q i) * r i :=
    Finset.sum_congr rfl fun i _ => by rw [monoMap_single_one]
  obtain ⟨n, a, y, hr, ha⟩ := exists_relation 𝕜 s (fun i => single (q i) 1) r hS
    (by rw [e]; exact h)
  rw [Finset.sum_congr rfl fun i hi => hr i (Finset.mem_filter.mp hi).1, Finset.sum_comm]
  refine sum_mem fun j _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  refine Ideal.mul_mem_right _ _ (monoIdeal_ne_zero_le (monoMap_mem_monoIdeal 𝕜 fun m hm => ?_))
  obtain rfl : m = 0 := not_not.mp hm
  by_cases hc : wt c = c₀
  · have key := ha j c (fun h' : wt c < c₀ => h'.ne hc)
    rw [coeff_sum, Finsupp.finsetSum_apply] at key ⊢
    rw [← key, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs with hqi
    · rw [← hqi, ← one_mul ((a i j).coeff 0),
        ← coeff_single_mul_add (a i j) (1 : 𝕜) (q i) 0, add_zero]
    · refine (coeff_single_mul_of_forall_add_ne _ _ fun d hd => hqi ?_).symm
      have hd' : wt d = 1 := by
        have h1 := congrArg wt hd
        rw [hadd, hq i hi, hc] at h1
        have h0 : 0 < c₀ := hq i hi ▸ hpos (q i)
        exact mul_left_cancel₀ h0.ne' (h1.trans (mul_one c₀).symm)
      obtain rfl : d = 0 := by
        by_contra hd0
        exact (hlt d hd0).ne hd'
      rwa [add_zero] at hd
  · rw [Finset.filter_false_of_mem fun i hi (hqi : q i = c) => hc (hqi ▸ hq i hi)]
    simp

end Weight

section Gauss

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {P : Ideal R}
  {C : LogChart R P} {s : ℕ} {b : Fin s → R}
  {τ : R →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R} {v : MulRingSeminorm R}
  (hv : ∀ f, v f ≤ 1) (hτ : IsLogTaylorMap C b τ)

/-- The Gauss point takes the value `|e^a|_v` on a monomial: every Taylor coefficient of `e^a`
lies in `e^a R` (the computation in the proof of Proposition 9.2.2(3)). -/
theorem taylorGaussSeminorm_mono (a : C.monoid) :
    taylorGaussSeminorm v τ hv hτ.constantCoeff_eq (C.mono a) = v (C.mono a) := by
  refine le_antisymm ?_ (le_taylorGaussSeminorm hv hτ.constantCoeff_eq _)
  rw [taylorGaussSeminorm_apply, gaussValue]
  refine Real.iSup_le (fun n => ?_) (apply_nonneg v _)
  have hn := coeff_mem_span_mono hτ 1 a n
  rw [one_mul] at hn
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hn
  rw [← hg, map_mul]
  exact mul_le_of_le_one_left (apply_nonneg v _) (hv g)

/-- **(G.3a), the monomial property of the Gauss point.** If `R` has characteristic `p` and the
lifting property, an element `f` with `|f|_η < c` lies in the ideal generated by the monomials
`e^a` with `|e^a|_v < c`. By Lemma 9.1.6(3) of Volume 10 of the handbook `f ∈ Tc_R(f R)` is a
combination of monomials of `Tc_R(f R)`, and each of them has `|e^a|_v ≤ |Tc_R(f R)|_v = |f|_η`
(Proposition 9.2.2(4)). -/
theorem mem_monoIdeal_of_taylorGaussSeminorm_lt {p : ℕ} [Fact p.Prime]
    (hL : C.HasLogLifting p b) (hp : (p : R) = 0)
    (hb : ∃ _ : ExpChar (ResidueField R) p, IsAbsolutePBasis p (fun m => residue R (b m)))
    {f : R} {c : ℝ} (hf : taylorGaussSeminorm v τ hv hτ.constantCoeff_eq f < c) :
    f ∈ C.monoIdeal {a | v (C.mono a) < c} := by
  have hfT : f ∈ taylorCoeffIdeal τ (Ideal.span {f}) :=
    le_taylorCoeffIdeal hτ.constantCoeff_eq _ (Ideal.mem_span_singleton_self f)
  rw [taylorCoeffIdeal_eq_span_mono_of_hasLogLifting hL hp hb hτ] at hfT
  rw [monoIdeal]
  refine Ideal.span_mono ?_ hfT
  rintro _ ⟨he, a, rfl⟩
  refine ⟨a, ?_, rfl⟩
  show v (C.mono a) < c
  have hη := taylorGaussSeminorm_le_one hv hτ.constantCoeff_eq
  calc v (C.mono a) ≤ seminormIdeal v (taylorCoeffIdeal τ (Ideal.span {f})) :=
        le_seminormIdeal hv he
    _ = seminormIdeal (taylorGaussSeminorm v τ hv hτ.constantCoeff_eq) (Ideal.span {f}) :=
        (seminormIdeal_taylorGaussSeminorm hv hτ.constantCoeff_eq _).symm
    _ ≤ taylorGaussSeminorm v τ hv hτ.constantCoeff_eq f := by
        rw [seminormIdeal_span_eq_iSup hη]
        exact Real.iSup_le (fun g => by rw [Set.mem_singleton_iff.mp g.2])
          (apply_nonneg _ _)
    _ < c := hf

end Gauss

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {P_A : Ideal A} {P_B : Ideal B} {C_A : LogChart A P_A} {C_B : LogChart B P_B} {φ : A →+* B}
  {h : C_A.monoid →+ C_B.monoid} {ε : C_A.monoid → Bˣ}

/-- Every element of the boundary ideal `I_Q` has value `< 1` for a seminorm `η ≤ 1` with
`|e^b|_η < 1` for `b ≠ 0`. -/
theorem seminorm_lt_one_of_mem_boundaryIdeal {R : Type u} [CommRing R] [IsLocalRing R]
    {P : Ideal R} {C : LogChart R P} {η : MulRingSeminorm R} (hη : ∀ g, η g ≤ 1)
    (h1 : ∀ b, b ≠ 0 → η (C.mono b) < 1) {x : R} (hx : x ∈ C.boundaryIdeal) : η x < 1 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact h1 a a.2
  | zero => rw [map_zero]; exact one_pos
  | add x y _ _ hx hy => exact (seminorm_add_le_max η hη x y).trans_lt (max_lt hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) (hη r)).trans_lt hx

variable [IsNoetherianRing A] {p : ℕ} [Fact p.Prime] (hp : (p : A) = 0)
include hp

/-- **(G.3a) at the level of seminorms.** Let `η_A ≤ 1` and `η_B ≤ 1` be multiplicative seminorms
with `η_B ∘ φ = η_A`, where `φ(x^a) = ε_a y^{h(a)}` and `h(a) ≠ 0` for `a ≠ 0`. Suppose that
`η_A` has the monomial property (`|f|_{η_A} < c` puts `f` in the ideal of the monomials of value
`< c`), that `|x^a|_{η_A} > 0` and that `|y^b|_{η_B} < 1` for `b ≠ 0`. Then `φ` satisfies the
comparison condition. If `∑_{a ∈ s} ε_a φ(r_a)` lay in `I_{Q_B}`, with all `h(a) = q` and some
`r_{a₀} ∉ I_{Q_A}`, then `f = ∑ x^a r_a` would have
`|f|_{η_A} = |y^q|_{η_B} |∑ ε_a φ(r_a)|_{η_B} < |y^q|_{η_B} = |x^a|_{η_A}` for `a ∈ s`, and the
real-weight relation lemma would put `r_{a₀}` in `I_{Q_A}`. -/
theorem isLeadingInjective_of_seminorm_eq (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a))
    (hh : ∀ a, a ≠ 0 → h a ≠ 0) {ηA : MulRingSeminorm A} {ηB : MulRingSeminorm B}
    (hηA : ∀ f, ηA f ≤ 1) (hηB : ∀ g, ηB g ≤ 1) (hη : ∀ f, ηB (φ f) = ηA f)
    (hA : ∀ (f : A) (c : ℝ), ηA f < c → f ∈ C_A.monoIdeal {a | ηA (C_A.mono a) < c})
    (hA0 : ∀ a, 0 < ηA (C_A.mono a)) (hB1 : ∀ b, b ≠ 0 → ηB (C_B.mono b) < 1) :
    IsLeadingInjective C_A C_B φ h ε := by
  classical
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  have hwA : ∀ a, ηA (C_A.mono a) = ηB (C_B.mono (h a)) := fun a => by
    rw [← hη, hφ, map_mul, apply_eq_one_of_isUnit hηB (ε a).isUnit, one_mul]
  rintro s r hs ⟨a₀, ha₀s, ha₀⟩ hS
  obtain ⟨c₀, hc₀⟩ : ∃ c, ηA (C_A.mono a₀) = c := ⟨_, rfl⟩
  have hq : ∀ a ∈ s, ηA (C_A.mono a) = c₀ := fun a ha => by
    rw [hwA, hs a ha a₀ ha₀s, ← hwA, hc₀]
  have hc0 : 0 < c₀ := hc₀ ▸ hA0 a₀
  have e : φ (∑ a ∈ s, C_A.mono a * r a) =
      C_B.mono (h a₀) * ∑ a ∈ s, (ε a : B) * φ (r a) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_mul, hφ, hs a ha a₀ ha₀s]
    ring
  have hlt : ηA (∑ a ∈ s, C_A.mono a * r a) < c₀ := by
    rw [← hη, e, map_mul, ← hwA, hc₀]
    exact mul_lt_of_lt_one_right hc0 (seminorm_lt_one_of_mem_boundaryIdeal hηB hB1 hS)
  have key := sum_mem_boundaryIdeal_of_weight (C := C_A) (ZMod p)
    (wt := fun a => ηA (C_A.mono a)) (fun a b => by simp only [C_A.mono_add, map_mul])
    hA0 (fun a => hηA _)
    (fun a ha => by rw [hwA]; exact hB1 _ (hh a ha)) s (fun a => a) r hq (hA _ _ hlt) a₀
  simp only [Finset.filter_eq', ha₀s, ↓reduceIte, Finset.sum_singleton] at key
  exact ha₀ key

/-- **(G.3a), Step 2 of the proof of (G) for the Gauss points.** Let `φ : A → B` be a map of
Noetherian local rings of characteristic `p` with log charts, `φ(x^a) = ε_a y^{h(a)}` and
`h(a) ≠ 0` for `a ≠ 0`, and let `η_A` and `η_B` be the Gauss points (Definition 9.2.1) of
seminorms `v_A ≤ 1` and `v_B ≤ 1` for log Taylor maps `τ_A` and `τ_B`, with the lifting property
for `A`. If `η_B ∘ φ = η_A`, `|x^a|_{v_A} > 0` for all `a` and `v_B < 1` on the maximal ideal, then
`φ` satisfies the comparison condition. -/
theorem isLeadingInjective_of_taylorGaussSeminorm_eq [IsNoetherianRing B]
    (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a)) (hh : ∀ a, a ≠ 0 → h a ≠ 0)
    {sA : ℕ} {bA : Fin sA → A}
    {τA : A →+* MvPowerSeries (Fin C_A.rank ⊕ Fin C_A.dim ⊕ Fin sA) A}
    (hτA : IsLogTaylorMap C_A bA τA) (hL : C_A.HasLogLifting p bA)
    (hbA : ∃ _ : ExpChar (ResidueField A) p, IsAbsolutePBasis p (fun m => residue A (bA m)))
    {sB : ℕ} {bB : Fin sB → B}
    {τB : B →+* MvPowerSeries (Fin C_B.rank ⊕ Fin C_B.dim ⊕ Fin sB) B}
    (hτB : IsLogTaylorMap C_B bB τB) {vA : MulRingSeminorm A} {vB : MulRingSeminorm B}
    (hvA : ∀ f, vA f ≤ 1) (hvB : ∀ g, vB g ≤ 1) (hvA0 : ∀ a, 0 < vA (C_A.mono a))
    (hvB1 : ∀ g ∈ maximalIdeal B, vB g < 1)
    (hη : ∀ f, taylorGaussSeminorm vB τB hvB hτB.constantCoeff_eq (φ f) =
      taylorGaussSeminorm vA τA hvA hτA.constantCoeff_eq f) :
    IsLeadingInjective C_A C_B φ h ε :=
  isLeadingInjective_of_seminorm_eq hp hφ hh (taylorGaussSeminorm_le_one hvA _)
    (taylorGaussSeminorm_le_one hvB _) hη
    (fun f c hf => by
      have := mem_monoIdeal_of_taylorGaussSeminorm_lt hvA hτA hL hp hbA hf
      simpa only [taylorGaussSeminorm_mono hvA hτA] using this)
    (fun a => by rw [taylorGaussSeminorm_mono hvA hτA]; exact hvA0 a)
    (fun b hb => by
      rw [taylorGaussSeminorm_mono hvB hτB]
      exact hvB1 _ (C_B.mono_mem_maximalIdeal hb))

/-- **(G.3a) with (G.2).** Under the hypotheses of
`LogChart.isLeadingInjective_of_taylorGaussSeminorm_eq`, the monomial points agree at every
positive integral weight: `v_ℓ(φ f) = v_{ℓ ∘ h}(f)`. -/
theorem level_map_eq_of_taylorGaussSeminorm_eq [IsNoetherianRing B]
    (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a)) (hh : ∀ a, a ≠ 0 → h a ≠ 0)
    {sA : ℕ} {bA : Fin sA → A}
    {τA : A →+* MvPowerSeries (Fin C_A.rank ⊕ Fin C_A.dim ⊕ Fin sA) A}
    (hτA : IsLogTaylorMap C_A bA τA) (hL : C_A.HasLogLifting p bA)
    (hbA : ∃ _ : ExpChar (ResidueField A) p, IsAbsolutePBasis p (fun m => residue A (bA m)))
    {sB : ℕ} {bB : Fin sB → B}
    {τB : B →+* MvPowerSeries (Fin C_B.rank ⊕ Fin C_B.dim ⊕ Fin sB) B}
    (hτB : IsLogTaylorMap C_B bB τB) {vA : MulRingSeminorm A} {vB : MulRingSeminorm B}
    (hvA : ∀ f, vA f ≤ 1) (hvB : ∀ g, vB g ≤ 1) (hvA0 : ∀ a, 0 < vA (C_A.mono a))
    (hvB1 : ∀ g ∈ maximalIdeal B, vB g < 1)
    (hη : ∀ f, taylorGaussSeminorm vB τB hvB hτB.constantCoeff_eq (φ f) =
      taylorGaussSeminorm vA τA hvA hτA.constantCoeff_eq f)
    {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ ⬝ᵥ b) {f : A} (hf : f ≠ 0) :
    C_B.level ℓ (φ f) = C_A.level μ f :=
  level_map_eq_of_isLeadingInjective hp hφ hh
    (isLeadingInjective_of_taylorGaussSeminorm_eq hp hφ hh hτA hL hbA hτB hvA hvB hvA0 hvB1 hη)
    hμ hℓ hf

end LogChart

namespace LogChart

section Param

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {P : Ideal R}
  (C : LogChart R P)

/-- The free parameters `y_l` are not in the boundary ideal `I_Q`: their images form a regular
system of parameters of `R / I_Q`, which has dimension `c`, so none of them is zero. -/
theorem param_notMem_boundaryIdeal (k : Fin C.dim) : C.param k ∉ C.boundaryIdeal := by
  classical
  intro hk
  have : Nontrivial (R ⧸ C.boundaryIdeal) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top boundaryIdeal_le_maximalIdeal)
  have : IsLocalRing (R ⧸ C.boundaryIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hmax : maximalIdeal (R ⧸ C.boundaryIdeal) =
      Ideal.span (Set.range fun l => Ideal.Quotient.mk C.boundaryIdeal (C.param l)) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
      C.maximalIdeal_eq, Ideal.map_sup]
    erw [Ideal.map_quotient_self]
    rw [bot_sup_eq, Ideal.map_span, ← Set.range_comp]
    rfl
  set y := fun l => Ideal.Quotient.mk C.boundaryIdeal (C.param l) with hy
  set s : Finset (Fin C.dim) := Finset.univ.erase k with hs
  have hspan : Ideal.span (Set.range y) = Ideal.span (y '' (s : Set (Fin C.dim))) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.image_subset_range _ _))
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = k
    · subst hl
      rw [SetLike.mem_coe, show y l = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hk]
      exact zero_mem _
    · exact Ideal.subset_span ⟨l, by simp [hs, hl], rfl⟩
  have hcard : (y '' (s : Set (Fin C.dim))).ncard ≤ C.dim - 1 := by
    rw [← Finset.coe_image, Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    simp [hs, Finset.card_erase_of_mem]
  have hdim : ringKrullDim (R ⧸ C.boundaryIdeal) = C.dim := C.ringKrullDim_quotient
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ C.boundaryIdeal)
  rw [hmax, hspan, hdim] at h1
  have h2 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R ⧸ C.boundaryIdeal)
    (Set.toFinite (y '' (s : Set (Fin C.dim))))
  have h3 : (C.dim : WithBot ℕ∞) ≤ ((C.dim - 1 : ℕ) : WithBot ℕ∞) :=
    h1.trans (by exact_mod_cast h2.trans hcard)
  have := k.pos
  norm_cast at h3
  omega

end Param

section DegreeStep

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing B] {P_A : Ideal A} {P_B : Ideal B} {C_A : LogChart A P_A}
  {C_B : LogChart B P_B} {φ : A →+* B} {h : C_A.monoid →+ C_B.monoid} {ε : C_A.monoid → Bˣ}
  {p : ℕ} [Fact p.Prime] (hp : (p : A) = 0)
include hp

/-- **The supports match** (Step 3 of the proof of (G), at ring level). Let `φ` satisfy the
comparison condition, with `φ(x^a) = ε_a y^{h(a)}` and `h(a) ≠ 0` for `a ≠ 0`, let `ℓ` be a
positive form of `Q_B` and `μ = ℓ ∘ h`. Let `z ∉ I_{Q_B}` and `z φ(g) = φ(f)`, and write the
leading parts of `f` and `g` along `μ` as `∑_{a ∈ F} x^a c_a` and `∑_{b ∈ G} x^b d_b`. Then some
`a ∈ F` and `b ∈ G` have `h(a) = h(b)`. The levels of `f` and `g` agree since `v_ℓ(z) = 0`; for
`q = h(b₀)` with `∑_{h(b) = q} ε_b φ(d_b) ∉ I_{Q_B}`, comparing the coefficients of `y^q` in the
leading parts of `z φ(g)` and `φ(f)` gives a term of `F` over `q`, because `I_{Q_B}` is prime. -/
theorem exists_map_eq_of_mul_map_eq (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a))
    (hh : ∀ a, a ≠ 0 → h a ≠ 0) (hInj : IsLeadingInjective C_A C_B φ h ε)
    {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ ⬝ᵥ b) {z : B} (hz : z ∉ C_B.boundaryIdeal)
    {f g : A} (hfg : z * φ g = φ f) {s t : ℤ} {F G : Finset C_A.monoid} {c d : C_A.monoid → A}
    (hF : ∀ a ∈ F, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = s)
    (hfF : f - ∑ a ∈ F, C_A.mono a * c a ∈ C_A.formIdeal μ (s + 1))
    (hf : f ∉ C_A.formIdeal μ (s + 1)) (hG : ∀ b ∈ G, μ ⬝ᵥ (b : Fin C_A.rank → ℤ) = t)
    (hgG : g - ∑ b ∈ G, C_A.mono b * d b ∈ C_A.formIdeal μ (t + 1))
    (hg : g ∉ C_A.formIdeal μ (t + 1)) :
    ∃ a ∈ F, ∃ b ∈ G, h a = h b := by
  classical
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  have hpB : (p : B) = 0 := by rw [← map_natCast φ, hp, map_zero]
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpB
  let _ : Algebra (ZMod p) B := ZMod.algebra B p
  have hμpos := pos_of_dotProduct_eq hμ hℓ hh
  have hlead : ∀ (H : Finset C_A.monoid) (e : C_A.monoid → A) (u : ℤ),
      (∀ a ∈ H, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = u) →
        ∑ a ∈ H, C_A.mono a * e a ∈ C_A.formIdeal μ u := fun H e u hH =>
    sum_mem fun a ha => Ideal.mul_mem_right _ _ (mono_mem_formIdeal (hH a ha).ge)
  have hfs : f ∈ C_A.formIdeal μ s := by
    have := add_mem (formIdeal_anti (by omega : s ≤ s + 1) hfF) (hlead F c s hF)
    rwa [sub_add_cancel] at this
  have hgt : g ∈ C_A.formIdeal μ t := by
    have := add_mem (formIdeal_anti (by omega : t ≤ t + 1) hgG) (hlead G d t hG)
    rwa [sub_add_cancel] at this
  have hφf := map_notMem_formIdeal hp hφ hh hInj hμ hℓ hfs hf
  have hφg := map_notMem_formIdeal hp hφ hh hInj hμ hℓ hgt hg
  have hφf' := map_mem_formIdeal hφ hμ hfs
  have hφg' := map_mem_formIdeal hφ hμ hgt
  have hz0 : z ∈ C_B.formIdeal ℓ 0 := by
    rw [formIdeal_zero hℓ]
    exact Submodule.mem_top
  have hz1 : z ∉ C_B.formIdeal ℓ (0 + 1) := by
    intro h1
    refine hz (monoIdeal_ne_zero_le (monoIdeal_mono ?_ h1))
    intro a ha
    change a ≠ 0
    intro h0
    change (0 : ℤ) + 1 ≤ ℓ ⬝ᵥ (a : Fin C_B.rank → ℤ) at ha
    rw [h0] at ha
    simp at ha
  have hzg := mul_notMem_formIdeal hℓ (ZMod p) hz0 hz1 hφg' hφg
  rw [hfg] at hzg
  have hst : s = t := by
    have h1 : ¬ t + 1 ≤ s := fun hle =>
      hzg (by rw [show (0 : ℤ) + t + 1 = t + 1 by ring]; exact formIdeal_anti hle hφf')
    have h2 : ¬ s + 1 ≤ t := fun hle => hφf (by
      have := mul_mem_formIdeal hz0 hφg'
      rw [zero_add, hfg] at this
      exact formIdeal_anti hle this)
    omega
  subst hst
  obtain ⟨b₀, hb₀G, hb₀⟩ : ∃ b ∈ G, d b ∉ C_A.boundaryIdeal := by
    by_contra hall
    push Not at hall
    refine hg ?_
    have hsum : ∑ b ∈ G, C_A.mono b * d b ∈ C_A.formIdeal μ (s + 1) :=
      sum_mem fun b hb => mul_mem_formIdeal (mono_mem_formIdeal (hG b hb).ge)
        (boundaryIdeal_le_formIdeal hμpos (hall b hb))
    have := add_mem hgG hsum
    rwa [sub_add_cancel] at this
  have hX : ∑ b ∈ G with h b = h b₀, (ε b : B) * φ (d b) ∉ C_B.boundaryIdeal :=
    hInj (G.filter fun b => h b = h b₀) d
      (fun a ha b hb => (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      ⟨b₀, Finset.mem_filter.mpr ⟨hb₀G, rfl⟩, hb₀⟩
  by_contra hne
  push Not at hne
  have emap : ∀ (H : Finset C_A.monoid) (e : C_A.monoid → A),
      φ (∑ a ∈ H, C_A.mono a * e a) = ∑ a ∈ H, C_B.mono (h a) * ((ε a : B) * φ (e a)) :=
    fun H e => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hφ]
      ring
  have hW : ∑ x ∈ G.disjSum F, C_B.mono (Sum.elim (fun b => h b) (fun a => h a) x) *
      Sum.elim (fun b => z * ((ε b : B) * φ (d b))) (fun a => -((ε a : B) * φ (c a))) x ∈
        C_B.formIdeal ℓ (s + 1) := by
    have e : ∑ x ∈ G.disjSum F, C_B.mono (Sum.elim (fun b => h b) (fun a => h a) x) *
        Sum.elim (fun b => z * ((ε b : B) * φ (d b))) (fun a => -((ε a : B) * φ (c a))) x =
          φ (f - ∑ a ∈ F, C_A.mono a * c a) - z * φ (g - ∑ b ∈ G, C_A.mono b * d b) := by
      rw [Finset.sum_disjSum, map_sub, map_sub, emap, emap, mul_sub, ← hfg, Finset.mul_sum]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_congr rfl fun b _ => mul_left_comm (C_B.mono (h b)) z _]
      ring
    rw [e]
    exact sub_mem (map_mem_formIdeal hφ hμ hfF)
      (Ideal.mul_mem_left _ _ (map_mem_formIdeal hφ hμ hgG))
  have key := sum_mem_boundaryIdeal hℓ (ZMod p) (G.disjSum F)
    (Sum.elim (fun b => h b) (fun a => h a))
    (Sum.elim (fun b => z * ((ε b : B) * φ (d b))) (fun a => -((ε a : B) * φ (c a))))
    (t := s) (fun x hx => by
      rcases x with b | a
      · rw [Sum.elim_inl, ← hμ]
        exact hG b (Finset.inl_mem_disjSum.mp hx)
      · rw [Sum.elim_inr, ← hμ]
        exact hF a (Finset.inr_mem_disjSum.mp hx)) hW (h b₀)
  have e2 : ∑ x ∈ G.disjSum F with Sum.elim (fun b => h b) (fun a => h a) x = h b₀,
      Sum.elim (fun b => z * ((ε b : B) * φ (d b))) (fun a => -((ε a : B) * φ (c a))) x =
        z * ∑ b ∈ G with h b = h b₀, (ε b : B) * φ (d b) := by
    rw [Finset.sum_filter, Finset.sum_disjSum, Finset.sum_eq_zero (s := F) ?_, add_zero,
      Finset.sum_filter, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · exact (mul_zero z).symm
    · intro a ha
      split_ifs with h1
      · exact absurd h1 (hne a ha b₀ hb₀G)
      · rfl
  have hzX : z * ∑ b ∈ G with h b = h b₀, (ε b : B) * φ (d b) ∈ C_B.boundaryIdeal := by
    rw [← e2]
    exact key
  have hprime : C_B.boundaryIdeal.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime C_B.boundaryIdeal).mp
      (isDomain_quotient_boundaryIdeal (C := C_B))
  rcases hprime.mem_or_mem hzX with h1 | h1
  exacts [hz h1, hX h1]

/-- **(G.3b), the degree step at ring level.** Under the hypotheses of
`LogChart.exists_map_eq_of_mul_map_eq`, some `a ∈ F` and `b ∈ G` have `φ(x^a) = u φ(x^b)` for a
unit `u` of `B`. In Step 3 of the proof of (G), `z` is a free parameter `z_k` of `B`, `f` and `g`
come from the local ring of `X_{S,s}` times a power of `t`, and the leading terms of `f` and `g`
are homogeneous of degrees differing by `d_k`, so `x^a x^{-b}` is a homogeneous unit of `B` of
degree `d_k`. -/
theorem exists_map_mono_eq_unit_mul (hφ : ∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a))
    (hh : ∀ a, a ≠ 0 → h a ≠ 0) (hInj : IsLeadingInjective C_A C_B φ h ε)
    {ℓ : Fin C_B.rank → ℤ} {μ : Fin C_A.rank → ℤ}
    (hμ : ∀ a : C_A.monoid, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = ℓ ⬝ᵥ (h a : Fin C_B.rank → ℤ))
    (hℓ : ∀ b ∈ C_B.monoid, b ≠ 0 → 0 < ℓ ⬝ᵥ b) {z : B} (hz : z ∉ C_B.boundaryIdeal)
    {f g : A} (hfg : z * φ g = φ f) {s t : ℤ} {F G : Finset C_A.monoid} {c d : C_A.monoid → A}
    (hF : ∀ a ∈ F, μ ⬝ᵥ (a : Fin C_A.rank → ℤ) = s)
    (hfF : f - ∑ a ∈ F, C_A.mono a * c a ∈ C_A.formIdeal μ (s + 1))
    (hf : f ∉ C_A.formIdeal μ (s + 1)) (hG : ∀ b ∈ G, μ ⬝ᵥ (b : Fin C_A.rank → ℤ) = t)
    (hgG : g - ∑ b ∈ G, C_A.mono b * d b ∈ C_A.formIdeal μ (t + 1))
    (hg : g ∉ C_A.formIdeal μ (t + 1)) :
    ∃ a ∈ F, ∃ b ∈ G, h a = h b ∧ ∃ u : Bˣ, φ (C_A.mono a) = u * φ (C_A.mono b) := by
  obtain ⟨a, ha, b, hb, hab⟩ :=
    exists_map_eq_of_mul_map_eq hp hφ hh hInj hμ hℓ hz hfg hF hfF hf hG hgG hg
  refine ⟨a, ha, b, hb, hab, ε a * (ε b)⁻¹, ?_⟩
  rw [hφ, hφ, hab, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

end DegreeStep

end LogChart

end Singularity
