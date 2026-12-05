/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Valuation.ValuationSubring
import Singularity.Valuation.HenselianUnitRoots
import Singularity.Valuation.T2UnionBase

/-!
# The coherent monomials of the union base of Target T2

This file is part of the work on Target T2 of the milestone HR2 (the tame part of the transcendence defect 1, issue #580, milestone HR2.1). It proves stage T2.2 of the research notes: the coherent monomials and the roots of 1 of order prime to `p`. This is Lemma 3.55.11 of Volume 9 of the handbook (the monomials), in the form that Section 5.1 (the setting, the homomorphism `φ` and `x^g = φ(g)`) and Section 5.2 (the union base `K_G = k(x^G)`) use. It also proves the valued field form of Lemma 3.55.10, part 3 (units and roots), which is the step "the monomials" in the proof of Theorem 5.2.6 and of kernel K1 of issue #580. Target T2 is open, and this file does not prove it.

## The setting

Let `K` be a field with a valuation `v` with values in `Γ₀`. We write the value group `Γ₀ˣ` additively, as `Additive Γ₀ˣ`. For a subgroup `H` of `Additive Γ₀ˣ`, a coherent system of monomials on `H` (`Singularity.CoherentMonomials.IsMonomialSection`) is a function `f` with `f (a + b) = f a * f b` and `v (f a) = a` for `a, b ∈ H`. We write `x^a = f a`. The function is defined on all of `Additive Γ₀ˣ`, and only its values on `H` matter. This makes the union of a chain of such functions easy to form.

## Main definitions

* `Singularity.CoherentMonomials.IsMonomialSection`: a coherent system of monomials on a subgroup `H` of the value group.

## Main results

* `Singularity.CoherentMonomials.IsMonomialSection.exists_extend_sup_zmultiples`: the cyclic extension lemma (the research notes, stage T2.2, Lemma B2.1). Let `N • g ∈ H` with `N > 0`, let `g` be a value, and let each unit of value `1` have a `d`-th root for each `d ∣ N`. Then a coherent system on `H` extends to `H + ℤ g`.
* `Singularity.CoherentMonomials.exists_isMonomialSection_of_forall_nsmul_mem`: the global extension with roots of given orders. Let `Λ ⊆ G`, and for each `a ∈ G` let there be `N > 0` with `N • a ∈ Λ` such that each unit of value `1` has a `d`-th root for each `d ∣ N`. Then each coherent system on `Λ` extends to `G`. This form also applies in characteristic `0`.
* `Singularity.CoherentMonomials.exists_isMonomialSection_of_primeToP`: the global extension. Let `Λ ⊆ G`, let each element of `G/Λ` have an order prime to `p`, and let each unit of value `1` have a `d`-th root for each `d` prime to `p`. Then each coherent system on `Λ` extends to `G`. The proof uses the lemma of Zorn, so `G` need not be countable.
* `Singularity.CoherentMonomials.exists_isMonomialSection_lattice`: on the lattice `Λ = ∑ ℤ γ_i` of a family `γ` that is linearly independent over `ℤ`, the monomials `x^{∑ n_i γ_i} = ∏ x_i ^ n_i` form a coherent system.
* `Singularity.CoherentMonomials.exists_isMonomialSection`: for a union base pair `(γ, G)` (`Singularity.IsUnionBasePair`) and elements `x_i` with `v (x_i) = γ_i`, there is a coherent system `x^g` on `G` with `x^{γ_i} = x_i`.
* `Singularity.CoherentMonomials.exists_monoidHom_valueGroup` (Lemma 3.55.11 of the handbook): let `A` be a henselian valuation subring of `K` with a separably closed residue field of characteristic `p`, and let `(γ, Γ)` be a union base pair for the value group `Γ` of `A`. Let `x_i ∈ K` with `v (x_i) = γ_i`. Then there is a homomorphism `φ : Γ → Kˣ` with `v (φ g) = g` and `φ (γ_i) = x_i`.
* `Singularity.CoherentMonomials.exists_monoidHom_of_isIndependentModP`: the same under the hypothesis of Target T2 on the value group, as in `Singularity.LocalUniformizationTameCorankOne`.
* `Singularity.CoherentMonomials.IsMonomialSection.exists_pow_div_eq_one` and `Singularity.CoherentMonomials.IsMonomialSection.mul` (the research notes, stage T2.2, Lemma B4.1): two coherent systems on `G` that agree on `Λ` differ by roots of 1 of order prime to `p`, and the product of a coherent system with a multiplicative function of value `1` is a coherent system.
* `Singularity.CoherentMonomials.eq_one_of_pow_eq_one_of_valuation_sub_lt`: a root of 1 of order prime to `p` with residue `1` is `1` (the research notes, stage T2.2, Lemma B1.2). So `Singularity.CoherentMonomials.IsMonomialSection.eqOn_of_valuation_div_sub_lt`: two coherent systems that agree on `Λ` and whose quotients have residue `1` are equal on `G`.
* `Singularity.CoherentMonomials.mem_range_of_pow_eq_of_valuation_eq` (Lemma 3.55.10, part 3, in valued field form): let `A` be as above, let `Ω` be a field that contains `K`, and let `y ∈ Ω` with `y ^ d = a ∈ K`, `d` prime to `p`. If `v (a) = v (z) ^ d` for some `z ∈ K`, that is `y` has the value of an element of `K`, then `y ∈ K`.

## The proof

The cyclic step follows the audit of the research notes, Part I, item 4. Let `d` be the least `d > 0` with `d • g ∈ H`. Then `d ∣ N`, and `k • g ∈ H` gives `d ∣ k`. Choose `z` with `v (z) = g`. The element `u = x^{d g} / z ^ d` has value `1`, so it has a `d`-th root `c`. Put `y = z c`. Then `y ^ d = x^{d g}` and `v (y) = g`. Define `x^{h + j g} = x^h y ^ j`. If `h + j g = h' + j' g`, then `(j - j') g = h' - h ∈ H`, so `d ∣ j - j'` and `x^{h' - h} = y ^ (j - j')`. So the definition does not depend on the choice of `h` and `j`. The global step takes a maximal pair `(H, f)` by the lemma of Zorn. If `g ∈ G \ H`, then `N • g ∈ Λ ⊆ H` for some `N` prime to `p`, and the cyclic step gives a larger pair. So `H = G`. The handbook proves Lemma 3.55.11 with a decomposition `χ = χ₁ χ₂` of a unit valued character and the injectivity of a divisible group. The proof here needs only the `d`-th roots of the units of value `1`, which the henselian property gives (`Singularity.exists_pow_eq_of_isUnit`).

## What is not proved

* The finite levels `K_{G_i}` and the union `K_G = ⋃ K_{G_i}` as fields (Lemma 5.2.4 of the handbook) are not formalized.
* Kernel K1 of issue #580 (the union base is defectless) is not proved. It needs the generalized stability theorem of Kuhlmann at each level (Lemma 5.2.5 of the handbook), which is not in the library. This file proves only the step "the monomials" of the proof of Theorem 5.2.6.
* This file does not prove Target T2 or Target T3 of the milestone HR2. They are proved in Lean in `Singularity/Valuation/T2Proof.lean` and `Singularity/Valuation/T3Main.lean`.

## References

* Volume 9, Lemma 3.55.10, Lemma 3.55.11, Section 5.1 and Theorem 5.2.6 of the singularity handbook.
* The research notes on T2 and T3 (v2), stage T2.2, Lemmas B1.2, B2.1, B3.1, B3.2 and B4.1, and the audit of the foundation, Part I, items 4 and 5.
-/

open IsLocalRing

namespace Singularity

namespace CoherentMonomials

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- **A coherent system of monomials** on a subgroup `H` of the value group `Additive Γ₀ˣ`: a function `f` with `f (a + b) = f a * f b` and `v (f a) = a` for `a, b ∈ H`. The values of `f` outside `H` do not matter. -/
structure IsMonomialSection (H : AddSubgroup (Additive Γ₀ˣ)) (f : Additive Γ₀ˣ → K) : Prop where
  map_add : ∀ a ∈ H, ∀ b ∈ H, f (a + b) = f a * f b
  valuation_eq : ∀ a ∈ H, v (f a) = ((Additive.toMul a : Γ₀ˣ) : Γ₀)

variable {v}

namespace IsMonomialSection

variable {H : AddSubgroup (Additive Γ₀ˣ)} {f : Additive Γ₀ˣ → K}

theorem ne_zero (hf : IsMonomialSection v H f) {a : Additive Γ₀ˣ} (ha : a ∈ H) : f a ≠ 0 := by
  intro h
  have := hf.valuation_eq a ha
  rw [h, map_zero] at this
  exact (Units.ne_zero _) this.symm

theorem map_zero (hf : IsMonomialSection v H f) : f 0 = 1 := by
  have h := hf.map_add 0 H.zero_mem 0 H.zero_mem
  rw [add_zero] at h
  exact mul_left_cancel₀ (hf.ne_zero H.zero_mem) (by rw [mul_one, ← h])

theorem map_nsmul (hf : IsMonomialSection v H f) {a : Additive Γ₀ˣ} (ha : a ∈ H) (n : ℕ) :
    f (n • a) = f a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, hf.map_zero]
  | succ n ih => rw [succ_nsmul, hf.map_add _ (H.nsmul_mem ha n) _ ha, ih, pow_succ]

theorem map_neg (hf : IsMonomialSection v H f) {a : Additive Γ₀ˣ} (ha : a ∈ H) :
    f (-a) = (f a)⁻¹ := by
  have h := hf.map_add _ (H.neg_mem ha) _ ha
  rw [neg_add_cancel, hf.map_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem map_zsmul (hf : IsMonomialSection v H f) {a : Additive Γ₀ˣ} (ha : a ∈ H) (j : ℤ) :
    f (j • a) = f a ^ j := by
  cases j with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, hf.map_nsmul ha, zpow_natCast]
  | negSucc n =>
    rw [negSucc_zsmul, hf.map_neg (H.nsmul_mem ha _), hf.map_nsmul ha, zpow_negSucc]

/-- A coherent system on `H` is a coherent system on each smaller subgroup. -/
theorem mono (hf : IsMonomialSection v H f) {H' : AddSubgroup (Additive Γ₀ˣ)} (h : H' ≤ H) :
    IsMonomialSection v H' f :=
  ⟨fun a ha b hb => hf.map_add a (h ha) b (h hb), fun a ha => hf.valuation_eq a (h ha)⟩

/-- **The cyclic extension lemma** (the research notes, stage T2.2, Lemma B2.1). Let `f` be a coherent system on `H`, let `g` be the value of some `z ∈ K`, and let `N • g ∈ H` with `N > 0`. If each element of value `1` has a `d`-th root for each `d ∣ N`, then there is a coherent system on `H + ℤ g` that agrees with `f` on `H`. -/
theorem exists_extend_sup_zmultiples (hf : IsMonomialSection v H f) {g : Additive Γ₀ˣ}
    (hz : ∃ z : K, v z = ((Additive.toMul g : Γ₀ˣ) : Γ₀)) {N : ℕ} (hN : 0 < N) (hNg : N • g ∈ H)
    (hroot : ∀ d, d ∣ N → ∀ u : K, v u = 1 → ∃ c : K, c ^ d = u) :
    ∃ f' : Additive Γ₀ˣ → K, IsMonomialSection v (H ⊔ AddSubgroup.zmultiples g) f' ∧
      ∀ a ∈ H, f' a = f a := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ d • g ∈ H := ⟨N, hN, hNg⟩
  obtain ⟨hd0, hdg⟩ := Nat.find_spec hex
  set d := Nat.find hex with hd_def
  have hmin : ∀ e : ℕ, 0 < e → e • g ∈ H → d ≤ e := fun e he hm => Nat.find_min' hex ⟨he, hm⟩
  have hdvd : ∀ k : ℤ, k • g ∈ H → (d : ℤ) ∣ k := by
    intro k hk
    have hr : (k % d) • g ∈ H := by
      have h1 : (k % (d : ℤ)) • g = k • g - (k / d) • ((d : ℤ) • g) := by
        rw [Int.emod_def, sub_smul, smul_smul, mul_comm]
      rw [h1]
      exact H.sub_mem hk (H.zsmul_mem (by rwa [natCast_zsmul]) _)
    have h0 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hd0.ne')
    have hlt : k % (d : ℤ) < d := Int.emod_lt_of_pos _ (by exact_mod_cast hd0)
    by_contra hnd
    have hne : k % (d : ℤ) ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
    have := hmin (k % (d : ℤ)).toNat (by omega)
      (by rwa [← natCast_zsmul, Int.toNat_of_nonneg h0])
    omega
  have hdN : d ∣ N := by
    have := hdvd N (by rwa [natCast_zsmul])
    exact_mod_cast this
  obtain ⟨z, hz⟩ := hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, _root_.map_zero] at hz
    exact (Units.ne_zero _) hz.symm
  have hfdg := hf.valuation_eq _ hdg
  rw [toMul_nsmul, Units.val_pow_eq_pow_val] at hfdg
  have hu : v (f (d • g) / z ^ d) = 1 := by
    rw [map_div₀, map_pow, hz, hfdg, div_self (pow_ne_zero _ (Units.ne_zero _))]
  obtain ⟨c, hc⟩ := hroot d hdN _ hu
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hd0.ne', eq_comm, div_eq_zero_iff] at hc
    rcases hc with h | h
    · exact hf.ne_zero hdg h
    · exact pow_ne_zero _ hz0 h
  set y := z * c with hy_def
  have hy0 : y ≠ 0 := mul_ne_zero hz0 hc0
  have hyd : y ^ d = f (d • g) := by
    rw [hy_def, mul_pow, hc, mul_div_cancel₀ _ (pow_ne_zero _ hz0)]
  have hvc : v c = 1 := by
    have h1 : v c ^ d = 1 := by rw [← map_pow, hc, hu]
    exact (pow_eq_one_iff_left hd0.ne').mp h1
  have hvy : v y = ((Additive.toMul g : Γ₀ˣ) : Γ₀) := by
    rw [hy_def, map_mul, hz, hvc, mul_one]
  have hkey : ∀ k : ℤ, k • g ∈ H → f (k • g) = y ^ k := by
    intro k hk
    obtain ⟨q, rfl⟩ := hdvd k hk
    rw [mul_comm, ← smul_smul, natCast_zsmul, hf.map_zsmul hdg, ← hyd, ← zpow_natCast,
      ← zpow_mul, mul_comm]
  let f' : Additive Γ₀ˣ → K := fun a =>
    if h : ∃ b ∈ H, ∃ j : ℤ, a = b + j • g then f h.choose * y ^ h.choose_spec.2.choose
    else f a
  have hf' : ∀ b ∈ H, ∀ j : ℤ, f' (b + j • g) = f b * y ^ j := by
    intro b hb j
    have h : ∃ b' ∈ H, ∃ j' : ℤ, b + j • g = b' + j' • g := ⟨b, hb, j, rfl⟩
    simp only [f', dite_eq_left h]
    have hb' : h.choose ∈ H := h.choose_spec.1
    have hj' := h.choose_spec.2.choose_spec
    set b' := h.choose
    set j' := h.choose_spec.2.choose
    have hdiff : (j' - j) • g = b - b' := by
      rw [sub_smul]
      rw [← sub_eq_zero] at hj' ⊢
      rw [← neg_eq_zero, ← hj']
      abel
    have hmem : (j' - j) • g ∈ H := by rw [hdiff]; exact H.sub_mem hb hb'
    have h1 : f b = f b' * y ^ (j' - j) := by
      rw [← hkey _ hmem, hdiff, ← hf.map_add _ hb' _ (H.sub_mem hb hb'), add_sub_cancel]
    rw [h1, mul_assoc, ← zpow_add₀ hy0, sub_add_cancel]
  have hmem : ∀ a ∈ H ⊔ AddSubgroup.zmultiples g, ∃ b ∈ H, ∃ j : ℤ, a = b + j • g := by
    intro a ha
    obtain ⟨b, hb, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp ha
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    exact ⟨b, hb, j, rfl⟩
  refine ⟨f', ⟨fun a ha a' ha' => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩
  · obtain ⟨b, hb, j, rfl⟩ := hmem a ha
    obtain ⟨b', hb', j', rfl⟩ := hmem a' ha'
    have he : b + j • g + (b' + j' • g) = (b + b') + (j + j') • g := by rw [add_smul]; abel
    rw [he, hf' _ (H.add_mem hb hb'), hf' _ hb, hf' _ hb', hf.map_add _ hb _ hb',
      zpow_add₀ hy0]
    ring
  · obtain ⟨b, hb, j, rfl⟩ := hmem a ha
    rw [hf' _ hb, map_mul, map_zpow₀, hf.valuation_eq _ hb, hvy, toMul_add, toMul_zsmul,
      Units.val_mul, Units.val_zpow_eq_zpow_val]
  · have := hf' a ha 0
    rwa [zero_smul, add_zero, zpow_zero, mul_one] at this

end IsMonomialSection

/-- **The global extension of a coherent system, with roots of given orders.** Let `Λ ⊆ G` be subgroups of the value group. For each `a ∈ G`, let there be `N > 0` with `N • a ∈ Λ` such that each element of value `1` has a `d`-th root for each `d ∣ N`. Let each element of `G` be a value. Then each coherent system on `Λ` extends to a coherent system on `G`. The proof uses the lemma of Zorn. -/
theorem exists_isMonomialSection_of_forall_nsmul_mem {Λ G : AddSubgroup (Additive Γ₀ˣ)}
    (hΛG : Λ ≤ G) (hH : ∀ a ∈ G, ∃ N : ℕ, 0 < N ∧ N • a ∈ Λ ∧
      ∀ d, d ∣ N → ∀ u : K, v u = 1 → ∃ c : K, c ^ d = u)
    {f₀ : Additive Γ₀ˣ → K} (hf₀ : IsMonomialSection v Λ f₀)
    (hval : ∀ a ∈ G, ∃ z : K, v z = ((Additive.toMul a : Γ₀ˣ) : Γ₀)) :
    ∃ f : Additive Γ₀ˣ → K, IsMonomialSection v G f ∧ ∀ a ∈ Λ, f a = f₀ a := by
  classical
  let P := {q : AddSubgroup (Additive Γ₀ˣ) × (Additive Γ₀ˣ → K) //
    Λ ≤ q.1 ∧ q.1 ≤ G ∧ IsMonomialSection v q.1 q.2 ∧ ∀ a ∈ Λ, q.2 a = f₀ a}
  let r : P → P → Prop := fun q q' => q.1.1 ≤ q'.1.1 ∧ ∀ a ∈ q.1.1, q.1.2 a = q'.1.2 a
  have htrans : ∀ {a b c : P}, r a b → r b c → r a c := fun ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    ⟨h1.trans h3, fun x hx => (h2 x hx).trans (h4 x (h1 hx))⟩
  let base : P := ⟨(Λ, f₀), le_rfl, hΛG, hf₀, fun _ _ => rfl⟩
  have hbase : ∀ q : P, r base q := fun q => ⟨q.2.1, fun a ha => (q.2.2.2.2 a ha).symm⟩
  have hchain : ∀ c : Set P, IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc
    let T := insert base c
    have hT : IsChain r T := hc.insert fun b _ _ => Or.inl (hbase b)
    let S : AddSubgroup (Additive Γ₀ˣ) :=
      { carrier := {a | ∃ q ∈ T, a ∈ q.1.1}
        zero_mem' := ⟨base, Set.mem_insert _ _, Λ.zero_mem⟩
        add_mem' := by
          rintro a b ⟨q, hq, ha⟩ ⟨q', hq', hb⟩
          by_cases hqq : q = q'
          · subst hqq
            exact ⟨q, hq, q.1.1.add_mem ha hb⟩
          rcases hT hq hq' hqq with h | h
          · exact ⟨q', hq', q'.1.1.add_mem (h.1 ha) hb⟩
          · exact ⟨q, hq, q.1.1.add_mem ha (h.1 hb)⟩
        neg_mem' := by
          rintro a ⟨q, hq, ha⟩
          exact ⟨q, hq, q.1.1.neg_mem ha⟩ }
    have hS : ∀ a, a ∈ S ↔ ∃ q ∈ T, a ∈ q.1.1 := fun _ => Iff.rfl
    have hcommon : ∀ {a b}, a ∈ S → b ∈ S → ∃ q ∈ T, a ∈ q.1.1 ∧ b ∈ q.1.1 := by
      rintro a b ⟨q, hq, ha⟩ ⟨q', hq', hb⟩
      by_cases hqq : q = q'
      · subst hqq
        exact ⟨q, hq, ha, hb⟩
      rcases hT hq hq' hqq with h | h
      · exact ⟨q', hq', h.1 ha, hb⟩
      · exact ⟨q, hq, ha, h.1 hb⟩
    let F : Additive Γ₀ˣ → K := fun a =>
      if h : ∃ q ∈ T, a ∈ q.1.1 then h.choose.1.2 a else f₀ a
    have hF : ∀ q ∈ T, ∀ a ∈ q.1.1, F a = q.1.2 a := by
      intro q hq a ha
      have h : ∃ q ∈ T, a ∈ q.1.1 := ⟨q, hq, ha⟩
      simp only [F, dite_eq_left h]
      obtain ⟨hq', ha'⟩ := h.choose_spec
      by_cases hqq : h.choose = q
      · rw [hqq]
      rcases hT hq' hq hqq with h1 | h1
      · exact h1.2 a ha'
      · exact (h1.2 a ha).symm
    refine ⟨⟨(S, F), fun a ha => ⟨base, Set.mem_insert _ _, ha⟩, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rintro a ⟨q, -, ha⟩
      exact q.2.2.1 ha
    · intro a ha b hb
      dsimp only
      obtain ⟨q, hq, ha', hb'⟩ := hcommon ha hb
      rw [hF q hq _ ha', hF q hq _ hb', hF q hq _ (q.1.1.add_mem ha' hb'),
        q.2.2.2.1.map_add _ ha' _ hb']
    · rintro a ⟨q, hq, ha⟩
      dsimp only
      rw [hF q hq a ha]
      exact q.2.2.2.1.valuation_eq a ha
    · intro a ha
      exact hF base (Set.mem_insert _ _) a (show a ∈ Λ from ha)
    · intro q hq
      exact ⟨fun a ha => ⟨q, Set.mem_insert_of_mem _ hq, ha⟩,
        fun a ha => (hF q (Set.mem_insert_of_mem _ hq) a ha).symm⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain htrans
  have hGm : G ≤ m.1.1 := by
    intro g hg
    by_contra hgm
    obtain ⟨N, hN0, hNg, hNroot⟩ := hH g hg
    obtain ⟨f', hf', hagree⟩ := m.2.2.2.1.exists_extend_sup_zmultiples (hval g hg) hN0
      (m.2.1 hNg) hNroot
    let q' : P := ⟨(m.1.1 ⊔ AddSubgroup.zmultiples g, f'), le_sup_of_le_left m.2.1,
      sup_le m.2.2.1 ((AddSubgroup.zmultiples_le_of_mem hg)), hf',
      fun a ha => (hagree a (m.2.1 ha)).trans (m.2.2.2.2 a ha)⟩
    have h1 : r m q' := ⟨le_sup_left, fun a ha => (hagree a ha).symm⟩
    exact hgm ((hm q' h1).1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g)))
  exact ⟨m.1.2, m.2.2.2.1.mono hGm, m.2.2.2.2⟩

/-- **The global extension of a coherent system** (the research notes, stage T2.2, Lemma B3.2, and Lemma 3.55.11 of the handbook). Let `p ≠ 1`, let `Λ ⊆ G` be subgroups of the value group, and let each element of `G/Λ` have an order prime to `p`. Let each element of `G` be a value, and let each element of value `1` have a `d`-th root for each `d` prime to `p`. Then each coherent system on `Λ` extends to a coherent system on `G`. -/
theorem exists_isMonomialSection_of_primeToP {p : ℕ} (hp : p ≠ 1)
    {Λ G : AddSubgroup (Additive Γ₀ˣ)} (hΛG : Λ ≤ G) (hH : PrimeToPDenominators p Λ G)
    {f₀ : Additive Γ₀ˣ → K} (hf₀ : IsMonomialSection v Λ f₀)
    (hval : ∀ a ∈ G, ∃ z : K, v z = ((Additive.toMul a : Γ₀ˣ) : Γ₀))
    (hroot : ∀ d : ℕ, d.Coprime p → ∀ u : K, v u = 1 → ∃ c : K, c ^ d = u) :
    ∃ f : Additive Γ₀ˣ → K, IsMonomialSection v G f ∧ ∀ a ∈ Λ, f a = f₀ a := by
  refine exists_isMonomialSection_of_forall_nsmul_mem hΛG (fun a ha => ?_) hf₀ hval
  obtain ⟨N, hNp, hNa⟩ := hH a ha
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.coprime_zero_left] at hNp
      exact (hp hNp).elim
    · exact h0
  exact ⟨N, hN0, hNa, fun d hd => hroot d (Nat.Coprime.coprime_dvd_left hd hNp)⟩

/-- **The monomials of the lattice** (the research notes, stage T2.2, Lemma B3.1). Let `γ` be linearly independent over `ℤ` and let `v (x_i) = γ_i`. Then `x^{∑ n_i γ_i} = ∏ x_i ^ n_i` is a coherent system on the lattice `Λ = ∑ ℤ γ_i`, with `x^{γ_i} = x_i`. -/
theorem exists_isMonomialSection_lattice {ι : Type*} [Fintype ι] {γ : ι → Additive Γ₀ˣ}
    (hli : LinearIndependent ℤ γ) {x : ι → K}
    (hx : ∀ i, v (x i) = ((Additive.toMul (γ i) : Γ₀ˣ) : Γ₀)) :
    ∃ f₀ : Additive Γ₀ˣ → K, IsMonomialSection v (UnionBase.lattice γ) f₀ ∧
      ∀ i, f₀ (γ i) = x i := by
  classical
  let b := Module.Basis.span hli
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by
    have := hx i
    rw [h, _root_.map_zero] at this
    exact (Units.ne_zero _) this.symm
  let f₀ : Additive Γ₀ˣ → K := fun a =>
    if h : a ∈ Submodule.span ℤ (Set.range γ) then ∏ i, x i ^ (b.repr ⟨a, h⟩ i) else 1
  have hf₀ : ∀ a (h : a ∈ Submodule.span ℤ (Set.range γ)),
      f₀ a = ∏ i, x i ^ (b.repr ⟨a, h⟩ i) := fun a h => dite_eq_left h
  have hsum : ∀ a (h : a ∈ Submodule.span ℤ (Set.range γ)),
      a = ∑ i, b.repr ⟨a, h⟩ i • γ i := by
    intro a h
    have h1 := congrArg Subtype.val (b.sum_repr ⟨a, h⟩)
    rw [Submodule.coe_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Submodule.coe_smul, Module.Basis.span_apply]
  refine ⟨f₀, ⟨fun a ha a' ha' => ?_, fun a ha => ?_⟩, fun i => ?_⟩
  · have ha2 : a + a' ∈ Submodule.span ℤ (Set.range γ) := Submodule.add_mem _ ha ha'
    rw [hf₀ a ha, hf₀ a' ha', hf₀ _ ha2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (⟨a + a', ha2⟩ : Submodule.span ℤ (Set.range γ)) = ⟨a, ha⟩ + ⟨a', ha'⟩ := rfl
    rw [this, map_add, Finsupp.add_apply, zpow_add₀ (hx0 i)]
  · rw [hf₀ a ha, map_prod]
    conv_rhs => rw [hsum a ha]
    rw [toMul_sum, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, hx i, toMul_zsmul, Units.val_zpow_eq_zpow_val]
  · have hγ : γ i ∈ Submodule.span ℤ (Set.range γ) := Submodule.subset_span ⟨i, rfl⟩
    rw [hf₀ _ hγ]
    have : (⟨γ i, hγ⟩ : Submodule.span ℤ (Set.range γ)) = b i := (Module.Basis.span_apply hli i).symm
    rw [this, b.repr_self, Finset.prod_eq_single i]
    · rw [Finsupp.single_eq_same, zpow_one]
    · intro j _ hji
      rw [Finsupp.single_eq_of_ne hji, zpow_zero]
    · intro h
      exact (h (Finset.mem_univ i)).elim

/-- **Coherent monomials over a union base pair** (the research notes, stage T2.2, Theorem B3). Let `(γ, G)` be a union base pair for a prime `p` (or any `p ≠ 1`), and let `v (x_i) = γ_i`. Let each element of `G` be a value, and let each element of value `1` have a `d`-th root for each `d` prime to `p`. Then there is a coherent system `x^g` on `G` with `x^{γ_i} = x_i`. -/
theorem exists_isMonomialSection {p : ℕ} (hp : p ≠ 1) {ι : Type*} [Fintype ι]
    {γ : ι → Additive Γ₀ˣ} {G : AddSubgroup (Additive Γ₀ˣ)} (hG : IsUnionBasePair p γ G)
    {x : ι → K} (hx : ∀ i, v (x i) = ((Additive.toMul (γ i) : Γ₀ˣ) : Γ₀))
    (hval : ∀ a ∈ G, ∃ z : K, v z = ((Additive.toMul a : Γ₀ˣ) : Γ₀))
    (hroot : ∀ d : ℕ, d.Coprime p → ∀ u : K, v u = 1 → ∃ c : K, c ^ d = u) :
    ∃ f : Additive Γ₀ˣ → K, IsMonomialSection v G f ∧ ∀ i, f (γ i) = x i := by
  obtain ⟨f₀, hf₀, hγ⟩ := exists_isMonomialSection_lattice hG.linearIndependent hx
  obtain ⟨f, hf, hagree⟩ :=
    exists_isMonomialSection_of_primeToP hp hG.lattice_le hG.primeToP hf₀ hval hroot
  exact ⟨f, hf, fun i => (hagree _ (UnionBase.mem_lattice γ i)).trans (hγ i)⟩

section Henselian

variable (A : ValuationSubring K) [HenselianLocalRing A] [IsSepClosed (ResidueField A)]

omit [HenselianLocalRing A] [IsSepClosed (ResidueField A)] in
/-- In a local ring whose residue field has the characteristic `p`, a natural number prime to `p` is a unit. -/
theorem isUnit_natCast_of_coprime {p : ℕ} [CharP (ResidueField A) p] {d : ℕ} (hd : d.Coprime p)
    (hp : p ≠ 1) : IsUnit (d : A) := by
  by_contra h
  have h1 : (d : A) ∈ maximalIdeal A := (mem_maximalIdeal _).mpr h
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff (ResidueField A) p] at h1
  exact hp (Nat.Coprime.eq_one_of_dvd (Nat.coprime_comm.mp hd) h1)

/-- **The roots of the units** (Lemma 3.55.10 of the handbook). Let `A` be a henselian valuation subring of `K` with a separably closed residue field of characteristic `p`. Then each `u ∈ K` with `v (u) = 1` has a `d`-th root in `K` for each `d` prime to `p`. -/
theorem exists_pow_eq_of_valuation_eq_one {p : ℕ} [CharP (ResidueField A) p] (hp : p ≠ 1) {d : ℕ}
    (hd : d.Coprime p) {u : K} (hu : A.valuation u = 1) : ∃ c : K, c ^ d = u := by
  have huA : u ∈ A := (A.valuation_le_one_iff u).mp hu.le
  have hunit : IsUnit (⟨u, huA⟩ : A) := (A.valuation_eq_one_iff _).mpr hu
  obtain ⟨b, hb⟩ := exists_pow_eq_of_isUnit (isUnit_natCast_of_coprime A hd hp) hunit
  exact ⟨b, by simpa using congrArg Subtype.val hb⟩

/-- **Lemma 3.55.11 of the handbook (the monomials)**, for a union base pair of the value group. Let `A` be a henselian valuation subring of `K` with a separably closed residue field of characteristic `p ≠ 1`, and let `(γ, Γ)` be a union base pair for the whole value group `Γ` of `A`. Let `v (x_i) = γ_i`. Then there is a homomorphism `φ : Γ → Kˣ` with `v (φ g) = g` for each `g` and `φ (γ_i) = x_i`. -/
theorem exists_monoidHom_valueGroup {p : ℕ} [CharP (ResidueField A) p] (hp : p ≠ 1)
    {ι : Type*} [Fintype ι] {γ : ι → Additive A.ValueGroupˣ} (hG : IsUnionBasePair p γ ⊤)
    {x : ι → K} (hx : ∀ i, A.valuation (x i) = ((Additive.toMul (γ i) : A.ValueGroupˣ) :
      A.ValueGroup)) :
    ∃ φ : A.ValueGroupˣ →* Kˣ, (∀ g, A.valuation (φ g : K) = g) ∧
      ∀ i, (φ (Additive.toMul (γ i)) : K) = x i := by
  obtain ⟨f, hf, hγ⟩ := exists_isMonomialSection hp hG hx
    (fun a _ => A.valuation_surjective _)
    (fun d hd u hu => exists_pow_eq_of_valuation_eq_one A hp hd hu)
  let φ : A.ValueGroupˣ →* Kˣ :=
    { toFun := fun g => Units.mk0 (f (Additive.ofMul g)) (hf.ne_zero (AddSubgroup.mem_top _))
      map_one' := Units.ext (by simpa using hf.map_zero)
      map_mul' := fun g h => Units.ext (by
        simpa using hf.map_add (Additive.ofMul g) (AddSubgroup.mem_top _) (Additive.ofMul h)
          (AddSubgroup.mem_top _)) }
  refine ⟨φ, fun g => ?_, fun i => ?_⟩
  · exact hf.valuation_eq (Additive.ofMul g) (AddSubgroup.mem_top _)
  · exact hγ i

/-- **Coherent monomials under the hypothesis of Target T2.** Let `A` be a henselian valuation subring of `K` with a separably closed residue field of characteristic `p`, a prime, and with rational rank `r` (`Singularity.rationalRank`). Let `x : Fin r → K` be nonzero elements whose values `g_i` are independent modulo `p` in the value group `Γ`, as in `Singularity.LocalUniformizationTameCorankOne`. Then there is a homomorphism `φ : Γ → Kˣ` with `v (φ g) = g` and `φ (g_i) = x_i`. -/
theorem exists_monoidHom_of_isIndependentModP {p r : ℕ} (hp : p.Prime) [CharP (ResidueField A) p]
    (hr : rationalRank A = r) {g : Fin r → Additive A.ValueGroupˣ}
    (hg : IsIndependentModP p g) {x : Fin r → K}
    (hx : ∀ i, A.valuation (x i) = ((Additive.toMul (g i) : A.ValueGroupˣ) : A.ValueGroup)) :
    ∃ φ : A.ValueGroupˣ →* Kˣ, (∀ g, A.valuation (φ g : K) = g) ∧
      ∀ i, (φ (Additive.toMul (g i)) : K) = x i :=
  exists_monoidHom_valueGroup A hp.one_lt.ne' (UnionBase.isUnionBasePair_of_valueGroup A hp hr hg)
    hx

omit [HenselianLocalRing A] [IsSepClosed (ResidueField A)] in
/-- **A root of 1 of order prime to `p` with residue `1` is `1`** (the research notes, stage T2.2, Lemma B1.2). Let `A` be a valuation subring of `K` and let `d` be a unit in `A`. If `ζ ^ d = 1` and `v (ζ - 1) < 1`, then `ζ = 1`. -/
theorem eq_one_of_pow_eq_one_of_valuation_sub_lt {d : ℕ} (hd : IsUnit (d : A)) {ζ : K}
    (hζ : ζ ^ d = 1) (h1 : A.valuation (ζ - 1) < 1) : ζ = 1 := by
  have hd0 : d ≠ 0 := ne_zero_of_isUnit_natCast hd
  have hv : A.valuation ζ = 1 := by
    have h2 : A.valuation ζ ^ d = 1 := by rw [← map_pow, hζ, _root_.map_one]
    exact (pow_eq_one_iff_left hd0).mp h2
  have hζA : ζ ∈ A := (A.valuation_le_one_iff ζ).mp hv.le
  have hsub : (⟨ζ, hζA⟩ : A) - 1 ∈ maximalIdeal A := by
    rw [A.valuation_lt_one_iff]
    simpa using h1
  have := eq_of_pow_eq_of_sub_one_mem hd (b := ⟨ζ, hζA⟩) (b' := 1)
    (Subtype.ext (by simp [hζ])) hsub (by simp)
  simpa using congrArg Subtype.val this

/-- **Lemma 3.55.10, part 3, of the handbook, in valued field form** (the step "the monomials" of Theorem 5.2.6 and of kernel K1). Let `A` be a henselian valuation subring of `K` with a separably closed residue field, let `Ω` be a field that contains `K`, and let `d` be a unit in `A`. Let `y ∈ Ω` with `y ^ d = a ∈ K`, and let `z ∈ K` with `v (a) = v (z) ^ d`, that is, `y` has the value of `z`. Then `y ∈ K`. -/
theorem mem_range_of_pow_eq_of_valuation_eq {Ω : Type*} [Field Ω] [Algebra K Ω] {d : ℕ}
    (hd : IsUnit (d : A)) {y : Ω} {a z : K} (hz : z ≠ 0) (hy : y ^ d = algebraMap K Ω a)
    (hv : A.valuation a = A.valuation z ^ d) : y ∈ (algebraMap K Ω).range := by
  have hd0 : d ≠ 0 := ne_zero_of_isUnit_natCast hd
  have hzd : A.valuation z ^ d ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hz)
  have hu : A.valuation (a / z ^ d) = 1 := by rw [map_div₀, map_pow, hv, div_self hzd]
  have huA : a / z ^ d ∈ A := (A.valuation_le_one_iff _).mp hu.le
  have hunit : IsUnit (⟨a / z ^ d, huA⟩ : A) := (A.valuation_eq_one_iff _).mpr hu
  obtain ⟨b, hb⟩ := exists_pow_eq_of_isUnit hd hunit
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_henselian hd
  have hb' : (b : K) ^ d = a / z ^ d := by simpa using congrArg Subtype.val hb
  have hb0 : (b : K) ≠ 0 := by
    intro h
    rw [h, zero_pow hd0, eq_comm, div_eq_zero_iff] at hb'
    rcases hb' with h' | h'
    · rw [h', _root_.map_zero] at hv
      exact hzd hv.symm
    · exact pow_ne_zero _ hz h'
  let ι : A →+* Ω := (algebraMap K Ω).comp A.subtype
  have hι : Function.Injective ι :=
    (algebraMap K Ω).injective.comp Subtype.val_injective
  have hζ' : IsPrimitiveRoot (ι ζ) d := hζ.map_of_injective hι
  have hbz : algebraMap K Ω ((b : K) * z) ≠ 0 :=
    (map_ne_zero _).mpr (mul_ne_zero hb0 hz)
  have hw : (y / algebraMap K Ω ((b : K) * z)) ^ d = 1 := by
    rw [div_pow, hy, ← map_pow, mul_pow, hb', div_mul_cancel₀ _ (pow_ne_zero _ hz),
      div_self ((map_ne_zero _).mpr ?_)]
    intro ha
    rw [ha, _root_.map_zero] at hv
    exact hzd hv.symm
  have : NeZero d := ⟨hd0⟩
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hw
  refine ⟨(ζ : K) ^ i * ((b : K) * z), ?_⟩
  rw [map_mul, map_pow]
  change ι ζ ^ i * _ = y
  rw [hi, div_mul_cancel₀ _ hbz]

end Henselian

namespace IsMonomialSection

variable {G : AddSubgroup (Additive Γ₀ˣ)} {f f' : Additive Γ₀ˣ → K}

/-- **Two coherent systems differ by roots of 1 of order prime to `p`** (the research notes, stage T2.2, Lemma B4.1). Let `f` and `f'` be coherent systems on `G` that agree on `Λ`, where each element of `G/Λ` has an order prime to `p`. Then for each `a ∈ G` there is `N` prime to `p` with `(f a / f' a) ^ N = 1`. -/
theorem exists_pow_div_eq_one {p : ℕ} {Λ : AddSubgroup (Additive Γ₀ˣ)}
    (hH : PrimeToPDenominators p Λ G) (hf : IsMonomialSection v G f)
    (hf' : IsMonomialSection v G f') (heq : ∀ a ∈ Λ, f a = f' a) {a : Additive Γ₀ˣ}
    (ha : a ∈ G) : ∃ N : ℕ, N.Coprime p ∧ (f a / f' a) ^ N = 1 := by
  obtain ⟨N, hN, hNa⟩ := hH a ha
  refine ⟨N, hN, ?_⟩
  rw [div_pow, ← hf.map_nsmul ha, ← hf'.map_nsmul ha, heq _ hNa,
    div_self (hf'.ne_zero (G.nsmul_mem ha N))]

/-- The quotient of two coherent systems on `G` is multiplicative on `G` and has the value `1`. -/
theorem valuation_div_eq_one (hf : IsMonomialSection v G f) (hf' : IsMonomialSection v G f')
    {a : Additive Γ₀ˣ} (ha : a ∈ G) : v (f a / f' a) = 1 := by
  rw [map_div₀, hf.valuation_eq a ha, hf'.valuation_eq a ha, div_self (Units.ne_zero _)]

/-- **The change of a coherent system by a character** (the research notes, stage T2.2, Lemma B4.1). If `f` is a coherent system on `G` and `χ` is multiplicative on `G` with `v (χ a) = 1`, then `f χ` is a coherent system on `G`. -/
theorem mul (hf : IsMonomialSection v G f) {χ : Additive Γ₀ˣ → K}
    (hχ : ∀ a ∈ G, ∀ b ∈ G, χ (a + b) = χ a * χ b) (hχv : ∀ a ∈ G, v (χ a) = 1) :
    IsMonomialSection v G (fun a => f a * χ a) :=
  ⟨fun a ha b hb => by rw [hf.map_add a ha b hb, hχ a ha b hb]; ring,
    fun a ha => by rw [map_mul, hf.valuation_eq a ha, hχv a ha, mul_one]⟩

/-- **A coherent system is fixed by its values on `Λ` and the residues of the quotients** (the research notes, stage T2.2, Lemma B4.1, and Lemma B1.2). Let `A` be a valuation subring of `K` with a residue field of characteristic `p ≠ 1`. Let `f` and `f'` be coherent systems for the valuation of `A` on `G` that agree on `Λ`, where each element of `G/Λ` has an order prime to `p`. If `v (f a / f' a - 1) < 1` for `a ∈ G`, then `f a = f' a`. -/
theorem eqOn_of_valuation_div_sub_lt (A : ValuationSubring K) {p : ℕ}
    [CharP (ResidueField A) p] (hp : p ≠ 1) {G Λ : AddSubgroup (Additive A.ValueGroupˣ)}
    {f f' : Additive A.ValueGroupˣ → K} (hH : PrimeToPDenominators p Λ G)
    (hf : IsMonomialSection A.valuation G f) (hf' : IsMonomialSection A.valuation G f')
    (heq : ∀ a ∈ Λ, f a = f' a) {a : Additive A.ValueGroupˣ} (ha : a ∈ G)
    (h1 : A.valuation (f a / f' a - 1) < 1) : f a = f' a := by
  obtain ⟨N, hN, hNa⟩ := hf.exists_pow_div_eq_one hH hf' heq ha
  have := eq_one_of_pow_eq_one_of_valuation_sub_lt A (isUnit_natCast_of_coprime A hN hp) hNa h1
  exact (div_eq_one_iff_eq (hf'.ne_zero ha)).mp this

end IsMonomialSection

end CoherentMonomials

end Singularity
