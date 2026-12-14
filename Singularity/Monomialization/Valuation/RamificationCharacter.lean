/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.RamificationNormal

/-!
# The character of the inertia group, and the ramification group is a `p`-group

This file proves the group parts of Theorem 4.5.3 of Volume 10 of the handbook, the main theorem of ramification theory, on the side of the groups. Let `L / K` be a finite extension and `w` a valuation of `L`, with decomposition group `G^Z`, inertia group `G^T` and ramification group `G^V` (Definition 4.5.2). Let `U₁` be the group of principal units of `w`, the `x` with `w(x - 1) > 0`.

* An element `τ ∈ G^Z` keeps `w`: `w(τ z) = w(z)`. With `e = e(w / v)`, the element `z ^ e` is a unit of `O_w` times an element of `K`, and `τ` maps units of `O_w` to units of `O_w` and fixes `K`. So `w(τ z) ^ e = w(z) ^ e`, and the value group has no torsion.
* For `σ ∈ G^T` the class of `σ(z) / z` modulo `U₁` depends on `z` only through `w(z)`, so `σ ↦ (z ↦ class of σ(z) / z)` is a homomorphism `χ` from `G^T` to a commutative group. This is the character of [EP, Theorem 5.3.3], with values in the residue field.
* The kernel of `χ` is `G^V`. So `G^V` is normal in `G^T`, and `G^T / G^V` is abelian.
* The target of `χ` has no elements of order `p`, the characteristic exponent of the residue field of `w`. So the index `(G^T : G^V)` is prime to `p`.
* The group `G^V` is a `p`-group, so `[L : K^V]` is a power of `p`. If `σ ∈ G^V` has order `n` prime to `p` and `σ(y) ≠ y`, then `x = y - σ(y)` has `n x = ∑_{i < n} (x - σ ^ i (x))`, and the right side has value greater than `w(x)`.

The proofs work in any characteristic, as in the book: the absence of `p`-torsion uses the characteristic of the residue field, not of `L`.

## Main definitions

* `Singularity.ratioHom σ`: the homomorphism `z ↦ σ(z) / z` of `Lˣ`. It is also used by the ramification character of Target T1 in `Singularity/Valuation/T1RamificationCharacter.lean`.
* `Singularity.Monomialization.inertiaCharacter K W`: the character `σ ↦ (z ↦ class of σ(z) / z)` from `G^T` to the commutative group of maps `Lˣ → Lˣ / U₁`.

## Main results

* `Singularity.Monomialization.valuation_apply_eq_of_mem_decompositionSubgroup`: for `L / K` finite, an element of `G^Z` keeps `w`.
* `Singularity.Monomialization.ker_inertiaCharacter`: the kernel of the character is `G^V`.
* `Singularity.Monomialization.ramificationGroup_subgroupOf_normal`: `G^V` is normal in `G^T`.
* `Singularity.Monomialization.commutator_mem_ramificationGroup`: the commutators of `G^T` lie in `G^V`, so `G^T / G^V` is abelian.
* `Singularity.Monomialization.mem_principalUnitGroup_of_pow_expChar_mem`: if `x ^ p` is a principal unit, then so is `x`.
* `Singularity.Monomialization.coprime_relIndex_ramificationGroup`: the index `(G^T : G^V)` is prime to `p`.
* `Singularity.Monomialization.isPGroup_ramificationGroup`: `G^V` is a `p`-group.
* `Singularity.Monomialization.exists_finrank_ramificationField_eq_pow`: `[L : K^V]` is a power of `p`.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorem 5.3.3.
-/

open IsLocalRing

universe u v

namespace Singularity

section Ratio

variable {N M : Type*} [Field N] [Field M] [Algebra N M]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation M Γ₀)

/-- **The ratio `σ(z) / z`.** For an automorphism `σ`, the map `z ↦ σ(z) / z` is a homomorphism of the group `Mˣ`. -/
def ratioHom (σ : M ≃ₐ[N] M) : Mˣ →* Mˣ :=
  Units.map (σ : M →* M) / MonoidHom.id Mˣ

theorem val_ratioHom (σ : M ≃ₐ[N] M) (z : Mˣ) : (ratioHom σ z : M) = σ z / z := by
  simp [ratioHom, MonoidHom.div_apply, Units.val_div_eq_div_val]

theorem ratioHom_one (z : Mˣ) : ratioHom (1 : M ≃ₐ[N] M) z = 1 :=
  Units.ext (by rw [val_ratioHom, AlgEquiv.one_apply, div_self z.ne_zero, Units.val_one])

theorem ratioHom_mul (σ τ : M ≃ₐ[N] M) (z : Mˣ) :
    ratioHom (σ * τ) z = ratioHom σ (Units.map (τ : M →* M) z) * ratioHom τ z := by
  apply Units.ext
  have hz : (z : M) ≠ 0 := z.ne_zero
  have hτ : τ (z : M) ≠ 0 := by simp
  rw [Units.val_mul, val_ratioHom, val_ratioHom, val_ratioHom, Units.coe_map, MonoidHom.coe_ofClass,
    AlgEquiv.mul_apply]
  field_simp

/-- **The kernel condition for one element.** The ratio `σ(z) / z` is a principal unit of `v` if and only if `v(σ(z) - z) < v(z)`. -/
theorem ratioHom_mem_principalUnitGroup_iff (σ : M ≃ₐ[N] M) (z : Mˣ) :
    ratioHom σ z ∈ v.valuationSubring.principalUnitGroup ↔ v (σ z - z) < v z := by
  have hz : (z : M) ≠ 0 := z.ne_zero
  have hv : 0 < v z := zero_lt_iff.2 ((v.ne_zero_iff).2 hz)
  rw [ValuationSubring.mem_principalUnitGroup_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one, val_ratioHom,
    show σ (z : M) / z - 1 = (σ z - z) / z by field_simp, map_div₀, div_lt_one₀ hv]

end Ratio

end Singularity

namespace Singularity.Monomialization

section Torsion

variable {L : Type v} [Field L] {W : ValuationSubring L}

/-- The ratio `σ(z) / z` is a principal unit of `W` if and only if `w(σ(z) - z) > w(z)`. -/
theorem ratioHom_mem_principalUnitGroup_iff_valuation {K : Type u} [Field K] [Algebra K L]
    (σ : L ≃ₐ[K] L) (z : Lˣ) :
    ratioHom σ z ∈ W.principalUnitGroup ↔ W.valuation (σ z - z) < W.valuation z := by
  have h := ratioHom_mem_principalUnitGroup_iff W.valuation σ z
  rwa [ValuationSubring.valuationSubring_valuation] at h

variable (p : ℕ) [ExpChar (ResidueField W) p]

/-- **No elements of order `p` modulo the principal units.** Let `p` be the characteristic exponent of the residue field of `w`. If `x ^ p` is a principal unit, then `x` is a principal unit. Indeed `w(x) = 1`, so `x` has a residue `x̄`, and `x̄ ^ p = 1` gives `(x̄ - 1) ^ p = 0` in the residue field. -/
theorem mem_principalUnitGroup_of_pow_expChar_mem (x : Lˣ) (h : x ^ p ∈ W.principalUnitGroup) :
    x ∈ W.principalUnitGroup := by
  have hp := expChar_ne_zero (ResidueField W) p
  have h0 := (W.mem_principalUnitGroup_iff _).1 h
  have h1 : W.valuation ((x ^ p : Lˣ) : L) = 1 := by
    rw [← W.valuation.map_one]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [W.valuation.map_one])
  have hx : W.valuation (x : L) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow] at h1
    exact (pow_eq_one_iff_of_nonneg zero_le hp).1 h1
  have hxW : (x : L) ∈ W := (W.valuation_le_one_iff _).1 hx.le
  let a : W := ⟨x, hxW⟩
  have ha : (a : L) = x := rfl
  have h2 : residue W a ^ p = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one (residue W), ← map_sub, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    rw [Units.val_pow_eq_pow_val] at h0
    push_cast
    rwa [ha]
  have h3 : (residue W a - 1) ^ p = 0 := by
    rw [sub_pow_expChar, one_pow, h2, sub_self]
  have h4 : residue W (a - 1) = 0 := by
    rw [map_sub, map_one]
    exact (pow_eq_zero_iff hp).1 h3
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h4
  rw [ValuationSubring.mem_principalUnitGroup_iff]
  push_cast at h4
  rwa [ha] at h4

/-- **The maps `Lˣ → Lˣ / U₁` have no elements of order `p`.** If `h ^ p = 1`, then `h = 1`. -/
theorem eq_one_of_pow_expChar_eq_one (h : Lˣ → Lˣ ⧸ W.principalUnitGroup) (hh : h ^ p = 1) :
    h = 1 := by
  funext z
  have hz := congrFun hh z
  rw [Pi.pow_apply, Pi.one_apply] at hz
  rw [Pi.one_apply]
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (h z)
  rw [← hy] at hz ⊢
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hz
  exact (QuotientGroup.eq_one_iff _).2 (mem_principalUnitGroup_of_pow_expChar_mem p y hz)

/-- An integer `n` with nonzero residue has value `1`. -/
theorem valuation_natCast_eq_one_of_residue_ne_zero {n : ℕ} (hn : (n : ResidueField W) ≠ 0) :
    W.valuation (n : L) = 1 := by
  have hmem : ((n : W) : L) = (n : L) := by simp
  refine le_antisymm ((W.valuation_le_one_iff _).2 (by rw [← hmem]; exact (n : W).2))
    (not_lt.1 fun hlt => hn ?_)
  rw [← hmem, ← ValuationSubring.valuation_lt_one_iff, ← residue_eq_zero_iff,
    map_natCast] at hlt
  exact hlt

end Torsion

section PGroup

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

/-- **An element of `G^V` of order prime to `p` is trivial.** Let `σ ∈ G^V` with `σ ^ n = 1` and `w(n) = 0`, that is, `n` is a unit of `O_w`. If `σ(y) ≠ y`, then `x = y - σ(y) ≠ 0` has `∑_{i < n} σ ^ i (x) = 0`. So `n x = ∑_{i < n} (x - σ ^ i (x))`, and each term has value greater than `w(x)`, since `σ ^ i ∈ G^V`. This contradicts `w(n x) = w(x)`. -/
theorem eq_one_of_mem_ramificationGroup_of_pow_eq_one {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ ramificationGroup K W) {n : ℕ} (hn : σ ^ n = 1) (hv : W.valuation (n : L) = 1) :
    σ = 1 := by
  by_contra hne
  obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
    by_contra h
    push Not at h
    exact hne (AlgEquiv.ext h)
  have hx : y - σ y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have hsum : ∑ i ∈ Finset.range n, (σ ^ i) (y - σ y) = 0 := by
    have h := Finset.sum_range_sub' (fun i => (σ ^ i) y) n
    have hs : ∀ i, (σ ^ i) (σ y) = (σ ^ (i + 1)) y := fun i => by
      rw [pow_succ, AlgEquiv.mul_apply]
    simp only [map_sub, hs]
    rw [h, hn, pow_zero, AlgEquiv.one_apply, sub_self]
  have hnx : (n : L) * (y - σ y) =
      ∑ i ∈ Finset.range n, ((y - σ y) - (σ ^ i) (y - σ y)) := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlt : W.valuation ((n : L) * (y - σ y)) < W.valuation (y - σ y) := by
    rw [hnx]
    refine Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 hx) fun i _ => ?_
    rw [Valuation.map_sub_swap]
    exact pow_mem hσ i _ hx
  rw [map_mul, hv, one_mul] at hlt
  exact lt_irrefl _ hlt

variable [FiniteDimensional K L]

/-- **The ramification group is a `p`-group** ([EP, Theorem 5.3.3]). Let `L / K` be finite and let `p` be the characteristic exponent of the residue field of `w`. Write the order of `σ ∈ G^V` as `p ^ a m` with `p ∤ m`. Then `σ ^ (p ^ a) ∈ G^V` has order `m`, and `m` is a unit of `O_w`. So `σ ^ (p ^ a) = 1` by `eq_one_of_mem_ramificationGroup_of_pow_eq_one`. -/
theorem isPGroup_ramificationGroup (p : ℕ) [ExpChar (ResidueField W) p] :
    IsPGroup p (ramificationGroup K W) := by
  intro g
  have hpos : 0 < orderOf g := orderOf_pos g
  rcases expChar_is_prime_or_one (ResidueField W) p with hprime | rfl
  · have : CharP (ResidueField W) p := (expChar_prime_iff (ResidueField W) hprime).1 inferInstance
    obtain ⟨a, m, hpm, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos.ne' p hprime.ne_one
    refine ⟨a, Subtype.ext ?_⟩
    refine eq_one_of_mem_ramificationGroup_of_pow_eq_one (g ^ p ^ a).2 (n := m) ?_ ?_
    · have h : (g ^ p ^ a) ^ m = 1 := by rw [← pow_mul, ← hm, pow_orderOf_eq_one]
      exact congrArg Subtype.val h
    · refine valuation_natCast_eq_one_of_residue_ne_zero fun h0 => hpm ?_
      exact (CharP.cast_eq_zero_iff (ResidueField W) p m).1 h0
  · have : CharZero (ResidueField W) := charZero_of_expChar_one' _
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    refine Subtype.ext (eq_one_of_mem_ramificationGroup_of_pow_eq_one g.2 (n := orderOf g) ?_ ?_)
    · exact congrArg Subtype.val (pow_orderOf_eq_one g)
    · exact valuation_natCast_eq_one_of_residue_ne_zero (Nat.cast_ne_zero.2 hpos.ne')

/-- **The degree `[L : K^V]` is a power of `p`.** For `L / K` finite, `[L : K^V]` is the order of `G^V`, a `p`-group by `isPGroup_ramificationGroup`. -/
theorem exists_finrank_ramificationField_eq_pow (p : ℕ) [ExpChar (ResidueField W) p] :
    ∃ a : ℕ, Module.finrank (ramificationField K W) L = p ^ a := by
  rw [ramificationField, IntermediateField.finrank_fixedField_eq_card]
  have hP := isPGroup_ramificationGroup (K := K) (W := W) p
  rcases expChar_is_prime_or_one (ResidueField W) p with hprime | rfl
  · have := Fact.mk hprime
    exact IsPGroup.iff_card.1 hP
  · refine ⟨0, ?_⟩
    rw [pow_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, inferInstance⟩
    obtain ⟨i, hi⟩ := hP a
    obtain ⟨j, hj⟩ := hP b
    rw [one_pow, pow_one] at hi hj
    rw [hi, hj]

end PGroup

section Character

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}
  [FiniteDimensional K L]

/-- **An element of the decomposition group keeps the valuation.** For `L / K` finite and `τ ∈ G^Z`, `w(τ z) = w(z)`. With `e = e(w / v)`, `z ^ e` is a unit `u` of `O_w` times an element `c` of `K`. Then `τ(z) ^ e = τ(u) c` and `τ(u)` is a unit of `O_w`, so `w(τ z) ^ e = w(c) = w(z) ^ e`. -/
theorem valuation_apply_eq_of_mem_decompositionSubgroup {τ : L ≃ₐ[K] L}
    (hτ : τ ∈ W.decompositionSubgroup K) (z : L) : W.valuation (τ z) = W.valuation z := by
  by_cases hz : z = 0
  · rw [hz, map_zero]
  set H := W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range
  have he : H.index ≠ 0 := (ramificationIndex_pos K W).ne'
  obtain ⟨u, hu, c, ⟨k, rfl⟩, huc⟩ := Subgroup.mem_sup.1 (H.pow_index_mem (Units.mk0 z hz))
  have hu1 : W.valuation (u : L) = 1 := hu
  have hτu : W.valuation (τ u) = 1 := by
    refine le_antisymm ((W.valuation_le_one_iff _).2
      ((apply_mem_iff_of_mem_decompositionSubgroup K hτ _).2
        ((W.valuation_le_one_iff _).1 hu1.le))) ?_
    rw [← not_lt, valuation_apply_lt_one_iff K hτ, hu1]
    exact lt_irrefl _
  have hz' : z ^ H.index = u * algebraMap K L k := by
    have h := congrArg Units.val huc
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.coe_map] at h
    exact h.symm
  have hτz : τ z ^ H.index = τ u * algebraMap K L k := by
    rw [← map_pow, hz', map_mul, AlgEquiv.commutes]
  have hpow : W.valuation (τ z) ^ H.index = W.valuation z ^ H.index := by
    rw [← W.valuation.map_pow, ← W.valuation.map_pow, hτz, hz', map_mul, map_mul, hτu, hu1]
  rcases lt_trichotomy (W.valuation (τ z)) (W.valuation z) with h | h | h
  · exact absurd hpow (pow_lt_pow_left₀ h zero_le he).ne
  · exact h
  · exact absurd hpow (pow_lt_pow_left₀ h zero_le he).ne'

/-- **The character is well defined.** For `σ, τ ∈ G^T` and `z ≠ 0`, the ratios `σ(τ z) / τ z` and `σ(z) / z` differ by a principal unit. Indeed `u = z / τ(z)` is a unit of `O_w`, and `σ ∈ G^T` gives `w(σ u - u) > 0`. -/
theorem ratioHom_inv_mul_mem_of_mem_inertiaGroup {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ inertiaGroup K W)
    (hτ : τ ∈ inertiaGroup K W) (z : Lˣ) :
    (ratioHom σ (Units.map (τ : L →* L) z))⁻¹ * ratioHom σ z ∈ W.principalUnitGroup := by
  rw [← map_inv, ← map_mul, ratioHom_mem_principalUnitGroup_iff_valuation]
  have hτz : W.valuation (τ z) = W.valuation z :=
    valuation_apply_eq_of_mem_decompositionSubgroup
      (inertiaGroup_le_decompositionSubgroup K W hτ) z
  have h0 : W.valuation (z : L) ≠ 0 := (Valuation.ne_zero_iff _).2 z.ne_zero
  have hu : W.valuation (((Units.map (τ : L →* L) z)⁻¹ * z : Lˣ) : L) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass, map_mul,
      map_inv₀, hτz, inv_mul_cancel₀ h0]
  rw [hu]
  exact ((mem_inertiaGroup_iff K).1 hσ).2 _ ((W.valuation_le_one_iff _).1 hu.le)

variable (K W) in
/-- **The character of the inertia group** ([EP, Theorem 5.3.3]). For `L / K` finite, the map `σ ↦ (z ↦ class of σ(z) / z modulo U₁)` is a homomorphism from `G^T` to the commutative group of maps `Lˣ → Lˣ / U₁`. The class of `σ(z) / z` is its residue, and it depends on `z` only through `w(z)`. -/
noncomputable def inertiaCharacter :
    inertiaGroup K W →* (Lˣ → Lˣ ⧸ W.principalUnitGroup) where
  toFun σ z := (ratioHom (σ : L ≃ₐ[K] L) z : Lˣ ⧸ W.principalUnitGroup)
  map_one' := by
    funext z
    rw [Subgroup.coe_one, ratioHom_one]
    rfl
  map_mul' σ τ := by
    funext z
    show ((ratioHom ((σ : L ≃ₐ[K] L) * (τ : L ≃ₐ[K] L)) z : Lˣ) : Lˣ ⧸ W.principalUnitGroup) =
      (ratioHom (σ : L ≃ₐ[K] L) z : Lˣ ⧸ W.principalUnitGroup) *
        (ratioHom (τ : L ≃ₐ[K] L) z : Lˣ ⧸ W.principalUnitGroup)
    rw [ratioHom_mul, QuotientGroup.mk_mul]
    congr 1
    exact QuotientGroup.eq.2 (ratioHom_inv_mul_mem_of_mem_inertiaGroup σ.2 τ.2 z)

theorem inertiaCharacter_apply (σ : inertiaGroup K W) (z : Lˣ) :
    inertiaCharacter K W σ z = (ratioHom (σ : L ≃ₐ[K] L) z : Lˣ ⧸ W.principalUnitGroup) :=
  rfl

/-- **The kernel of the character is the ramification group.** `σ ∈ G^T` is in the kernel if and only if `w(σ(z) - z) > w(z)` for each `z ≠ 0`, that is, `σ ∈ G^V`. -/
theorem mem_ker_inertiaCharacter_iff (σ : inertiaGroup K W) :
    σ ∈ (inertiaCharacter K W).ker ↔ (σ : L ≃ₐ[K] L) ∈ ramificationGroup K W := by
  rw [MonoidHom.mem_ker, mem_ramificationGroup_iff]
  constructor
  · intro h z hz
    have h1 := congrFun h (Units.mk0 z hz)
    rwa [inertiaCharacter_apply, Pi.one_apply, QuotientGroup.eq_one_iff,
      ratioHom_mem_principalUnitGroup_iff_valuation] at h1
  · intro h
    funext z
    rw [inertiaCharacter_apply, Pi.one_apply, QuotientGroup.eq_one_iff,
      ratioHom_mem_principalUnitGroup_iff_valuation]
    exact h z z.ne_zero

/-- The kernel of the character of `G^T` is `G^V`, as a subgroup of `G^T`. -/
theorem ker_inertiaCharacter :
    (inertiaCharacter K W).ker = (ramificationGroup K W).subgroupOf (inertiaGroup K W) := by
  ext σ
  rw [mem_ker_inertiaCharacter_iff, Subgroup.mem_subgroupOf]

/-- For `L / K` finite, the ramification group `G^V` is normal in the inertia group `G^T`. -/
theorem ramificationGroup_subgroupOf_normal :
    ((ramificationGroup K W).subgroupOf (inertiaGroup K W)).Normal := by
  rw [← ker_inertiaCharacter]
  infer_instance

/-- The commutators of `G^T` lie in the kernel of the character, since its target is commutative. -/
theorem commutator_mem_ker_inertiaCharacter (σ τ : inertiaGroup K W) :
    σ * τ * σ⁻¹ * τ⁻¹ ∈ (inertiaCharacter K W).ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
  funext z
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
  rw [mul_comm (inertiaCharacter K W σ z), mul_inv_cancel_right, mul_inv_cancel]

/-- **`G^T / G^V` is abelian.** For `L / K` finite and `σ, τ ∈ G^T`, the commutator `σ τ σ⁻¹ τ⁻¹` lies in `G^V`. -/
theorem commutator_mem_ramificationGroup {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ inertiaGroup K W)
    (hτ : τ ∈ inertiaGroup K W) : σ * τ * σ⁻¹ * τ⁻¹ ∈ ramificationGroup K W := by
  set σ' : inertiaGroup K W := ⟨σ, hσ⟩
  set τ' : inertiaGroup K W := ⟨τ, hτ⟩
  have h := (mem_ker_inertiaCharacter_iff _).1 (commutator_mem_ker_inertiaCharacter σ' τ')
  rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.coe_inv] at h

/-- **The index `(G^T : G^V)` is prime to `p`** ([EP, Theorem 5.3.3]). Let `L / K` be finite and let `p` be the characteristic exponent of the residue field of `w`. The index of `G^V` in `G^T` is the order of the image of the character. If `p` divides it, the theorem of Cauchy gives `σ ∈ G^T` with `σ ^ p ∈ G^V` and `σ ∉ G^V`. This is false, since the target of the character has no elements of order `p`. -/
theorem coprime_relIndex_ramificationGroup (p : ℕ) [ExpChar (ResidueField W) p] :
    ((ramificationGroup K W).relIndex (inertiaGroup K W)).Coprime p := by
  rcases expChar_is_prime_or_one (ResidueField W) p with hprime | rfl
  swap
  · exact Nat.coprime_one_right _
  have := Fact.mk hprime
  show ((ramificationGroup K W).subgroupOf (inertiaGroup K W)).index.Coprime p
  rw [← ker_inertiaCharacter]
  refine ((Nat.Prime.coprime_iff_not_dvd hprime).2 fun hdvd => ?_).symm
  set χ := inertiaCharacter K W
  rw [Subgroup.index_eq_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : g ^ p ∈ χ.ker := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hx]
    exact pow_orderOf_eq_one _
  have h2 : g ∈ χ.ker := by
    rw [MonoidHom.mem_ker] at h1 ⊢
    exact eq_one_of_pow_expChar_eq_one p _ ((map_pow χ g p).symm.trans h1)
  rw [(QuotientGroup.eq_one_iff g).2 h2, orderOf_one] at hx
  exact hprime.one_lt.ne hx

end Character

end Singularity.Monomialization
