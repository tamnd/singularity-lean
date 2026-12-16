/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Singularity.Frames.TorusExpansion

/-!
# Invariant ideals and the coefficients of the torus expansion

This file is part 1 of item PC.4s.3b of the route change for Statement P on issue #1432. Let `W_ℓ`, for `ℓ ∈ ℤ^r`, be additive subgroups of a commutative ring `L`, and let `θ_i : L → L⟦T⟧`, for `i < r`, be ring maps with `θ_i(f) = f (1 + T)^(ℓ_i)` for `f ∈ W_ℓ`, stated without negative powers as `θ_i(f) (1 + T)^((-ℓ_i)⁺) = f (1 + T)^((ℓ_i)⁺)`. For a link frame, `θ_i` is the torus expansion `τ` followed by the substitution `X_i ↦ T`, `X_j ↦ 0` for `j ≠ i` (`IsTorusExpansion.axis`).

An additive subgroup `S` of the sum of the `W_ℓ` is graded, the sum of its intersections with the `W_ℓ`, if and only if it is closed under the coefficients of every `θ_i` (`isGradedBy_iff_forall_coeff`). So an ideal sheaf of a link frame is invariant if and only if, on each torus stable affine open set, its sections are closed under these coefficients (`LinkFrame.isInvariant_iff_forall_coeff`).

## The proof

If `f ∈ S ∩ W_ℓ`, then `θ_i(f) = f (1 + T)^(ℓ_i)` and the coefficients of `(1 + T)^(ℓ_i)` are integers, so the coefficients of `θ_i(f)` are integer multiples of `f`. Conversely, let `f = ∑_{ℓ ∈ F} f_ℓ ∈ S` with `f_ℓ ∈ W_ℓ` and two distinct weights in `F`, so that a coordinate `i` is not constant on `F`. Let `a` be the largest value of `ℓ_i` on `F` and `M ≥ (-ℓ_i)⁺` for every `ℓ ∈ F`. Then `θ_i(f) (1 + T)^M = ∑_ℓ f_ℓ (1 + T)^(ℓ_i + M)`, and its coefficient of degree `a + M` is the sum of the `f_ℓ` with `ℓ_i = a`, since the top binomial coefficient is `1`. It is an integer combination of coefficients of `θ_i(f)`, so it lies in `S`. This splits `f` into two elements of `S` with fewer weights, and induction on the number of weights gives `f_ℓ ∈ S` for every `ℓ`.

The argument holds in every characteristic and for all weights, including weights divisible by the characteristic: it uses only the top binomial coefficient. The first coefficient `∑ ℓ_i f_ℓ` alone would not do, and nor would the action of the rational points of the torus over a finite field.

## Main results

* `coeff_mem_of_isGradedBy`, `isGradedBy_of_forall_coeff`, `isGradedBy_iff_forall_coeff`: a subgroup of the sum of the `W_ℓ` is graded if and only if it is closed under the coefficients of the `θ_i`.
* `torusAxis`: the substitution `X_i ↦ T`, `X_j ↦ 0` for `j ≠ i`.
* `LinkFrame.IsTorusExpansion.axis`: the maps `θ_i` of a torus expansion.
* `LinkFrame.isInvariant_iff_forall_coeff`: invariant ideals are those whose sections on the torus stable affine open sets are closed under the coefficients of the `θ_i`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

section Criterion

variable {L : Type*} [CommRing L]

/-- The coefficients of `(1 + T)^n` are the binomial coefficients. -/
theorem coeff_one_add_X_pow (n d : ℕ) : coeff d ((1 + X : PowerSeries L) ^ n) = n.choose d := by
  have h : ((1 + X : PowerSeries L) ^ n) = (((1 + Polynomial.X : Polynomial L) ^ n : Polynomial L) :
      PowerSeries L) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [h, Polynomial.coeff_coe, add_comm, Polynomial.coeff_X_add_one_pow]

/-- If `S` is closed under the coefficients of `θ`, then the coefficients of `θ(f) (1 + T)^M` lie in `S` for `f ∈ S`: they are integer combinations of coefficients of `θ(f)`. -/
theorem coeff_mul_one_add_X_pow_mem (θ : L →+* PowerSeries L) {S : AddSubgroup L}
    (hS : ∀ f ∈ S, ∀ n, coeff n (θ f) ∈ S) {f : L} (hf : f ∈ S) (M n : ℕ) :
    coeff n (θ f * (1 + X) ^ M) ∈ S := by
  rw [coeff_mul]
  refine S.sum_mem fun p _ => ?_
  rw [coeff_one_add_X_pow, mul_comm, ← nsmul_eq_mul]
  exact S.nsmul_mem (hS f hf p.1) _

/-- **The top coefficient** (item PC.4s.3b). Let `θ` be a ring map with `θ(v_j) (1 + T)^((-c_j)⁺) = v_j (1 + T)^((c_j)⁺)` for `j ∈ F`, let `S` be closed under the coefficients of `θ`, and let `a` bound the `c_j`. If `∑_{j ∈ F} v_j ∈ S`, then the sum of the `v_j` with `c_j = a` lies in `S`: it is the coefficient of degree `a + M` of `θ(∑ v_j) (1 + T)^M`. -/
theorem sum_filter_mem_of_coeff (θ : L →+* PowerSeries L) {S : AddSubgroup L}
    (hS : ∀ f ∈ S, ∀ n, coeff n (θ f) ∈ S) {ι : Type*} (F : Finset ι) (c : ι → ℤ) (v : ι → L)
    (hv : ∀ j ∈ F, θ (v j) * (1 + X) ^ (-c j).toNat = C (v j) * (1 + X) ^ (c j).toNat)
    (hF : ∑ j ∈ F, v j ∈ S) (a : ℤ) (ha : ∀ j ∈ F, c j ≤ a) :
    ∑ j ∈ F with c j = a, v j ∈ S := by
  classical
  set M := ∑ j ∈ F, (-c j).toNat
  have hM : ∀ j ∈ F, (-c j).toNat ≤ M := fun j hj =>
    Finset.single_le_sum (f := fun j => (-c j).toNat) (fun _ _ => Nat.zero_le _) hj
  have hshift : ∀ j ∈ F, θ (v j) * (1 + X) ^ M = C (v j) * (1 + X) ^ (c j + M).toNat := by
    intro j hj
    have e : (c j).toNat + (M - (-c j).toNat) = (c j + M).toNat := by
      have := hM j hj
      omega
    rw [show (1 + X : PowerSeries L) ^ M = (1 + X) ^ (-c j).toNat * (1 + X) ^ (M - (-c j).toNat) by
      rw [← pow_add, Nat.add_sub_cancel' (hM j hj)], ← mul_assoc, hv j hj, mul_assoc, ← pow_add, e]
  have hcoeff := coeff_mul_one_add_X_pow_mem θ hS hF M (a + M).toNat
  rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_congr rfl fun j hj => by rw [hshift j hj]]
    at hcoeff
  convert hcoeff using 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_C_mul, coeff_one_add_X_pow]
  split_ifs with hja
  · rw [hja, Nat.choose_self, Nat.cast_one, mul_one]
  · have hlt : (c j + M).toNat < (a + M).toNat := by
      have := ha j hj
      have : c j ≠ a := hja
      have := hM j hj
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

variable {r : ℕ} {W : (Fin r → ℤ) → AddSubgroup L}

/-- An element of the sum of the `W_ℓ` is a finite sum `∑_{ℓ ∈ F} v_ℓ` with `v_ℓ ∈ W_ℓ`. -/
theorem exists_finset_sum_of_mem_iSup {f : L} (hf : f ∈ ⨆ ℓ, W ℓ) :
    ∃ (F : Finset (Fin r → ℤ)) (v : (Fin r → ℤ) → L), (∀ ℓ, v ℓ ∈ W ℓ) ∧ f = ∑ ℓ ∈ F, v ℓ := by
  classical
  obtain ⟨F, v, hv, -, hf⟩ : ∃ (F : Finset (Fin r → ℤ)) (v : (Fin r → ℤ) → L),
      (∀ ℓ, v ℓ ∈ W ℓ) ∧ (∀ ℓ ∉ F, v ℓ = 0) ∧ f = ∑ ℓ ∈ F, v ℓ := by
    refine AddSubgroup.iSup_induction W hf
      (C := fun f => ∃ (F : Finset (Fin r → ℤ)) (v : (Fin r → ℤ) → L), (∀ ℓ, v ℓ ∈ W ℓ) ∧
        (∀ ℓ ∉ F, v ℓ = 0) ∧ f = ∑ ℓ ∈ F, v ℓ)
      (fun μ g hg => ⟨{μ}, fun ℓ => if ℓ = μ then g else 0,
        fun ℓ => by
          dsimp only
          split_ifs with h
          · exact h ▸ hg
          · exact zero_mem _,
        fun ℓ hℓ => by simp_all, by simp⟩)
      ⟨∅, 0, fun _ => zero_mem _, fun _ _ => rfl, by simp⟩
      (fun g g' ⟨F, v, hv, hv0, hg⟩ ⟨F', v', hv', hv0', hg'⟩ => ⟨F ∪ F', v + v',
        fun ℓ => add_mem (hv ℓ) (hv' ℓ),
        fun ℓ hℓ => by
          rw [Finset.mem_union, not_or] at hℓ
          simp [hv0 ℓ hℓ.1, hv0' ℓ hℓ.2], ?_⟩)
    rw [hg, hg', Finset.sum_subset Finset.subset_union_left fun ℓ _ hℓ => hv0 ℓ hℓ,
      Finset.sum_subset Finset.subset_union_right fun ℓ _ hℓ => hv0' ℓ hℓ,
      ← Finset.sum_add_distrib]
    rfl
  exact ⟨F, v, hv, hf⟩

variable (θ : Fin r → L →+* PowerSeries L)

/-- **Closed under the coefficients implies graded** (item PC.4s.3b). Let `θ_i(f) (1 + T)^((-ℓ_i)⁺) = f (1 + T)^((ℓ_i)⁺)` for `f ∈ W_ℓ`, and let `S` be closed under the coefficients of every `θ_i`. If `∑_{ℓ ∈ F} v_ℓ ∈ S` with `v_ℓ ∈ W_ℓ`, then every `v_ℓ` with `ℓ ∈ F` lies in `S`. By induction on the size of `F`: a coordinate `i` that is not constant on `F` splits the sum into the part with the largest `ℓ_i`, which lies in `S` by `sum_filter_mem_of_coeff`, and the rest. -/
theorem mem_of_sum_mem
    (hθ : ∀ i ℓ f, f ∈ W ℓ → θ i f * (1 + X) ^ (-ℓ i).toNat = C f * (1 + X) ^ (ℓ i).toNat)
    {S : AddSubgroup L} (hS : ∀ i, ∀ f ∈ S, ∀ n, coeff n (θ i f) ∈ S)
    (F : Finset (Fin r → ℤ)) (v : (Fin r → ℤ) → L) (hv : ∀ ℓ, v ℓ ∈ W ℓ)
    (hF : ∑ ℓ ∈ F, v ℓ ∈ S) : ∀ ℓ ∈ F, v ℓ ∈ S := by
  classical
  induction h : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  by_cases hone : F.card ≤ 1
  · intro ℓ hℓ
    have hFℓ : F = {ℓ} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hℓ, fun m hm => Finset.card_le_one.1 hone m hm ℓ hℓ⟩
    rwa [hFℓ, Finset.sum_singleton] at hF
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hone)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
  set m := F.sup' ⟨a, ha⟩ fun ℓ => ℓ i
  have hle : ∀ ℓ ∈ F, ℓ i ≤ m := fun ℓ hℓ => Finset.le_sup' (fun ℓ => ℓ i) hℓ
  have htop : ∑ ℓ ∈ F with ℓ i = m, v ℓ ∈ S :=
    sum_filter_mem_of_coeff (θ i) (hS i) F (fun ℓ => ℓ i) v (fun ℓ _ => hθ i ℓ _ (hv ℓ)) hF m hle
  have hrest : ∑ ℓ ∈ F with ¬ ℓ i = m, v ℓ ∈ S := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun ℓ => ℓ i = m) v] at hF
    simpa using S.sub_mem hF htop
  have hcard_top : (F.filter fun ℓ => ℓ i = m).card < n := by
    rw [← h]
    refine Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
    by_cases ham : a i = m
    · exact ⟨b, hb, fun hbm => hi (ham.trans hbm.symm)⟩
    · exact ⟨a, ha, ham⟩
  have hcard_rest : (F.filter fun ℓ => ¬ ℓ i = m).card < n := by
    rw [← h]
    obtain ⟨c, hc, hcm⟩ := Finset.exists_mem_eq_sup' ⟨a, ha⟩ fun ℓ => ℓ i
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨c, hc, by simp [m, hcm]⟩)
  intro ℓ hℓ
  by_cases hℓm : ℓ i = m
  · exact ih _ hcard_top _ htop rfl ℓ (Finset.mem_filter.2 ⟨hℓ, hℓm⟩)
  · exact ih _ hcard_rest _ hrest rfl ℓ (Finset.mem_filter.2 ⟨hℓ, hℓm⟩)

/-- **Closed under the coefficients implies graded** (item PC.4s.3b). Let `θ_i(f) (1 + T)^((-ℓ_i)⁺) = f (1 + T)^((ℓ_i)⁺)` for `f ∈ W_ℓ`. An additive subgroup `S` of the sum of the `W_ℓ` that is closed under the coefficients of every `θ_i` is graded. -/
theorem isGradedBy_of_forall_coeff
    (hθ : ∀ i ℓ f, f ∈ W ℓ → θ i f * (1 + X) ^ (-ℓ i).toNat = C f * (1 + X) ^ (ℓ i).toNat)
    {S : AddSubgroup L} (hSW : S ≤ ⨆ ℓ, W ℓ) (hS : ∀ i, ∀ f ∈ S, ∀ n, coeff n (θ i f) ∈ S) :
    IsGradedBy W S := by
  refine le_antisymm (fun f hf => ?_) (iSup_le fun _ => inf_le_left)
  obtain ⟨F, v, hv, rfl⟩ := exists_finset_sum_of_mem_iSup (hSW hf)
  have hmem := mem_of_sum_mem θ hθ hS F v hv hf
  exact AddSubgroup.sum_mem _ fun ℓ hℓ =>
    AddSubgroup.mem_iSup_of_mem ℓ (AddSubgroup.mem_inf.2 ⟨hmem ℓ hℓ, hv ℓ⟩)

/-- The unit `1 + T` of `ℤ⟦T⟧`. -/
noncomputable def oneAddXUnit : (PowerSeries ℤ)ˣ :=
  (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + X : PowerSeries ℤ)).unit

/-- If `θ(f) (1 + T)^((-c)⁺) = f (1 + T)^(c⁺)`, then `θ(f) = f (1 + T)^c`, where `(1 + T)^c` has integer coefficients. -/
theorem eq_C_mul_map_of_mul_eq (θ : L →+* PowerSeries L) {c : ℤ} {f : L}
    (h : θ f * (1 + X) ^ (-c).toNat = C f * (1 + X) ^ c.toNat) :
    θ f = C f * map (Int.castRingHom L) (oneAddXUnit ^ c : (PowerSeries ℤ)ˣ) := by
  have hunit : IsUnit ((1 + X : PowerSeries L) ^ (-c).toNat) :=
    (isUnit_iff_constantCoeff.2 (by simp)).pow _
  have hu : (oneAddXUnit : PowerSeries ℤ) = 1 + X := IsUnit.unit_spec _
  have hZ : ((oneAddXUnit ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (1 + X) ^ (-c).toNat =
      (1 + X) ^ c.toNat := by
    have e : c + ((-c).toNat : ℤ) = (c.toNat : ℤ) := by omega
    rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast oneAddXUnit (-c).toNat, ← zpow_natCast oneAddXUnit c.toNat, ← zpow_add, e]
  have hL : map (Int.castRingHom L) ((oneAddXUnit ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (1 + X) ^ (-c).toNat = (1 + X) ^ c.toNat := by
    simpa using congrArg (map (Int.castRingHom L)) hZ
  refine hunit.mul_left_injective ?_
  dsimp only
  rw [h, mul_assoc, hL]

/-- **Graded implies closed under the coefficients** (item PC.4s.3b). If `S` is graded and `θ(f) (1 + T)^((-ℓ_i)⁺) = f (1 + T)^((ℓ_i)⁺)` for `f ∈ W_ℓ`, then `S` is closed under the coefficients of `θ`: on `S ∩ W_ℓ` they are integer multiples. -/
theorem coeff_mem_of_isGradedBy (θ : L →+* PowerSeries L) (i : Fin r)
    (hθ : ∀ ℓ f, f ∈ W ℓ → θ f * (1 + X) ^ (-ℓ i).toNat = C f * (1 + X) ^ (ℓ i).toNat)
    {S : AddSubgroup L} (hS : IsGradedBy W S) {f : L} (hf : f ∈ S) (n : ℕ) :
    coeff n (θ f) ∈ S := by
  rw [hS] at hf ⊢
  refine AddSubgroup.iSup_induction _ hf (C := fun f => coeff n (θ f) ∈ ⨆ ℓ, S ⊓ W ℓ)
    (fun ℓ g hg => ?_) (by simp) fun g g' h h' => by simpa using add_mem h h'
  rw [eq_C_mul_map_of_mul_eq θ (hθ ℓ g (AddSubgroup.mem_inf.1 hg).2), coeff_C_mul, coeff_map,
    eq_intCast, mul_comm, ← zsmul_eq_mul]
  exact AddSubgroup.mem_iSup_of_mem ℓ (AddSubgroup.zsmul_mem _ hg _)

/-- **Graded if and only if closed under the coefficients** (item PC.4s.3b). -/
theorem isGradedBy_iff_forall_coeff
    (hθ : ∀ i ℓ f, f ∈ W ℓ → θ i f * (1 + X) ^ (-ℓ i).toNat = C f * (1 + X) ^ (ℓ i).toNat)
    {S : AddSubgroup L} (hSW : S ≤ ⨆ ℓ, W ℓ) :
    IsGradedBy W S ↔ ∀ i, ∀ f ∈ S, ∀ n, coeff n (θ i f) ∈ S :=
  ⟨fun hS i _ hf n => coeff_mem_of_isGradedBy (θ i) i (hθ i) hS hf n,
    isGradedBy_of_forall_coeff θ hθ hSW⟩

end Criterion

section Axis

variable {L : Type*} [CommRing L] {r : ℕ}

/-- The substitution `X_i ↦ T` and `X_j ↦ 0` for `j ≠ i`, as a family of power series. -/
noncomputable def torusAxisSubst (i : Fin r) : Fin r → PowerSeries L :=
  fun j => if j = i then X else 0

/-- The family `torusAxisSubst i` has zero constant coefficients, so it can be substituted. -/
theorem hasSubst_torusAxisSubst (i : Fin r) :
    MvPowerSeries.HasSubst (torusAxisSubst (L := L) i) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by
    unfold torusAxisSubst
    split_ifs
    · exact constantCoeff_X
    · exact map_zero _

/-- The substitution `X_i ↦ T` and `X_j ↦ 0` for `j ≠ i`, from `L⟦X_1, ..., X_r⟧` to `L⟦T⟧`. -/
noncomputable def torusAxis (i : Fin r) : MvPowerSeries (Fin r) L →+* PowerSeries L :=
  (MvPowerSeries.substAlgHom (R := L) (hasSubst_torusAxisSubst i)).toRingHom

/-- `torusAxis i` is the identity on constants. -/
theorem torusAxis_C (i : Fin r) (f : L) : torusAxis i (MvPowerSeries.C f) = C f := by
  have h := (MvPowerSeries.substAlgHom (R := L) (hasSubst_torusAxisSubst (L := L) i)).commutes f
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
  exact h.trans (by rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]; rfl)

/-- `torusAxis i` sends `X_i` to `T` and `X_j` to `0` for `j ≠ i`. -/
theorem torusAxis_X (i j : Fin r) :
    torusAxis i (MvPowerSeries.X j : MvPowerSeries (Fin r) L) = if j = i then X else 0 :=
  MvPowerSeries.substAlgHom_X (hasSubst_torusAxisSubst i) j

/-- The image of `∏_j (1 + X_j)^(e_j)` under `torusAxis i` is `(1 + T)^(e_i)`. -/
theorem torusAxis_prod (i : Fin r) (e : Fin r → ℕ) :
    torusAxis i (∏ j, (1 + MvPowerSeries.X j : MvPowerSeries (Fin r) L) ^ e j) = (1 + X) ^ e i := by
  rw [map_prod]
  refine (Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
  · simp [torusAxis_X, hj]
  · simp [torusAxis_X]

end Axis

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **The axes of the torus expansion** (item PC.4s.3b). For a torus expansion `τ` and `f ∈ K_ℓ`, the map `θ_i = torusAxis i ∘ τ` has `θ_i(f) (1 + T)^((-ℓ_i)⁺) = f (1 + T)^((ℓ_i)⁺)`. -/
theorem IsTorusExpansion.axis {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ) (i : Fin A.rank) (ℓ : Fin A.rank → ℤ) (f : A.X.functionField)
    (hf : f ∈ A.weight ℓ) :
    (torusAxis i).comp τ f * (1 + PowerSeries.X) ^ (-ℓ i).toNat =
      C f * (1 + PowerSeries.X) ^ (ℓ i).toNat := by
  have h := congrArg (torusAxis i) (hτ ℓ f hf)
  rw [map_mul, map_mul, torusAxis_prod, torusAxis_prod, torusAxis_C] at h
  exact h

/-- The image in `K` of the sections of an ideal sheaf `J` on the torus stable affine open set `U_x`. -/
noncomputable def stableSections (J : A.X.IdealSheafData) (x : A.X) : AddSubgroup A.X.functionField :=
  (J.ideal (A.stableOpen x)).toAddSubgroup.map
    (sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).toAddMonoidHom

/-- The image of the sections of an ideal sheaf on `U_x` lies in the sum of the `K_ℓ`. -/
theorem stableSections_le_iSup (J : A.X.IdealSheafData) (x : A.X) :
    stableSections J x ≤ ⨆ ℓ, A.weight ℓ := by
  rintro _ ⟨a, -, rfl⟩
  have ha : sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x) a ∈
      (sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).range.toAddSubgroup :=
    ⟨a, rfl⟩
  rw [A.graded x] at ha
  exact (iSup_mono fun _ => inf_le_right : (⨆ ℓ, _ ⊓ A.weight ℓ) ≤ ⨆ ℓ, A.weight ℓ) ha

/-- **Invariant ideals and the torus expansion** (item PC.4s.3b). For a torus expansion `τ`, an ideal sheaf `J` is invariant if and only if, on every torus stable affine open set `U_x`, the image in `K` of its sections is closed under the coefficients of every `θ_i = torusAxis i ∘ τ`. -/
theorem isInvariant_iff_forall_coeff
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ) (J : A.X.IdealSheafData) :
    A.IsInvariant J ↔ ∀ x i, ∀ f ∈ stableSections J x, ∀ n,
      coeff n ((torusAxis i).comp τ f) ∈ stableSections J x :=
  forall_congr' fun x => isGradedBy_iff_forall_coeff (fun i => (torusAxis i).comp τ)
    (fun i => hτ.axis i) (stableSections_le_iSup J x)

end LinkFrame

end Singularity
