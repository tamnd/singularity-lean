/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3StepCriterion
import Singularity.Valuation.T3IndexChain

/-!
# The Frobenius field `G = F^{1/p}`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D10 of the plan for (UP_m) when the value group is not finitely generated. It proves link L10 of the note A11: the field `G = F^{1/p}` with the valuation `ν'(a) = ν(a ^ p) / p` is a rational complete field of rational rank `m` of the analytic regime, and its value group `(1/p) Γ_F` is not finitely generated when `Γ_F` is not. This is the converse half of Proposition 6.12.16 of Volume 9 of the handbook.

## Main results

* `Singularity.T3FrobeniusField.rootEquiv`: if `G ^ p ⊆ F` and each element of `F` is a `p`-th power in `G`, then `u ↦ u ^ p` is an isomorphism of rings from `G` onto `F`.
* `Singularity.T3FrobeniusField.isRationalCompleteField`: if `F` with `v` is a rational complete field of rational rank `m`, then so is `G` with the valuation `w` that extends `v`.
* `Singularity.T3FrobeniusField.isAnalyticRegime_of_ringEquiv`: the analytic regime is invariant under isomorphisms of rings. So `G` is of the analytic regime when `F` is.
* `Singularity.T3FrobeniusField.mem_valueGroup_iff`: the value group of `G` is `(1/p) Γ_F`. In multiplicative notation, `g ∈ Γ_G` if and only if `g ^ p ∈ Γ_F`.
* `Singularity.T3FrobeniusField.not_fg_valueGroup`: if `Γ_F` is not finitely generated, then `Γ_G` is not finitely generated.
* `Singularity.T3FrobeniusField.exists_frobeniusField`: the field `G` exists. It is `F` itself, with `F` embedded by `a ↦ a ^ p`, and with the valuation `w(b) = v(b) ^ (1/p)`.
* `Singularity.T3FrobeniusField.frobeniusField_spec` and `Singularity.T3FrobeniusField.exists_frobeniusField_spec`: link L10 in one statement.

## The proof

The map `φ(u) = u ^ p` from `G` to `F` is a ring homomorphism (`Singularity.T3StepCriterion.frobeniusToBase`). It is injective, and it is surjective because each element of `F` is a `p`-th power in `G`. It maps `k` onto `k` by the Frobenius map of the perfect field `k`, and `v(φ u) = w(u) ^ p`. So the coordinate systems correspond (`Singularity.T3StepCriterion.isRationalCoordinateSystem_map_iff`): if `ζ` is a rational coordinate system of `F`, then `φ⁻¹ ∘ ζ` (the `p`-th roots `T^{1/p}, X^{1/p}`) is one of `G`. The other conditions of a rational complete field (the valuation is trivial on `k`, the completeness, the residue field and the rational rank) pass from `v` to `w` since `w(u) ^ p = v(φ u)` and `x ↦ x ^ p` is strictly monotone on `ℝ≥0`.

The analytic regime says `[F : F^p] = p ^ (m + 1)`. A ring isomorphism maps `G^p` onto `F^p`, so `[G : G^p] = [F : F^p]` (`Algebra.finrank_eq_of_equiv_equiv`).

For the value group, `w(b) ^ p = v(φ b)` gives `Γ_G ^ p ⊆ Γ_F`, and `w(a) = v(a)` for `a ∈ F` gives `Γ_F ⊆ Γ_G`. A subgroup of a finitely generated commutative group is finitely generated (`Singularity.T3IndexChain.not_fg_of_pow_mem` with the exponent 1).

## The scope

* The field `G` is given by the hypotheses `G ^ p ⊆ F` and `F ⊆ G ^ p`, for any field `G` over `F`. The field `F(s^{1/p})` of the handbook lies between `G ^ p` and `G` for each such `G` that contains a `p`-th root of `s`. `exists_frobeniusField` gives one such `G`.
* The valuations take values in `ℝ≥0`, as in `Singularity.IsRationalCompleteField`. The valuation `ν' = ν / p` of the handbook (additive notation) is `w = v ^ (1/p)` here.
* The induction of link L11 and the rationality of the fields between `G ^ p` and `G` are not proved here.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.11 (Definition 6.11.7, Proposition 6.11.11, part 3) and Section 6.12 (Proposition 6.12.16).
* The research notes on Target T3, A11 (link L10) and the blueprint L2 (box C10).
-/

open scoped NNReal

universe u

namespace Singularity

namespace T3FrobeniusField

open T3StepCriterion

/-! ### The `p`-th powers under a ring homomorphism -/

section PthPowers

variable {A B : Type*} [Field A] [Field B] {p : ℕ}

/-- A ring homomorphism maps `A^p` into `B^p`. -/
theorem map_mem_pthPowers (f : A →+* B) {x : A} (hx : x ∈ pthPowers A p) :
    f x ∈ pthPowers B p := by
  have hle : (pthPowers A p).map f ≤ pthPowers B p := by
    change (Subfield.closure _).map f ≤ _
    rw [RingHom.map_field_closure]
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    change f (y ^ p) ∈ pthPowers B p
    rw [map_pow]
    exact pow_mem_pthPowers p (f y)
  exact hle (Subfield.mem_map.mpr ⟨x, hx, rfl⟩)

/-- **The analytic regime is invariant under isomorphisms.** A ring isomorphism `A ≃ B` maps `A^p` onto `B^p`, so `[A : A^p] = [B : B^p]`. -/
theorem isAnalyticRegime_of_ringEquiv (φ : A ≃+* B) {m : ℕ} (h : IsAnalyticRegime B p m) :
    IsAnalyticRegime A p m := by
  unfold IsAnalyticRegime at h ⊢
  rw [← h]
  let i : pthPowers A p ≃+* pthPowers B p :=
    { toFun := fun x => ⟨φ x, map_mem_pthPowers φ.toRingHom x.2⟩
      invFun := fun y => ⟨φ.symm y, map_mem_pthPowers φ.symm.toRingHom y.2⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y)
      map_mul' := fun x y => Subtype.ext (map_mul φ x y)
      map_add' := fun x y => Subtype.ext (map_add φ x y) }
  exact Algebra.finrank_eq_of_equiv_equiv i φ (RingHom.ext fun x => rfl)

end PthPowers

/-! ### The Frobenius field -/

section Frobenius

variable {k F G : Type*} [Field k] [Field F] [Field G] [Algebra k F] [Algebra F G] [Algebra k G]
  [IsScalarTower k F G] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

omit [Algebra k F] [Algebra k G] [IsScalarTower k F G] in
/-- `u ↦ u ^ p` maps `G` onto `F` if each element of `F` is a `p`-th power in `G`. -/
theorem frobeniusToBase_surjective (hG : ∀ u : G, u ^ p ∈ Set.range (algebraMap F G))
    (hroot : ∀ a : F, ∃ b : G, b ^ p = algebraMap F G a) :
    Function.Surjective (frobeniusToBase p hG) := fun a => by
  obtain ⟨b, hb⟩ := hroot a
  exact ⟨b, frobeniusToBase_root hG hb⟩

omit [Algebra k F] [Algebra k G] [IsScalarTower k F G] in
variable (p) in
/-- **The isomorphism `G ≅ F`.** If `G ^ p ⊆ F` and each element of `F` is a `p`-th power in `G`, then `u ↦ u ^ p` is an isomorphism of rings from `G` onto `F`. -/
noncomputable def rootEquiv (hG : ∀ u : G, u ^ p ∈ Set.range (algebraMap F G))
    (hroot : ∀ a : F, ∃ b : G, b ^ p = algebraMap F G a) : G ≃+* F :=
  RingEquiv.ofBijective (frobeniusToBase p hG)
    ⟨(frobeniusToBase p hG).injective, frobeniusToBase_surjective hG hroot⟩

omit [Algebra k F] [Algebra k G] [IsScalarTower k F G] in
theorem rootEquiv_apply (hG : ∀ u : G, u ^ p ∈ Set.range (algebraMap F G))
    (hroot : ∀ a : F, ∃ b : G, b ^ p = algebraMap F G a) (u : G) :
    rootEquiv p hG hroot u = frobeniusToBase p hG u :=
  rfl

/-- `u ↦ u ^ p` maps `k` onto `k` by the Frobenius map of `k`. -/
theorem frobeniusToBase_algebraMap_base [CharP k p] [PerfectRing k p]
    (hG : ∀ u : G, u ^ p ∈ Set.range (algebraMap F G)) (c : k) :
    frobeniusToBase p hG (algebraMap k G c) =
      algebraMap k F ((frobeniusEquiv k p : k →+* k) c) := by
  change frobeniusToBase p hG (algebraMap k G c) = algebraMap k F (frobenius k p c)
  rw [IsScalarTower.algebraMap_apply k F G c, frobeniusToBase_algebraMap, frobenius_def, map_pow]

variable [CharP k p] [PerfectRing k p] {v : Valuation F ℝ≥0} {w : Valuation G ℝ≥0}

/-- **Link L10: `G` is rational complete.** Volume 9, Proposition 6.12.16 of the handbook, the converse half. Let `G ^ p ⊆ F`, let each element of `F` be a `p`-th power in `G`, and let `w` extend `v`. If `F` with `v` is a rational complete field of rational rank `m`, then so is `G` with `w`. If `ζ` is a rational coordinate system of `F`, then the `p`-th roots of the `ζ_i` form one of `G`. -/
theorem isRationalCompleteField (hw : ∀ a, w (algebraMap F G a) = v a)
    (hG : ∀ u : G, u ^ p ∈ Set.range (algebraMap F G))
    (hroot : ∀ a : F, ∃ b : G, b ^ p = algebraMap F G a) {m : ℕ}
    (h : IsRationalCompleteField k v m) : IsRationalCompleteField k w m := by
  obtain ⟨htriv, ⟨x₀, hx₀, hx₁⟩, hcomp, hres, ζ, hζ, hval⟩ := h
  set φ := frobeniusToBase p hG
  have hsurj : Function.Surjective φ := frobeniusToBase_surjective hG hroot
  have hv : ∀ u, v (φ u) = w u ^ p := valuation_frobeniusToBase hw hG
  have hφk := frobeniusToBase_algebraMap_base (k := k) hG
  have hp0 : p ≠ 0 := hp.out.ne_zero
  refine ⟨fun c hc => ?_, ⟨algebraMap F G x₀, by rwa [hw], by rwa [hw]⟩, fun a ha => ?_,
    fun x hx => ?_, ?_⟩
  · have h1 := hv (algebraMap k G c)
    rw [hφk, htriv _ ((map_ne_zero (frobeniusEquiv k p)).mpr hc)] at h1
    exact (T3StepCriterion.pow_eq_one_iff_of_ne_zero hp0).mp h1.symm
  · obtain ⟨x, hx⟩ := hcomp (φ ∘ a) fun ε hε => by
      obtain ⟨N, hN⟩ := ha (min ε 1) (lt_min hε one_pos)
      refine ⟨N, fun i j hi hj => ?_⟩
      have h1 := hN i j hi hj
      rw [Function.comp_apply, Function.comp_apply, ← map_sub, hv]
      calc w (a i - a j) ^ p ≤ w (a i - a j) :=
            pow_le_of_le_one zero_le' (h1.le.trans (min_le_right _ _)) hp0
        _ < min ε 1 := h1
        _ ≤ ε := min_le_left _ _
    obtain ⟨b, rfl⟩ := hsurj x
    refine ⟨b, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hx (ε ^ p) (pow_pos hε p)
    refine ⟨N, fun i hi => ?_⟩
    have h1 := hN i hi
    rw [Function.comp_apply, ← map_sub, hv] at h1
    exact (T3StepCriterion.pow_lt_pow_iff hp0).mp h1
  · have h1 : v (φ x) = 1 := by rw [hv, hx, one_pow]
    obtain ⟨c, hc⟩ := hres _ h1
    refine ⟨(frobeniusEquiv k p).symm c, ?_⟩
    have h2 : φ (x - algebraMap k G ((frobeniusEquiv k p).symm c)) = φ x - algebraMap k F c := by
      rw [map_sub, hφk, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    have h3 := hc
    rw [← h2, hv, ← one_pow p] at h3
    exact (T3StepCriterion.pow_lt_pow_iff hp0).mp h3
  · choose ζ' hζ' using fun i => hsurj (ζ i)
    have hζeq : φ ∘ ζ' = ζ := funext hζ'
    have htop : (⊤ : Subfield G).map φ = ⊤ := eq_top_iff.mpr fun y _ => by
      obtain ⟨b, hb⟩ := hsurj y
      exact Subfield.mem_map.mpr ⟨b, trivial, hb⟩
    refine ⟨ζ', ?_, fun x hx => ?_⟩
    · refine (isRationalCoordinateSystem_map_iff φ (frobeniusEquiv k p : k →+* k)
        (frobeniusEquiv k p).surjective hφk hp0 hv ⊤ ζ').mp ?_
      rw [hζeq, htop]
      exact hζ
    · obtain ⟨n, hn, a, ha⟩ := hval (φ x) ((map_ne_zero φ).mpr hx)
      refine ⟨n, hn, a, ?_⟩
      rw [← hζeq] at ha
      simp only [Function.comp_apply, hv] at ha
      have key : (w x ^ n) ^ p = (∏ i, w (ζ' i.succ) ^ a i) ^ p := by
        rw [← Finset.prod_pow, ← pow_mul, mul_comm n p, pow_mul, ha]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      exact (T3StepCriterion.pow_eq_pow_iff hp0).mp key

omit [CharP k p] [PerfectRing k p] [Algebra k F] [Algebra k G] [IsScalarTower k F G] in
/-- **Link L10: `G` is of the analytic regime** when `F` is. -/
theorem isAnalyticRegime (hG : ∀ u : G, u ^ p ∈ Set.range (algebraMap F G))
    (hroot : ∀ a : F, ∃ b : G, b ^ p = algebraMap F G a) {m : ℕ} (h : IsAnalyticRegime F p m) :
    IsAnalyticRegime G p m :=
  isAnalyticRegime_of_ringEquiv (rootEquiv p hG hroot) h

/-- An element of the value group of a valuation of a field is a value. -/
theorem mem_valueGroup_iff_exists {A : Type*} [Field A] (u : Valuation A ℝ≥0) {g : ℝ≥0ˣ} :
    g ∈ (u : A →*₀ ℝ≥0).valueGroup ↔ ∃ x, u x = g := by
  rw [← SetLike.mem_coe, ← MonoidWithZeroHom.valueMonoid_eq_valueGroup']
  exact Iff.rfl

omit [CharP k p] [PerfectRing k p] [Algebra k F] [Algebra k G] [IsScalarTower k F G] in
/-- **Link L10: the value group of `G` is `(1/p) Γ_F`.** In multiplicative notation, `g ∈ Γ_G` if and only if `g ^ p ∈ Γ_F`. -/
theorem mem_valueGroup_iff (hw : ∀ a, w (algebraMap F G a) = v a)
    (hG : ∀ u : G, u ^ p ∈ Set.range (algebraMap F G))
    (hroot : ∀ a : F, ∃ b : G, b ^ p = algebraMap F G a) {g : ℝ≥0ˣ} :
    g ∈ (w : G →*₀ ℝ≥0).valueGroup ↔ g ^ p ∈ (v : F →*₀ ℝ≥0).valueGroup := by
  rw [mem_valueGroup_iff_exists, mem_valueGroup_iff_exists]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨frobeniusToBase p hG x, ?_⟩
    rw [valuation_frobeniusToBase hw hG, hx, Units.val_pow_eq_pow_val]
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := hroot a
    refine ⟨b, (T3StepCriterion.pow_eq_pow_iff hp.out.ne_zero).mp ?_⟩
    rw [← map_pow, hb, hw, ha, Units.val_pow_eq_pow_val]

omit [Fact p.Prime] [CharP F p] [CharP k p] [PerfectRing k p] [Algebra k F] [Algebra k G]
  [IsScalarTower k F G] in
/-- **Link L10: the value group of `G` is not finitely generated** when the value group of `F` is not. The group `Γ_F` is a subgroup of `Γ_G`. -/
theorem not_fg_valueGroup (hw : ∀ a, w (algebraMap F G a) = v a)
    (hnfg : ¬ (v : F →*₀ ℝ≥0).valueGroup.FG) : ¬ (w : G →*₀ ℝ≥0).valueGroup.FG := by
  refine T3IndexChain.not_fg_of_pow_mem (p := 1) (fun x hx => by rwa [pow_one] at hx) hnfg
    fun g hg => ?_
  rw [pow_one]
  rw [mem_valueGroup_iff_exists] at hg ⊢
  obtain ⟨a, ha⟩ := hg
  exact ⟨algebraMap F G a, by rw [hw, ha]⟩

/-- **Link L10.** Volume 9, Proposition 6.12.16 of the handbook, the converse half, with link L10 of A11. Let `F` with `v` be a rational complete field of rational rank `m` of the analytic regime whose value group is not finitely generated. Let `G ⊇ F` with `G ^ p ⊆ F ⊆ G ^ p`, and let `w` extend `v`. Then `G` with `w` is a rational complete field of rational rank `m` of the analytic regime whose value group is not finitely generated. -/
theorem frobeniusField_spec (hw : ∀ a, w (algebraMap F G a) = v a)
    (hG : ∀ u : G, u ^ p ∈ Set.range (algebraMap F G))
    (hroot : ∀ a : F, ∃ b : G, b ^ p = algebraMap F G a) {m : ℕ}
    (hF : IsRationalCompleteField k v m) (hreg : IsAnalyticRegime F p m)
    (hnfg : ¬ (v : F →*₀ ℝ≥0).valueGroup.FG) :
    IsRationalCompleteField k w m ∧ IsAnalyticRegime G p m ∧
      ¬ (w : G →*₀ ℝ≥0).valueGroup.FG :=
  ⟨isRationalCompleteField hw hG hroot hF, isAnalyticRegime hG hroot hreg,
    not_fg_valueGroup hw hnfg⟩

end Frobenius

/-! ### The existence of the Frobenius field -/

section Existence

variable {F : Type*} [Field F]

/-- **The valuation `v ^ c`.** For a real `c > 0`, the map `x ↦ v(x) ^ c` is a valuation. In additive notation it is the valuation `c ν`. -/
noncomputable def rpowValuation (v : Valuation F ℝ≥0) {c : ℝ} (hc : 0 < c) : Valuation F ℝ≥0 where
  toFun x := v x ^ c
  map_zero' := by simp only [map_zero, NNReal.zero_rpow hc.ne']
  map_one' := by simp only [map_one, NNReal.one_rpow]
  map_mul' x y := by simp only [map_mul, NNReal.mul_rpow]
  map_add_le_max' x y := by
    simp only
    rcases le_total (v x) (v y) with h | h
    · exact (NNReal.rpow_le_rpow ((v.map_add x y).trans (max_le h le_rfl)) hc.le).trans
        (le_max_right _ _)
    · exact (NNReal.rpow_le_rpow ((v.map_add x y).trans (max_le le_rfl h)) hc.le).trans
        (le_max_left _ _)

theorem rpowValuation_apply (v : Valuation F ℝ≥0) {c : ℝ} (hc : 0 < c) (x : F) :
    rpowValuation v hc x = v x ^ c :=
  rfl

/-- **The Frobenius field exists.** Volume 9, link L10 of A11. For a field `F` of characteristic `p` over `k` and a valuation `v`, there are a field `G` over `F` and `k` and a valuation `w` of `G` that extends `v`, with `G ^ p ⊆ F` and each element of `F` a `p`-th power in `G`. The field `G` is `F` itself, with `F` embedded by `a ↦ a ^ p`, and `w(b) = v(b) ^ (1/p)`. -/
theorem exists_frobeniusField (k : Type*) [Field k] [Algebra k F] {p : ℕ} [hp : Fact p.Prime]
    [CharP F p] (v : Valuation F ℝ≥0) :
    ∃ (G : Type _) (_ : Field G) (_ : Algebra F G) (_ : Algebra k G) (_ : IsScalarTower k F G)
      (w : Valuation G ℝ≥0), (∀ a, w (algebraMap F G a) = v a) ∧
        (∀ u : G, u ^ p ∈ Set.range (algebraMap F G)) ∧
          ∀ a : F, ∃ b : G, b ^ p = algebraMap F G a := by
  have hc : (0 : ℝ) < 1 / p := one_div_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  letI iF : Algebra F F := (frobenius F p).toAlgebra
  letI ik : Algebra k F := ((frobenius F p).comp (algebraMap k F)).toAlgebra
  refine ⟨F, inferInstance, iF, ik, ?_, rpowValuation v hc, fun a => ?_, fun u => ⟨u, rfl⟩,
    fun a => ⟨a, rfl⟩⟩
  · exact @IsScalarTower.of_algebraMap_eq' k F F _ _ _ _ ik iF rfl
  · change v (a ^ p) ^ (1 / p : ℝ) = v a
    rw [map_pow, ← NNReal.rpow_natCast, ← NNReal.rpow_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hp.out.ne_zero), NNReal.rpow_one]

end Existence

/-! ### Link L10 in one statement -/

section Spec

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  [CharP k p] [PerfectRing k p]

/-- **Link L10.** Volume 9, Proposition 6.12.16 of the handbook, the converse half. Let `F` with `v` be a rational complete field of rational rank `m` of the analytic regime whose value group is not finitely generated. Then there are a field `G = F^{1/p}` over `F` and `k` with `G ^ p ⊆ F ⊆ G ^ p` and a valuation `w` of `G` that extends `v`, and each such `G` with `w` is a rational complete field of rational rank `m` of the analytic regime whose value group is not finitely generated. -/
theorem exists_frobeniusField_spec (v : Valuation F ℝ≥0) {m : ℕ}
    (hF : IsRationalCompleteField k v m) (hreg : IsAnalyticRegime F p m)
    (hnfg : ¬ (v : F →*₀ ℝ≥0).valueGroup.FG) :
    ∃ (G : Type u) (_ : Field G) (_ : Algebra F G) (_ : Algebra k G) (_ : IsScalarTower k F G)
      (w : Valuation G ℝ≥0), (∀ a, w (algebraMap F G a) = v a) ∧
        (∀ u : G, u ^ p ∈ Set.range (algebraMap F G)) ∧
        (∀ a : F, ∃ b : G, b ^ p = algebraMap F G a) ∧
        IsRationalCompleteField k w m ∧ IsAnalyticRegime G p m ∧
          ¬ (w : G →*₀ ℝ≥0).valueGroup.FG := by
  obtain ⟨G, _, _, _, _, w, hw, hG, hroot⟩ := exists_frobeniusField (p := p) k v
  exact ⟨G, _, _, _, _, w, hw, hG, hroot, frobeniusField_spec hw hG hroot hF hreg hnfg⟩

end Spec

end T3FrobeniusField

end Singularity
