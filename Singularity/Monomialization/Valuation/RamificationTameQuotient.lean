/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.Sylow
import Singularity.Monomialization.Valuation.RamificationInertiaField

/-!
# The inertia group modulo the ramification group

This file proves part (b) of Theorem 4.5.3 of Volume 10 of the handbook. Let `(K, v)` be a henselian field with residue characteristic exponent `p`, let `L / K` be a finite Galois extension with group `G`, and let `w` be the extension of `v` to `L`, with inertia group `G^T` and ramification group `G^V`.

* `G^V` is the unique Sylow `p`-subgroup of `G^T`, and `G^V = 1` if `p = 1`.
* The map sending `σ` to the homomorphism `w(a) Γ_v ↦ (σ(a) / a)‾` induces an isomorphism `G^T / G^V ≅ Hom(Γ_w / Γ_v, κ_w^×)`, an abelian group of order prime to `p`.

The Sylow statement needs no henselian hypothesis: `G^V` is a `p`-group of index prime to `p` in `G^T`, and it is normal in `G^T`. For the isomorphism, the residue of `σ(a) / a` for `σ ∈ G^T` depends only on the class of `w(a)` modulo `Γ_v`, since it is `1` on `O_w^×` and on `K^×`. This gives a homomorphism `G^T → Hom(Γ_w / Γ_v, κ_w^×)` with kernel `G^V`. A homomorphism from `Γ_w / Γ_v` to `κ_w^×` is determined by its restriction to `Γ_{K^V} / Γ_v`, since `Γ_w / Γ_{K^V}` is a `p`-group and `κ_w^×` has no elements of order `p`. By Dedekind's bound there are at most `(Γ_{K^V} : Γ_v) = (G^T : G^V)` of these restrictions, so the homomorphism is onto.

## Main results

* `Singularity.Monomialization.eq_ramificationSylow`: Theorem 4.5.3(b), `G^V` is the unique Sylow `p`-subgroup of `G^T`.
* `Singularity.Monomialization.ramificationGroup_eq_bot`: Theorem 4.5.3(b), `G^V = 1` if `p = 1`.
* `Singularity.Monomialization.tameCharacter`: the homomorphism `G^T → Hom(Γ_w / Γ_v, κ_w^×)`.
* `Singularity.Monomialization.ker_tameCharacter`: its kernel is `G^V`.
* `Singularity.Monomialization.tameQuotientEquiv`: Theorem 4.5.3(b), the isomorphism `G^T / G^V ≅ Hom(Γ_w / Γ_v, κ_w^×)`.
* `Singularity.Monomialization.coprime_natCard_monoidHom`: Theorem 4.5.3(b), its order is prime to `p`.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorem 5.3.3.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

/-- In a field of characteristic exponent `p`, the map `x ↦ x ^ p ^ k` is injective on units. -/
theorem eq_of_pow_expChar_pow_eq {κ : Type*} [Field κ] (p : ℕ) [ExpChar κ p] {x y : κˣ} (k : ℕ)
    (h : x ^ p ^ k = y ^ p ^ k) : x = y :=
  Units.ext (iterateFrobenius_inj κ p k (by
    rw [iterateFrobenius_def, iterateFrobenius_def, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, h]))

/-- A finite group has finitely many homomorphisms to the units of a field: they take values in the roots of unity of order the order of the group. -/
theorem finite_monoidHom_units {Q κ : Type*} [Group Q] [Finite Q] [Field κ] : Finite (Q →* κˣ) := by
  classical
  have hn : 0 < Nat.card Q := Nat.card_pos
  have hS : ∀ (f : Q →* κˣ) (q : Q),
      (f q : κ) ∈ (Polynomial.nthRoots (Nat.card Q) (1 : κ)).toFinset := fun f q => by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, ← Units.val_pow_eq_pow_val, ← map_pow,
      pow_card_eq_one', map_one, Units.val_one]
  refine Finite.of_injective (fun f : Q →* κˣ => fun q : Q => (⟨(f q : κ), hS f q⟩ : (Polynomial.nthRoots (Nat.card Q) (1 : κ)).toFinset)) ?_
  intro f g h
  exact MonoidHom.ext fun q => Units.ext (congrArg Subtype.val (congrFun h q))

section Sylow

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {W : ValuationSubring L}

/-- **Theorem 4.5.3(b), `G^V = 1` if `p = 1`.** For `L / K` finite and residue characteristic `0`, the ramification group is trivial, since it is a `1`-group. -/
theorem ramificationGroup_eq_bot [ExpChar (ResidueField W) 1] : ramificationGroup K W = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  obtain ⟨k, hk⟩ := isPGroup_ramificationGroup (K := K) (W := W) 1 ⟨σ, hσ⟩
  rw [one_pow, pow_one] at hk
  exact congrArg Subtype.val hk

variable (p : ℕ) [ExpChar (ResidueField W) p]

/-- `G^V` is a `p`-group, as a subgroup of `G^T`. -/
theorem isPGroup_ramificationGroup_subgroupOf :
    IsPGroup p ((ramificationGroup K W).subgroupOf (inertiaGroup K W)) :=
  (isPGroup_ramificationGroup (K := K) (W := W) p).comap_of_injective _
    (inertiaGroup K W).subtype_injective

variable [Fact p.Prime]

variable (K W) in
/-- **Theorem 4.5.3(b), `G^V` is a Sylow `p`-subgroup of `G^T`** ([EP, Theorem 5.3.3]). For `L / K` finite, `G^V` is a `p`-group whose index in `G^T` is prime to `p`. -/
noncomputable def ramificationSylow : Sylow p (inertiaGroup K W) :=
  (isPGroup_ramificationGroup_subgroupOf p).toSylow fun h =>
    (Nat.Prime.coprime_iff_not_dvd Fact.out).1 (coprime_relIndex_ramificationGroup p).symm h

theorem coe_ramificationSylow :
    (ramificationSylow K W p : Subgroup (inertiaGroup K W)) =
      (ramificationGroup K W).subgroupOf (inertiaGroup K W) :=
  rfl

/-- **Theorem 4.5.3(b), `G^V` is the unique Sylow `p`-subgroup of `G^T`** ([EP, Theorem 5.3.3]). For `L / K` finite, every Sylow `p`-subgroup of `G^T` is `G^V`, since `G^V` is a normal Sylow `p`-subgroup. -/
theorem eq_ramificationSylow (P : Sylow p (inertiaGroup K W)) : P = ramificationSylow K W p := by
  have hN : (ramificationSylow K W p : Subgroup (inertiaGroup K W)).Normal :=
    ramificationGroup_subgroupOf_normal
  let hU := Sylow.unique_of_normal (ramificationSylow K W p) hN
  exact (hU.uniq P).trans (hU.uniq _).symm

end Sylow

section Character

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

variable (K W) in
/-- The map `L^× → Γ_w / Γ_v` sending `a` to the class of `w(a)`. -/
noncomputable def valueGroupClass : Lˣ →* W.ValueGroupˣ ⧸ valueGroupImage K W :=
  (QuotientGroup.mk' (valueGroupImage K W)).comp (unitsValuation W)

theorem valueGroupClass_surjective : Function.Surjective (valueGroupClass K W) :=
  (QuotientGroup.mk'_surjective _).comp (unitsValuation_surjective W)

/-- The kernel of `L^× → Γ_w / Γ_v` is `O_w^× K^×`. -/
theorem ker_valueGroupClass :
    (valueGroupClass K W).ker = W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range := by
  have hker : (unitsValuation W).ker ≤ W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range :=
    fun x hx => le_sup_left (a := W.unitGroup) ((W.mem_unitGroup_iff x).mpr
      (congrArg Units.val (MonoidHom.mem_ker.mp hx)))
  rw [valueGroupClass, ← MonoidHom.comap_ker, QuotientGroup.ker_mk', valueGroupImage,
    Subgroup.comap_map_eq, sup_of_le_left hker]

variable [FiniteDimensional K L]

/-- For `σ ∈ G^T`, the residue of `σ(a) / a` is `1` on the kernel `O_w^× K^×` of `L^× → Γ_w / Γ_v`. -/
theorem residueRatio_eq_one_of_mem_ker_valueGroupClass {σ : L ≃ₐ[K] L} (hσ : σ ∈ inertiaGroup K W)
    {z : Lˣ} (hz : z ∈ (valueGroupClass K W).ker) :
    residueRatio W σ (inertiaGroup_le_decompositionSubgroup K W hσ) z = 1 := by
  rw [ker_valueGroupClass] at hz
  have hle : (Units.map (algebraMap K L : K →* L)).range ≤
      (Units.map (algebraMap (inertiaField K W) L : inertiaField K W →* L)).range := by
    rintro _ ⟨c, rfl⟩
    exact (mem_range_unitsMap_iff _ _).2 ((inertiaField K W).algebraMap_mem c)
  exact residueRatio_eq_one_of_mem_sup_inertiaField hσ (sup_le_sup_left hle _ hz)

variable (K W) in
/-- For `σ ∈ G^T`, the homomorphism `Γ_w / Γ_v → κ_w^×` sending the class of `w(a)` to the residue of `σ(a) / a`. -/
noncomputable def tameCharacterAux (σ : inertiaGroup K W) :
    (W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ :=
  (QuotientGroup.lift (valueGroupClass K W).ker
      (residueRatio W (σ : L ≃ₐ[K] L) (inertiaGroup_le_decompositionSubgroup K W σ.2))
      (show (valueGroupClass K W).ker ≤ _ from fun _ hz =>
        residueRatio_eq_one_of_mem_ker_valueGroupClass σ.2 hz)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _ valueGroupClass_surjective).symm.toMonoidHom

theorem tameCharacterAux_valueGroupClass (σ : inertiaGroup K W) (z : Lˣ) :
    tameCharacterAux K W σ (valueGroupClass K W z) =
      residueRatio W (σ : L ≃ₐ[K] L) (inertiaGroup_le_decompositionSubgroup K W σ.2) z := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (valueGroupClass_surjective (K := K) (W := W))).symm (valueGroupClass K W z) =
        (z : Lˣ ⧸ (valueGroupClass K W).ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [tameCharacterAux, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk]

variable (K W) in
/-- **The tame character** ([EP, Theorem 5.3.3]). For `L / K` finite, the homomorphism from `G^T` to `Hom(Γ_w / Γ_v, κ_w^×)` sending `σ` to `w(a) Γ_v ↦ (σ(a) / a)‾`. -/
noncomputable def tameCharacter :
    inertiaGroup K W →* ((W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ) where
  toFun := tameCharacterAux K W
  map_one' := by
    refine MonoidHom.ext fun q => ?_
    obtain ⟨z, rfl⟩ := valueGroupClass_surjective q
    rw [tameCharacterAux_valueGroupClass, MonoidHom.one_apply, residueRatio_eq_one_iff,
      Subgroup.coe_one, ratioHom_one]
    exact one_mem _
  map_mul' σ τ := by
    refine MonoidHom.ext fun q => ?_
    obtain ⟨z, rfl⟩ := valueGroupClass_surjective q
    rw [MonoidHom.mul_apply, tameCharacterAux_valueGroupClass, tameCharacterAux_valueGroupClass,
      tameCharacterAux_valueGroupClass]
    exact residueRatio_mul σ.2 τ.2 _ _ _ z

theorem tameCharacter_valueGroupClass (σ : inertiaGroup K W) (z : Lˣ) :
    tameCharacter K W σ (valueGroupClass K W z) =
      residueRatio W (σ : L ≃ₐ[K] L) (inertiaGroup_le_decompositionSubgroup K W σ.2) z :=
  tameCharacterAux_valueGroupClass σ z

/-- **The kernel of the tame character is `G^V`** ([EP, Theorem 5.3.3]). -/
theorem ker_tameCharacter :
    (tameCharacter K W).ker = (ramificationGroup K W).subgroupOf (inertiaGroup K W) := by
  rw [← ker_inertiaCharacter]
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    funext z
    have h1 := DFunLike.congr_fun h (valueGroupClass K W z)
    rw [tameCharacter_valueGroupClass, MonoidHom.one_apply, residueRatio_eq_one_iff] at h1
    rw [inertiaCharacter_apply, Pi.one_apply, QuotientGroup.eq_one_iff]
    exact h1
  · intro h
    refine MonoidHom.ext fun q => ?_
    obtain ⟨z, rfl⟩ := valueGroupClass_surjective q
    have h1 := congrFun h z
    rw [inertiaCharacter_apply, Pi.one_apply, QuotientGroup.eq_one_iff] at h1
    rw [tameCharacter_valueGroupClass, MonoidHom.one_apply, residueRatio_eq_one_iff]
    exact h1

end Character

section Henselian

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {V : ValuationSubring K} {W : ValuationSubring L} (hV : IsHenselian V) (hW : IsExtension V W)
  (p : ℕ) [ExpChar (ResidueField W) p]

include hV hW p

/-- **There are at most `(G^T : G^V)` homomorphisms `Γ_w / Γ_v → κ_w^×`.** Over a henselian field and for `L / K` finite Galois, such a homomorphism is determined by its restriction to `Γ_{K^V} / Γ_v`, since `Γ_w / Γ_{K^V}` is a `p`-group and `κ_w^×` has no elements of order `p`. By Dedekind's bound there are at most `(Γ_{K^V} : Γ_v) = (G^T : G^V)` homomorphisms from `Γ_{K^V} / Γ_v` to `κ_w^×`. -/
theorem natCard_monoidHom_le :
    Nat.card ((W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ) ≤
      (ramificationGroup K W).relIndex (inertiaGroup K W) := by
  set R := valueGroupImage (ramificationField K W) W
  set N := (valueGroupImage K W).subgroupOf R
  have := finite_quotient_valueGroup_of_finiteDimensional (K := K) W (valueGroupImage K W)
    (mem_valueGroupImage W)
  have : Finite ((W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ) :=
    finite_monoidHom_units
  have hidx : N.index = (ramificationGroup K W).relIndex (inertiaGroup K W) :=
    (relIndex_valueGroupImage_inertiaField_eq_one_and hV hW p).2.2.1
  have hidx0 : N.index ≠ 0 := by
    change (valueGroupImage K W).relIndex R ≠ 0
    rw [relIndex_valueGroupImage W]
    exact (ramificationIndex_pos K _).ne'
  have hfin : Finite (R ⧸ N) := Nat.finite_of_card_ne_zero hidx0
  have hle : ∀ f : (W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ,
      N ≤ (f.comp ((QuotientGroup.mk' (valueGroupImage K W)).comp R.subtype)).ker := by
    intro f x hx
    show f ((x : W.ValueGroupˣ) : W.ValueGroupˣ ⧸ valueGroupImage K W) = 1
    rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.1 hx), map_one]
  refine (natCard_le_of_injective_monoidHom (fun f => QuotientGroup.lift N _ (hle f))
    fun f g hfg => ?_).trans_eq (by rw [← Subgroup.index_eq_card, hidx])
  refine MonoidHom.ext fun q => ?_
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k, hk⟩ := isPGroup_valueGroup_quotient_ramificationField (K := K) (W := W) p
    (γ : W.ValueGroupˣ ⧸ R)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
  have h := DFunLike.congr_fun hfg (QuotientGroup.mk (⟨γ ^ p ^ k, hk⟩ : R))
  refine eq_of_pow_expChar_pow_eq p k ?_
  simpa only [QuotientGroup.lift_mk, MonoidHom.comp_apply, Subgroup.coe_subtype,
    QuotientGroup.mk'_apply, QuotientGroup.mk_pow, map_pow] using h

/-- **Theorem 4.5.3(b), the tame character is onto** ([EP, Theorem 5.3.3]). Over a henselian field and for `L / K` finite Galois, every homomorphism `Γ_w / Γ_v → κ_w^×` is `w(a) Γ_v ↦ (σ(a) / a)‾` for some `σ ∈ G^T`. -/
theorem tameCharacter_surjective : Function.Surjective (tameCharacter K W) := by
  have := finite_quotient_valueGroup_of_finiteDimensional (K := K) W (valueGroupImage K W)
    (mem_valueGroupImage W)
  have : Finite ((W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ) :=
    finite_monoidHom_units
  rw [← MonoidHom.range_eq_top]
  refine Subgroup.eq_top_of_le_card _ ?_
  rw [← Subgroup.index_ker, ker_tameCharacter]
  exact natCard_monoidHom_le hV hW p

/-- **Theorem 4.5.3(b), `G^T / G^V ≅ Hom(Γ_w / Γ_v, κ_w^×)`** ([EP, Theorem 5.3.3]). Over a henselian field and for `L / K` finite Galois, the tame character induces an isomorphism from `G^T / G^V` to the group of homomorphisms from `Γ_w / Γ_v` to `κ_w^×`. -/
noncomputable def tameQuotientEquiv [((ramificationGroup K W).subgroupOf (inertiaGroup K W)).Normal] :
    inertiaGroup K W ⧸ (ramificationGroup K W).subgroupOf (inertiaGroup K W) ≃*
      ((W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ) :=
  (QuotientGroup.quotientMulEquivOfEq ker_tameCharacter.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (tameCharacter_surjective hV hW p))

theorem tameQuotientEquiv_mk [((ramificationGroup K W).subgroupOf (inertiaGroup K W)).Normal]
    (σ : inertiaGroup K W) (z : Lˣ) :
    tameQuotientEquiv hV hW p (σ : inertiaGroup K W ⧸ (ramificationGroup K W).subgroupOf
      (inertiaGroup K W)) (valueGroupClass K W z) =
      residueRatio W (σ : L ≃ₐ[K] L) (inertiaGroup_le_decompositionSubgroup K W σ.2) z :=
  tameCharacter_valueGroupClass σ z

/-- **Theorem 4.5.3(b), `Hom(Γ_w / Γ_v, κ_w^×)` has order `(G^T : G^V)`.** -/
theorem natCard_monoidHom :
    Nat.card ((W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ) =
      (ramificationGroup K W).relIndex (inertiaGroup K W) := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
    (tameCharacter_surjective hV hW p)).toEquiv, ← Subgroup.index_eq_card, ker_tameCharacter]
  rfl

/-- **Theorem 4.5.3(b), `Hom(Γ_w / Γ_v, κ_w^×)` has order prime to `p`** ([EP, Theorem 5.3.3]). -/
theorem coprime_natCard_monoidHom :
    (Nat.card ((W.ValueGroupˣ ⧸ valueGroupImage K W) →* (ResidueField W)ˣ)).Coprime p := by
  rw [natCard_monoidHom hV hW p]
  exact coprime_relIndex_ramificationGroup p

end Henselian

end Singularity.Monomialization
