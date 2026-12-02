/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2ChainM
import Singularity.Valuation.T2RationalSubfield
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.Nth

/-!
# The chain of key polynomials from the support

DOC

-/

open Polynomial

namespace Singularity

open T2Assembly T2Transfer UnionBase T2RationalSubfield T1DescentAssembly

namespace T2KeyChain

universe u

/-! ### The twists of a group algebra -/

section Twist

variable {k : Type*} [Field k] {H : Type*} [CommGroup H] (N : Subgroup H)

/-- The twist of the group algebra `k[H]` by a character `χ` of `H / N`: it sends `h` to `χ(h) h`. -/
noncomputable def twist (χ : H ⧸ N →* kˣ) : MonoidAlgebra k H →ₐ[k] MonoidAlgebra k H :=
  MonoidAlgebra.lift k (MonoidAlgebra k H) H
    { toFun := fun h => MonoidAlgebra.single h ((χ (QuotientGroup.mk h) : kˣ) : k)
      map_one' := by
        rw [QuotientGroup.mk_one, map_one, Units.val_one]
        rfl
      map_mul' := fun h h' => by
        rw [MonoidAlgebra.single_mul_single, QuotientGroup.mk_mul, map_mul, Units.val_mul] }

theorem twist_single (χ : H ⧸ N →* kˣ) (h : H) (b : k) :
    twist N χ (MonoidAlgebra.single h b) =
      MonoidAlgebra.single h (b * (χ (QuotientGroup.mk h) : k)) := by
  rw [twist, MonoidAlgebra.lift_single]
  exact MonoidAlgebra.smul_single' _ _ _

theorem coeff_twist (χ : H ⧸ N →* kˣ) (q : MonoidAlgebra k H) (h : H) :
    (twist N χ q).coeff h = (χ (QuotientGroup.mk h) : k) * q.coeff h := by
  classical
  induction q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add q q' hq hq' => rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hq, hq', mul_add]
  | single h' b =>
    rw [twist_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hh
    · subst hh
      ring
    · ring

theorem twist_twist (ψ χ : H ⧸ N →* kˣ) (q : MonoidAlgebra k H) :
    twist N ψ (twist N χ q) = twist N (ψ * χ) q := by
  ext h
  rw [coeff_twist, coeff_twist, coeff_twist, MonoidHom.mul_apply, Units.val_mul]
  ring

variable [Fintype (H ⧸ N →* kˣ)]

/-- The norm `∏_χ (X - χ(b))` of an element `b` of `k[H]` over the characters of `H / N`. -/
noncomputable def normPoly (b : MonoidAlgebra k H) : (MonoidAlgebra k H)[X] :=
  ∏ χ : H ⧸ N →* kˣ, (X - C (twist N χ b))

theorem map_twist_normPoly (ψ : H ⧸ N →* kˣ) (b : MonoidAlgebra k H) :
    (normPoly N b).map (twist N ψ : MonoidAlgebra k H →+* MonoidAlgebra k H) = normPoly N b := by
  simp only [normPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, RingHom.coe_coe, twist_twist]
  exact Fintype.prod_equiv (Equiv.mulLeft ψ) _ _ fun _ => rfl

theorem monic_normPoly (b : MonoidAlgebra k H) : (normPoly N b).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_normPoly (b : MonoidAlgebra k H) :
    (normPoly N b).natDegree = Fintype.card (H ⧸ N →* kˣ) := by
  rw [normPoly, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ]

variable [Finite (H ⧸ N)] [HasEnoughRootsOfUnity k (Monoid.exponent (H ⧸ N))]

/-- The coefficients of the norm are supported on `N`: they are fixed by each twist, and the characters of `H / N` separate its points. -/
theorem mem_of_coeff_normPoly_ne_zero (b : MonoidAlgebra k H) {n : ℕ} {h : H}
    (hne : ((normPoly N b).coeff n).coeff h ≠ 0) : h ∈ N := by
  by_contra hn
  have h1 : (QuotientGroup.mk h : H ⧸ N) ≠ 1 := by rwa [Ne, QuotientGroup.eq_one_iff]
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (H ⧸ N) k h1
  have h2 := congrArg (fun P : (MonoidAlgebra k H)[X] => (P.coeff n).coeff h)
    (map_twist_normPoly N ψ b)
  simp only [Polynomial.coeff_map, RingHom.coe_coe, coeff_twist] at h2
  have h3 : (ψ (QuotientGroup.mk h) : k) = 1 := by
    have := mul_right_cancel₀ hne (h2.trans (one_mul _).symm)
    exact this
  exact hψ (Units.val_eq_one.mp h3)

end Twist

/-! ### Finite quotients of order prime to the characteristic -/

section Quotient

variable {H : Type*} [CommGroup H] (N : Subgroup H)

/-- A finitely generated commutative group modulo a subgroup is finite if each element has a power in the subgroup. -/
theorem finite_quotient [Group.FG H] (hT : ∀ h : H, ∃ d : ℕ, d ≠ 0 ∧ h ^ d ∈ N) :
    Finite (H ⧸ N) := by
  have hfg : Group.FG (H ⧸ N) := Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
  have : Module.Finite ℤ (Additive (H ⧸ N)) :=
    Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 hfg)
  have hfin := Module.finite_of_fg_torsion (Additive (H ⧸ N)) (by
    intro y
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain ⟨d, hd, hdN⟩ := hT q
    refine ⟨⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hd)⟩, ?_⟩
    change ((d : ℤ) • y) = 0
    apply Additive.toMul.injective
    rw [toMul_zsmul, toMul_zero, ← hq, zpow_natCast, ← QuotientGroup.mk_pow,
      QuotientGroup.eq_one_iff]
    exact hdN)
  exact Finite.of_equiv _ Additive.toMul

variable {k : Type*} [Field k]

/-- The exponent of a finite group is not zero in `k` if each element is killed by a number that is not zero in `k`. -/
theorem neZero_exponent (p : ℕ) [CharP k p] [Finite (H ⧸ N)]
    (hT : ∀ q : H ⧸ N, ∃ d : ℕ, (d : k) ≠ 0 ∧ q ^ d = 1) :
    NeZero ((Monoid.exponent (H ⧸ N) : ℕ) : k) := by
  refine ⟨fun h0 => ?_⟩
  have hdvd : p ∣ Monoid.exponent (H ⧸ N) := (CharP.cast_eq_zero_iff k p _).1 h0
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · have := Fact.mk hp
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' p
      (hdvd.trans Group.exponent_dvd_nat_card)
    obtain ⟨d, hd, hqd⟩ := hT q
    exact hd ((CharP.cast_eq_zero_iff k p d).2 (hq ▸ orderOf_dvd_of_pow_eq_one hqd))
  · exact Monoid.exponent_ne_zero_of_finite (Nat.eq_zero_of_zero_dvd hdvd)

end Quotient

/-! ### The groups of the first values of the support -/

section Levels

variable {G : Type*} [CommGroup G] (S : Set G) (a : ℕ → G)

/-- The group `H_J` generated by `S` and the values `a_i` with `i < J`. -/
def supportLevel (J : ℕ) : Subgroup G :=
  Subgroup.closure (S ∪ a '' Set.Iio J)

theorem supportLevel_mono : Monotone (supportLevel S a) := fun _ _ h =>
  Subgroup.closure_mono (Set.union_subset_union_right _
    (Set.image_mono (Set.Iio_subset_Iio h)))

theorem closure_le_supportLevel (J : ℕ) : Subgroup.closure S ≤ supportLevel S a J :=
  Subgroup.closure_mono Set.subset_union_left

theorem mem_supportLevel {i J : ℕ} (h : i < J) : a i ∈ supportLevel S a J :=
  Subgroup.subset_closure (Set.mem_union_right _ ⟨i, Set.mem_Iio.2 h, rfl⟩)

theorem supportLevel_zero : supportLevel S a 0 = Subgroup.closure S := by
  simp [supportLevel]

theorem supportLevel_succ_le {J : ℕ} (h : a J ∈ supportLevel S a J) :
    supportLevel S a (J + 1) ≤ supportLevel S a J := by
  rw [supportLevel, Subgroup.closure_le]
  rintro _ (hs | ⟨i, hi, rfl⟩)
  · exact Subgroup.subset_closure (Set.mem_union_left _ hs)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Set.mem_Iio.1 hi) with hi | rfl
    · exact mem_supportLevel S a hi
    · exact h

/-- Between two jumps the group does not change. -/
theorem supportLevel_eq {J J' : ℕ} (hJ : J ≤ J')
    (h : ∀ i, J ≤ i → i < J' → a i ∈ supportLevel S a i) :
    supportLevel S a J' = supportLevel S a J := by
  induction J', hJ using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have ih' := ih fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2)
    refine le_antisymm ?_ (ih' ▸ supportLevel_mono S a (Nat.le_succ n))
    rw [← ih']
    exact supportLevel_succ_le S a (h n hn (Nat.lt_succ_self n))

/-- The jumps `J` with `a_J ∉ H_J`. -/
def IsJump (J : ℕ) : Prop := a J ∉ supportLevel S a J

/-- If the group is not finitely generated, there are infinitely many jumps. -/
theorem infinite_isJump (hS : S.Finite) (htop : Subgroup.closure (S ∪ Set.range a) = ⊤)
    (hfg : ¬ Group.FG G) : (Set.ofPred (IsJump S a)).Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hconst : ∀ n, M + 1 ≤ n → supportLevel S a n = supportLevel S a (M + 1) := fun n hn =>
    supportLevel_eq S a hn fun i hi _ => by
      by_contra hj
      have := hM (show i ∈ Set.ofPred (IsJump S a) from hj)
      omega
  apply hfg
  refine Group.fg_iff.2 ⟨S ∪ a '' Set.Iio (M + 1), eq_top_iff.2 ?_,
    hS.union ((Set.finite_Iio _).image a)⟩
  rw [← htop, Subgroup.closure_le]
  rintro _ (hs | ⟨i, rfl⟩)
  · exact Subgroup.subset_closure (Set.mem_union_left _ hs)
  · have h1 := mem_supportLevel S a (Nat.lt_succ_self i)
    have h2 := supportLevel_mono S a (le_max_left (i + 1) (M + 1)) h1
    rw [hconst _ (le_max_right _ _)] at h2
    exact h2

variable {S a}

/-- The first jump gives the group generated by `S`. -/
theorem supportLevel_nth_zero :
    supportLevel S a (Nat.nth (IsJump S a) 0) = Subgroup.closure S := by
  rw [← supportLevel_zero S a]
  refine supportLevel_eq S a (Nat.zero_le _) fun i _ hi => ?_
  by_contra hj
  have h1 : Nat.nth (IsJump S a) 0 ≤ i := by
    rw [Nat.nth_zero]
    exact Nat.sInf_le hj
  omega

/-- The group at the next jump is the group after the last jump. -/
theorem supportLevel_nth_succ (hinf : (Set.ofPred (IsJump S a)).Infinite) (l : ℕ) :
    supportLevel S a (Nat.nth (IsJump S a) (l + 1)) =
      supportLevel S a (Nat.nth (IsJump S a) l + 1) := by
  refine supportLevel_eq S a (Nat.nth_strictMono hinf (Nat.lt_succ_self l)) fun i hi hi' => ?_
  by_contra hj
  have := Nat.le_nth_of_lt_nth_succ hi' hj
  omega

end Levels

end T2KeyChain

end Singularity
