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

/-! ### The values in the setting of Target T2 -/

section Values

variable {p r : ℕ} {k K Ω : Type*} [Field k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}

omit [Field K] in
/-- An element of the lattice `Γ` of the values `g_i` lies in the group generated by the `g_i`. -/
theorem toMul_mem_closure {G : Type*} [CommGroup G] {g : Fin r → Additive G} {b : Additive G}
    (hb : b ∈ lattice g) :
    Additive.toMul b ∈ Subgroup.closure (Set.range fun i => Additive.toMul (g i)) := by
  obtain ⟨e, rfl⟩ := mem_lattice_iff.1 hb
  rw [toMul_sum]
  refine Subgroup.prod_mem _ fun i _ => ?_
  rw [toMul_zsmul]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

omit [Algebra k Ω] [IsScalarTower k K Ω] [IsScalarTower k V K] in
/-- In the setting of Target T2, each value has a power in the group `Γ` of the values `g_i`, with an exponent that is not zero in `k`. -/
theorem exists_pow_mem_closure (hS : IsT2Setting r k K Ω V W) (hM : IsMonomialData p V g x)
    (u : V.ValueGroupˣ) : ∃ d : ℕ, (d : k) ≠ 0 ∧
      u ^ d ∈ Subgroup.closure (Set.range fun i => Additive.toMul (g i)) := by
  obtain ⟨d, hd, hdu⟩ := exists_nsmul_mem_lattice_of_isMonomialData hS hM (Additive.ofMul u)
  refine ⟨d, hd, ?_⟩
  have := toMul_mem_closure hdu
  rwa [toMul_nsmul, toMul_ofMul] at this

omit [CharP k p] [Algebra k V] [IsScalarTower k V K] in
/-- The monomial `x^u` of an element `u` of `Γ` lies in the image of `L_0 = k[x^{±1}]`. -/
theorem monomial_mem_laurentRing (hφ : IsMonomialMap k K V W g x φ) {u : V.ValueGroupˣ}
    (hu : u ∈ Subgroup.closure (Set.range fun i => Additive.toMul (g i))) :
    (φ u : Ω) ∈ (T2ChainM.laurentRing k x).map (IsScalarTower.toAlgHom k K Ω) := by
  set L := (T2ChainM.laurentRing k x).map (IsScalarTower.toAlgHom k K Ω)
  have hmem : ∀ y ∈ T2ChainM.laurentRing k x, algebraMap K Ω y ∈ L := fun y hy =>
    Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
  let T : Subgroup V.ValueGroupˣ :=
    { carrier := {u | (φ u : Ω) ∈ L ∧ (φ u⁻¹ : Ω) ∈ L}
      mul_mem' := fun {u v} hu hv => by
        refine ⟨?_, ?_⟩
        · rw [map_mul, Units.val_mul]
          exact mul_mem hu.1 hv.1
        · rw [mul_inv, map_mul, Units.val_mul]
          exact mul_mem hu.2 hv.2
      one_mem' := by
        refine ⟨?_, ?_⟩
        · rw [map_one, Units.val_one]
          exact one_mem L
        · rw [inv_one, map_one, Units.val_one]
          exact one_mem L
      inv_mem' := fun {u} hu => by
        refine ⟨hu.2, ?_⟩
        rw [inv_inv]
        exact hu.1 }
  have hle : Subgroup.closure (Set.range fun i => Additive.toMul (g i)) ≤ T := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hφ.apply_eq]
      exact hmem _ (Algebra.subset_adjoin (Set.mem_union_left _ ⟨i, rfl⟩))
    · rw [map_inv, Units.val_inv_eq_inv_val, hφ.apply_eq, ← map_inv₀]
      exact hmem _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩))
  exact (hle hu).1

omit [CharP k p] [IsScalarTower k V K] in
/-- The value of `y ∈ K` is `u` if the image of `y` has the value of `x^u`. -/
theorem valuation_eq_of_valuation_algebraMap (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ) {y : K} {u : V.ValueGroupˣ}
    (h : W.valuation (algebraMap K Ω y) = W.valuation (φ u : Ω)) : V.valuation y = u := by
  obtain ⟨b, hb⟩ := V.valuation_surjective (u : V.ValueGroup)
  rw [hφ.valuation_eq u b hb] at h
  rw [(valuation_eq_iff_of_comap_eq hS.comap_eq y b).2 h, hb]

omit [CharP k p] in
/-- In the setting of Target T2, the constants have value at most 1. -/
theorem valuation_algebraMap_le_one (hS : IsT2Setting r k K Ω V W) (e : k) :
    W.valuation (algebraMap k Ω e) ≤ 1 := by
  rcases eq_or_ne e 0 with rfl | he
  · rw [map_zero, map_zero]
    exact zero_le
  · exact (valuation_algebraMap_eq_one hS he).le

omit [CharP k p] in
/-- **The value of a twisted partial sum** (Volume 9, Lemma 5.5.6, fact (γ) of the proof). Let `θ` have the support `(a, c)`, and let `t_i ∈ k` with `t_i = 1` for `i < i_0` and `t_{i_0} ≠ 1`, where `i_0 < J`. Then `v(θ - ∑_{i < J} t_i c_i x^{a_i}) = a_{i_0}`. -/
theorem valuation_sub_twist (hS : IsT2Setting r k K Ω V W) {θ : Ω} {a : ℕ → V.ValueGroupˣ}
    {c : ℕ → k} (hs : IsSupport k W φ θ a c) {J i₀ : ℕ} (t : ℕ → k) (hi₀ : i₀ < J)
    (ht : ∀ i < i₀, t i = 1) (hti₀ : t i₀ ≠ 1) :
    W.valuation (θ - ∑ i ∈ Finset.range J, algebraMap k Ω (c i * t i) * (φ (a i) : Ω)) =
      W.valuation (φ (a i₀) : Ω) := by
  classical
  have hsplit : θ - ∑ i ∈ Finset.range J, algebraMap k Ω (c i * t i) * (φ (a i) : Ω) =
      (θ - ∑ i ∈ Finset.range J, algebraMap k Ω (c i) * (φ (a i) : Ω)) +
        ∑ i ∈ Finset.range J, algebraMap k Ω (c i * (1 - t i)) * (φ (a i) : Ω) := by
    have : ∑ i ∈ Finset.range J, algebraMap k Ω (c i * t i) * (φ (a i) : Ω) =
        ∑ i ∈ Finset.range J, algebraMap k Ω (c i) * (φ (a i) : Ω) -
          ∑ i ∈ Finset.range J, algebraMap k Ω (c i * (1 - t i)) * (φ (a i) : Ω) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_sub, map_one]
      ring
    rw [this]
    ring
  have hterm : W.valuation (algebraMap k Ω (c i₀ * (1 - t i₀)) * (φ (a i₀) : Ω)) =
      W.valuation (φ (a i₀) : Ω) := by
    rw [map_mul, valuation_algebraMap_eq_one hS
      (mul_ne_zero (hs.ne_zero i₀) (sub_ne_zero.2 (Ne.symm hti₀))), one_mul]
  have hpos : W.valuation (φ (a i₀) : Ω) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact Units.ne_zero _
  have hD : W.valuation (∑ i ∈ Finset.range J,
      algebraMap k Ω (c i * (1 - t i)) * (φ (a i) : Ω)) = W.valuation (φ (a i₀) : Ω) := by
    rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_range.2 hi₀), hterm]
    intro i hi
    rw [hterm]
    have hne : i ≠ i₀ := fun h => (Finset.mem_sdiff.1 hi).2 (Finset.mem_singleton.2 h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ht i hlt, sub_self, mul_zero, map_zero, zero_mul, map_zero]
      exact lt_of_le_of_ne zero_le (Ne.symm hpos)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_algebraMap_le_one hS _))
        (hs.strictAnti hgt)
  rw [hsplit, Valuation.map_add_eq_of_lt_right, hD]
  rw [hD, hs.valuation_sub J]
  exact hs.strictAnti hi₀

end Values

/-! ### The key polynomial of a level -/

section KeyPolynomial

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}

/-- **The key polynomial of a level** (Volume 9, Lemma 5.5.6 of the handbook, with Lemma 5.13.8, part 1). Let `w` have the support `(a, c)`, let `J ≥ 0`, and let `H_J` be the group generated by the values `g_i` of `x_i` and the `a_i` with `i < J`. Then there is a monic polynomial `Q` over `L_0 = k[x^{±1}]` of degree `(H_J : Γ)` whose value `v(Q(w))` lies in `a_J H_J`. The polynomial is the norm `∏_χ (Y - χ(b))` of `b = ∑_{i < J} c_i x^{a_i}` over the characters `χ` of `H_J / Γ`, where `χ` acts on the monomial `x^h` by `x^h ↦ χ(h) x^h`. -/
theorem exists_keyPoly (hS : IsT2Setting r k K Ω V W) (hM : IsMonomialData p V g x)
    (hφ : IsMonomialMap k K V W g x φ) {w : K} {a : ℕ → V.ValueGroupˣ} {c : ℕ → k}
    (hs : IsSupport k W φ (algebraMap K Ω w) a c) (J : ℕ) :
    ∃ (Q : K[X]) (γ : V.ValueGroupˣ), Q.Monic ∧ (∀ i, Q.coeff i ∈ T2ChainM.laurentRing k x) ∧
      Q.natDegree = (Subgroup.closure (Set.range fun i => Additive.toMul (g i))).relIndex
        (supportLevel (Set.range fun i => Additive.toMul (g i)) a J) ∧
      (Subgroup.closure (Set.range fun i => Additive.toMul (g i))).relIndex
        (supportLevel (Set.range fun i => Additive.toMul (g i)) a J) ≠ 0 ∧
      V.valuation (Q.eval w) = γ ∧
      ∃ h ∈ supportLevel (Set.range fun i => Additive.toMul (g i)) a J, γ = a J * h := by
  classical
  set Γ := Subgroup.closure (Set.range fun i => Additive.toMul (g i)) with hΓ
  set H := supportLevel (Set.range fun i => Additive.toMul (g i)) a J with hH
  have hΓH : Γ ≤ H := closure_le_supportLevel _ _ _
  set N : Subgroup H := Γ.subgroupOf H with hN
  -- The group `H / Γ` is finite, of order prime to the characteristic.
  have hfgH : Group.FG H := (Group.fg_iff_subgroup_fg H).2 ((Subgroup.fg_iff H).2
    ⟨_, rfl, (Set.finite_range _).union ((Set.finite_Iio J).image a)⟩)
  have hpow : ∀ q : H ⧸ N, ∃ d : ℕ, (d : k) ≠ 0 ∧ q ^ d = 1 := by
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨d, hd, hdΓ⟩ := exists_pow_mem_closure hS hM (h : V.ValueGroupˣ)
    refine ⟨d, hd, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow]
    exact hdΓ
  have : Finite (H ⧸ N) := finite_quotient N fun h => by
    obtain ⟨d, hd, hq⟩ := hpow (QuotientGroup.mk h)
    refine ⟨d, fun h0 => hd (by rw [h0, Nat.cast_zero]), ?_⟩
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  have : NeZero ((Monoid.exponent (H ⧸ N) : ℕ) : k) := neZero_exponent N p hpow
  have hcard : Nat.card (H ⧸ N →* kˣ) = Nat.card (H ⧸ N) :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _
  have hidx : Γ.relIndex H = Nat.card (H ⧸ N) := rfl
  have hidx0 : Γ.relIndex H ≠ 0 := by
    rw [hidx]
    exact Nat.card_pos.ne'
  have : Finite (H ⧸ N →* kˣ) := Nat.finite_of_card_ne_zero (by rw [hcard, ← hidx]; exact hidx0)
  let : Fintype (H ⧸ N →* kˣ) := Fintype.ofFinite _
  -- The element `b`, the evaluation `ε` and the polynomial `P` over `Ω`.
  set b : MonoidAlgebra k H := ∑ i ∈ Finset.range J,
    if h : a i ∈ H then MonoidAlgebra.single (⟨a i, h⟩ : H) (c i) else 0 with hb
  set ε : MonoidAlgebra k H →ₐ[k] Ω :=
    MonoidAlgebra.lift k Ω H ((Units.coeHom Ω).comp (φ.comp H.subtype)) with hε
  set tw : (H ⧸ N →* kˣ) → V.ValueGroupˣ → k := fun χ u =>
    if h : u ∈ H then (χ (QuotientGroup.mk (⟨u, h⟩ : H)) : k) else 1 with htw
  have hεb : ∀ χ, ε (twist N χ b) =
      ∑ i ∈ Finset.range J, algebraMap k Ω (c i * tw χ (a i)) * (φ (a i) : Ω) := by
    intro χ
    rw [hb, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiH : a i ∈ H := mem_supportLevel _ _ (Finset.mem_range.1 hi)
    simp only [htw, hiH, ↓reduceDIte]
    rw [twist_single, hε, MonoidAlgebra.lift_single, Algebra.smul_def]
    rfl
  set P : Polynomial Ω := (normPoly N b).map (ε : MonoidAlgebra k H →+* Ω) with hP
  have hPprod : P = ∏ χ : H ⧸ N →* kˣ, (X - C (ε (twist N χ b))) := by
    simp only [hP, normPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, RingHom.coe_coe]
  have hPmonic : P.Monic := (monic_normPoly N b).map _
  have hPdeg : P.natDegree = Γ.relIndex H := by
    rw [hP, (monic_normPoly N b).natDegree_map, natDegree_normPoly, ← Nat.card_eq_fintype_card,
      hcard, hidx]
  -- The coefficients of `P` lie in the image of `L_0`.
  have hPcoeff : ∀ n, P.coeff n ∈ (T2ChainM.laurentRing k x).map (IsScalarTower.toAlgHom k K Ω) := by
    intro n
    rw [hP, Polynomial.coeff_map, RingHom.coe_coe, hε, MonoidAlgebra.lift_apply]
    refine Subalgebra.sum_mem _ fun h hh => Subalgebra.smul_mem _ ?_ _
    have hhN := mem_of_coeff_normPoly_ne_zero N b (Finsupp.mem_support_iff.1 hh)
    rw [hN, Subgroup.mem_subgroupOf] at hhN
    exact monomial_mem_laurentRing hφ hhN
  -- The polynomial `Q` over `K`.
  obtain ⟨Q, hQmap, hQdeg, hQmonic⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨y, -, hy⟩ := Subalgebra.mem_map.1 (hPcoeff n)
      exact ⟨y, hy⟩) hPmonic
  replace hQmap : Q.map (algebraMap K Ω) = P := hQmap
  have hQcoeff : ∀ i, Q.coeff i ∈ T2ChainM.laurentRing k x := by
    intro i
    have h1 := hPcoeff i
    rw [← hQmap, Polynomial.coeff_map] at h1
    obtain ⟨y, hy, hyeq⟩ := Subalgebra.mem_map.1 h1
    have : y = Q.coeff i := (algebraMap K Ω).injective hyeq
    rwa [← this]
  -- The value of `Q(w)`.
  set θ := algebraMap K Ω w with hθ
  have heval : algebraMap K Ω (Q.eval w) = ∏ χ : H ⧸ N →* kˣ, (θ - ε (twist N χ b)) := by
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hQmap, hPprod, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rfl
  have hone : W.valuation (θ - ε (twist N 1 b)) = W.valuation (φ (a J) : Ω) := by
    rw [hεb, ← hs.valuation_sub J]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [htw, MonoidHom.one_apply, Units.val_one, dite_eq_ite, ite_self, mul_one]
  have hne : ∀ χ : H ⧸ N →* kˣ, χ ≠ 1 →
      ∃ u ∈ H, W.valuation (θ - ε (twist N χ b)) = W.valuation (φ u : Ω) := by
    intro χ hχ
    have hex : ∃ i, i < J ∧ tw χ (a i) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hχ
      let T : Subgroup V.ValueGroupˣ := (χ.comp (QuotientGroup.mk' N)).ker.map H.subtype
      have hHT : H ≤ T := by
        rw [hH, supportLevel, Subgroup.closure_le]
        rintro _ (hu | ⟨i, hi, rfl⟩)
        · refine Subgroup.mem_map.2 ⟨⟨_, hΓH (Subgroup.subset_closure hu)⟩, ?_, rfl⟩
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2
              (Subgroup.subset_closure hu)), map_one]
        · have hiH : a i ∈ H := mem_supportLevel _ _ (Set.mem_Iio.1 hi)
          refine Subgroup.mem_map.2 ⟨⟨a i, hiH⟩, ?_, rfl⟩
          have h1 := hall i (Set.mem_Iio.1 hi)
          simp only [htw, hiH, ↓reduceDIte] at h1
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
          exact Units.val_eq_one.1 h1
      refine MonoidHom.ext fun q => ?_
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨h', hh', hh'eq⟩ := Subgroup.mem_map.1 (hHT h.2)
      have : h' = h := Subtype.ext hh'eq
      subst this
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hh'
      rw [hh', MonoidHom.one_apply]
    refine ⟨a (Nat.find hex), mem_supportLevel _ _ (Nat.find_spec hex).1, ?_⟩
    rw [hεb]
    refine valuation_sub_twist hS hs (fun i => tw χ (a i)) (Nat.find_spec hex).1
      (fun i hi => ?_) (Nat.find_spec hex).2
    have := Nat.find_min hex hi
    push Not at this
    exact this (hi.trans (Nat.find_spec hex).1)
  choose! u hu hvu using hne
  set h₀ : V.ValueGroupˣ := ∏ χ ∈ Finset.univ.erase 1, u χ with hh₀
  have hh₀H : h₀ ∈ H := Subgroup.prod_mem _ fun χ hχ => hu χ (Finset.ne_of_mem_erase hχ)
  have hval : W.valuation (algebraMap K Ω (Q.eval w)) = W.valuation (φ (a J * h₀) : Ω) := by
    rw [heval, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), hone,
      Finset.prod_congr rfl fun χ hχ => hvu χ (Finset.ne_of_mem_erase hχ), map_mul,
      Units.val_mul, map_mul, hh₀, map_prod, Units.coe_prod, map_prod]
  refine ⟨Q, a J * h₀, hQmonic, hQcoeff, hQdeg.trans hPdeg, hidx0,
    valuation_eq_of_valuation_algebraMap hS hφ hval, h₀, hh₀H, rfl⟩

end KeyPolynomial

end T2KeyChain

end Singularity
