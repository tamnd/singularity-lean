/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2ChainCharts

/-!
# The step of the charts (hypothesis B12 of Target T2)

MODULEDOC
-/

open Polynomial
open scoped Matrix

namespace Singularity

namespace T2ChartStep

open T2Assembly T2ChainM T2ChainCharts

universe u

/-! ### The levels of the chain as groups -/

section Groups

variable {G : Type*} [CommGroup G]

/-- The relative index of `H` in `H ⊔ ⟨a⟩` is the order of the class of `a` modulo `H`. -/
theorem relIndex_sup_zpowers (H : Subgroup G) (a : G) :
    H.relIndex (H ⊔ Subgroup.zpowers a) = orderOf (QuotientGroup.mk a : G ⧸ H) := by
  set K := H ⊔ Subgroup.zpowers a
  set f : K →* G ⧸ H := (QuotientGroup.mk' H).comp K.subtype with hf
  have hker : f.ker = H.subgroupOf K := by
    rw [hf, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    rfl
  have hrange : f.range = Subgroup.zpowers (QuotientGroup.mk a : G ⧸ H) := by
    rw [hf, MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_sup,
      QuotientGroup.map_mk'_self, bot_sup_eq, MonoidHom.map_zpowers]
    rfl
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker, hrange, Nat.card_zpowers]

/-- A power `a^j` lies in `H` if and only if the order of `a` modulo `H` divides `j`. -/
theorem zpow_mem_iff (H : Subgroup G) (a : G) (j : ℤ) :
    a ^ j ∈ H ↔ ((H.relIndex (H ⊔ Subgroup.zpowers a) : ℕ) : ℤ) ∣ j := by
  rw [relIndex_sup_zpowers, orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow,
    QuotientGroup.eq_one_iff]

/-- **A basis of a group of finite index over a free group.** Let `H` be a group with the basis `ζ_1, ..., ζ_r`, inside a torsion free commutative group `G`, and let `a^m ∈ H` with `m ≥ 1`. Then `H ⊔ ⟨a⟩` has a basis with `r` elements. The group `H ⊔ ⟨a⟩` is finitely generated and torsion free, so it is free over `ℤ`. Its rank is `r`, because it contains the `ζ_i`, and its image under `x ↦ x^m` lies in `H`. -/
theorem exists_basis_sup [HasUniqueRoots G] {r : ℕ} {H : Subgroup G} {ζ : Fin r → G}
    (hζ : Subgroup.closure (Set.range ζ) = H) (hind : ∀ b : Fin r → ℤ, ∏ i, ζ i ^ b i = 1 → b = 0)
    {a : G} {m : ℕ} (hm : m ≠ 0) (ham : a ^ m ∈ H) :
    ∃ b : Fin r → G, Subgroup.closure (Set.range b) = H ⊔ Subgroup.zpowers a ∧
      ∀ c : Fin r → ℤ, ∏ i, b i ^ c i = 1 → c = 0 := by
  classical
  set K := H ⊔ Subgroup.zpowers a with hK
  have hHK : H ≤ K := le_sup_left
  -- The module `M`.
  let M := Additive K
  have hfgK : Group.FG K := by
    rw [Group.fg_iff_subgroup_fg]
    refine ⟨(Set.finite_range ζ ∪ Set.finite_singleton a).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, Subgroup.closure_union, hζ, Subgroup.zpowers_eq_closure]
  have hfin : Module.Finite ℤ M :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr hfgK)
  have huniq : HasUniqueDiv M := ⟨fun n hn x y hxy => by
    have h : (Additive.toMul x : G) ^ n = (Additive.toMul y : G) ^ n := by
      have h2 := congrArg (fun z : M => ((Additive.toMul z : K) : G)) hxy
      simpa [toMul_nsmul] using h2
    exact Additive.toMul.injective (Subtype.ext (HasUniqueRoots.pow_left_injective hn h))⟩
  have htf : Module.IsTorsionFree ℤ M := inferInstance
  have hfree : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  -- The elements `ζ_i` in `M`.
  let ζM : Fin r → M := fun i => Additive.ofMul ⟨ζ i, hHK (hζ ▸ Subgroup.subset_closure ⟨i, rfl⟩)⟩
  have htoMul_sum : ∀ c : Fin r → ℤ, ((Additive.toMul (∑ i, c i • ζM i) : K) : G) =
      ∏ i, ζ i ^ c i := fun c => by
    rw [toMul_sum, Subgroup.coe_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [toMul_zsmul, Subgroup.coe_zpow]; rfl
  have hli : LinearIndependent ℤ ζM := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := htoMul_sum c
    rw [hc, toMul_zero, OneMemClass.coe_one] at h
    exact congrFun (hind c h.symm)
  -- The rank of `M` is `r`.
  have hle1 : r ≤ Module.finrank ℤ M := by
    simpa using hli.fintype_card_le_finrank
  have hle2 : Module.finrank ℤ M ≤ r := by
    let φ : M →ₗ[ℤ] M := DistribSMul.toLinearMap ℤ M m
    have hφ : Function.Injective φ :=
      AddSubgroup.distribSMulToLinearMap_injective_of_isTorsionFree hm
    have hrange : LinearMap.range φ ≤ Submodule.span ℤ (Set.range ζM) := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨h, hh, z, hz, hyz⟩ := Subgroup.mem_sup.mp (Additive.toMul y).2
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      have hmem : ((Additive.toMul y : K) : G) ^ m ∈ H := by
        rw [← hyz, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        exact H.mul_mem (H.pow_mem hh m) (H.zpow_mem ham j)
      rw [← hζ, Subgroup.mem_closure_range_iff_of_fintype] at hmem
      obtain ⟨c, hc⟩ := hmem
      have heq : φ y = ∑ i, c i • ζM i := by
        apply Additive.toMul.injective
        apply Subtype.ext
        rw [htoMul_sum, hc]
        change ((Additive.toMul (m • y) : K) : G) = _
        rw [toMul_nsmul, Subgroup.coe_pow]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hfinspan : Module.Finite ℤ (Submodule.span ℤ (Set.range ζM)) :=
      Module.Finite.span_of_finite ℤ (Set.finite_range ζM)
    calc Module.finrank ℤ M = Module.finrank ℤ (LinearMap.range φ) :=
          (LinearMap.finrank_range_of_inj hφ).symm
      _ ≤ Module.finrank ℤ (Submodule.span ℤ (Set.range ζM)) := Submodule.finrank_mono hrange
      _ ≤ Fintype.card (Fin r) := finrank_range_le_card ζM
      _ = r := Fintype.card_fin r
  let bM : Module.Basis (Fin r) ℤ M := Module.finBasisOfFinrankEq ℤ M (le_antisymm hle2 hle1)
  have htoMul_sum' : ∀ c : Fin r → ℤ, ((Additive.toMul (∑ i, c i • bM i) : K) : G) =
      ∏ i, ((Additive.toMul (bM i) : K) : G) ^ c i := fun c => by
    rw [toMul_sum, Subgroup.coe_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [toMul_zsmul, Subgroup.coe_zpow]
  refine ⟨fun i => ((Additive.toMul (bM i) : K) : G), le_antisymm ?_ ?_, fun c hc => ?_⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (Additive.toMul (bM i)).2
  · intro y hy
    have h := bM.sum_repr (Additive.ofMul (⟨y, hy⟩ : K))
    have h2 := congrArg (fun z : M => ((Additive.toMul z : K) : G)) h
    simp only [htoMul_sum'] at h2
    change _ = y at h2
    rw [← h2]
    exact Subgroup.prod_mem _ fun i _ =>
      Subgroup.zpow_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) _
  · have h : ∑ i, c i • bM i = 0 := by
      apply Additive.toMul.injective
      apply Subtype.ext
      rw [htoMul_sum', hc, toMul_zero, OneMemClass.coe_one]
    exact funext fun i => by
      simpa using congrFun ((Fintype.linearIndependent_iff.mp bM.linearIndependent) c h) i

/-- The group `Γ_{l + 1}` is `Γ_l ⊔ ⟨γ_l⟩`. -/
theorem chainLevel_succ {K : Type*} [Field K] {r : ℕ} (V : ValuationSubring K)
    (g : Fin r → Additive V.ValueGroupˣ) (γ : ℕ → V.ValueGroupˣ) (l : ℕ) :
    chainLevel V g γ (l + 1) = chainLevel V g γ l ⊔ Subgroup.zpowers (γ l) := by
  have h : Set.range (fun i => Additive.toMul (g i)) ∪ γ '' Set.Iio (l + 1) =
      (Set.range (fun i => Additive.toMul (g i)) ∪ γ '' Set.Iio l) ∪ {γ l} := by
    ext y
    simp only [Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
        · exact Or.inr rfl
    · rintro ((h | ⟨j, hj, rfl⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, rfl⟩
      · exact Or.inr ⟨l, by omega, rfl⟩
  rw [chainLevel, chainLevel, h, Subgroup.closure_union, Subgroup.zpowers_eq_closure]

end Groups

/-! ### The expansion in powers of a monic polynomial -/

section Digits

variable {R : Type*} [CommRing R]

/-- The digits of `f` in base `Q`: `f = ∑ digit Q f j * Q^j`. -/
noncomputable def digit (Q : R[X]) : R[X] → ℕ → R[X]
  | f, 0 => f %ₘ Q
  | f, j + 1 => digit Q (f /ₘ Q) j

theorem digit_succ (Q f : R[X]) (j : ℕ) : digit Q f (j + 1) = digit Q (f /ₘ Q) j := rfl

/-- **The expansion of `f` in powers of `Q`** (step (a) of the proof of Theorem 5.13.10). If `deg f < (N + 1) deg Q`, then `f = ∑_{j ≤ N} f_j Q^j`. -/
theorem sum_digit [Nontrivial R] {Q : R[X]} (hQ : Q.Monic) (hQ1 : 1 ≤ Q.natDegree) :
    ∀ (N : ℕ) (f : R[X]), f.natDegree < (N + 1) * Q.natDegree →
      f = ∑ j ∈ Finset.range (N + 1), digit Q f j * Q ^ j
  | 0, f, hf => by
    rw [Finset.sum_range_one, pow_zero, mul_one, digit,
      (modByMonic_eq_self_iff hQ).mpr (degree_lt_degree (by omega))]
  | N + 1, f, hf => by
    have hdiv : (f /ₘ Q).natDegree < (N + 1) * Q.natDegree := by
      rw [natDegree_divByMonic f hQ]
      have : (N + 1 + 1) * Q.natDegree = (N + 1) * Q.natDegree + Q.natDegree := by ring
      omega
    have h1 := sum_digit hQ hQ1 N (f /ₘ Q) hdiv
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    simp only [digit_succ, pow_succ]
    conv_lhs => rw [← modByMonic_add_div f hQ, h1, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring

/-- The digits have degree less than `deg Q`. -/
theorem natDegree_digit_lt [Nontrivial R] {Q : R[X]} (hQ : Q.Monic) (hQ1 : 1 ≤ Q.natDegree) :
    ∀ (j : ℕ) (f : R[X]), (digit Q f j).natDegree < Q.natDegree
  | 0, f => natDegree_modByMonic_lt f hQ fun h => by rw [h, natDegree_one] at hQ1; omega
  | j + 1, f => natDegree_digit_lt hQ hQ1 j (f /ₘ Q)

/-- The digits commute with a ring map. -/
theorem map_digit {S : Type*} [CommRing S] (φ : R →+* S) {Q : R[X]} (hQ : Q.Monic) :
    ∀ (j : ℕ) (f : R[X]), (digit Q f j).map φ = digit (Q.map φ) (f.map φ) j
  | 0, f => by rw [digit, digit, map_modByMonic φ hQ]
  | j + 1, f => by rw [digit_succ, digit_succ, map_digit φ hQ j, map_divByMonic φ hQ]

/-- The digits of a polynomial with coefficients in a subalgebra `L` have coefficients in `L`. -/
theorem coeff_digit_mem {k K : Type*} [Field k] [Field K] [Algebra k K] {L : Subalgebra k K}
    {Q f : K[X]} (hQ : Q.Monic) (hQL : ∀ i, Q.coeff i ∈ L) (hfL : ∀ i, f.coeff i ∈ L) (j i : ℕ) :
    (digit Q f j).coeff i ∈ L := by
  have hlift : ∀ g : K[X], (∀ i, g.coeff i ∈ L) → g ∈ lifts (algebraMap L K) := fun g hg =>
    (lifts_iff_coeff_lifts g).mpr fun i => ⟨⟨_, hg i⟩, rfl⟩
  obtain ⟨Q', hQ'map, -, hQ'⟩ := lifts_and_natDegree_eq_and_monic (hlift Q hQL) hQ
  obtain ⟨f', rfl⟩ := (mem_lifts f).mp (hlift f hfL)
  rw [← hQ'map, ← map_digit _ hQ', coeff_map]
  exact (((digit Q' f' j).coeff i : L)).2

/-- The polynomials with coefficients in a subalgebra `L` are closed under the ring operations. -/
theorem coeff_mem_of_mem_liftsRing {k K : Type*} [Field k] [Field K] [Algebra k K]
    {L : Subalgebra k K} {f : K[X]} :
    f ∈ liftsRing (algebraMap L K) ↔ ∀ i, f.coeff i ∈ L := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  exact forall_congr' fun i => ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

end Digits

/-! ### Valuations and Laurent monomials -/

section Monomials

variable {K : Type*} [Field K]

/-- **The strict maximum.** Let the values of the nonzero terms `T_j`, `j ∈ s`, be pairwise different. Then one term `T_{j_0}` has the largest value, the other values are smaller, and the value of the sum is the value of `T_{j_0}`. -/
theorem exists_valuation_sum_eq (V : ValuationSubring K) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) (T : ι → K)
    (hinj : Set.InjOn (fun j => V.valuation (T j)) s) :
    ∃ j₀ ∈ s, V.valuation (∑ j ∈ s, T j) = V.valuation (T j₀) ∧
      ∀ j ∈ s, j ≠ j₀ → V.valuation (T j) < V.valuation (T j₀) := by
  obtain ⟨j₀, hj₀, hmax⟩ := s.exists_max_image (fun j => V.valuation (T j)) hs
  have hlt : ∀ j ∈ s, j ≠ j₀ → V.valuation (T j) < V.valuation (T j₀) := fun j hj hne =>
    lt_of_le_of_ne (hmax j hj) fun h => hne (hinj hj hj₀ h)
  refine ⟨j₀, hj₀, Valuation.map_sum_eq_of_lt _ hj₀ fun j hj => ?_, hlt⟩
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
  exact hlt j hj.1 hj.2

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Laurent monomial of a product of exponents, for a rectangular matrix. -/
theorem laurentMonomial_vecMul' {x : ι → K} (hx : ∀ i, x i ≠ 0) (n : κ → ℤ) (B : Matrix κ ι ℤ) :
    laurentMonomial x (n ᵥ* B) = laurentMonomial (fun l => laurentMonomial x (B l)) n := by
  have hu : ∀ l, laurentMonomial x (B l) ≠ 0 := fun l => laurentMonomial_ne_zero hx _
  rw [laurentMonomial_eq_units hx, laurentMonomial_eq_units hu]
  congr 1
  have h2 : ∀ l, Units.mk0 (laurentMonomial x (B l)) (hu l) = ∏ i, Units.mk0 (x i) (hx i) ^ B l i :=
    fun l => Units.ext (by rw [Units.val_mk0, laurentMonomial_eq_units hx])
  simp only [h2, Matrix.vecMul, dotProduct, units_zpow_sum, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- The Laurent monomial of a multiple of an exponent is a power. -/
theorem laurentMonomial_zsmul (x : ι → K) (θ : ℤ) (a : ι → ℤ) :
    laurentMonomial x (θ • a) = laurentMonomial x a ^ θ := by
  rw [laurentMonomial, laurentMonomial, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

end Monomials

/-! ### The named hypothesis: Lemma 5.13.7 -/

/-- **A monomial transform of a regular local ring** (Volume 9, Lemma 5.13.7 of the handbook). Let `A ⊆ F` be a regular local ring of dimension `m + 1`, essentially of finite type over `k`, with the residue field `k` and the fraction field `F`, dominated by `V`, with the regular system of parameters `η_0, η_1, ..., η_m` (the index `none` is `η_0`). Let `z'_q = η^{W_q}` and `s = η^ρ` be Laurent monomials, with `η_i = z'^{B_i} s^{θ_i}` and `B_i ∈ ℕ^m \ {0}`. Let `v(z'_q) < 1`, `c ∈ k^×` and `v(s - c) < 1`. Then there is a regular local ring `A' ⊇ A` of dimension `m + 1`, with the same properties, with the regular system of parameters `z'_1, ..., z'_m, s - c`, and with `m_A A' ⊆ (z') A'`.

The handbook asks that `W_1, ..., W_m, ρ` is a basis of `ℤ^{m + 1}`. This follows from `η_i = z'^{B_i} s^{θ_i}`, because the `η_i` are algebraically independent. The handbook proves the lemma with flatness, with [Mat, Theorems 14.4, 15.1, 17.8, 23.1 and 23.7]. These results are not in the project. This is a named hypothesis: it is not proved here. -/
def MonomialTransform : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (V : ValuationSubring F)
    (A : Subalgebra k F) (m : ℕ) (η : Option (Fin m) → A),
    IsState V A (Finset.univ.image η) → Function.Injective η → ringKrullDim A = (m + 1 : ℕ) →
    (∀ a : A, ∃ c : k, ¬ IsUnit (a - algebraMap k A c)) →
    ∀ (W : Fin m → Option (Fin m) → ℤ) (ρ : Option (Fin m) → ℤ) (B : Option (Fin m) → Fin m → ℕ)
      (θ : Option (Fin m) → ℤ) (c : k),
      (∀ i, (η i : F) = (∏ q, laurentMonomial (fun o => (η o : F)) (W q) ^ B i q) *
        laurentMonomial (fun o => (η o : F)) ρ ^ θ i) →
      (∀ i, B i ≠ 0) → (∀ q, V.valuation (laurentMonomial (fun o => (η o : F)) (W q)) < 1) →
      c ≠ 0 → V.valuation (laurentMonomial (fun o => (η o : F)) ρ - algebraMap k F c) < 1 →
      ∃ (A' : Subalgebra k F) (ζ : Option (Fin m) → A') (hAA' : A ≤ A'),
        (∀ q, (ζ (some q) : F) = laurentMonomial (fun o => (η o : F)) (W q)) ∧
        (ζ none : F) = laurentMonomial (fun o => (η o : F)) ρ - algebraMap k F c ∧
        IsState V A' (Finset.univ.image ζ) ∧ Function.Injective ζ ∧
        ringKrullDim A' = (m + 1 : ℕ) ∧
        ∀ a : A, ¬ IsUnit a →
          Subalgebra.inclusion hAA' a ∈ Ideal.span (Set.range fun q => ζ (some q))

end T2ChartStep

end Singularity
