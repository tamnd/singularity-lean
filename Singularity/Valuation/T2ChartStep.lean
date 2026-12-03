/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2ChainCharts

/-!
# The step of the charts (hypothesis B12 of Target T2)

This file is a step to Target T2 of the milestone HR2 (issue #580). It works on the named hypothesis `Singularity.T2ChainCharts.ChartStep`, the last open input of the hypothesis B12 (`Singularity.T2Assembly.ChainM`). `ChartStep` is the step from `n` to `n + 1` in the proof of Volume 9, Theorem 5.13.10 of the handbook, with Definition 5.13.9 and Lemmas 5.13.7 and 5.13.8.

This file proves the step from a named hypothesis `MonomialTransform`. This is the Lean form of Lemma 5.13.7 alone. The handbook proves Lemma 5.13.7 with flatness and results of [Mat] that are not in the project. `MonomialTransform` is not proved here.

## The step

The proof follows the steps (a) to (g) of the handbook. Write `v` for the valuation and `Q = Q_n`, `e` for the relative index of `Γ_n` in `Γ_{n+1}`.

1. **(a) The expansion.** Each `f ∈ Z` of degree less than `deg Q_{n+1} = e deg Q` is `∑_j f_j Q^j` with `deg f_j < deg Q` (`exists_digits`). The chart of level `n` is applied to the set of all `f_j` and to a larger set of values.
2. **(b) The dominant term.** The value of `f_j(w) Q(w)^j` is `h_j γ^j` with `h_j ∈ Γ_n`. Because `j < e`, one term has a larger value than all the others (`exists_max_term`).
3. **(c) The lattice.** The lattice lemma gives a basis `W` of the monomials in the parameters `η = (t, z)` of level `n`, a monomial `s = η^ρ` with value in `Γ_n` times `γ^e`, and coordinates in `ℕ` (`exists_lattice`).
4. **(d) The transform.** `MonomialTransform` gives a new ring `A'` with the parameters `z'_q = η^{W_q}` and `t' = s - c`, where `c ∈ k` is the residue of `s`.
5. **(e) The parameter `t'`.** `Q_{n+1}(w)` is a unit times a monomial in `z'` times `t'`. The parameters `(t', z')` are a regular system of parameters of `A'`.
6. **(f) The monomials.** Each `f ∈ Z` is a unit of `A'` times a monomial in `z'`.
7. **(g) The values.** Each element of `S` is a monomial in `v(z')` with exponents in `ℕ`.

## Main results

* `Singularity.T2ChartStep.MonomialTransform`: the named hypothesis (Lemma 5.13.7).
* `Singularity.T2ChartStep.hasRegularCharts_succ`: the step from `n` to `n + 1` from `MonomialTransform`.
* `Singularity.T2ChartStep.chartStep_of_monomialTransform`: `MonomialTransform → ChartStep p r`.
* `Singularity.T2ChartStep.chainM_of_monomialTransform`: `MonomialTransform → ChainM p r`.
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
    refine (Group.fg_iff_subgroup_fg K).mpr ((Subgroup.fg_iff K).mpr
      ⟨Set.range ζ ∪ {a}, ?_, (Set.finite_range ζ).union (Set.finite_singleton a)⟩)
    rw [Subgroup.closure_union, hζ, hK, Subgroup.zpowers_eq_closure]
  have hfin : Module.Finite ℤ M :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr hfgK)
  have htf : Module.IsTorsionFree ℤ M := inferInstance
  have hfree : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  -- The elements `ζ_i` in `M`.
  let ζM : Fin r → M := fun i => Additive.ofMul ⟨ζ i, hHK (hζ ▸ Subgroup.subset_closure (Set.mem_range_self i))⟩
  have htoMul_sum : ∀ c : Fin r → ℤ, ((Additive.toMul (∑ i, c i • ζM i) : K) : G) =
      ∏ i, ζ i ^ c i := fun c => by
    rw [toMul_sum, SubmonoidClass.coe_finsetProd]
    exact Finset.prod_congr rfl fun i _ => by rw [toMul_zsmul, SubgroupClass.coe_zpow]; rfl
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
    have hφ : Function.Injective φ := fun x y hxy => nsmul_right_injective hm hxy
    have hrange : LinearMap.range φ ≤ Submodule.span ℤ (Set.range ζM) := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨h, hh, z, hz, hyz⟩ := Subgroup.mem_sup.mp (Additive.toMul y).2
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      have hmem : ((Additive.toMul y : K) : G) ^ m ∈ H := by
        have hpow : (a ^ j) ^ m = (a ^ m) ^ j := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
        rw [← hyz, mul_pow, hpow]
        exact H.mul_mem (H.pow_mem hh m) (H.zpow_mem ham j)
      rw [← hζ, Subgroup.mem_closure_range_iff_of_fintype] at hmem
      obtain ⟨c, hc⟩ := hmem
      have heq : φ y = ∑ i, c i • ζM i := by
        apply Additive.toMul.injective
        apply Subtype.ext
        rw [htoMul_sum, ← hc]
        change ((Additive.toMul (m • y) : K) : G) = _
        rw [toMul_nsmul, SubmonoidClass.coe_pow]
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
    rw [toMul_sum, SubmonoidClass.coe_finsetProd]
    exact Finset.prod_congr rfl fun i _ => by rw [toMul_zsmul, SubgroupClass.coe_zpow]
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
    exact prod_mem fun i _ => zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _
  · have h : ∑ i, c i • bM i = 0 := by
      apply Additive.toMul.injective
      apply Subtype.ext
      rw [htoMul_sum', hc, toMul_zero, OneMemClass.coe_one]
    exact funext (Fintype.linearIndependent_iff.mp bM.linearIndependent c h)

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
      have h3 : f.natDegree < (N + 1) * Q.natDegree + Q.natDegree := by
        have h2 : (N + 1 + 1) * Q.natDegree = (N + 1) * Q.natDegree + Q.natDegree := by ring
        rw [← h2]
        exact hf
      have hpos : 0 < (N + 1) * Q.natDegree := Nat.mul_pos (Nat.succ_pos N) hQ1
      omega
    have h1 := sum_digit hQ hQ1 N (f /ₘ Q) hdiv
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    simp only [digit_succ, pow_succ]
    conv_lhs => rw [← modByMonic_add_div f Q, h1, Finset.mul_sum]
    rw [add_comm]
    congr 1
    all_goals exact Finset.sum_congr rfl fun j _ => by ring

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

/-- A power with a sum of exponents in `ℤ` is a product of powers. -/
theorem zpow_finset_sum {G : Type*} [CommGroup G] {α : Type*} (a : G) (s : Finset α) (f : α → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]

/-- The Laurent monomial of a product of exponents, for a rectangular matrix. -/
theorem laurentMonomial_vecMul' {x : ι → K} (hx : ∀ i, x i ≠ 0) (n : κ → ℤ) (B : Matrix κ ι ℤ) :
    laurentMonomial x (n ᵥ* B) = laurentMonomial (fun l => laurentMonomial x (B l)) n := by
  have hu : ∀ l, laurentMonomial x (B l) ≠ 0 := fun l => laurentMonomial_ne_zero hx _
  rw [laurentMonomial_eq_units hx, laurentMonomial_eq_units hu]
  congr 1
  have h2 : ∀ l, Units.mk0 (laurentMonomial x (B l)) (hu l) = ∏ i, Units.mk0 (x i) (hx i) ^ B l i :=
    fun l => Units.ext (by rw [Units.val_mk0, laurentMonomial_eq_units hx])
  simp only [h2, Matrix.vecMul, dotProduct, zpow_finset_sum, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- The Laurent monomial of a multiple of an exponent is a power. -/
theorem laurentMonomial_zsmul (x : ι → K) (θ : ℤ) (a : ι → ℤ) :
    laurentMonomial x (θ • a) = laurentMonomial x a ^ θ := by
  rw [laurentMonomial, laurentMonomial, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

/-- **A term of the expansion** (step (e) of the proof of Theorem 5.13.10). With `η = (t, z)`, the term `(U z^b) (u_0 z^β t)^j` is `U u_0^j η^a` with `a = (j, b + jβ)`. -/
theorem term_eq {r : ℕ} {z : Fin r → K} (hz : ∀ i, z i ≠ 0) (t U u0 : K) (b β : Fin r → ℤ)
    (j : ℕ) : (U * ∏ i, z i ^ b i) * (u0 * (∏ i, z i ^ β i) * t) ^ j =
      U * u0 ^ j * laurentMonomial (fun o : Option (Fin r) => o.elim t z)
        (fun o => o.elim (j : ℤ) (fun i => b i + β i * j)) := by
  rw [laurentMonomial, Fintype.prod_option]
  simp only [Option.elim]
  have h1 : ∏ i, z i ^ (b i + β i * (j : ℤ)) = (∏ i, z i ^ b i) * (∏ i, z i ^ β i) ^ j := by
    rw [← zpow_natCast (∏ i, z i ^ β i), ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_add₀ (hz i), zpow_mul]
  rw [h1, zpow_natCast]
  ring

end Monomials

/-! ### The lattice of the exponents (step (c)) -/

section Lattice

variable {K : Type*} [Field K]

/-- Laurent monomials commute with a ring map. -/
theorem map_laurentMonomial' {L : Type*} [Field L] {ι : Type*} [Fintype ι] (f : K →+* L)
    (x : ι → K) (a : ι → ℤ) : f (laurentMonomial x a) = laurentMonomial (fun i => f (x i)) a := by
  simp [laurentMonomial, map_prod, map_zpow₀]

/-- The group `H ⊔ ⟨a h⟩` is `H ⊔ ⟨a⟩` for `h ∈ H`. -/
theorem sup_zpowers_mul {G : Type*} [CommGroup G] (H : Subgroup G) (a : G) {h : G} (hh : h ∈ H) :
    H ⊔ Subgroup.zpowers (a * h) = H ⊔ Subgroup.zpowers a := by
  apply le_antisymm
  · refine sup_le le_sup_left ((Subgroup.zpowers_le).mpr ?_)
    exact mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers a)) (Subgroup.mem_sup_left hh)
  · refine sup_le le_sup_left ((Subgroup.zpowers_le).mpr ?_)
    have h1 : a * h * h⁻¹ ∈ H ⊔ Subgroup.zpowers (a * h) :=
      mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_left (inv_mem hh))
    simpa using h1

/-- Let `e` be the order of `a` modulo `H`. If `x a^i = y a^j` with `x, y ∈ H` and `i, j < e`, then `i = j`. This is the argument of step (b) of the proof of Theorem 5.13.10. -/
theorem eq_of_mul_pow_eq {G : Type*} [CommGroup G] {H : Subgroup G} {a : G} {e : ℕ}
    (he : H.relIndex (H ⊔ Subgroup.zpowers a) = e) {x y : G} (hx : x ∈ H) (hy : y ∈ H)
    {i j : ℕ} (hi : i < e) (hj : j < e) (h : x * a ^ i = y * a ^ j) : i = j := by
  have h2 : a ^ ((i : ℤ) - j) = x⁻¹ * y := by
    rw [zpow_sub, zpow_natCast, zpow_natCast]
    calc a ^ i * (a ^ j)⁻¹ = x⁻¹ * (x * a ^ i) * (a ^ j)⁻¹ := by group
      _ = x⁻¹ * (y * a ^ j) * (a ^ j)⁻¹ := by rw [h]
      _ = x⁻¹ * y := by group
  have hmem : a ^ ((i : ℤ) - j) ∈ H := by
    rw [h2]
    exact mul_mem (inv_mem hx) hy
  rw [zpow_mem_iff, he] at hmem
  have h3 := Int.eq_zero_of_abs_lt_dvd hmem (by rw [abs_lt]; constructor <;> omega)
  omega

/-- Let `e` be the order of `a` modulo `H`. If `x a^i = a^e` with `x ∈ H` and `i < e`, then `i = 0`. -/
theorem eq_zero_of_mul_pow_eq_pow {G : Type*} [CommGroup G] {H : Subgroup G} {a : G} {e : ℕ}
    (he : H.relIndex (H ⊔ Subgroup.zpowers a) = e) {x : G} (hx : x ∈ H) {i : ℕ} (hi : i < e)
    (h : x * a ^ i = a ^ e) : i = 0 := by
  have hae : a ^ (e : ℤ) ∈ H := (zpow_mem_iff H a e).mpr (by rw [he])
  have h2 : a ^ (i : ℤ) = x⁻¹ * a ^ (e : ℤ) := by
    rw [zpow_natCast, zpow_natCast, ← h]
    group
  have hmem : a ^ (i : ℤ) ∈ H := by
    rw [h2]
    exact mul_mem (inv_mem hx) hae
  rw [zpow_mem_iff, he] at hmem
  have h3 := Int.eq_zero_of_abs_lt_dvd hmem (by rw [abs_lt]; constructor <;> omega)
  omega

variable (V : ValuationSubring K)

/-- **The lattice of step (c)** (Volume 9, Theorem 5.13.10, step (c) of the proof). Let `η_0, η_1, ..., η_r` be nonzero, with the values `τ`, where `τ_1, ..., τ_r` is a basis of a group `H`, and `e ≠ 0` is the order of `τ_0` modulo `H`. Let `S'` be a finite set of elements of `Γ = H ⊔ ⟨τ_0⟩` of value at most 1. Then there are exponents `w_1, ..., w_r` and `ρ` with these properties.

* The values `ζ'_q = v(η^{w_q})` are less than 1, and they form a basis of `Γ`.
* The monomial `s = η^ρ` has value 1, and `ρ_0 = e`. Each `a` with `v(η^a) = 1` is a multiple of `ρ`.
* Each monomial is `η^a = z'^{c(a)} s^{θ(a)}`, with `z'_q = η^{w_q}`.
* Each element of `S'` is a monomial in `ζ'` with exponents in `ℕ`, and `c(a) ≥ 0` if `v(η^a) ∈ S'`.

The handbook takes the basis from Lemma 3.48.5. Here the basis comes from `Singularity.MonomialChart.exists_chart`, applied to a basis of `Γ` (`exists_basis_sup`). -/
theorem exists_lattice {r : ℕ} {η : Option (Fin r) → K} (hη : ∀ o, η o ≠ 0)
    {τ : Option (Fin r) → V.ValueGroupˣ} (hτ : ∀ o, V.valuation (η o) = τ o)
    (hind : ∀ b : Fin r → ℤ, ∏ i, τ (some i) ^ b i = 1 → b = 0) {e : ℕ} (he : e ≠ 0)
    (hrel : (Subgroup.closure (Set.range fun i => τ (some i))).relIndex
      (Subgroup.closure (Set.range fun i => τ (some i)) ⊔ Subgroup.zpowers (τ none)) = e)
    (Sv : Finset V.ValueGroupˣ)
    (hSv : ∀ s ∈ Sv, s ∈ Subgroup.closure (Set.range fun i => τ (some i)) ⊔
      Subgroup.zpowers (τ none) ∧ (s : V.ValueGroup) ≤ 1) :
    ∃ (W : Fin r → Option (Fin r) → ℤ) (ρ : Option (Fin r) → ℤ) (ζ' : Fin r → V.ValueGroupˣ)
      (cf : (Option (Fin r) → ℤ) → Fin r → ℤ) (θf : (Option (Fin r) → ℤ) → ℤ),
      (∀ q, V.valuation (laurentMonomial η (W q)) = ζ' q) ∧ (∀ q, (ζ' q : V.ValueGroup) < 1) ∧
      Subgroup.closure (Set.range ζ') = Subgroup.closure (Set.range fun i => τ (some i)) ⊔
        Subgroup.zpowers (τ none) ∧
      (∀ b : Fin r → ℤ, ∏ q, ζ' q ^ b q = 1 → b = 0) ∧
      V.valuation (laurentMonomial η ρ) = 1 ∧ ρ none = e ∧
      (∀ a, V.valuation (laurentMonomial η a) = 1 → ∃ θ : ℤ, a = θ • ρ) ∧
      (∀ a, laurentMonomial η a =
        laurentMonomial (fun q => laurentMonomial η (W q)) (cf a) * laurentMonomial η ρ ^ θf a) ∧
      (∀ s ∈ Sv, ∃ c : Fin r → ℕ, s = ∏ q, ζ' q ^ c q) ∧
      (∀ a, ∀ s ∈ Sv, V.valuation (laurentMonomial η a) = s → ∀ q, 0 ≤ cf a q) := by
  classical
  set H := Subgroup.closure (Set.range fun i => τ (some i)) with hH
  set Γ := H ⊔ Subgroup.zpowers (τ none) with hΓ
  have hvη : ∀ a, V.valuation (laurentMonomial η a) =
      ((∏ o, τ o ^ a o : V.ValueGroupˣ) : V.ValueGroup) := valuation_laurentMonomial_of hτ
  have hHmem : ∀ b : Fin r → ℤ, ∏ i, τ (some i) ^ b i ∈ H := fun b =>
    prod_mem fun i _ => zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _
  -- The kernel of `a ↦ v(η^a)`.
  have hemem : τ none ^ (e : ℤ) ∈ H := (zpow_mem_iff H (τ none) e).mpr (by rw [hrel])
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin r → ℤ, ∏ i, τ (some i) ^ β' i = τ none ^ (e : ℤ) := by
    have h := hemem
    rw [hH, Subgroup.mem_closure_range_iff_of_fintype] at h
    obtain ⟨β', hβ'⟩ := h
    exact ⟨β', hβ'.symm⟩
  set ρ : Option (Fin r) → ℤ := fun o => o.elim (e : ℤ) (fun i => -β' i) with hρ
  have hφρ : ∏ o, τ o ^ ρ o = 1 := by
    rw [Fintype.prod_option]
    simp only [hρ, Option.elim, zpow_neg, Finset.prod_inv_distrib, hβ', mul_inv_cancel]
  have hker : ∀ a : Option (Fin r) → ℤ, ∏ o, τ o ^ a o = 1 → ∃ θ : ℤ, a = θ • ρ := by
    intro a ha
    rw [Fintype.prod_option] at ha
    have hmem : τ none ^ a none ∈ H := by
      rw [eq_inv_of_mul_eq_one_left ha]
      exact inv_mem (hHmem _)
    obtain ⟨θ, hθ⟩ := (zpow_mem_iff H (τ none) (a none)).mp hmem
    rw [hrel] at hθ
    refine ⟨θ, ?_⟩
    have hb : (fun i => a (some i) + β' i * θ) = 0 := hind _ (by
      have h1 : ∏ i, τ (some i) ^ (a (some i) + β' i * θ) =
          (∏ i, τ (some i) ^ a (some i)) * (∏ i, τ (some i) ^ β' i) ^ θ := by
        rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [zpow_add, zpow_mul]
      rw [h1, hβ', ← zpow_mul, ← hθ, mul_comm]
      exact ha)
    funext o
    cases o with
    | none => simp [hρ, hθ, mul_comm]
    | some i =>
      have := congrFun hb i
      simp only [Pi.zero_apply] at this
      simp only [hρ, Pi.smul_apply, Option.elim, smul_eq_mul]
      linarith
  -- A basis of `Γ`.
  have hepow : τ none ^ e ∈ H := by
    have := hemem
    rwa [zpow_natCast] at this
  obtain ⟨b, hbcl, hbind⟩ := exists_basis_sup (H := H) (ζ := fun i => τ (some i)) rfl hind he hepow
  replace hbcl : Subgroup.closure (Set.range b) = Γ := hbcl
  have hbΓ : ∀ q, b q ∈ Γ := fun q => by
    rw [← hbcl]
    exact Subgroup.subset_closure (Set.mem_range_self q)
  have hφsurj : ∀ g ∈ Γ, ∃ a : Option (Fin r) → ℤ, ∏ o, τ o ^ a o = g := by
    intro g hg
    obtain ⟨h, hh, y, hy, rfl⟩ := Subgroup.mem_sup.mp hg
    rw [hH, Subgroup.mem_closure_range_iff_of_fintype] at hh
    obtain ⟨c, rfl⟩ := hh
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine ⟨fun o => o.elim j c, ?_⟩
    rw [Fintype.prod_option]
    simp only [Option.elim]
    rw [mul_comm]
  choose W0 hW0 using fun q => hφsurj (b q) (hbΓ q)
  set y : Fin r → K := fun q => laurentMonomial η (W0 q) with hy
  have hy0 : ∀ q, y q ≠ 0 := fun q => laurentMonomial_ne_zero hη _
  have hvy : ∀ q, V.valuation (y q) = b q := fun q => by rw [hy, hvη, hW0]
  have hindy : ∀ c : Fin r → ℤ, V.valuation (laurentMonomial y c) = 1 → c = 0 := by
    intro c hc
    refine hbind c (Units.ext ?_)
    rw [← valuation_laurentMonomial_of hvy, hc, Units.val_one]
  -- The coordinates in the basis `b`.
  have hbG : ∀ g ∈ Γ, ∃ c : Fin r → ℤ, ∏ q, b q ^ c q = g := fun g hg => by
    rw [← hbcl, Subgroup.mem_closure_range_iff_of_fintype] at hg
    obtain ⟨c, hc⟩ := hg
    exact ⟨c, hc.symm⟩
  choose! bG hbGeq using hbG
  set Eset : Finset (Fin r → ℤ) := Sv.image bG with hEset
  have hEv : ∀ c ∈ Eset, V.valuation (laurentMonomial y c) ≤ 1 := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    rw [valuation_laurentMonomial_of hvy, hbGeq s (hSv s hs).1]
    exact (hSv s hs).2
  obtain ⟨B, C, hBC, hCB, hBv, hEC⟩ := MonomialChart.exists_chart hy0 hindy Eset hEv
  set Wm : Matrix (Fin r) (Option (Fin r)) ℤ := B * Matrix.of W0 with hWm
  set ζ' : Fin r → V.ValueGroupˣ := fun q => ∏ l, b l ^ B q l with hζ'
  have hWy : ∀ n : Fin r → ℤ, laurentMonomial η (n ᵥ* Wm) = laurentMonomial y (n ᵥ* B) := by
    intro n
    rw [hWm, ← Matrix.vecMul_vecMul, laurentMonomial_vecMul' hη]
    rfl
  have hWq : ∀ q, laurentMonomial η (Wm q) = laurentMonomial y (B q) := fun q => by
    have h := hWy (Pi.single q 1)
    rw [Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h
    exact h
  have hvz : ∀ q, V.valuation (laurentMonomial η (Wm q)) = ζ' q := fun q => by
    rw [hWq, valuation_laurentMonomial_of hvy]
  have hζ'b : ∀ n : Fin r → ℤ, ∏ q, ζ' q ^ n q = ∏ l, b l ^ (n ᵥ* B) l := by
    intro n
    apply Units.ext
    rw [← valuation_laurentMonomial_of hvz, ← laurentMonomial_vecMul' hη, hWy,
      valuation_laurentMonomial_of hvy]
  have hCBv : ∀ a : Fin r → ℤ, (a ᵥ* C) ᵥ* B = a := fun a => by
    rw [Matrix.vecMul_vecMul, hCB, Matrix.vecMul_one]
  set cf : (Option (Fin r) → ℤ) → Fin r → ℤ := fun a => bG (∏ o, τ o ^ a o) ᵥ* C with hcf
  have hφcf : ∀ a, ∏ q, ζ' q ^ cf a q = ∏ o, τ o ^ a o := fun a => by
    rw [hζ'b, hcf, hCBv, hbGeq _ (by
      exact prod_mem fun o _ => zpow_mem (by
        cases o with
        | none => exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
        | some i => exact Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_range_self i))) _)]
  have hdec : ∀ a, ∃ θ : ℤ, laurentMonomial η a =
      laurentMonomial (fun q => laurentMonomial η (Wm q)) (cf a) * laurentMonomial η ρ ^ θ := by
    intro a
    obtain ⟨θ, hθ⟩ := hker (a - cf a ᵥ* Wm) (Units.ext (by
      rw [← hvη, laurentMonomial_sub hη, map_div₀, hvη, hWy, valuation_laurentMonomial_of hvy,
        ← hζ'b, hφcf, Units.val_one, div_self (Units.ne_zero _)]))
    refine ⟨θ, ?_⟩
    rw [← laurentMonomial_vecMul' hη, ← laurentMonomial_zsmul, ← laurentMonomial_add hη, ← hθ,
      add_sub_cancel]
  choose θf hθf using hdec
  refine ⟨fun q => Wm q, ρ, ζ', cf, θf, hvz, fun q => ?_, ?_, ?_, ?_, rfl, fun a ha => hker a ?_,
    hθf, ?_, ?_⟩
  · rw [← hvz, hWq]
    exact hBv q
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨q, rfl⟩
      exact prod_mem fun l _ => zpow_mem (hbΓ l) _
    · rw [← hbcl, Subgroup.closure_le]
      rintro _ ⟨l, rfl⟩
      have h0 : C l ᵥ* B = Pi.single l (1 : ℤ) := by
        rw [show C l = Pi.single l 1 ᵥ* C from (Matrix.single_one_vecMul l C).symm,
          Matrix.vecMul_vecMul, hCB, Matrix.vecMul_one]
      have h1 : b l = ∏ q, ζ' q ^ C l q := by
        rw [hζ'b, h0, Fintype.prod_eq_single l fun l' hl' => by
          rw [Pi.single_eq_of_ne hl', zpow_zero], Pi.single_eq_same, zpow_one]
      rw [SetLike.mem_coe, h1]
      exact prod_mem fun q _ => zpow_mem (Subgroup.subset_closure (Set.mem_range_self q)) _
  · intro n hn
    refine MonomialChart.independent_chart hy0 hindy hBC n ?_
    rw [valuation_laurentMonomial_of (fun q => (hWq q) ▸ hvz q), hn, Units.val_one]
  · rw [hvη, hφρ, Units.val_one]
  · exact Units.ext (by rw [← hvη, ha, Units.val_one])
  · intro s hs
    have hnn := hEC _ (Finset.mem_image_of_mem bG hs)
    refine ⟨fun q => ((bG s ᵥ* C) q).toNat, ?_⟩
    have h1 : ∏ q, ζ' q ^ ((bG s ᵥ* C) q).toNat = ∏ q, ζ' q ^ (bG s ᵥ* C) q :=
      Finset.prod_congr rfl fun q _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (hnn q)]
    rw [h1, hζ'b, hCBv, hbGeq s (hSv s hs).1]
  · intro a s hs has q
    have h1 : ∏ o, τ o ^ a o = s := Units.ext (by rw [← hvη, has])
    have h2 := hEC _ (Finset.mem_image_of_mem bG hs) q
    rwa [← h1] at h2

end Lattice

/-! ### States and their parameters -/

section States

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
  {A : Subalgebra k F} {D : Finset A}

/-- A unit of the ring of a state has value 1. -/
theorem _root_.Singularity.IsState.valuation_eq_one_of_isUnit (h : IsState V A D) {u : A}
    (hu : IsUnit u) : V.valuation (u : F) = 1 := by
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  exact T2Transfer.valuation_eq_one_of_mul_eq_one (h.mem u.2) (h.mem u'.2)
    (congrArg Subtype.val hu')

/-- A nonunit of the ring of a state has value less than 1. -/
theorem _root_.Singularity.IsState.valuation_lt_one (h : IsState V A D) {a : A}
    (ha : ¬ IsUnit a) : V.valuation (a : F) < 1 := by
  obtain ⟨_, -, -, -, hdom, -⟩ := h
  exact hdom a ha

/-- The elements of a part of a regular system of parameters lie in the maximal ideal. -/
theorem mem_maximalIdeal_of_isPart {S : Type*} [CommRing S] [IsLocalRing S] {D : Finset S}
    (h : IsPartOfRegularSystemOfParameters D) {x : S} (hx : x ∈ D) :
    x ∈ IsLocalRing.maximalIdeal S := by
  classical
  obtain ⟨s, -, hspan, -⟩ := h
  rw [← hspan]
  exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ hx))

/-- A part of a regular system of parameters with `dim S` elements generates the maximal ideal. -/
theorem span_eq_of_isPart {S : Type*} [CommRing S] [IsLocalRing S] {D : Finset S}
    (h : IsPartOfRegularSystemOfParameters D)
    (hcard : (D.card : WithBot ℕ∞) = ringKrullDim S) :
    Ideal.span (D : Set S) = IsLocalRing.maximalIdeal S := by
  classical
  obtain ⟨s, hdisj, hspan, hcard'⟩ := h
  have h1 : (D ∪ s).card = D.card := by
    have h2 : ((D ∪ s).card : WithBot ℕ∞) = (D.card : WithBot ℕ∞) := hcard'.trans hcard.symm
    exact_mod_cast h2
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [hs, Finset.union_empty] at hspan
  exact hspan

/-- A set of at most `dim S` elements that generates the maximal ideal is a part of a regular system of parameters, with `dim S` elements. -/
theorem isPart_of_span_eq {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {n : ℕ}
    (hdim : ringKrullDim S = n) {D : Finset S}
    (hspan : Ideal.span (D : Set S) = IsLocalRing.maximalIdeal S) (hcard : D.card ≤ n) :
    IsPartOfRegularSystemOfParameters D ∧ D.card = n := by
  classical
  obtain ⟨hdisj, hrsp, hc, -⟩ := isRegularSystemOfParameters_union_of_card_le (S := S)
    (D := n) (t := D) (s := ∅) (le_of_eq hdim.symm) (by rw [Finset.union_empty]; exact hspan)
    (by rw [Finset.card_empty, add_zero]; exact hcard)
  refine ⟨⟨∅, hdisj, hrsp⟩, ?_⟩
  rw [Finset.card_empty, add_zero] at hc
  exact hc

/-- The elements of the set of a state are not units. -/
theorem _root_.Singularity.IsState.not_isUnit (h : IsState V A D) {x : A} (hx : x ∈ D) :
    ¬ IsUnit x := by
  obtain ⟨_, -, -, -, -, hpart⟩ := h
  exact (IsLocalRing.mem_maximalIdeal x).mp (mem_maximalIdeal_of_isPart hpart hx)

/-- A state with `dim A` parameters: the parameters generate the maximal ideal. -/
theorem _root_.Singularity.IsState.span_eq [IsLocalRing A] (h : IsState V A D)
    (hcard : (D.card : WithBot ℕ∞) = ringKrullDim A) :
    Ideal.span (D : Set A) = IsLocalRing.maximalIdeal A := by
  obtain ⟨_, -, -, -, -, hpart⟩ := h
  exact span_eq_of_isPart hpart hcard

/-- **A state from a set of generators.** In a state of dimension `n`, a set `D'` of at most `n` elements that generates the maximal ideal gives a state, and it has `n` elements. -/
theorem _root_.Singularity.IsState.of_span_eq [IsLocalRing A] (h : IsState V A D) {n : ℕ}
    (hdim : ringKrullDim A = n) {D' : Finset A}
    (hspan : Ideal.span (D' : Set A) = IsLocalRing.maximalIdeal A) (hcard : D'.card ≤ n) :
    IsState V A D' ∧ D'.card = n := by
  obtain ⟨hreg, h2, h3, h4, h5, -⟩ := h
  obtain ⟨hpart, hc⟩ := isPart_of_span_eq hdim hspan hcard
  exact ⟨⟨hreg, h2, h3, h4, h5, hpart⟩, hc⟩

/-- Powers with exponents in `ℤ` of an element `y` with `y, y⁻¹ ∈ A` lie in `A`. -/
theorem zpow_mem_of_inv_mem {y : F} (hy : y ∈ A) (hy' : y⁻¹ ∈ A) (n : ℤ) : y ^ n ∈ A := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem hy m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem hy' m

/-- A Laurent monomial with exponents in `ℕ` in elements of `A` is a product in `A`. -/
theorem laurentMonomial_coe_of_nonneg {ι : Type*} [Fintype ι] (z : ι → A) (c : ι → ℤ)
    (hc : ∀ i, 0 ≤ c i) :
    laurentMonomial (fun i => (z i : F)) c = ((∏ i, z i ^ (c i).toNat : A) : F) := by
  rw [laurentMonomial, SubmonoidClass.coe_finsetProd]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [SubmonoidClass.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg (hc i)]

end States

section Ideals

variable {R : Type*} [CommRing R]

/-- If `Ψ - κ y ∈ (Z)` with a unit `κ`, then `(Ψ, Z) = (y, Z)`. -/
theorem span_insert_eq_of_sub_mem {Z : Set R} {Ψ y κ : R} (hκ : IsUnit κ)
    (h : Ψ - κ * y ∈ Ideal.span Z) : Ideal.span (insert Ψ Z) = Ideal.span (insert y Z) := by
  have hZΨ : Ideal.span Z ≤ Ideal.span (insert Ψ Z) := Ideal.span_mono (Set.subset_insert _ _)
  have hZy : Ideal.span Z ≤ Ideal.span (insert y Z) := Ideal.span_mono (Set.subset_insert _ _)
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro a (rfl | ha)
    · have h1 : a = (a - κ * y) + κ * y := by ring
      rw [h1]
      exact Ideal.add_mem _ (hZy h) (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ ha)
  · rw [Ideal.span_le]
    rintro a (rfl | ha)
    · obtain ⟨u, rfl⟩ := hκ
      have h1 : a = (↑u⁻¹ : R) * (Ψ - (Ψ - ↑u * a)) := by
        rw [sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (hZΨ h))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ ha)

/-- A monomial `z^c` with `c ∈ ℕ^r \ {0}` lies in the ideal `(z)`. -/
theorem prod_pow_mem_span {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → R) {c : ι → ℕ}
    (hc : c ≠ 0) : ∏ i, z i ^ c i ∈ Ideal.span (Set.range z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _
    (Nat.pos_of_ne_zero hi))

end Ideals

/-- The residue of an element of `V`: if the residue field of `V` is `k`, then each `y ∈ V` has `v(y - c) < 1` for some `c ∈ k`. -/
theorem exists_valuation_sub_lt_one {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V))) {y : K} (hy : y ∈ V) :
    ∃ c : k, V.valuation (y - algebraMap k K c) < 1 := by
  obtain ⟨c, hc⟩ := hres (IsLocalRing.residue V ⟨y, hy⟩)
  refine ⟨c, ?_⟩
  have h1 : (⟨y, hy⟩ : V) - algebraMap k V c ∈ IsLocalRing.maximalIdeal V := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← hc,
      IsScalarTower.algebraMap_apply k V (IsLocalRing.ResidueField V),
      IsLocalRing.ResidueField.algebraMap_eq, sub_self]
  have h2 := (ValuationSubring.valuation_lt_one_iff V _).mp h1
  have h3 : ((⟨y, hy⟩ - algebraMap k V c : V) : K) = y - algebraMap k K c := by
    rw [IsScalarTower.algebraMap_apply k V K]
    rfl
  rwa [h3] at h2

/-! ### The named hypothesis: Lemma 5.13.7 -/

open scoped Classical in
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

/-! ### The steps of the induction -/

section Helpers

/-- The image of `o ↦ o.elim t z` is `{t} ∪ z(univ)`. -/
theorem image_elim {α : Type*} [DecidableEq α] {r : ℕ} (t : α) (z : Fin r → α) :
    Finset.univ.image (fun o : Option (Fin r) => o.elim t z) = insert t (Finset.univ.image z) := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨o, rfl⟩
    cases o with
    | none => exact Or.inl rfl
    | some l => exact Or.inr ⟨l, rfl⟩
  · rintro (rfl | ⟨l, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some l, rfl⟩

open scoped Classical in
/-- **The expansion in powers of `Q`** (step (a) of the proof of Theorem 5.13.10). If `deg f < e deg Q` and `f ≠ 0`, then `f(w) = ∑_j f_j(w) Q(w)^j` over the `j < e` with `f_j ≠ 0`, and there is such a `j`. -/
theorem exists_digits {K : Type*} [Field K] {Q f : K[X]} (hQ : Q.Monic) (hQ1 : 1 ≤ Q.natDegree)
    {e : ℕ} (he : e ≠ 0) (hf0 : f ≠ 0) (hf : f.natDegree < e * Q.natDegree) (w : K) :
    ((Finset.range e).filter (fun j => digit Q f j ≠ 0)).Nonempty ∧
      f.eval w = ∑ j ∈ (Finset.range e).filter (fun j => digit Q f j ≠ 0),
        (digit Q f j).eval w * Q.eval w ^ j := by
  have he1 : e - 1 + 1 = e := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)
  have h := sum_digit hQ hQ1 (e - 1) f (by rwa [he1])
  rw [he1] at h
  constructor
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [Finset.filter_eq_empty_iff] at h0
    apply hf0
    rw [h]
    exact Finset.sum_eq_zero fun j hj => by rw [not_not.mp (h0 hj), zero_mul]
  · conv_lhs => rw [h]
    rw [eval_finsetSum]
    simp only [eval_mul, eval_pow]
    rw [Finset.sum_filter_of_ne]
    intro j _ hj h0
    rw [h0, eval_zero, zero_mul] at hj
    exact hj rfl

/-- **The dominant term** (step (b) of the proof of Theorem 5.13.10). If the values of the terms are `h_j a^j` with `h_j ∈ H` and `j < e`, where `e` is the order of `a` modulo `H`, then one term has a larger value than the others. -/
theorem exists_max_term {K : Type*} [Field K] {V : ValuationSubring K}
    {H : Subgroup V.ValueGroupˣ} {a : V.ValueGroupˣ} {e : ℕ}
    (he : H.relIndex (H ⊔ Subgroup.zpowers a) = e) {s : Finset ℕ} (hs : s.Nonempty)
    (hse : ∀ j ∈ s, j < e) (T : ℕ → K) (h : ℕ → V.ValueGroupˣ) (hh : ∀ j ∈ s, h j ∈ H)
    (hT : ∀ j ∈ s, V.valuation (T j) = ((h j * a ^ j : V.ValueGroupˣ) : V.ValueGroup)) :
    ∃ j₀ ∈ s, V.valuation (∑ j ∈ s, T j) = V.valuation (T j₀) ∧
      ∀ j ∈ s, j ≠ j₀ → V.valuation (T j) < V.valuation (T j₀) :=
  exists_valuation_sum_eq V hs T fun i hi j hj hij => by
    have h1 : h i * a ^ i = h j * a ^ j := Units.ext (by rw [← hT i hi, ← hT j hj]; exact hij)
    exact eq_of_mul_pow_eq he (hh i hi) (hh j hj) (hse i hi) (hse j hj) h1

/-- If `v(y) = a` and `v(z) = b` lie in `Γ` and `v(y + z) = c` does not, then `b = a` and `c < a`. -/
theorem eq_and_lt_of_not_mem {K : Type*} [Field K] (V : ValuationSubring K)
    {Γ : Subgroup V.ValueGroupˣ} {a b c : V.ValueGroupˣ} {y z : K}
    (hy : V.valuation y = a) (hz : V.valuation z = b) (hc : V.valuation (y + z) = c)
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hcΓ : c ∉ Γ) : b = a ∧ (c : V.ValueGroup) < a := by
  by_cases hab : (b : V.ValueGroup) = a
  · refine ⟨Units.ext hab, lt_of_le_of_ne ?_ fun h => hcΓ (by rw [Units.ext h]; exact ha)⟩
    rw [← hc]
    exact le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq hy) (le_of_eq (hz.trans hab)))
  · exfalso
    have h := Valuation.map_add_of_distinct_val V.valuation (x := y) (y := z)
      (by rw [hy, hz]; exact Ne.symm hab)
    rw [hc, hy, hz] at h
    rcases max_choice (a : V.ValueGroup) b with h' | h' <;> rw [h'] at h
    · exact hcΓ (by rw [Units.ext h]; exact ha)
    · exact hcΓ (by rw [Units.ext h]; exact hb)

/-- A sum `∑ T_j` with `T_j / T_{j₀}` in an ideal `I` for `j ≠ j₀` is `T_{j₀} (1 + F)` with `F ∈ I`. -/
theorem exists_sum_eq_mul_one_add {R E : Type*} [CommRing R] [Field E] [Algebra R E]
    {A : Subalgebra R E} (I : Ideal A) {ι : Type*} [DecidableEq ι] {s : Finset ι} {j₀ : ι}
    (hj₀ : j₀ ∈ s) (T : ι → E) (hT : T j₀ ≠ 0)
    (hm : ∀ j ∈ s, j ≠ j₀ → ∃ m ∈ I, (m : E) = T j / T j₀) :
    ∃ F ∈ I, ∑ j ∈ s, T j = T j₀ * ((1 + F : A) : E) := by
  choose! m hmI hmeq using hm
  refine ⟨∑ j ∈ s.erase j₀, m j, Ideal.sum_mem _ fun j hj =>
    hmI j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj), ?_⟩
  rw [← Finset.add_sum_erase s T hj₀, Subalgebra.coe_add, Subalgebra.coe_one, mul_add, mul_one,
    AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hmeq j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj), mul_div_cancel₀ _ hT]

/-- In a local ring, `1 + m` is a unit for `m` in the maximal ideal. -/
theorem isUnit_one_add_of_mem {S : Type*} [CommRing S] [IsLocalRing S] {m : S}
    (hm : m ∈ IsLocalRing.maximalIdeal S) : IsUnit (1 + m) := by
  by_contra h
  have h1 : 1 + m ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).mpr h
  have h2 := Ideal.sub_mem _ h1 hm
  rw [add_sub_cancel_right] at h2
  exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr h2)

/-- In a state with the residue field `k`, each `a` is a constant plus a nonunit. -/
theorem exists_not_isUnit_sub {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    {E : IntermediateField k K} {A : Subalgebra k E} {D : Finset A}
    (h : IsState (V.comap (algebraMap E K)) A D) (a : A) :
    ∃ c : k, ¬ IsUnit (a - algebraMap k A c) := by
  have ha : ((a : E) : K) ∈ V := ValuationSubring.mem_comap.mp (h.mem a.2)
  obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one hres ha
  refine ⟨c, fun hu => ?_⟩
  have h1 := (valuation_comap_eq_one_iff V (algebraMap E K) _).mp (h.valuation_eq_one_of_isUnit hu)
  have h2 : algebraMap E K ((a - algebraMap k A c : A) : E) =
      ((a : E) : K) - algebraMap k K c := by
    rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, map_sub,
      ← IsScalarTower.algebraMap_apply]
    rfl
  rw [h2] at h1
  rw [h1] at hc
  exact lt_irrefl _ hc

end Helpers


/-! ### The step from `n` to `n + 1` -/

section Step

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {r : ℕ}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {w : K} {Q : ℕ → K[X]}
  {γ : ℕ → V.ValueGroupˣ}

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **The step of the regular charts** (Volume 9, Theorem 5.13.10, the step from `n` to `n + 1` in the proof, steps (a) to (g)). If Lemma 5.13.7 holds (`MonomialTransform`) and the residue field of `V` is `k`, then the full charts of level `n` with the dimension give the full charts of level `n + 1` with the dimension. -/
theorem hasRegularCharts_succ (hT : MonomialTransform.{u})
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    (hQ : IsKeyChain k V g x w Q γ) (n : ℕ) (ih : HasRegularCharts k V g x w Q γ n) :
    HasRegularCharts k V g x w Q γ (n + 1) := by
  intro Z S hZ hS
  -- Step (a): the index `e`, the polynomial `G = Q_{n+1} - Q_n^e` and the digits.
  obtain ⟨e, he⟩ : ∃ e, (chainLevel V g γ n).relIndex (chainLevel V g γ (n + 1)) = e := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ hQ.relIndex_ne_zero n
  have he' : (chainLevel V g γ n).relIndex (chainLevel V g γ n ⊔ Subgroup.zpowers (γ n)) = e := by
    rw [← chainLevel_succ]
    exact he
  have hd1 : 1 ≤ (Q n).natDegree := le_trans (by omega) (hQ.le_natDegree n)
  have hdeg1 : (Q (n + 1)).natDegree = e * (Q n).natDegree := by rw [hQ.natDegree_succ, he]
  have hγmem : γ n ∈ chainLevel V g γ (n + 1) := by
    rw [chainLevel_succ]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hle : chainLevel V g γ n ≤ chainLevel V g γ (n + 1) := by
    rw [chainLevel_succ]
    exact le_sup_left
  obtain ⟨G, hG⟩ : ∃ G, G = Q (n + 1) - Q n ^ e := ⟨_, rfl⟩
  have hG0 : G ≠ 0 := by
    intro h0
    have h1 : Q (n + 1) = Q n ^ e := by rw [hG, sub_eq_zero] at h0; exact h0
    apply hQ.not_mem (n + 1)
    have h2 : γ (n + 1) = γ n ^ e := Units.ext (by
      rw [← hQ.valuation_eq (n + 1), h1, eval_pow, map_pow, hQ.valuation_eq n,
        Units.val_pow_eq_pow_val])
    rw [h2]
    exact pow_mem hγmem e
  have hGdeg : G.natDegree < e * (Q n).natDegree := by
    rw [← hdeg1]
    refine natDegree_lt_natDegree hG0 ?_
    rw [hG]
    refine degree_sub_lt_left ?_ (hQ.monic _).ne_zero ?_
    · rw [degree_eq_natDegree (hQ.monic _).ne_zero,
        degree_eq_natDegree ((hQ.monic n).pow e).ne_zero, hdeg1, (hQ.monic n).natDegree_pow]
    · rw [(hQ.monic _).leadingCoeff, ((hQ.monic n).pow e).leadingCoeff]
  have hQL : ∀ l, Q l ∈ liftsRing (algebraMap (laurentRing k x) K) :=
    fun l => coeff_mem_of_mem_liftsRing.mpr (hQ.coeff_mem l)
  have hGc : ∀ i, G.coeff i ∈ laurentRing k x := by
    rw [← coeff_mem_of_mem_liftsRing, hG]
    exact sub_mem (hQL _) (pow_mem (hQL n) e)
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset K[X], Zs = insert G Z := ⟨_, rfl⟩
  have hGZs : G ∈ Zs := by rw [hZs]; exact Finset.mem_insert_self _ _
  have hZZs : ∀ f ∈ Z, f ∈ Zs := fun f hf => by rw [hZs]; exact Finset.mem_insert_of_mem hf
  have hZs' : ∀ f ∈ Zs, f ≠ 0 ∧ (∀ i, f.coeff i ∈ laurentRing k x) ∧
      f.natDegree < e * (Q n).natDegree := by
    intro f hf
    rw [hZs, Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · exact ⟨hG0, hGc, hGdeg⟩
    · obtain ⟨h1, h2, h3⟩ := hZ f hf
      exact ⟨h1, h2, by rw [← hdeg1]; exact h3⟩
  obtain ⟨sP, hsP⟩ : ∃ sP : K[X] → Finset ℕ,
      sP = fun f => (Finset.range e).filter (fun j => digit (Q n) f j ≠ 0) := ⟨_, rfl⟩
  have hsPmem : ∀ f j, j ∈ sP f ↔ j < e ∧ digit (Q n) f j ≠ 0 := by
    intro f j
    rw [hsP]
    simp
  have hdig : ∀ f ∈ Zs, (sP f).Nonempty ∧
      f.eval w = ∑ j ∈ sP f, (digit (Q n) f j).eval w * (Q n).eval w ^ j := by
    intro f hf
    rw [hsP]
    obtain ⟨h1, -, h3⟩ := hZs' f hf
    exact exists_digits (hQ.monic n) hd1 he0 h1 h3 w
  obtain ⟨Zf, hZf⟩ : ∃ Zf : Finset K[X],
      Zf = Zs.biUnion (fun f => (sP f).image (digit (Q n) f)) := ⟨_, rfl⟩
  have hmemZf : ∀ f ∈ Zs, ∀ j ∈ sP f, digit (Q n) f j ∈ Zf := by
    intro f hf j hj
    rw [hZf]
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ hj⟩
  have hZf' : ∀ q ∈ Zf, q ≠ 0 ∧ (∀ i, q.coeff i ∈ laurentRing k x) ∧
      q.natDegree < (Q n).natDegree := by
    intro q hq
    rw [hZf] at hq
    obtain ⟨f, hf, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨((hsPmem f j).mp hj).2,
      fun i => coeff_digit_mem (hQ.monic n) (hQ.coeff_mem n) (hZs' f hf).2.1 j i,
      natDegree_digit_lt (hQ.monic n) hd1 j f⟩
  -- The chart of level `n` for the digits.
  set E := IntermediateField.adjoin k (insert w (Set.range x))
  obtain ⟨A, z, ζ, t, hc, hdim⟩ : ∃ (A : Subalgebra k E) (z : Fin r → A) (ζ : Fin r → V.ValueGroupˣ)
      (t : A), IsFullChart V E w (chainLevel V g γ n) (Q n) Zf ∅ A z ζ t ∧
        ringKrullDim A = (r + 1 : ℕ) :=
    ih Zf ∅ hZf' (fun s hs => by simp at hs)
  have hch := hc.chart
  have hst := hc.isState
  obtain ⟨u0, β, hu0, hkey⟩ := hc.key
  choose! uh bh huh hbh using hch.monomial
  -- Step (b): the terms of the expansion as monomials in `η = (t, z)`.
  obtain ⟨ηA, hηA⟩ : ∃ ηA : Option (Fin r) → A, ηA = fun o => o.elim t z := ⟨_, rfl⟩
  obtain ⟨ηE, hηE⟩ : ∃ ηE : Option (Fin r) → E, ηE = fun o => o.elim (t : E) (fun i => (z i : E)) :=
    ⟨_, rfl⟩
  obtain ⟨ηK, hηK⟩ : ∃ ηK : Option (Fin r) → K, ηK = fun o => algebraMap E K (ηE o) := ⟨_, rfl⟩
  have hηAE : (fun o => ((ηA o : A) : E)) = ηE := by
    subst hηA hηE
    funext o
    cases o <;> rfl
  have hηAi : ∀ o, ((ηA o : A) : E) = ηE o := fun o => congrFun hηAE o
  have hηKo : ∀ o, ηK o = algebraMap E K (ηE o) := fun o => by subst hηK; rfl
  have hηEn : ηE none = t := by subst hηE; rfl
  have hηEs : ∀ i, ηE (some i) = z i := fun i => by subst hηE; rfl
  have hηmem : ∀ o, ηA o ∈ insert t (Finset.univ.image z) := by
    intro o
    subst hηA
    cases o with
    | none => exact Finset.mem_insert_self _ _
    | some i => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hηE0 : ∀ o, ηE o ≠ 0 := fun o => by
    rw [← hηAi o]
    exact hst.ne_zero (hηmem o)
  have hηK0 : ∀ o, ηK o ≠ 0 := fun o => by
    rw [hηKo]
    exact (_root_.map_ne_zero _).mpr (hηE0 o)
  have hιlm : ∀ a, algebraMap E K (laurentMonomial ηE a) = laurentMonomial ηK a := by
    intro a
    rw [hηK]
    exact map_laurentMonomial' _ _ _
  have hηlt : ∀ o, V.valuation (ηK o) < 1 := by
    intro o
    have h1 := hst.valuation_lt_one (hst.not_isUnit (hηmem o))
    rw [hηAi o] at h1
    rw [hηKo]
    exact (valuation_comap_lt_one_iff V (algebraMap E K) _).mp h1
  have hvU : ∀ u : A, IsUnit u → V.valuation (algebraMap E K (u : E)) = 1 :=
    fun u hu => hch.valuation_unit (u := u) hu
  have ht0 : V.valuation (algebraMap E K (t : E)) ≠ 0 := by
    rw [← hηEn, Valuation.ne_zero_iff]
    exact (_root_.map_ne_zero _).mpr (hηE0 none)
  obtain ⟨τt, hτt⟩ : ∃ τt : V.ValueGroupˣ,
      (τt : V.ValueGroup) = V.valuation (algebraMap E K (t : E)) := ⟨Units.mk0 _ ht0, rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : Option (Fin r) → V.ValueGroupˣ, τ = fun o => o.elim τt ζ :=
    ⟨_, rfl⟩
  have hτn : τ none = τt := by subst hτdef; rfl
  have hτs : ∀ i, τ (some i) = ζ i := fun i => by subst hτdef; rfl
  have hτ : ∀ o, V.valuation (ηK o) = τ o := by
    intro o
    rw [hηKo]
    cases o with
    | none => rw [hτn, hτt, hηEn]
    | some i => rw [hτs, hηEs]; exact hch.valuation_eq i
  have hvlm : ∀ a, V.valuation (laurentMonomial ηK a) =
      ((∏ o, τ o ^ a o : V.ValueGroupˣ) : V.ValueGroup) := valuation_laurentMonomial_of hτ
  have hHmem : ∀ b : Fin r → ℤ, ∏ i, ζ i ^ b i ∈ chainLevel V g γ n := by
    intro b
    rw [← hch.closure_eq]
    exact prod_mem fun i _ => zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _
  have hγn : γ n = (∏ i, ζ i ^ β i) * τt := by
    apply Units.ext
    rw [← hQ.valuation_eq n, ← hkey, map_mul, Valuation.map_mul, hch.valuation_monomial hu0 β,
      Units.val_mul, hτt]
  have hτtγ : τt = γ n * (∏ i, ζ i ^ β i)⁻¹ := by rw [hγn, mul_inv_cancel_comm]
  have hζτ : (fun i => τ (some i)) = ζ := funext hτs
  have hΓ' : chainLevel V g γ n ⊔ Subgroup.zpowers (τ none) = chainLevel V g γ (n + 1) := by
    rw [hτn, hτtγ, sup_zpowers_mul _ _ (inv_mem (hHmem β)), ← chainLevel_succ]
  have hΓ : Subgroup.closure (Set.range fun i => τ (some i)) ⊔ Subgroup.zpowers (τ none) =
      chainLevel V g γ (n + 1) := by
    rw [hζτ, hch.closure_eq, hΓ']
  have hτmem : ∀ o, τ o ∈ chainLevel V g γ (n + 1) := by
    intro o
    rw [← hΓ]
    cases o with
    | none => exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    | some i => exact Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_range_self i))
  -- The exponents and the units of the terms.
  obtain ⟨a', ha'⟩ : ∃ a' : K[X] → ℕ → Option (Fin r) → ℤ,
      a' = fun f j o => o.elim (j : ℤ) (fun i => bh (digit (Q n) f j) i + β i * j) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : K[X] → ℕ → A, U = fun f j => uh (digit (Q n) f j) * u0 ^ j :=
    ⟨_, rfl⟩
  have hUu : ∀ f ∈ Zs, ∀ j ∈ sP f, IsUnit (U f j) := by
    intro f hf j hj
    rw [hU]
    exact (huh _ (hmemZf f hf j hj)).mul (hu0.pow j)
  have hTE : ∀ f ∈ Zs, ∀ j ∈ sP f, (digit (Q n) f j).eval w * (Q n).eval w ^ j =
      algebraMap E K ((U f j : E) * laurentMonomial ηE (a' f j)) := by
    intro f hf j hj
    have h1 := term_eq (fun i => hch.ne_zero i) (t : E) (uh (digit (Q n) f j) : E) (u0 : E)
      (bh (digit (Q n) f j)) β j
    rw [← hbh _ (hmemZf f hf j hj), ← hkey, ← map_pow, ← map_mul, h1]
    subst hηE hU ha'
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
  have hvT : ∀ f ∈ Zs, ∀ j ∈ sP f,
      V.valuation (algebraMap E K ((U f j : E) * laurentMonomial ηE (a' f j))) =
        V.valuation (laurentMonomial ηK (a' f j)) := by
    intro f hf j hj
    rw [map_mul, Valuation.map_mul, hvU _ (hUu f hf j hj), one_mul, hιlm]
  have hvT2 : ∀ f j, V.valuation (laurentMonomial ηK (a' f j)) =
      (((∏ i, ζ i ^ bh (digit (Q n) f j) i) * γ n ^ j : V.ValueGroupˣ) : V.ValueGroup) := by
    intro f j
    rw [hvlm, hγn]
    congr 1
    rw [Fintype.prod_option, hτn]
    simp only [hτs, ha', Option.elim_none, Option.elim_some, zpow_add, zpow_mul, zpow_natCast,
      Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]
    rw [mul_comm ((∏ i, ζ i ^ β i) ^ j)]
    exact mul_left_comm _ _ _
  have hfeval : ∀ f ∈ Zs, f.eval w =
      algebraMap E K (∑ j ∈ sP f, (U f j : E) * laurentMonomial ηE (a' f j)) := by
    intro f hf
    rw [(hdig f hf).2, map_sum]
    exact Finset.sum_congr rfl fun j hj => hTE f hf j hj
  -- The dominant term of each expansion.
  have hmax : ∀ f ∈ Zs, ∃ j₀ ∈ sP f,
      V.valuation (∑ j ∈ sP f, algebraMap E K ((U f j : E) * laurentMonomial ηE (a' f j))) =
        V.valuation (algebraMap E K ((U f j₀ : E) * laurentMonomial ηE (a' f j₀))) ∧
      ∀ j ∈ sP f, j ≠ j₀ →
        V.valuation (algebraMap E K ((U f j : E) * laurentMonomial ηE (a' f j))) <
          V.valuation (algebraMap E K ((U f j₀ : E) * laurentMonomial ηE (a' f j₀))) := by
    intro f hf
    exact exists_max_term he' (hdig f hf).1 (fun j hj => ((hsPmem f j).mp hj).1) _
      (fun j => ∏ i, ζ i ^ bh (digit (Q n) f j) i) (fun j _ => hHmem _)
      (fun j hj => by rw [hvT f hf j hj, hvT2])
  choose! j0 hj0 hj0v hj0lt using hmax
  -- The dominant term of `G` is the term `j = 0`, and `γ_{n+1} < γ_n^e`.
  have hGv := eq_and_lt_of_not_mem V (Γ := chainLevel V g γ (n + 1)) (y := (Q n).eval w ^ e)
    (z := G.eval w) (a := γ n ^ e) (b := (∏ i, ζ i ^ bh (digit (Q n) G (j0 G)) i) * γ n ^ j0 G)
    (c := γ (n + 1)) (by rw [map_pow, hQ.valuation_eq n, Units.val_pow_eq_pow_val])
    (by rw [hfeval G hGZs, map_sum, hj0v G hGZs, hvT G hGZs _ (hj0 G hGZs), hvT2])
    (by rw [← hQ.valuation_eq (n + 1), hG, eval_sub, eval_pow, add_sub_cancel])
    (pow_mem hγmem e) (mul_mem (hle (hHmem _)) (pow_mem hγmem _)) (hQ.not_mem (n + 1))
  obtain ⟨hb', hlt⟩ := hGv
  have hj00 : j0 G = 0 :=
    eq_zero_of_mul_pow_eq_pow he' (hHmem _) ((hsPmem _ _).mp (hj0 G hGZs)).1 hb'
  -- Step (c): the lattice.
  have hvδ : ∀ f ∈ Zs, ∀ j ∈ sP f, j ≠ j0 f →
      V.valuation (laurentMonomial ηK (a' f j - a' f (j0 f))) < 1 := by
    intro f hf j hj hne
    have h1 := hj0lt f hf j hj hne
    rw [hvT f hf j hj, hvT f hf _ (hj0 f hf)] at h1
    rw [laurentMonomial_sub hηK0, map_div₀]
    exact (div_lt_one₀ ((Valuation.pos_iff _).mpr (laurentMonomial_ne_zero hηK0 _))).mpr h1
  obtain ⟨Sv, hSv⟩ : ∃ Sv : Finset V.ValueGroupˣ, Sv = S ∪ Finset.univ.image τ ∪
      Zs.biUnion (fun f => ((sP f).erase (j0 f)).image
        fun j => ∏ o, τ o ^ (a' f j - a' f (j0 f)) o) := ⟨_, rfl⟩
  have hSvS : ∀ s ∈ S, s ∈ Sv := fun s hs => by
    rw [hSv]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
  have hSvτ : ∀ o, τ o ∈ Sv := fun o => by
    rw [hSv]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ o)))
  have hSvδ : ∀ f ∈ Zs, ∀ j ∈ sP f, j ≠ j0 f → ∏ o, τ o ^ (a' f j - a' f (j0 f)) o ∈ Sv := by
    intro f hf j hj hne
    rw [hSv]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, rfl⟩⟩)
  have hSvc : ∀ s ∈ Sv, s ∈ Subgroup.closure (Set.range fun i => τ (some i)) ⊔
      Subgroup.zpowers (τ none) ∧ (s : V.ValueGroup) ≤ 1 := by
    rw [hΓ]
    intro s hs
    rw [hSv] at hs
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_erase] at hs
    rcases hs with (hs | ⟨o, rfl⟩) | ⟨f, hf, j, ⟨hne, hj⟩, rfl⟩
    · exact hS s hs
    · exact ⟨hτmem o, by rw [← hτ o]; exact (hηlt o).le⟩
    · exact ⟨prod_mem fun o _ => zpow_mem (hτmem o) _,
        by rw [← hvlm]; exact (hvδ f hf j hj hne).le⟩
  obtain ⟨W, ρ, ζ', cf, θf, hWv, hζ'lt, hcl', hind', hρv, hρe, hker, hdec, hSnn, hcfnn⟩ :=
    exists_lattice V hηK0 hτ (fun b hb => hch.independent b (by simpa only [hτs] using hb)) he0
      (by rw [hζτ, hch.closure_eq, hΓ']; exact he) Sv hSvc
  -- Step (d): the monomial transform.
  have hρmem : laurentMonomial ηK ρ ∈ V := (ValuationSubring.valuation_le_one_iff V _).mp hρv.le
  obtain ⟨c, hcv⟩ := exists_valuation_sub_lt_one hres hρmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hρv] at hcv
    exact lt_irrefl _ hcv
  have hdecE : ∀ a, laurentMonomial ηE a = laurentMonomial (fun q => laurentMonomial ηE (W q)) (cf a) *
      laurentMonomial ηE ρ ^ θf a := by
    intro a
    apply (algebraMap E K).injective
    rw [map_mul, map_zpow₀, hιlm, hιlm, map_laurentMonomial']
    simp only [hιlm]
    exact hdec a
  have hcf0 : ∀ a, V.valuation (laurentMonomial ηK a) < 1 → cf a ≠ 0 := by
    intro a ha h0
    rw [hdec a, h0, laurentMonomial_zero, one_mul, map_zpow₀, hρv, one_zpow] at ha
    exact lt_irrefl _ ha
  have hcfs : ∀ i q, 0 ≤ cf (Pi.single i 1) q := fun i q =>
    hcfnn (Pi.single i 1) (τ i) (hSvτ i) (by rw [laurentMonomial_single, hτ]) q
  obtain ⟨B, hB⟩ : ∃ B : Option (Fin r) → Fin r → ℕ, B = fun i q => (cf (Pi.single i 1) q).toNat :=
    ⟨_, rfl⟩
  have hBc : ∀ i q, (B i q : ℤ) = cf (Pi.single i 1) q := fun i q => by
    rw [hB]
    exact Int.toNat_of_nonneg (hcfs i q)
  have hηdec : ∀ i, ((ηA i : A) : E) = (∏ q, laurentMonomial (fun o => ((ηA o : A) : E)) (W q) ^ B i q) *
      laurentMonomial (fun o => ((ηA o : A) : E)) ρ ^ θf (Pi.single i 1) := by
    intro i
    rw [hηAE, hηAi i]
    have h := hdecE (Pi.single i 1)
    rw [laurentMonomial_single] at h
    rw [h, laurentMonomial]
    congr 1
    exact Finset.prod_congr rfl fun q _ => by rw [← hBc, zpow_natCast]
  have hB0 : ∀ i, B i ≠ 0 := by
    intro i h0
    apply hcf0 (Pi.single i 1) (by rw [laurentMonomial_single]; exact hηlt i)
    funext q
    have h1 := hBc i q
    rw [h0] at h1
    simp only [Pi.zero_apply, Nat.cast_zero] at h1
    exact h1.symm
  have hinjA : Function.Injective ηA := by
    subst hηA
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩) hc.not_mem
    · exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩) hc.not_mem
    · exact congrArg some (hch.injective h)
  have hstA : IsState (V.comap (algebraMap E K)) A (Finset.univ.image ηA) := by
    rw [hηA, image_elim]
    exact hst
  have hWlt : ∀ q, (V.comap (algebraMap E K)).valuation
      (laurentMonomial (fun o => ((ηA o : A) : E)) (W q)) < 1 := by
    intro q
    rw [hηAE, valuation_comap_lt_one_iff, hιlm, hWv]
    exact hζ'lt q
  have hslt : (V.comap (algebraMap E K)).valuation
      (laurentMonomial (fun o => ((ηA o : A) : E)) ρ - algebraMap k E c) < 1 := by
    rw [hηAE, valuation_comap_lt_one_iff, map_sub, hιlm, ← IsScalarTower.algebraMap_apply]
    exact hcv
  obtain ⟨A', ζA, hAA', hζs, hζn, hst', hinj', hdim', hmaxI⟩ :=
    hT k E (V.comap (algebraMap E K)) A r ηA (by convert hstA) hinjA hdim
      (exists_not_isUnit_sub hres hst) W ρ B (fun i => θf (Pi.single i 1)) c hηdec hB0 hWlt hc0
      hslt
  rw [hηAE] at hζs hζn
  have hst'' : IsState (V.comap (algebraMap E K)) A' (Finset.univ.image ζA) := by convert hst'
  obtain ⟨hreg, -⟩ := id hst''
  have : IsLocalRing A' := hreg.toIsLocalRing
  obtain ⟨I, hI⟩ : ∃ I : Ideal A', I = Ideal.span (Set.range fun q => ζA (some q)) := ⟨_, rfl⟩
  have hspanA' : Ideal.span ((Finset.univ.image ζA : Finset A') : Set A') =
      IsLocalRing.maximalIdeal A' := by
    refine hst''.span_eq ?_
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, hdim']
  have hζmax : ∀ o, ζA o ∈ IsLocalRing.maximalIdeal A' := by
    intro o
    rw [← hspanA']
    exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ o)))
  have hIle : I ≤ IsLocalRing.maximalIdeal A' := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨q, rfl⟩
    exact hζmax _
  have hsA' : laurentMonomial ηE ρ ∈ A' := by
    have h := add_mem (ζA none).2 (A'.algebraMap_mem c)
    rwa [hζn, sub_add_cancel] at h
  have hsv1 : (V.comap (algebraMap E K)).valuation (laurentMonomial ηE ρ) = 1 := by
    rw [valuation_comap_eq_one_iff, hιlm]
    exact hρv
  have hsinv : (laurentMonomial ηE ρ)⁻¹ ∈ A' := hst''.inv_mem hsA' hsv1
  obtain ⟨spw, hspw⟩ : ∃ spw : ℤ → A', ∀ θ, (spw θ : E) = laurentMonomial ηE ρ ^ θ :=
    ⟨fun θ => ⟨_, zpow_mem_of_inv_mem hsA' hsinv θ⟩, fun θ => rfl⟩
  have hspwU : ∀ θ, IsUnit (spw θ) := fun θ =>
    hst''.isUnit_of_valuation_eq_one (by rw [hspw, map_zpow₀, hsv1, one_zpow])
  have hlmz : ∀ a, laurentMonomial ηE a =
      (∏ q, ((ζA (some q) : A') : E) ^ cf a q) * (spw (θf a) : E) := by
    intro a
    rw [hdecE a, hspw, laurentMonomial]
    simp only [hζs]
  have hlmI : ∀ a, ∀ s ∈ Sv, V.valuation (laurentMonomial ηK a) = s → (s : V.ValueGroup) < 1 →
      ∃ m ∈ I, (m : E) = laurentMonomial ηE a := by
    intro a s hs hvs hs1
    have hnn := hcfnn a s hs hvs
    have hne := hcf0 a (hvs ▸ hs1)
    refine ⟨(∏ q, ζA (some q) ^ (cf a q).toNat) * spw (θf a), ?_, ?_⟩
    · rw [hI]
      refine Ideal.mul_mem_right _ _ (prod_pow_mem_span _ fun h => hne (funext fun q => ?_))
      have h1 := congrFun h q
      simp only [Pi.zero_apply, Int.toNat_eq_zero] at h1
      exact le_antisymm h1 (hnn q)
    · rw [hlmz a, Subalgebra.coe_mul, ← laurentMonomial_coe_of_nonneg (fun q => ζA (some q)) (cf a) hnn]
      rfl
  -- Step (e): each `f ∈ Zs` is its dominant term times `1 + F` with `F ∈ I`.
  have hdecomp : ∀ f ∈ Zs, ∃ F ∈ I, f.eval w = algebraMap E K
      ((U f (j0 f) : E) * laurentMonomial ηE (a' f (j0 f)) * ((1 + F : A') : E)) := by
    intro f hf
    have hj0' := hj0 f hf
    have hU0 : (U f (j0 f) : E) ≠ 0 := fun h =>
      (hUu f hf _ hj0').ne_zero (Subtype.ext h)
    have hT0 : (U f (j0 f) : E) * laurentMonomial ηE (a' f (j0 f)) ≠ 0 :=
      mul_ne_zero hU0 (laurentMonomial_ne_zero hηE0 _)
    obtain ⟨v0, hv0⟩ := (hUu f hf _ hj0').exists_right_inv
    have hv0E : (U f (j0 f) : E) * (v0 : E) = 1 := by
      rw [← Subalgebra.coe_mul, hv0, Subalgebra.coe_one]
    obtain ⟨F, hFI, hFeq⟩ := exists_sum_eq_mul_one_add I hj0'
      (fun j => (U f j : E) * laurentMonomial ηE (a' f j)) hT0 (fun j hj hne => by
        obtain ⟨mδ, hmδI, hmδ⟩ := hlmI (a' f j - a' f (j0 f)) _ (hSvδ f hf j hj hne)
          (hvlm _) (by rw [← hvlm]; exact hvδ f hf j hj hne)
        refine ⟨Subalgebra.inclusion hAA' (U f j * v0) * mδ, Ideal.mul_mem_left _ _ hmδI, ?_⟩
        have h1 : laurentMonomial ηE (a' f j) =
            laurentMonomial ηE (a' f j - a' f (j0 f)) * laurentMonomial ηE (a' f (j0 f)) := by
          rw [← laurentMonomial_add hηE0, sub_add_cancel]
        rw [eq_div_iff hT0, Subalgebra.coe_mul, Subalgebra.coe_inclusion, Subalgebra.coe_mul, hmδ,
          h1]
        linear_combination ((U f j : E) * laurentMonomial ηE (a' f j - a' f (j0 f)) *
          laurentMonomial ηE (a' f (j0 f))) * hv0E)
    exact ⟨F, hFI, by rw [hfeval f hf, hFeq]⟩
  -- The key of level `n + 1`.
  obtain ⟨aβ, haβ⟩ : ∃ aβ : Option (Fin r) → ℤ, aβ = fun o => o.elim 1 β := ⟨_, rfl⟩
  have hlmβ : laurentMonomial ηE aβ = (∏ i, (z i : E) ^ β i) * (t : E) := by
    rw [laurentMonomial, Fintype.prod_option, hηEn]
    simp only [haβ, hηEs, Option.elim_none, Option.elim_some, zpow_one]
    ring
  have hvu0e : V.valuation (algebraMap E K ((u0 : E) ^ e)) = 1 := by
    rw [map_pow, Valuation.map_pow, hvU u0 hu0, one_pow]
  have hQe : (Q n).eval w ^ e =
      algebraMap E K ((u0 : E) ^ e * laurentMonomial ηE ((e : ℤ) • aβ)) := by
    rw [← hkey, laurentMonomial_zsmul, hlmβ, ← map_pow, zpow_natCast]
    congr 1
    ring
  have hvG : V.valuation (laurentMonomial ηK (a' G (j0 G))) = ((γ n ^ e : V.ValueGroupˣ) : V.ValueGroup) := by
    rw [hvT2, hb']
  have hvβ : V.valuation (laurentMonomial ηK ((e : ℤ) • aβ)) =
      ((γ n ^ e : V.ValueGroupˣ) : V.ValueGroup) := by
    have h := congrArg V.valuation hQe
    rw [map_pow, hQ.valuation_eq, map_mul, Valuation.map_mul, hvu0e, one_mul, hιlm] at h
    rw [← h, Units.val_pow_eq_pow_val]
  have hρeq : (e : ℤ) • aβ = a' G (j0 G) + ρ := by
    have h1 : V.valuation (laurentMonomial ηK ((e : ℤ) • aβ - a' G (j0 G))) = 1 := by
      rw [laurentMonomial_sub hηK0, map_div₀, hvβ, hvG, div_self (Units.ne_zero _)]
    obtain ⟨θ, hθ⟩ := hker _ h1
    have h2 := congrFun hθ none
    simp only [haβ, ha', hj00, hρe, Pi.sub_apply, Pi.smul_apply, Option.elim_none, smul_eq_mul,
      mul_one, Nat.cast_zero, sub_zero] at h2
    have he0' : (e : ℤ) ≠ 0 := by exact_mod_cast he0
    have hθ1 : θ = 1 := mul_right_cancel₀ he0' (by rw [one_mul]; exact h2.symm)
    rw [hθ1, one_smul] at hθ
    exact eq_add_of_sub_eq' hθ
  have hρE : laurentMonomial ηE ρ = (ζA none : E) + algebraMap k E c := by
    rw [hζn, sub_add_cancel]
  obtain ⟨FG, hFGI, hFG⟩ := hdecomp G hGZs
  have hUG := hUu G hGZs _ (hj0 G hGZs)
  obtain ⟨vG, hvG'⟩ := hUG.exists_right_inv
  have hvGE : (U G (j0 G) : E) * (vG : E) = 1 := by
    rw [← Subalgebra.coe_mul, hvG', Subalgebra.coe_one]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : A', Ψ = Subalgebra.inclusion hAA' (u0 ^ e * vG) *
      (ζA none + algebraMap k A' c) + 1 + FG := ⟨_, rfl⟩
  have hQ1w : (Q (n + 1)).eval w =
      algebraMap E K ((U G (j0 G) : E) * laurentMonomial ηE (a' G (j0 G)) * (Ψ : E)) := by
    have h1 : (Q (n + 1)).eval w = (Q n).eval w ^ e + G.eval w := by
      rw [hG, eval_sub, eval_pow]
      ring
    rw [h1, hQe, hFG, ← map_add, hρeq, laurentMonomial_add hηE0, hρE, hΨ]
    congr 1
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one,
      Subalgebra.coe_inclusion, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    linear_combination (-((u0 : E) ^ e * laurentMonomial ηE (a' G (j0 G)) *
      ((ζA none : E) + algebraMap k E c))) * hvGE
  have hΨlt : V.valuation (algebraMap E K (Ψ : E)) < 1 := by
    have h1 := congrArg V.valuation hQ1w
    rw [hQ.valuation_eq] at h1
    simp only [map_mul] at h1
    rw [hvU _ hUG, one_mul, hιlm, hvG] at h1
    by_contra hge
    rw [not_lt] at hge
    have h2 := mul_le_mul_right hge ((γ n ^ e : V.ValueGroupˣ) : V.ValueGroup)
    rw [mul_one, ← h1] at h2
    exact absurd hlt (not_lt.mpr h2)
  have hΨmax : Ψ ∈ IsLocalRing.maximalIdeal A' := by
    refine (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu => ?_)
    have h1 := hst''.valuation_eq_one_of_isUnit hu
    rw [valuation_comap_eq_one_iff] at h1
    rw [h1] at hΨlt
    exact lt_irrefl _ hΨlt
  obtain ⟨cκ, hcκ⟩ := exists_not_isUnit_sub hres hst (u0 ^ e * vG)
  have hm1 : Subalgebra.inclusion hAA' (u0 ^ e * vG - algebraMap k A cκ) ∈ I := by
    rw [hI]
    exact hmaxI _ hcκ
  have hκU : IsUnit (Subalgebra.inclusion hAA' (u0 ^ e * vG)) :=
    ((hu0.pow e).mul (isUnit_iff_exists_inv.mpr ⟨U G (j0 G), by rw [mul_comm]; exact hvG'⟩)).map
      (Subalgebra.inclusion hAA')
  have hκsplit : Subalgebra.inclusion hAA' (u0 ^ e * vG) =
      Subalgebra.inclusion hAA' (u0 ^ e * vG - algebraMap k A cκ) + algebraMap k A' cκ := by
    rw [map_sub, AlgHom.commutes, sub_add_cancel]
  have hΨid : Ψ - Subalgebra.inclusion hAA' (u0 ^ e * vG) * ζA none =
      algebraMap k A' (cκ * c + 1) +
        (Subalgebra.inclusion hAA' (u0 ^ e * vG - algebraMap k A cκ) * algebraMap k A' c + FG) := by
    rw [hΨ, map_add (algebraMap k A'), map_mul (algebraMap k A'), map_one (algebraMap k A')]
    linear_combination (algebraMap k A' c) * hκsplit
  have hκc : cκ * c + 1 = 0 := by
    by_contra hne
    have h1 : algebraMap k A' (cκ * c + 1) ∈ IsLocalRing.maximalIdeal A' := by
      have h2 : algebraMap k A' (cκ * c + 1) = Ψ - Subalgebra.inclusion hAA' (u0 ^ e * vG) * ζA none -
          (Subalgebra.inclusion hAA' (u0 ^ e * vG - algebraMap k A cκ) * algebraMap k A' c + FG) := by
        rw [hΨid]
        ring
      rw [h2]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ hΨmax (Ideal.mul_mem_left _ _ (hζmax none)))
        (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hIle hm1)) (hIle hFGI))
    exact (IsLocalRing.mem_maximalIdeal _).mp h1 ((IsUnit.mk0 _ hne).map _)
  have hΨsub : Ψ - Subalgebra.inclusion hAA' (u0 ^ e * vG) * ζA none ∈
      Ideal.span (Set.range fun q => ζA (some q)) := by
    rw [hΨid, hκc, map_zero, zero_add, ← hI]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hm1) hFGI
  have hspanΨ : Ideal.span ((insert Ψ (Finset.univ.image fun q => ζA (some q)) : Finset A') :
      Set A') = IsLocalRing.maximalIdeal A' := by
    rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      span_insert_eq_of_sub_mem hκU hΨsub, ← hspanA', Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Option.range_eq]
    rfl
  have hcardle : (insert Ψ (Finset.univ.image fun q => ζA (some q))).card ≤ r + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (by simp)) 1)
  have hfull := hst''.of_span_eq hdim' hspanΨ hcardle
  have hnot : Ψ ∉ Finset.univ.image fun q => ζA (some q) := by
    intro h
    have h1 := hfull.2
    rw [Finset.insert_eq_of_mem h] at h1
    have h2 : (Finset.univ.image fun q => ζA (some q)).card ≤ r :=
      Finset.card_image_le.trans (by simp)
    omega
  -- Step (f): the monomials of level `n + 1`.
  have hmono : ∀ f ∈ Z, ∃ (u : A') (b : Fin r → ℤ), IsUnit u ∧
      algebraMap E K ((u : E) * ∏ q, ((ζA (some q) : A') : E) ^ b q) = f.eval w := by
    intro f hf
    have hfs := hZZs f hf
    obtain ⟨F, hFI, hF⟩ := hdecomp f hfs
    refine ⟨Subalgebra.inclusion hAA' (U f (j0 f)) * spw (θf (a' f (j0 f))) * (1 + F),
      cf (a' f (j0 f)), (((hUu f hfs _ (hj0 f hfs)).map (Subalgebra.inclusion hAA')).mul (hspwU _)).mul
        (isUnit_one_add_of_mem (hIle hFI)), ?_⟩
    rw [hF, hlmz]
    refine congrArg (algebraMap E K) ?_
    simp only [Subalgebra.coe_mul, Subalgebra.coe_inclusion]
    ring
  -- Step (g): the full chart of level `n + 1`.
  refine ⟨A', fun q => ζA (some q), ζ', Ψ, ⟨⟨isState_of_subset hfull.1 (Finset.subset_insert _ _),
    fun q => ?_, hcl'.trans hΓ, hind', hmono, fun s hs => hSnn s (hSvS s hs)⟩, hfull.1, hnot,
    ⟨Subalgebra.inclusion hAA' (U G (j0 G)) * spw (θf (a' G (j0 G))), cf (a' G (j0 G)),
      (hUG.map (Subalgebra.inclusion hAA')).mul (hspwU _), ?_⟩⟩, hdim'⟩
  · show V.valuation (algebraMap E K (ζA (some q) : E)) = ζ' q
    rw [hζs q, hιlm, hWv]
  · rw [hQ1w, hlmz]
    congr 1
    simp only [Subalgebra.coe_mul, Subalgebra.coe_inclusion]
    ring

end Step

/-! ### The step of the charts from Lemma 5.13.7 -/

/-- **The step of the charts from Lemma 5.13.7** (Volume 9, Theorem 5.13.10 of the handbook). The named hypothesis `MonomialTransform` (Lemma 5.13.7) gives the named hypothesis `Singularity.T2ChainCharts.ChartStep`. The proof builds the full charts with the dimension at each level, by induction from `hasRegularCharts_zero` with `hasRegularCharts_succ`. -/
theorem chartStep_of_monomialTransform {p r : ℕ} (hT : MonomialTransform.{u}) :
    ChartStep.{u} p r := by
  intro k K _ _ _ _ _ V _ _ hdata g x w Q γ hM hind hQ n _
  have hall : ∀ n, HasRegularCharts k V g x w Q γ n := by
    intro n
    induction n with
    | zero => exact hasRegularCharts_zero hM hind hQ
    | succ n ih => exact hasRegularCharts_succ hT hdata.residue_surjective hQ n ih
  exact (hall (n + 1)).hasFullCharts

/-- **Hypothesis B12 of Target T2 from Lemma 5.13.7** (Volume 9, Theorems 5.13.10 and 5.13.11 of the handbook). The named hypothesis `MonomialTransform` gives `Singularity.T2Assembly.ChainM p r`. -/
theorem chainM_of_monomialTransform {p r : ℕ} (hT : MonomialTransform.{u}) : ChainM.{u} p r :=
  chainM_of_chartStep (chartStep_of_monomialTransform hT)

end T2ChartStep

end Singularity
