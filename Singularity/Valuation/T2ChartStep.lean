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

end T2ChartStep

end Singularity
