/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Transfer
import Singularity.Valuation.T2FiniteChainM
import Singularity.Valuation.RegularCenterTowers

/-!
# The chain of the support gives the property M (hypothesis B12 of Target T2)

This file is a step to Target T2 of the milestone HR2 (issue #580). It reduces the hypothesis `Singularity.T2Assembly.ChainM` (field `chainM` of `Singularity.T2Assembly.T2Hypotheses`, item B12) to two smaller named hypotheses. This is Volume 9, Lemma 5.5.6, Proposition 5.5.8 and Corollary 5.9.4, part 2 of the handbook, in the form of Theorem 5.13.11, part 3. Let the value group `G` not be finitely generated, let `w, x_1, ..., x_r` be algebraically independent over `k`, and let the support of `w` generate `G` with the values of `x`. Then the field `E' = k(x, w)` has the property M and local uniformization for the restriction of `V`.

The file also proves Lemma 3.45.6 of the handbook: the property M gives local uniformization (`hasLocalUniformization_of_hasPropertyM`). Before this file, the library had no relation in Lean between `Singularity.HasPropertyM` and `Singularity.HasLocalUniformization`.

## The proof

Write `v` for the valuation and `L_0 = k[x_1^{±1}, ..., x_r^{±1}]`.

1. **The chain** (Lemma 5.5.6 with Lemma 5.13.8, part 1). The support of `w` gives monic polynomials `Q_1, Q_2, ...` in `L_0[y]` with the values `γ_l = v(Q_l(w))`. Put `Γ_l = Γ_{l - 1} + ℤγ_l`, with `Γ_0` the group of the values of `x`, and `e_l = (Γ_l : Γ_{l - 1})`. The chain has the properties (P1) to (P3) of Setting C: `deg Q_1 = 1`, `γ_l ∉ Γ_{l - 1}` with `e_l` finite, and `deg Q_{l + 1} = e_l deg Q_l` (`IsKeyChain`). This step is the named hypothesis `KeyChain`.
2. **The charts** (Theorem 5.13.10, without the condition (C3)). In Setting C, let `n` be a level, let `Z` be a finite set of nonzero polynomials over `L_0` of degree less than `deg Q_{n + 1}`, and let `S` be a finite set of elements of `Γ_n` that are at least `0`. Then there is a chart (`IsChart`): a state `(A, z)` of `E'` with parameters `z_1, ..., z_r`, whose values `ζ_i` are a basis of `Γ_n`, such that each `f(w)` with `f ∈ Z` is a unit of `A` times a Laurent monomial in `z`, and each element of `S` is a combination of the `ζ_i` with coefficients in `ℕ`. This step is the named hypothesis `ChainCharts`.
3. **The states from the charts** (Theorem 5.13.11, part 1). Each nonzero element of `E'` is a quotient `F(w) / G(w)` of two polynomials over `L_0` (`Singularity.T2FiniteChainM.exists_eq_div`). Take a level `n` above the degrees of all these polynomials. A first chart gives the values of the elements of the set. A second chart for the same polynomials, with the nonnegative differences of these values in `S`, makes each element a monomial and orders the set by divisibility (`chainStates_of_chainCharts`). This gives the named hypothesis `ChainStates`.
4. **The property M from the states** (Lemma 5.9.3). This is `Singularity.T2Transfer.hasPropertyM_of_forall_finset`.
5. **Local uniformization from the property M** (Lemma 3.45.6). Let `s` be a finite subset of `V`. The property M gives a state `(A, D)` in which the nonzero elements of `s` and `1` are totally ordered by divisibility. Rule (C) puts each nonzero element of `s` in `A`. The ring `A` is essentially of finite type over `k`, so it is the localization of a finitely generated subalgebra `B ⊆ A` at the center of `V`. The model `B` is affine, and its local ring at the center is `A`, which is regular.

## Main definitions

* `Singularity.T2ChainM.laurentRing`: the ring `L_0 = k[x^{±1}]`.
* `Singularity.T2ChainM.chainLevel`: the groups `Γ_l`.
* `Singularity.T2ChainM.IsKeyChain`: Setting C of Section 5.13.
* `Singularity.T2ChainM.KeyChain`: the hypothesis of Lemma 5.5.6 with Lemma 5.13.8, part 1.
* `Singularity.T2ChainM.ChainStates`: the hypothesis of Theorem 5.13.11, part 1.
* `Singularity.T2ChainM.IsChart`: a chart of a level, Definition 5.13.9 without the condition (C3).
* `Singularity.T2ChainM.ChainCharts`: the hypothesis of Theorem 5.13.10 without the condition (C3).

## Main results

* `Singularity.T2ChainM.hasRegularCenter_of_isState`: the ring of a state is the local ring of an affine model at a regular center.
* `Singularity.T2ChainM.hasLocalUniformization_of_hasPropertyM`: the property M gives local uniformization (Lemma 3.45.6).
* `Singularity.T2ChainM.chainStates_of_chainCharts`: the charts give the states (Theorem 5.13.11, part 1).
* `Singularity.T2ChainM.chainM_of_keyChain_of_chainStates`: the hypotheses `KeyChain` and `ChainStates` give the hypothesis B12.
* `Singularity.T2ChainM.chainM_of_keyChain_of_chainCharts`: the hypotheses `KeyChain` and `ChainCharts` give the hypothesis B12.

## Comparison with the handbook

The handbook gets M(`E'`) from Proposition 5.5.8, and Remark 5.13.13 replaces this citation by Theorem 5.13.11, part 3. The file follows Theorem 5.13.11. The groups `Γ_l` of the handbook start at `l = 0` and the polynomials `Q_l` start at `l = 1`. In Lean the polynomial `Q l` is `Q_{l + 1}`, the value `γ l` is `γ_{l + 1}`, and `chainLevel V g γ l` is `Γ_l`. The proof of Lemma 3.45.6 here uses the rule (C) of Section 3.45, and it takes the finitely generated model from the definition of a ring essentially of finite type.

## What is not proved

* The hypothesis `KeyChain` is not proved in this file. In the handbook it is Lemma 5.5.6 with Lemma 5.13.8, part 1. The file `Singularity.Valuation.T2KeyChain` proves it (`Singularity.T2KeyChain.keyChain_holds`), with the norm in a group algebra in place of the norm over a Kummer extension.
* The hypothesis `ChainCharts` is not proved. In the handbook it is Theorem 5.13.10. Each level of the charts is a monomial transform of a regular local ring, and Lemma 5.13.7 gets its regularity from flatness [Mat, Theorems 14.4, 15.1, 17.8, 23.1 and 23.7]. The condition (C3) of Definition 5.13.9 (`Q_{n + 1}` is a unit times a monomial in `z` times the parameter `t`) is not in `IsChart`, because the proof of Theorem 5.13.11, part 1, does not use it. The file `Singularity.Valuation.T2ChainCharts` proves the level 0 with (C3) and reduces `ChainCharts` to the named hypothesis `Singularity.T2ChainCharts.ChartStep`, the step from level `n` to level `n + 1`.
* The other hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Lemma 3.45.6, Lemma 5.5.6, Proposition 5.5.8 and Corollary 5.9.4, part 2.
* The handbook, Volume 9, Section 5.13 (Setting C, Lemma 5.13.8, Theorem 5.13.10, Theorem 5.13.11 and Remark 5.13.13).
* [Mat] H. Matsumura, Commutative Ring Theory, Cambridge University Press, 1986.
-/

open Polynomial

namespace Singularity

open T2Assembly T2Transfer

namespace T2ChainM

universe u

/-! ### The property M gives local uniformization -/

section Uniformization

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **The ring of a state is a regular center.** Let `(A, D)` be a state of `F` for `V`, and let `s` be a finite subset of `A`. Then `V` has a regular center on an affine model of `F` that contains `s`. The ring `A` is the localization at the center of `V` of a finitely generated subalgebra `B ⊆ A`, and `B` is the model. -/
theorem hasRegularCenter_of_isState {A : Subalgebra k F} {D : Finset A} (h : IsState V A D)
    (s : Finset F) (hs : ∀ x ∈ s, x ∈ A) : HasRegularCenter k V (s : Set F) := by
  have hAV : ∀ x ∈ A, x ∈ V := fun x hx => h.mem hx
  have h' := h
  obtain ⟨hreg, hfin, hfrac, -, -, -⟩ := h'
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k A).mp hfin
  set B : Subalgebra k F := (Algebra.adjoin k (σ : Set A)).map A.val with hB
  have hBA : B ≤ A := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hBV : ∀ x ∈ B, x ∈ V := fun x hx => hAV x (hBA hx)
  have hBfg : B.FG := (Subalgebra.fg_adjoin_finset σ).map A.val
  -- Each element of `A` is a quotient `b / t` with `b, t ∈ B` and `v(t) = 1`.
  have hquot : ∀ y ∈ A, ∃ b ∈ B, ∃ t ∈ B, V.valuation t = 1 ∧ y * t = b := by
    intro y hy
    obtain ⟨t, ht, htu, hyt⟩ := hσ ⟨y, hy⟩
    obtain ⟨u, hu⟩ := htu.exists_right_inv
    have htu' : (t : F) * (u : F) = 1 := congrArg Subtype.val hu
    exact ⟨A.val (⟨y, hy⟩ * t), ⟨_, hyt, rfl⟩, A.val t, ⟨t, ht, rfl⟩,
      valuation_eq_one_of_mul_eq_one (hAV _ t.2) (hAV _ u.2) htu', rfl⟩
  have hne : ∀ t : F, V.valuation t = 1 → t ≠ 0 := fun t ht h0 => by
    rw [h0, map_zero] at ht
    exact zero_ne_one ht
  -- The local ring of `B` at the center of `V` is `A`.
  have hT : centerSubring V B.toSubring = A.toSubring := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, hb, c, hc, hc1, hzc⟩ := mem_centerSubring.mp hz
      have hcinv : c⁻¹ ∈ A := h.inv_mem (hBA hc) hc1
      have hz' : z = b * c⁻¹ := by rw [← hzc, mul_assoc, mul_inv_cancel₀ (hne c hc1), mul_one]
      rw [hz']
      exact A.toSubring.mul_mem (hBA hb) hcinv
    · intro hz
      obtain ⟨b, hb, t, ht, ht1, hyt⟩ := hquot z hz
      exact mem_centerSubring.mpr ⟨b, hb, t, ht, ht1, hyt⟩
  have hfracB : IsFractionRing B F := by
    refine IsFractionRing.of_field B F fun z => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    obtain ⟨a', ha', t, ht, ht1, hat⟩ := hquot a a.2
    obtain ⟨b', hb', t', ht', ht1', hbt⟩ := hquot b b.2
    refine ⟨⟨a' * t', B.mul_mem ha' ht'⟩, ⟨b' * t, B.mul_mem hb' ht⟩, ?_⟩
    show (a : F) / (b : F) = a' * t' / (b' * t)
    rw [← hat, ← hbt, show (a : F) * t * t' = a * (t * t') by ring,
      show (b : F) * t' * t = b * (t * t') by ring,
      mul_div_mul_right _ _ (mul_ne_zero (hne t ht1) (hne t' ht1'))]
  let e : A ≃+* A.toSubring :=
    { toFun := fun a => ⟨a, a.2⟩
      invFun := fun a => ⟨a, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hregB : IsRegularLocalRing (centerSubring V B.toSubring) :=
    IsRegularLocalRing.of_ringEquiv (e.trans (RingEquiv.subringCongr hT.symm))
  have hres := hasRegularCenter_union_of_mem_centerSubring (S := ∅) hBV ⟨hBfg, hfracB⟩
    (Set.empty_subset _) hregB s fun x hx => by
      rw [hT]
      exact hs x hx
  rwa [Set.empty_union] at hres

/-- **The property M gives local uniformization** (Volume 9, Lemma 3.45.6 of the handbook). If `F` has the property M for `V`, then `V` has local uniformization. Let `s` be a finite subset of `V`. The property M gives a state `(A, D)` in which the nonzero elements of `s` and `1` are totally ordered by divisibility. Then rule (C) puts `s` in `A`, and `hasRegularCenter_of_isState` gives the regular center. -/
theorem hasLocalUniformization_of_hasPropertyM (hM : HasPropertyM k V) :
    HasLocalUniformization k V := by
  classical
  intro s hs
  obtain ⟨⟨A₀, D₀, h₀⟩, hM⟩ := hM
  set S : Finset F := insert 1 (s.filter (· ≠ 0)) with hS
  have hS0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_ne_zero
    · exact (Finset.mem_filter.mp hx).2
  obtain ⟨A, D, ⟨hA, -, -⟩, -, hord⟩ := hM A₀ D₀ h₀ S hS0
  refine hasRegularCenter_of_isState hA s fun x hx => ?_
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem A
  · exact hA.mem_of_dividesIn (hs x hx) hx0
      (hord x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hx0⟩)) 1
        (Finset.mem_insert_self _ _))

end Uniformization

/-! ### Setting C -/

section Chain

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

/-- The ring `L_0 = k[x_1^{±1}, ..., x_r^{±1}]` of Section 5.13 of the handbook (Volume 9), as a subalgebra of `K`. -/
def laurentRing (x : Fin r → K) : Subalgebra k K :=
  Algebra.adjoin k (Set.range x ∪ Set.range fun i => (x i)⁻¹)

variable {k}

/-- The group `Γ_l` of Setting C (Volume 9, Section 5.13 of the handbook). It is generated by the values `g_i` of `x_i` and the values `γ_0, ..., γ_{l - 1}` of the first `l` polynomials of the chain. The value `γ i` here is `γ_{i + 1}` in the handbook. -/
noncomputable def chainLevel (V : ValuationSubring K) (g : Fin r → Additive V.ValueGroupˣ)
    (γ : ℕ → V.ValueGroupˣ) (l : ℕ) : Subgroup V.ValueGroupˣ :=
  Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ γ '' Set.Iio l)

variable (k)

/-- **Setting C** (Volume 9, Section 5.13 of the handbook). The monic polynomials `Q_0, Q_1, ...` have coefficients in `L_0 = k[x^{±1}]`, and `γ_l = v(Q_l(w))`. Let `Γ_l` be the group `chainLevel V g γ l`, and `e_l = (Γ_{l + 1} : Γ_l)`. Then:

* (P1) `Q_0` has degree 1;
* (P2) `γ_l ∉ Γ_l`, and `e_l` is finite;
* (P3) `deg Q_{l + 1} = e_l deg Q_l`.

The polynomial `Q l` here is `Q_{l + 1}` in the handbook. -/
structure IsKeyChain (V : ValuationSubring K) (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
    (w : K) (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ) : Prop where
  /-- The coefficients lie in `L_0`. -/
  coeff_mem : ∀ l i, (Q l).coeff i ∈ laurentRing k x
  /-- The polynomials are monic. -/
  monic : ∀ l, (Q l).Monic
  /-- (P1) The first polynomial has degree 1. -/
  natDegree_zero : (Q 0).natDegree = 1
  /-- The value of `Q_l(w)` is `γ_l`. -/
  valuation_eq : ∀ l, V.valuation ((Q l).eval w) = γ l
  /-- (P2) The value `γ_l` is not in `Γ_l`. -/
  not_mem : ∀ l, γ l ∉ chainLevel V g γ l
  /-- (P2) The index `e_l` is finite. -/
  relIndex_ne_zero : ∀ l, (chainLevel V g γ l).relIndex (chainLevel V g γ (l + 1)) ≠ 0
  /-- (P3) The degrees grow by the indices. -/
  natDegree_succ : ∀ l, (Q (l + 1)).natDegree =
    (chainLevel V g γ l).relIndex (chainLevel V g γ (l + 1)) * (Q l).natDegree

end Chain

/-! ### The named hypotheses -/

section Hypotheses

/-- **The chain from the support** (Volume 9, Lemma 5.5.6 and Lemma 5.13.8, part 1 of the handbook). In the setting of `Singularity.T2Assembly.ChainM`, the support of `w` gives a chain `Q` with values `γ` in Setting C for `E' = k(x, w)`, with `u_i = x_i` and `y = w`. -/
def KeyChain (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (w : K) (a : ℕ → V.ValueGroupˣ) (c : ℕ → k),
      ¬ Module.Finite ℤ (Additive V.ValueGroupˣ) →
      IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) →
      IsSupport k W φ (algebraMap K Ω w) a c →
      Subgroup.closure (Set.range (fun i => Additive.toMul (g i)) ∪ Set.range a) = ⊤ →
        ∃ (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ), IsKeyChain k V g x w Q γ

/-- **The states of a chain** (Volume 9, Theorem 5.13.11, part 1 of the handbook, from Theorem 5.13.10). In the setting of Target T2, let the values of `x_1, ..., x_r` be independent modulo `p`, let `w, x_1, ..., x_r` be algebraically independent over `k`, and let `Q` be a chain in Setting C for `E' = k(x, w)`. Then for each finite set `S` of nonzero elements of `E'` there is a state `(A, D)` of `E'` for the restriction of `V`, such that each element of `S` is a monomial of `(A, D)` and `S` is totally ordered by divisibility in `A`. -/
def ChainStates (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsT2Data r k K V → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K) (w : K)
      (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ), IsMonomialData p V g x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) → IsKeyChain k V g x w Q γ →
      ∀ S : Finset (IntermediateField.adjoin k (insert w (Set.range x))), (∀ s ∈ S, s ≠ 0) →
        ∃ (A : Subalgebra k (IntermediateField.adjoin k (insert w (Set.range x)))) (D : Finset A),
          IsState (V.comap (algebraMap (IntermediateField.adjoin k (insert w (Set.range x))) K))
            A D ∧ (∀ s ∈ S, IsMonomial A D s) ∧
          IsTotallyOrderedByDivisibility A S

end Hypotheses

/-! ### The degrees of a chain -/

section Degree

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ} {V : ValuationSubring K}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {w : K} {Q : ℕ → K[X]}
  {γ : ℕ → V.ValueGroupˣ}

/-- The degrees of a chain grow: `deg Q_l ≥ l + 1`. Each index `e_l` is at least 2, because `γ_l` lies in `Γ_{l + 1}` and not in `Γ_l`. -/
theorem IsKeyChain.le_natDegree (hQ : IsKeyChain k V g x w Q γ) (l : ℕ) :
    l + 1 ≤ (Q l).natDegree := by
  induction l with
  | zero => rw [hQ.natDegree_zero]
  | succ l ih =>
    rw [hQ.natDegree_succ]
    have h1 : (chainLevel V g γ l).relIndex (chainLevel V g γ (l + 1)) ≠ 1 := by
      intro h1
      rw [Subgroup.relIndex_eq_one] at h1
      exact hQ.not_mem l (h1 (Subgroup.subset_closure
        (Set.mem_union_right _ ⟨l, Set.mem_Iio.mpr (Nat.lt_succ_self l), rfl⟩)))
    have h0 := hQ.relIndex_ne_zero l
    have h2 : 2 ≤ (chainLevel V g γ l).relIndex (chainLevel V g γ (l + 1)) := by omega
    nlinarith

end Degree

/-! ### The charts of a level -/

section Charts

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

open scoped Classical in
/-- **A chart of level `n`** (Volume 9, Definition 5.13.9 of the handbook, without (C3)). Let `E` be a subfield of `K`, let `Γ` be a subgroup of the value group, let `Z` be a finite set of polynomials, and let `S` be a finite set of values. The subalgebra `A` of `E` with the elements `z_1, ..., z_r` of values `ζ_1, ..., ζ_r` is a chart for `(Z, S)`:

* (C1) `A` is a state of `E` for the restriction of `V`, with the set `{z_1, ..., z_r}`;
* (C2) the values `ζ_i` of `z_i` are a basis of `Γ`;
* (C4) each `f ∈ Z` has `f(w) = u z^b` with a unit `u` of `A` and `b ∈ ℤ^r`, and each element of `S` is `ζ^c` with `c ∈ ℕ^r`.

Condition (C3) of the handbook is about the next polynomial of the chain. The induction of Theorem 5.13.10 uses it, and Theorem 5.13.11 does not use it, so the definition leaves it out. In (C1) the handbook asks that `(z, t)` is a regular system of parameters. Here the set `{z_1, ..., z_r}` is only part of a regular system of parameters. -/
structure IsChart (V : ValuationSubring K) (E : IntermediateField k K) (w : K)
    (Γ : Subgroup V.ValueGroupˣ) (Z : Finset K[X]) (S : Finset V.ValueGroupˣ) (A : Subalgebra k E)
    (z : Fin r → A) (ζ : Fin r → V.ValueGroupˣ) : Prop where
  /-- (C1) The ring `A` is a state of `E`. -/
  isState : IsState (V.comap (algebraMap E K)) A (Finset.univ.image z)
  /-- (C2) The value of `z_i` is `ζ_i`. -/
  valuation_eq : ∀ i, V.valuation ((z i : E) : K) = ζ i
  /-- (C2) The values `ζ` generate `Γ`. -/
  closure_eq : Subgroup.closure (Set.range ζ) = Γ
  /-- (C2) The values `ζ` are independent. -/
  independent : ∀ b : Fin r → ℤ, ∏ i, ζ i ^ b i = 1 → b = 0
  /-- (C4) Each `f ∈ Z` is a unit times a monomial in `z`. -/
  monomial : ∀ f ∈ Z, ∃ (u : A) (b : Fin r → ℤ), IsUnit u ∧
    algebraMap E K ((u : E) * ∏ i, (z i : E) ^ b i) = f.eval w
  /-- (C4) Each element of `S` is a monomial in `ζ` with exponents in `ℕ`. -/
  nonneg : ∀ s ∈ S, ∃ c : Fin r → ℕ, s = ∏ i, ζ i ^ c i

namespace IsChart

variable {V : ValuationSubring K} {E : IntermediateField k K} {w : K} {Γ : Subgroup V.ValueGroupˣ}
  {Z : Finset K[X]} {S : Finset V.ValueGroupˣ} {A : Subalgebra k E} {z : Fin r → A}
  {ζ : Fin r → V.ValueGroupˣ}

/-- The elements of the ring of a chart lie in `V`. -/
theorem mem (hc : IsChart V E w Γ Z S A z ζ) {y : E} (hy : y ∈ A) : (y : K) ∈ V := by
  have h := ValuationSubring.mem_comap.mp (hc.isState.mem hy)
  simpa using h

/-- A unit of the ring of a chart has value 1. -/
theorem valuation_unit (hc : IsChart V E w Γ Z S A z ζ) {u : A} (hu : IsUnit u) :
    V.valuation ((u : E) : K) = 1 := by
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have h1 : ((u : E) : K) * ((u' : E) : K) = 1 := by
    have h := congrArg (fun y : A => ((y : E) : K)) hu'
    simpa using h
  exact valuation_eq_one_of_mul_eq_one (hc.mem u.2) (hc.mem u'.2) h1

/-- The elements `z_i` are not zero. -/
theorem ne_zero (hc : IsChart V E w Γ Z S A z ζ) (i : Fin r) : (z i : E) ≠ 0 := by
  intro h0
  have h := hc.valuation_eq i
  rw [h0, ZeroMemClass.coe_zero, map_zero] at h
  exact (ζ i).ne_zero h.symm

/-- The value of a unit times a monomial in `z`. -/
theorem valuation_monomial (hc : IsChart V E w Γ Z S A z ζ) {u : A} (hu : IsUnit u)
    (b : Fin r → ℤ) : V.valuation (algebraMap E K ((u : E) * ∏ i, (z i : E) ^ b i)) =
      ((∏ i, ζ i ^ b i : V.ValueGroupˣ) : V.ValueGroup) := by
  rw [map_mul, map_mul, IntermediateField.algebraMap_apply, hc.valuation_unit hu, one_mul,
    map_prod, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, map_zpow₀, IntermediateField.algebraMap_apply, hc.valuation_eq,
    Units.val_zpow_eq_zpow_val]

/-- Two monomials in `ζ` with the same value have the same exponents. -/
theorem eq_of_prod_eq (hc : IsChart V E w Γ Z S A z ζ) {b c : Fin r → ℤ}
    (h : ∏ i, ζ i ^ b i = ∏ i, ζ i ^ c i) : b = c := by
  refine sub_eq_zero.mp (hc.independent (b - c) ?_)
  rw [Finset.prod_congr rfl fun i _ => (by rw [Pi.sub_apply, zpow_sub] :
    ζ i ^ (b - c) i = ζ i ^ b i * (ζ i ^ c i)⁻¹), Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    h, mul_inv_cancel]

/-- The elements `z_i` are distinct. -/
theorem injective (hc : IsChart V E w Γ Z S A z ζ) : Function.Injective z := by
  intro i j hij
  by_contra hne
  have hζ : ζ i = ζ j := Units.ext (by rw [← hc.valuation_eq i, ← hc.valuation_eq j, hij])
  have hsingle : ∀ m, ∏ l, ζ l ^ ((Pi.single m 1 : Fin r → ℤ) l) = ζ m := fun m => by
    rw [Fintype.prod_eq_single m fun l hl => by rw [Pi.single_eq_of_ne hl, zpow_zero],
      Pi.single_eq_same, zpow_one]
  have h := hc.eq_of_prod_eq (b := (Pi.single i 1 : Fin r → ℤ)) (c := (Pi.single j 1 : Fin r → ℤ))
    (by rw [hsingle, hsingle, hζ])
  have h' := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h'
  exact one_ne_zero h'

open scoped Classical in
/-- A unit times a monomial in `z` is a monomial of the state. -/
theorem isMonomial (hc : IsChart V E w Γ Z S A z ζ) {u : A} (hu : IsUnit u) (b : Fin r → ℤ) :
    IsMonomial A (Finset.univ.image z) ((u : E) * ∏ i, (z i : E) ^ b i) := by
  classical
  have hinj := hc.injective
  refine ⟨u, hu, fun y => if h : ∃ i, z i = y then b h.choose else 0, ?_⟩
  rw [Finset.prod_image fun i _ j _ hij => hinj hij]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : ∃ j, z j = z i := ⟨i, rfl⟩
  dsimp only
  rw [dite_eq_left h, hinj h.choose_spec]

/-- An element of `A` times a monomial in `z` whose value is a monomial in `ζ` with exponents in `ℕ` lies in the ring of the chart. -/
theorem mem_of_prod_eq (hc : IsChart V E w Γ Z S A z ζ) (u : A) {b : Fin r → ℤ}
    {c : Fin r → ℕ} (h : ∏ i, ζ i ^ b i = ∏ i, ζ i ^ c i) :
    (u : E) * ∏ i, (z i : E) ^ b i ∈ A := by
  have hb : b = fun i => (c i : ℤ) := hc.eq_of_prod_eq (by simpa only [zpow_natCast] using h)
  subst hb
  simp only [zpow_natCast]
  exact mul_mem u.2 (prod_mem fun i _ => pow_mem (z i).2 _)

/-- The quotient of two units times monomials in `z` is a unit times a monomial in `z`. -/
theorem exists_div (hc : IsChart V E w Γ Z S A z ζ) {u u' : A} (hu : IsUnit u) (hu' : IsUnit u')
    (b b' : Fin r → ℤ) : ∃ v : A, IsUnit v ∧
      ((u' : E) * ∏ i, (z i : E) ^ b' i) / ((u : E) * ∏ i, (z i : E) ^ b i) =
        (v : E) * ∏ i, (z i : E) ^ (b' - b) i := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have huv : (u : E) * (v : E) = 1 := by
    have h := congrArg (fun y : A => (y : E)) hv
    simpa using h
  have hvE : (v : E) = (u : E)⁻¹ := eq_inv_of_mul_eq_one_right huv
  refine ⟨u' * v, hu'.mul (isUnit_iff_exists_inv.mpr ⟨u, by rw [mul_comm]; exact hv⟩), ?_⟩
  have hprod : ∏ i, (z i : E) ^ (b' - b) i =
      (∏ i, (z i : E) ^ b' i) / ∏ i, (z i : E) ^ b i := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.sub_apply, zpow_sub₀ (hc.ne_zero i)]
  rw [hprod, Subalgebra.coe_mul, hvE, mul_div_mul_comm, div_eq_mul_inv (u' : E) (u : E)]

end IsChart

end Charts

/-- **The charts at each level** (Volume 9, Theorem 5.13.10, part 1 of the handbook, without (C3)). In the setting of `ChainStates`, let `n ≥ 0`, let `Z` be a finite set of nonzero polynomials in `L_0[y]` of degree less than the degree of `Q_n`, and let `S` be a finite set of elements of `Γ_n` of value at most 1. Then there is a chart of level `n` for `(Z, S)`. In the handbook the polynomial `Q_n` here is `Q_{n + 1}`. -/
def ChainCharts (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsT2Data r k K V → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K) (w : K)
      (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ), IsMonomialData p V g x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) → IsKeyChain k V g x w Q γ →
      ∀ (n : ℕ) (Z : Finset K[X]) (S : Finset V.ValueGroupˣ),
        (∀ f ∈ Z, f ≠ 0 ∧ (∀ i, f.coeff i ∈ laurentRing k x) ∧ f.natDegree < (Q n).natDegree) →
        (∀ s ∈ S, s ∈ chainLevel V g γ n ∧ (s : V.ValueGroup) ≤ 1) →
        ∃ (A : Subalgebra k (IntermediateField.adjoin k (insert w (Set.range x))))
          (z : Fin r → A) (ζ : Fin r → V.ValueGroupˣ),
          IsChart V (IntermediateField.adjoin k (insert w (Set.range x))) w (chainLevel V g γ n) Z S
            A z ζ

/-! ### Theorem 5.13.11, part 1, from the charts -/

section States

/-- **The states of a chain from the charts** (Volume 9, Theorem 5.13.11, part 1 of the handbook). The charts of Theorem 5.13.10 (`ChainCharts`) give the hypothesis `ChainStates`.

The proof. Each `σ` of the finite set `Σ` is `F_σ(w) / G_σ(w)` with `F_σ, G_σ ∈ k[x][y]` (`Singularity.T2FiniteChainM.exists_eq_div`). Choose `n` such that `deg Q_n` is larger than the degrees of all `F_σ` and `G_σ` (`IsKeyChain.le_natDegree`). A first chart of level `n` for the set `Z` of the `F_σ` and `G_σ` shows that the values of `Σ` lie in `Γ_n`. A second chart for `Z` and the set of the quotients `v(σ) / v(τ) ≤ 1` gives the state. Each `σ` is a unit times a monomial `z^{b_σ}`. If `v(σ) ≤ v(τ)`, then `v(σ / τ) = ζ^c` with `c ∈ ℕ^r`, the independence of `ζ` gives `b_σ - b_τ = c`, and so `σ / τ ∈ A`. -/
theorem chainStates_of_chainCharts {p r : ℕ} (hC : ChainCharts.{u} p r) : ChainStates.{u} p r := by
  classical
  intro k K _ _ _ _ _ V _ _ hdata g x w Q γ hM hind hQ
  set E := IntermediateField.adjoin k (insert w (Set.range x)) with hE
  intro S hS
  -- Each element of `S` is a quotient of two polynomials in `L_0[w]`.
  have hpoly : ∀ s : E, s ≠ 0 → ∃ F G : K[X], (F ≠ 0 ∧ ∀ i, F.coeff i ∈ laurentRing k x) ∧
      (G ≠ 0 ∧ ∀ i, G.coeff i ∈ laurentRing k x) ∧ (s : K) = F.eval w / G.eval w := by
    intro s hs0
    have hsK : (s : K) ≠ 0 := by simpa using hs0
    obtain ⟨P, R, hP, hR, hPR⟩ := T2FiniteChainM.exists_eq_div s.2 hsK
    have hpol : ∀ P' : MvPolynomial (Option (Fin r)) k,
        MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P' ≠ 0 →
        ((MvPolynomial.optionEquivLeft k (Fin r) P').map (MvPolynomial.aeval x).toRingHom ≠ 0 ∧
          ∀ i, ((MvPolynomial.optionEquivLeft k (Fin r) P').map
            (MvPolynomial.aeval x).toRingHom).coeff i ∈ laurentRing k x) := by
      intro P' hP'
      refine ⟨fun h0 => hP' ?_, fun i => ?_⟩
      · rw [← T2FiniteChainM.eval_map_optionEquivLeft, h0, eval_zero]
      · rw [coeff_map]
        refine Algebra.adjoin_mono Set.subset_union_left ?_
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨_, rfl⟩
    refine ⟨_, _, hpol P hP, hpol R hR, ?_⟩
    rw [T2FiniteChainM.eval_map_optionEquivLeft, T2FiniteChainM.eval_map_optionEquivLeft]
    exact hPR
  choose! F G hF hG hFG using hpoly
  -- The set `Z` and the level `n`.
  set Z : Finset K[X] := S.image F ∪ S.image G with hZ
  have hFZ : ∀ s ∈ S, F s ∈ Z := fun s hs => Finset.mem_union_left _ (Finset.mem_image_of_mem F hs)
  have hGZ : ∀ s ∈ S, G s ∈ Z := fun s hs => Finset.mem_union_right _ (Finset.mem_image_of_mem G hs)
  set n := Z.sup Polynomial.natDegree with hn
  have hZ' : ∀ f ∈ Z, f ≠ 0 ∧ (∀ i, f.coeff i ∈ laurentRing k x) ∧ f.natDegree < (Q n).natDegree := by
    intro f hf
    have hf' : f ≠ 0 ∧ ∀ i, f.coeff i ∈ laurentRing k x := by
      rcases Finset.mem_union.mp hf with hf | hf <;> obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
      · exact hF s (hS s hs)
      · exact hG s (hS s hs)
    refine ⟨hf'.1, hf'.2, ?_⟩
    have h1 : f.natDegree ≤ n := Finset.le_sup (f := Polynomial.natDegree) hf
    have h2 := hQ.le_natDegree n
    omega
  -- A first chart: the values of `Z` lie in `Γ_n`.
  obtain ⟨A₁, z₁, ζ₁, hc₁⟩ := hC k K V hdata g x w Q γ hM hind hQ n Z ∅ hZ' (by simp)
  have hvalZ : ∀ f ∈ Z, ∃ μ ∈ chainLevel V g γ n, (μ : V.ValueGroup) = V.valuation (f.eval w) := by
    intro f hf
    obtain ⟨u, b, hu, hfu⟩ := hc₁.monomial f hf
    refine ⟨∏ i, ζ₁ i ^ b i, ?_, ?_⟩
    · rw [← hc₁.closure_eq]
      exact Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
    · rw [← hfu, hc₁.valuation_monomial hu]
  choose! μ hμ hμv using hvalZ
  obtain ⟨ν, hν⟩ : ∃ ν : E → V.ValueGroupˣ, ∀ s, ν s = μ (F s) * (μ (G s))⁻¹ :=
    ⟨fun s => μ (F s) * (μ (G s))⁻¹, fun _ => rfl⟩
  have hνlevel : ∀ s ∈ S, ν s ∈ chainLevel V g γ n := fun s hs => by
    rw [hν s]
    exact mul_mem (hμ _ (hFZ s hs)) (inv_mem (hμ _ (hGZ s hs)))
  have hνv : ∀ s ∈ S, (ν s : V.ValueGroup) = V.valuation (s : K) := fun s hs => by
    rw [hν s, hFG s (hS s hs), map_div₀, ← hμv _ (hFZ s hs), ← hμv _ (hGZ s hs), Units.val_mul,
      Units.val_inv_eq_inv_val, div_eq_mul_inv]
  -- A second chart for `Z` and the quotients of the values.
  set T : Finset V.ValueGroupˣ := ((S ×ˢ S).image fun q : E × E => ν q.2 * (ν q.1)⁻¹).filter
    fun ρ => (ρ : V.ValueGroup) ≤ 1 with hTdef
  have hT : ∀ ρ ∈ T, ρ ∈ chainLevel V g γ n ∧ (ρ : V.ValueGroup) ≤ 1 := by
    intro ρ hρ
    rw [Finset.mem_filter, Finset.mem_image] at hρ
    obtain ⟨⟨q, hq, rfl⟩, hle⟩ := hρ
    rw [Finset.mem_product] at hq
    exact ⟨mul_mem (hνlevel _ hq.2) (inv_mem (hνlevel _ hq.1)), hle⟩
  obtain ⟨A, z, ζ, hc⟩ := hC k K V hdata g x w Q γ hM hind hQ n Z T hZ' hT
  -- Each element of `S` is a unit times a monomial in `z`.
  choose! uZ bZ huZ hZeq using hc.monomial
  have hrep : ∀ s ∈ S, ∃ (v : A) (β : Fin r → ℤ), IsUnit v ∧ s = (v : E) * ∏ i, (z i : E) ^ β i := by
    intro s hs
    obtain ⟨v, hv, hdiv⟩ := hc.exists_div (huZ _ (hGZ s hs)) (huZ _ (hFZ s hs)) (bZ (G s)) (bZ (F s))
    refine ⟨v, bZ (F s) - bZ (G s), hv, ?_⟩
    rw [← hdiv]
    apply (algebraMap E K).injective
    rw [map_div₀, hZeq _ (hFZ s hs), hZeq _ (hGZ s hs), IntermediateField.algebraMap_apply]
    exact hFG s (hS s hs)
  choose! uS βS huS hSeq using hrep
  -- The order by divisibility.
  have hdiv : ∀ s ∈ S, ∀ s' ∈ S, V.valuation (s' : K) ≤ V.valuation (s : K) → DividesIn A s s' := by
    intro s hs s' hs' hle
    obtain ⟨v, hv, hq⟩ := hc.exists_div (huS s hs) (huS s' hs') (βS s) (βS s')
    have hmemT : ν s' * (ν s)⁻¹ ∈ T := by
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨(s, s'), Finset.mem_product.mpr ⟨hs, hs'⟩, rfl⟩, ?_⟩
      calc ((ν s' * (ν s)⁻¹ : V.ValueGroupˣ) : V.ValueGroup)
          = (ν s' : V.ValueGroup) * (((ν s)⁻¹ : V.ValueGroupˣ) : V.ValueGroup) := Units.val_mul _ _
        _ ≤ (ν s : V.ValueGroup) * (((ν s)⁻¹ : V.ValueGroupˣ) : V.ValueGroup) :=
          mul_le_mul_left (by rw [hνv s' hs', hνv s hs]; exact hle) _
        _ = 1 := Units.mul_inv _
    obtain ⟨c, hcT⟩ := hc.nonneg _ hmemT
    have hprod : ∏ i, ζ i ^ (βS s' - βS s) i = ∏ i, ζ i ^ c i := by
      rw [← hcT]
      apply Units.ext
      rw [← hc.valuation_monomial hv, ← hq, ← hSeq s hs, ← hSeq s' hs', map_div₀, map_div₀,
        IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply, Units.val_mul,
        Units.val_inv_eq_inv_val, hνv s' hs', hνv s hs, div_eq_mul_inv]
    have hmem := hc.mem_of_prod_eq v hprod
    rw [← hq, ← hSeq s hs, ← hSeq s' hs'] at hmem
    exact hmem
  refine ⟨A, _, hc.isState, fun s hs => ?_, fun s hs s' hs' => ?_⟩
  · rw [hSeq s hs]
    exact hc.isMonomial (huS s hs) (βS s)
  · rcases le_total (V.valuation (s' : K)) (V.valuation (s : K)) with h | h
    · exact Or.inl (hdiv s hs s' hs' h)
    · exact Or.inr (hdiv s' hs' s hs h)

end States

/-! ### The hypothesis B12 of Target T2 -/

section Main

/-- **Hypothesis B12 of Target T2 from two named hypotheses** (Volume 9, Lemma 5.5.6, Proposition 5.5.8 and Theorem 5.13.11 of the handbook). The chain of Lemma 5.5.6 (`KeyChain`) and the states of Theorem 5.13.11, part 1 (`ChainStates`), give the hypothesis `Singularity.T2Assembly.ChainM p r`. Lemma 5.9.3 gives the property M of `E'`, and Lemma 3.45.6 gives local uniformization of `E'`. -/
theorem chainM_of_keyChain_of_chainStates {p r : ℕ} (hQ : KeyChain.{u} p r)
    (hS : ChainStates.{u} p r) : ChainM.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hT g x φ w a c hfin hM hφ hind hsup hgen
  obtain ⟨Q, γ, hchain⟩ := hQ k K Ω V W hT g x φ w a c hfin hM hφ hind hsup hgen
  have hPM : HasPropertyM k
      (V.comap (algebraMap (IntermediateField.adjoin k (insert w (Set.range x))) K)) :=
    hasPropertyM_of_forall_finset (hS k K V hT.data g x w Q γ hM hind hchain)
  exact ⟨hPM, hasLocalUniformization_of_hasPropertyM hPM⟩

/-- **Hypothesis B12 of Target T2 from the chain and the charts** (Volume 9, Lemma 5.5.6, Theorem 5.13.10 and Theorem 5.13.11 of the handbook). The chain of Lemma 5.5.6 (`KeyChain`) and the charts of Theorem 5.13.10 (`ChainCharts`) give the hypothesis `Singularity.T2Assembly.ChainM p r`. -/
theorem chainM_of_keyChain_of_chainCharts {p r : ℕ} (hQ : KeyChain.{u} p r)
    (hC : ChainCharts.{u} p r) : ChainM.{u} p r :=
  chainM_of_keyChain_of_chainStates hQ (chainStates_of_chainCharts hC)

end Main

end T2ChainM

end Singularity
