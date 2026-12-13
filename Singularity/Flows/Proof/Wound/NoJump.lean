/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Perfect
import Singularity.Statements.FunctionField
import Singularity.Valuation.ResidueTranscendenceReduction

/-!
# A `p`-basis without jumps

Let `k` be a perfect field of characteristic `p`, let `K / k` be a function field and let `v` be a nontrivial valuation of `K` with rational rank `r` and residue transcendence degree `s`, such that `r + s < trdeg_k K`. This file proves the steps that find a `p`-basis `B` of `K` and an element `y₀ ∈ B` such that the subfield `M = k(B \ {y₀})` already carries the values and the residues of `K`:

* every value `v(g)`, `g ≠ 0`, has a positive power `v(g)^N` that is a value `v(m)` with `m ∈ M`;
* every `g` with `v(g) ≤ 1` is a root, modulo the maximal ideal, of a monic polynomial over `M` with coefficients of value at most one.

So `K / M` has no jump of the value group and no jump of the residue field, up to torsion and algebraic extensions. This is the field `M` of branch (II) of the proof of Statement F in Chapter 19 of Volume 10 of the handbook.

## Proof

Choose `u_1, ..., u_r ∈ K` whose values are a maximal family of values linearly independent over `ℤ`, and `l_1, ..., l_s` in the valuation ring whose residues are a transcendence basis of the residue field. There are `r + s` of them, fewer than `trdeg_k K`, which is the number of elements of a `p`-basis of `K`. Let `L = K^p`. If `A` is a finite set with fewer elements than a `p`-basis, then `L(A) ≠ K`, so some `c ∉ L(A)`, and for each `x` one of `x` and `x + π^{pN} c` is not in `L(A)`, where `0 < v(π) < 1`. For `N` large the step `π^{pN} c` is small. Moving each `u_i` and `l_j` in turn by such a small step keeps the values of the `u_i` and the residues of the `l_j`, and makes the family `p`-independent. It extends to a `p`-basis `B`, which has a member `y₀` outside the family. The values of the `u_i` and the residues of the `l_j` then lie over `M`.

## Main results

* `Singularity.NoJump.exists_notMem_adjoin_sub_lt`: one small step off `L(A)`.
* `Singularity.NoJump.exists_isPIndependent_sub_lt`: small steps make a finite family `p`-independent.
* `Singularity.NoJump.exists_pow_eq_prod_zpow`: a finite family of values that generates the value group up to torsion.
* `Singularity.NoJump.exists_monic_valuation_lt_one`: a lift of an algebraic equation of a residue.
* `Singularity.NoJump.exists_isPBasis_noJump`: the `p`-basis `B` and the point `y₀`.
* `Singularity.NoJump.isPBasis_erase`: `B \ {y₀}` is a `p`-basis of `M`.
* `Singularity.NoJump.nonempty_noJumpBase`: the same data packed as a `NoJumpBase`.
-/

open Module Singularity.Algebra IsLocalRing Polynomial Cardinal TensorProduct

open scoped NNReal

universe u

namespace Singularity

namespace NoJump

section Perturb

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}

/-- If `B` is a finite `p`-basis of `K` over `k` and `A` is a finite set with fewer elements, then `A` does not generate `K` over `L = k K^p`. -/
theorem exists_notMem_adjoin_of_card_lt [hp : Fact p.Prime] {C : Finset K} (hC : IsPBasis k p C)
    {A : Finset K} (hA : A.card < C.card) :
    ∃ c, c ∉ IntermediateField.adjoin (pSubring (K := K) k p) (A : Set K) := by
  by_contra h
  simp only [not_exists, not_not] at h
  have htop : IntermediateField.adjoin (pSubring (K := K) k p) (A : Set K) = ⊤ :=
    eq_top_iff.mpr fun c _ => h c
  have hle := finrank_adjoin_le (k := k) (p := p) A
  rw [htop, IntermediateField.finrank_top', finrank_pSubring_eq hC] at hle
  exact absurd ((pow_le_pow_iff_right₀ hp.out.one_lt).mp hle) (not_le.mpr hA)

variable [hp : Fact p.Prime] [CharP K p]

omit [CharP K p] in
/-- **One small step off `L(A)`.** Let `0 < v(π) < 1`, and let `c ∉ L(A)`, where `L = k K^p`. For each `x` and `ε > 0` there is `y ∉ L(A)` with `v(y - x) < ε`: either `x` itself, or `x + π^{pN} c` for `N` large. -/
theorem exists_notMem_adjoin_sub_lt (v : Valuation K ℝ≥0) {π : K} (hπ0 : v π ≠ 0)
    (hπ1 : v π < 1) {A : Set K} {c : K}
    (hc : c ∉ IntermediateField.adjoin (pSubring (K := K) k p) A) (x : K)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ y ∉ IntermediateField.adjoin (pSubring (K := K) k p) A, v (y - x) < ε := by
  set E := IntermediateField.adjoin (pSubring (K := K) k p) A
  by_cases hx : x ∈ E
  swap
  · exact ⟨x, hx, by simpa using hε⟩
  have hc0 : c ≠ 0 := fun h => hc (h ▸ E.zero_mem)
  have hvc : 0 < v c := pos_iff_ne_zero.mpr ((v.ne_zero_iff).mpr hc0)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε hvc) hπ1
  set t : K := (π ^ N) ^ p
  have htE : t ∈ E := E.algebraMap_mem (⟨t, pow_mem_pSubring _⟩ : pSubring (K := K) k p)
  have ht0 : t ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ((v.ne_zero_iff).mp hπ0))
  refine ⟨x + t * c, fun h => hc ?_, ?_⟩
  · have htc : t * c ∈ E := by simpa using E.sub_mem h hx
    have := E.mul_mem (E.inv_mem htE) htc
    rwa [← mul_assoc, inv_mul_cancel₀ ht0, one_mul] at this
  · rw [add_sub_cancel_left, map_mul]
    have h1 : v t ≤ v π ^ N := by
      rw [map_pow, map_pow, ← pow_mul]
      exact pow_le_pow_of_le_one zero_le hπ1.le (Nat.le_mul_of_pos_right N hp.out.pos)
    calc v t * v c ≤ v π ^ N * v c := mul_le_mul_of_nonneg_right h1 zero_le
      _ < ε / v c * v c := mul_lt_mul_of_pos_right hN hvc
      _ = ε := div_mul_cancel₀ ε hvc.ne'

/-- **Small steps make a family `p`-independent.** Let `0 < v(π) < 1`, and assume that every finite set with fewer than `n` elements fails to generate `K` over `L = k K^p`. Then a family `x` of at most `n` elements can be moved by steps smaller than given `ε_t > 0` to an injective family whose image is `p`-independent over `k`. -/
theorem exists_isPIndependent_sub_lt (v : Valuation K ℝ≥0) {π : K} (hπ0 : v π ≠ 0) (hπ1 : v π < 1)
    {n : ℕ} (hn : ∀ A : Finset K, A.card < n →
      ∃ c, c ∉ IntermediateField.adjoin (pSubring (K := K) k p) (A : Set K))
    {T : Type*} [Fintype T] [DecidableEq K] (hT : Fintype.card T ≤ n) (x : T → K) (ε : T → ℝ≥0)
    (hε : ∀ t, 0 < ε t) :
    ∃ y : T → K, Function.Injective y ∧ (∀ t, v (y t - x t) < ε t) ∧
      IsPIndependent k p (Finset.univ.image y) := by
  classical
  suffices H : ∀ S : Finset T, ∃ y : T → K, (S.image y).card = S.card ∧
      (∀ t, v (y t - x t) < ε t) ∧ IsPIndependent k p (S.image y) by
    obtain ⟨y, hcard, hy, hind⟩ := H Finset.univ
    exact ⟨y, fun a b h => Finset.card_image_iff.mp hcard (by simp) (by simp) h, hy, hind⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨x, by simp, fun t => by simpa using hε t, ?_⟩
    rw [isPIndependent_iff_finrank, Finset.image_empty, Finset.card_empty, pow_zero,
      Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
  | insert a S haS ih =>
    obtain ⟨y, hcard, hy, hind⟩ := ih
    have hlt : (S.image y).card < n := by
      rw [hcard]
      exact (Finset.card_lt_card (Finset.ssubset_insert haS)).trans_le
        ((Finset.card_le_univ _).trans hT)
    obtain ⟨c, hc⟩ := hn _ hlt
    obtain ⟨z, hz, hzx⟩ := exists_notMem_adjoin_sub_lt v hπ0 hπ1 hc (x a) (hε a)
    have hzA : z ∉ S.image y := fun h =>
      hz (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
    have himg : (insert a S).image (Function.update y a z) = insert z (S.image y) := by
      rw [Finset.image_insert, Function.update_self]
      congr 1
      refine Finset.image_congr fun t ht => ?_
      exact Function.update_of_ne (by rintro rfl; exact haS ht) _ _
    refine ⟨Function.update y a z, ?_, fun t => ?_, ?_⟩
    · rw [himg, Finset.card_insert_of_notMem hzA, hcard, Finset.card_insert_of_notMem haS]
    · by_cases hta : t = a
      · subst hta
        simpa using hzx
      · rw [Function.update_of_ne hta]
        exact hy t
    · rw [isPIndependent_iff_finrank] at hind
      rw [himg, isPIndependent_iff_finrank, finrank_adjoin_insert hz, hind,
        Finset.card_insert_of_notMem hzA, pow_succ']

end Perturb

section Values

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

/-- **Values up to torsion.** If the rational rank of `v` is finite, there is a finite family `u_s`, `s ∈ S`, of nonzero elements, with at most as many members as the rational rank, such that a positive power `v(g)^N` of each nonzero value is a product of integer powers of the `v(u_s)`. The values `v(u_s)` are a maximal family of values that is linearly independent over `ℤ`. -/
theorem exists_pow_eq_prod_zpow
    (hrr : Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) < ℵ₀) :
    ∃ (S : Type u) (_ : Fintype S) (u : S → K),
      #S ≤ Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) ∧ (∀ s, u s ≠ 0) ∧
      ∀ g : K, g ≠ 0 → ∃ (N : ℕ) (n : ℕ) (e : Fin n → ℤ) (σ : Fin n → S), 0 < N ∧
        v g ^ N = ∏ i, v (u (σ i)) ^ e i := by
  classical
  set O := v.valuationSubring
  have hO : v.IsEquiv v.valuationSubring.valuation := v.isEquiv_valuation_valuationSubring
  obtain ⟨S, hSli, hSmax⟩ := exists_maximal_linearIndepOn ℤ (id : Additive O.ValueGroupˣ → _)
  have hS : #S ≤ Module.rank ℚ (ℚ ⊗[ℤ] Additive O.ValueGroupˣ) := by
    rw [(TensorProduct.isBaseChange ℤ _ ℚ).rank_eq]
    exact hSli.linearIndependent.cardinal_le_rank
  have hSfin : S.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hS.trans_lt hrr)
  let := hSfin.fintype
  choose u hu using fun s : S =>
    O.valuation_surjective ((Additive.toMul (s : _) : O.ValueGroupˣ) : _)
  refine ⟨S, inferInstance, u, hS, fun s h => ?_, fun g hg => ?_⟩
  · have := hu s
    rw [h, map_zero] at this
    exact (Additive.toMul (s : Additive O.ValueGroupˣ)).ne_zero this.symm
  set γ : Additive O.ValueGroupˣ :=
    Additive.ofMul (Units.mk0 (O.valuation g) ((O.valuation.ne_zero_iff).mpr hg))
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℤ, a ≠ 0 ∧ a • γ ∈ Submodule.span ℤ S := by
    by_cases hγ : γ ∈ S
    · exact ⟨1, one_ne_zero, by simpa using Submodule.subset_span hγ⟩
    · simpa using hSmax γ hγ
  obtain ⟨N, hN, hNγ⟩ : ∃ N : ℕ, 0 < N ∧ (N : ℤ) • γ ∈ Submodule.span ℤ S := by
    refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
    rcases Int.natAbs_eq a with h | h
    · rwa [← h]
    · have := Submodule.neg_mem _ ha
      rwa [← neg_smul, h, neg_neg] at this
  obtain ⟨n, e, σ, hsum⟩ := Submodule.mem_span_set'.mp hNγ
  refine ⟨N, n, e, σ, hN, ?_⟩
  have key := congrArg
    (fun z : Additive O.ValueGroupˣ => ((Additive.toMul z : O.ValueGroupˣ) : O.ValueGroup)) hsum
  simp only [toMul_sum, toMul_zsmul, Units.coe_prod, Units.val_zpow_eq_zpow_val, γ, toMul_ofMul,
    Units.val_pow_eq_pow_val, Units.val_mk0, zpow_natCast] at key
  have hval : O.valuation (g ^ N) = O.valuation (∏ i, u (σ i) ^ e i) := by
    rw [map_pow, ← key, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, hu]
  have h2 : v (g ^ N) = v (∏ i, u (σ i) ^ e i) :=
    le_antisymm ((hO _ _).mpr hval.le) ((hO _ _).mpr hval.ge)
  rw [← map_pow, h2, map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow₀ _ _ _

end Values

section Residues

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (O : ValuationSubring K) [Algebra k O] [IsScalarTower k O K]

/-- **Lifting an equation of a residue.** Let `M` be an intermediate field and let `l_i` be elements of the valuation ring in `M` whose residues form a transcendence basis of the residue field over `k`. Then every `g` with `v(g) ≤ 1` satisfies `v(f(g)) < 1` for a monic polynomial `f` over `M` with coefficients of value at most one. The residues of the elements of `M` with value at most one form a subfield, which contains the residues of the `l_i`, so the residue of `g` is algebraic over it, and its minimal polynomial lifts. -/
theorem exists_monic_valuation_lt_one (hO : v.IsEquiv O.valuation) (M : IntermediateField k K)
    {ι : Type*} {l : ι → O} (hl : IsTranscendenceBasis k fun i => residue _ (l i))
    (hlM : ∀ i, (l i : K) ∈ M) (g : K) (hg : v g ≤ 1) :
    ∃ f : Polynomial M, f.Monic ∧ (∀ i, v (f.coeff i : K) ≤ 1) ∧ v (aeval g f) < 1 := by
  classical
  let φ : O →ₐ[k] ResidueField O := IsScalarTower.toAlgHom k O (ResidueField O)
  let S0 : Subalgebra k O := M.toSubalgebra.comap (IsScalarTower.toAlgHom k O K)
  have hinv : ∀ z ∈ S0.map φ, z⁻¹ ∈ S0.map φ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hz
    by_cases h0 : φ x = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    have hu : IsUnit x := (residue_ne_zero_iff_isUnit x).mp h0
    refine Subalgebra.mem_map.mpr ⟨((hu.unit⁻¹ : Oˣ) : O), ?_, ?_⟩
    · have h1 : (x : K) * ((↑(hu.unit⁻¹) : O) : K) = 1 :=
        congrArg (fun z : O => (z : K)) hu.mul_val_inv
      change ((↑(hu.unit⁻¹) : O) : K) ∈ M
      rw [eq_inv_of_mul_eq_one_right h1]
      exact M.inv_mem hx
    · refine eq_inv_of_mul_eq_one_right ?_
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
  let F0 : IntermediateField k (ResidueField O) := (S0.map φ).toIntermediateField hinv
  set E := IntermediateField.adjoin k (Set.range fun i => residue O (l i))
  have hE : E ≤ F0 := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨l i, hlM i, rfl⟩
  have : Algebra.IsAlgebraic E (ResidueField O) := hl.isAlgebraic_field
  set g0 : O := ⟨g, O.mem_of_valuation_le_one g (hO.le_one_iff_le_one.mp hg)⟩
  set q := (minpoly E (residue O g0)).map (algebraMap E (ResidueField O))
  have hqm : q.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral _)).map _
  have hq0 : q.eval (residue O g0) = 0 := by
    rw [eval_map, ← aeval_def]
    exact minpoly.aeval _ _
  let ψ : S0 →+* O := S0.val.toRingHom
  have hlift : q ∈ Polynomial.lifts ((residue O).comp ψ) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    have hj : q.coeff j ∈ F0 := hE (by rw [coeff_map]; exact ((minpoly E _).coeff j).2)
    obtain ⟨x, hx, hxz⟩ := Subalgebra.mem_map.mp hj
    exact ⟨⟨x, hx⟩, hxz⟩
  obtain ⟨q1, hq1, -, hq1m⟩ := lifts_and_degree_eq_and_monic hlift hqm
  let χ : S0 →+* M := RingHom.codRestrict (O.subtype.comp ψ) M (fun x => x.2)
  refine ⟨q1.map χ, hq1m.map χ, fun i => ?_, ?_⟩
  · rw [coeff_map]
    exact hO.le_one_iff_le_one.mpr (O.valuation_le_one _)
  · set e : O := q1.eval₂ ψ g0
    have he : aeval g (q1.map χ) = (e : K) := by
      rw [aeval_def, eval₂_map]
      exact (hom_eval₂ q1 ψ O.subtype g0).symm
    have hres : residue O e = 0 := by
      rw [hom_eval₂, ← eval_map, hq1, hq0]
    rw [he]
    exact hO.lt_one_iff_lt_one.mpr ((O.valuation_lt_one_iff e).mp ((residue_eq_zero_iff e).mp hres))

end Residues

section Main

variable {p : ℕ} [hp : Fact p.Prime] {k K : Type u} [Field k] [PerfectField k] [Field K] [CharP K p]
  [Algebra k K]

/-- **A `p`-basis without jumps.** Let `k` be perfect, `K / k` a function field and `v` a nontrivial valuation of `K` with `rr(v) + s(v) < trdeg_k K`. Then `K` has a `p`-basis `B` with a member `y₀` such that, for `M = k(B \ {y₀})`, a positive power of each nonzero value is a value of an element of `M`, and each `g` with `v(g) ≤ 1` satisfies `v(f(g)) < 1` for a monic polynomial `f` over `M` with coefficients of value at most one. -/
theorem exists_isPBasis_noJump (hK : IsFunctionField k K) (v : Valuation K ℝ≥0)
    (hv : v.IsNontrivial) [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]
    (hrr : Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
      Algebra.trdeg k (ResidueField v.valuationSubring) < Algebra.trdeg k K) :
    ∃ (B : Finset K) (y₀ : K), y₀ ∈ B ∧ IsPBasis (⊥ : Subfield K) p B ∧
      (∀ g : K, g ≠ 0 → ∃ (N : ℕ) (m : K), 0 < N ∧
        m ∈ IntermediateField.adjoin k ((B : Set K) \ {y₀}) ∧ v g ^ N = v m) ∧
      ∀ g : K, v g ≤ 1 →
        ∃ f : Polynomial (IntermediateField.adjoin k ((B : Set K) \ {y₀})),
          f.Monic ∧ (∀ i, v (f.coeff i : K) ≤ 1) ∧ v (aeval g f) < 1 := by
  classical
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  obtain ⟨C, hC, hCn⟩ := exists_isPBasis_card_eq_trdeg (k := k) (L := K) (p := p)
  have := hv
  obtain ⟨π, hπ0, hπ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  rw [hCn] at hrr
  obtain ⟨S, _, u, hS, hu0, hval⟩ :=
    exists_pow_eq_prod_zpow v ((le_self_add.trans_lt hrr).trans (natCast_lt_aleph0))
  obtain ⟨ι, l, hl⟩ := exists_isTranscendenceBasis_residue (k := k) v.valuationSubring
  have hι : #ι = Algebra.trdeg k (ResidueField v.valuationSubring) := hl.cardinalMk_eq_trdeg
  have : Finite ι := lt_aleph0_iff_finite.mp
    (by rw [hι]; exact (le_add_self.trans_lt hrr).trans (natCast_lt_aleph0))
  let := Fintype.ofFinite ι
  have hT : Fintype.card (S ⊕ ι) < C.card := by
    have h1 : #(S ⊕ ι) < C.card := by
      rw [mk_sum, lift_id, lift_id, hι]
      exact (add_le_add hS le_rfl).trans_lt hrr
    rwa [mk_fintype, Nat.cast_lt] at h1
  obtain ⟨y, hyinj, hyx, hyind⟩ := exists_isPIndependent_sub_lt v ((v.ne_zero_iff).mpr hπ0) hπ1
    (fun A hA => exists_notMem_adjoin_of_card_lt hC hA) hT.le
    (Sum.elim u fun i => (l i : K)) (Sum.elim (fun s => v (u s)) fun _ => 1)
    (by rintro (s | i) <;> simp [pos_iff_ne_zero, hu0])
  have : FiniteDimensional (pSubring (K := K) (⊥ : Subfield K) p) K :=
    Module.finite_of_finrank_pos (by rw [finrank_pSubring_eq hC]; exact pow_pos hp.out.pos _)
  obtain ⟨B, hAB, hB⟩ := hyind.exists_isPBasis_superset
  obtain ⟨y₀, hy₀B, hy₀A⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Finset.univ.image y)
    (t := B) (by rw [Finset.card_image_of_injective _ hyinj, Finset.card_univ,
      hB.card_eq hp.out.two_le hC]; exact hT)
  set M := IntermediateField.adjoin k ((B : Set K) \ {y₀})
  have hyM : ∀ t, y t ∈ M := fun t => by
    have ht : y t ∈ Finset.univ.image y := Finset.mem_image_of_mem _ (Finset.mem_univ t)
    refine IntermediateField.subset_adjoin _ _ ⟨Finset.mem_coe.mpr (hAB ht), ?_⟩
    rintro (h : y t = y₀)
    exact hy₀A (h ▸ ht)
  refine ⟨B, y₀, hy₀B, hB, fun g hg => ?_, fun g hg => ?_⟩
  · have hvy : ∀ s, v (y (Sum.inl s)) = v (u s) := fun s =>
      Valuation.map_eq_of_sub_lt v (hyx (Sum.inl s))
    obtain ⟨N, n, e, σ, hN, h⟩ := hval g hg
    refine ⟨N, ∏ i, y (Sum.inl (σ i)) ^ e i, hN,
      prod_mem fun i _ => zpow_mem (hyM _) _, ?_⟩
    rw [h, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, hvy]
  · have hO : v.IsEquiv v.valuationSubring.valuation := v.isEquiv_valuation_valuationSubring
    have hyl : ∀ i, v (y (Sum.inr i) - l i) < 1 := fun i => hyx (Sum.inr i)
    have hy1 : ∀ i, v (y (Sum.inr i)) ≤ 1 := fun i => by
      rw [← sub_add_cancel (y (Sum.inr i)) (l i)]
      exact (v.map_add _ _).trans (max_le (hyl i).le (l i).2)
    let l' : ι → v.valuationSubring := fun i => ⟨y (Sum.inr i), hy1 i⟩
    have hres : ∀ i, residue _ (l' i) = residue _ (l i) := fun i => by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      exact (hO.lt_one_iff_lt_one).mp (hyl i)
    have hl' : IsTranscendenceBasis k fun i => residue _ (l' i) := by
      simpa only [hres] using hl
    exact exists_monic_valuation_lt_one v _ hO M hl' (fun i => hyM _) g hg

end Main

section Base

variable {p : ℕ} [hp : Fact p.Prime] {k K : Type u} [Field k] [PerfectField k] [Field K] [CharP K p]
  [Algebra k K]

/-- **The `p`-basis of the smaller field.** If `B` is a finite `p`-basis of `K` and `y₀` is a point of `K`, then `B \ {y₀}` is a `p`-basis of `M = k(B \ {y₀})`: it is algebraically independent over `k` and generates `M`, so Proposition 3.2.5 of Volume 10 of the handbook applies. -/
theorem isPBasis_erase [Algebra.EssFiniteType k K] [DecidableEq K] {B : Finset K}
    (hB : IsPBasis (⊥ : Subfield K) p B) (y₀ : K) :
    IsPBasis (⊥ : Subfield (IntermediateField.adjoin k ((B : Set K) \ {y₀}))) p
      ((B.erase y₀).preimage ((↑) : IntermediateField.adjoin k ((B : Set K) \ {y₀}) → K)
        (Set.injOn_of_injective Subtype.val_injective)) := by
  set M := IntermediateField.adjoin k ((B : Set K) \ {y₀})
  set B' := (B.erase y₀).preimage ((↑) : M → K) (Set.injOn_of_injective Subtype.val_injective)
    with hB'
  have : CharP k p := (Algebra.charP_iff k K p).mpr inferInstance
  have : CharP M p := (Algebra.charP_iff k M p).mp inferInstance
  have hI : AlgebraicIndependent k ((↑) : B' → M) := by
    have h1 := (isTranscendenceBasis_of_isPBasis (k := k) hB).1.comp
      (fun x : B' => (⟨(x : M), (Finset.mem_erase.mp (Finset.mem_preimage.mp x.2)).2⟩ : B))
      fun a b hab => by
        have := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext this)
    exact h1.of_comp M.val
  have hB'' : (B' : Set M) = (↑) ⁻¹' ((B : Set K) \ {y₀}) := by
    ext x
    simp [hB', and_comm]
  have hadj : IntermediateField.adjoin k (B' : Set M) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, hB'',
      Set.image_preimage_eq_of_subset fun x hx =>
        ⟨⟨x, IntermediateField.subset_adjoin _ _ hx⟩, rfl⟩]
  have key : ∀ E : IntermediateField k M, E = ⊤ → Algebra.IsSeparable E M := by
    rintro E rfl
    exact ⟨fun x => isSeparable_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField k M))⟩
  have := key _ hadj
  exact isPBasis_of_algebraicIndependent_of_isSeparable hI

omit [PerfectField k] [CharP K p] in
/-- Separability over an intermediate field passes to any intermediate field containing it, possibly over another base. -/
theorem isSeparable_of_forall_mem {F : Type*} [Field F] [Algebra F K] {E₁ : IntermediateField k K}
    {E₂ : IntermediateField F K} (h : ∀ x ∈ E₁, x ∈ E₂) [Algebra.IsSeparable E₁ K] :
    Algebra.IsSeparable E₂ K := by
  let : Algebra E₁ E₂ := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h _ a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have : IsScalarTower E₁ E₂ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.isSeparable_tower_top_of_isSeparable E₁ K (L := E₂)

end Base

section Structure

variable {K : Type u} [Field K]

/-- **The data of a `p`-basis without jumps.** For a valuation `v` of `K / k`: a finitely generated subfield `M` with `trdeg_k M + 1 = trdeg_k K`, a point `y0` with `K` separable over `M(y0)`, an element `u` of `M` with nontrivial value, a positive power of every nonzero value among the values of `M`, and for every `g` with `v(g) ≤ 1` a monic polynomial `f` over `M` with coefficients of value at most one and `v(f(g)) < 1`. -/
structure NoJumpBase (k : Type u) [Field k] [Algebra k K] (v : Valuation K ℝ≥0) where
  /-- The subfield `k(B \ {y0})`. -/
  M : IntermediateField k K
  fg : M.FG
  trdeg_succ : Algebra.trdeg k M + 1 = Algebra.trdeg k K
  /-- The basis element left out. -/
  y0 : K
  sep : Algebra.IsSeparable (IntermediateField.adjoin M {y0}) K
  /-- An element of `M` with nontrivial value. -/
  u : M
  nontriv : v (u : K) ≠ 0 ∧ v (u : K) ≠ 1
  valTorsion : ∀ g : K, g ≠ 0 → ∃ (N : ℕ) (m : M), 0 < N ∧ v g ^ N = v (m : K)
  resAlg : ∀ g : K, v g ≤ 1 → ∃ f : Polynomial M, f.Monic ∧ (∀ i, v (f.coeff i : K) ≤ 1) ∧
    v (aeval g f) < 1

end Structure

section Exists

variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]

/-- **A `p`-basis without jumps, as data.** Under the hypotheses of `exists_isPBasis_noJump`, the valuation `v` has a `NoJumpBase`, taken from `M = k(B \ {y₀})`. -/
theorem nonempty_noJumpBase (p : ℕ) [Fact p.Prime] [CharP K p] (hK : IsFunctionField k K)
    (v : Valuation K ℝ≥0) (hv : v.IsNontrivial) [Algebra k v.valuationSubring]
    [IsScalarTower k v.valuationSubring K]
    (hrr : Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
      Algebra.trdeg k (ResidueField v.valuationSubring) < Algebra.trdeg k K) :
    Nonempty (NoJumpBase k v) := by
  classical
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : CharP k p := (Algebra.charP_iff k K p).mpr inferInstance
  obtain ⟨B, y₀, hy₀, hB, hval, hres⟩ := exists_isPBasis_noJump (p := p) hK v hv hrr
  set M := IntermediateField.adjoin k ((B : Set K) \ {y₀})
  have hMfg : M.FG := ⟨B.erase y₀, by rw [Finset.coe_erase]⟩
  have : Algebra.EssFiniteType k M := IntermediateField.essFiniteType_iff.mpr hMfg
  have : CharP M p := (Algebra.charP_iff k M p).mp inferInstance
  have hTM := isTranscendenceBasis_of_isPBasis (k := k) (isPBasis_erase (k := k) hB y₀)
  have hTK := isTranscendenceBasis_of_isPBasis (k := k) hB
  have hcard : ((B.erase y₀).preimage ((↑) : M → K)
      (Set.injOn_of_injective Subtype.val_injective)).card =
      (B.erase y₀).card := by
    rw [Finset.card_preimage, Finset.filter_true_of_mem fun x hx =>
      ⟨⟨x, IntermediateField.subset_adjoin _ _ (by rw [← Finset.coe_erase]; exact hx)⟩, rfl⟩]
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin M {y₀}) K := by
    have := isSeparable_of_isPBasis (k := k) hB
    refine isSeparable_of_forall_mem fun x hx => IntermediateField.adjoin_le_iff.mpr
      (show (B : Set K) ⊆ ((IntermediateField.adjoin M {y₀}).restrictScalars k : Set K) from
        fun b hb => ?_) hx
    by_cases hb0 : b = y₀
    · rw [hb0]
      exact IntermediateField.mem_adjoin_simple_self M y₀
    · exact (IntermediateField.adjoin M {y₀}).algebraMap_mem
        (⟨b, IntermediateField.subset_adjoin _ _ ⟨hb, hb0⟩⟩ : M)
  obtain ⟨g, hg0, hg1⟩ := hv.exists_val_nontrivial
  obtain ⟨N, m, hN, hm, hgm⟩ := hval g ((v.ne_zero_iff).mp hg0)
  exact ⟨{
    M := M
    fg := hMfg
    trdeg_succ := by
      rw [← hTM.cardinalMk_eq_trdeg, ← hTK.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset,
        Cardinal.mk_coe_finset, hcard, ← Nat.cast_one, ← Nat.cast_add,
        Finset.card_erase_add_one hy₀]
    y0 := y₀
    sep := hsep
    u := ⟨m, hm⟩
    nontriv := ⟨by rw [← hgm]; exact pow_ne_zero _ hg0, fun h =>
      hg1 ((pow_eq_one_iff_of_nonneg zero_le hN.ne').mp (hgm.trans h))⟩
    valTorsion := fun g hg => by
      obtain ⟨N, m, hN, hm, h⟩ := hval g hg
      exact ⟨N, ⟨m, hm⟩, hN, h⟩
    resAlg := hres }⟩

end Exists

end NoJump

end Singularity
