/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.CoverGraphChars

/-!
# The identity component of the graph of two additive covers is a zero locus

Statement C, issue #1435 (R1 block B3.3). This file proves `ComponentOfCoverGraphZeroLocus`. Let
`C` be the identity component of the graph of two equivariant additive covers. It is connected, so
it is the common zero locus of the characters vanishing on it. These characters are mapped into
themselves by all automorphisms, so in each degree they are spanned by those whose coefficients
have a `p ^ n`-th power in `L`; their left and right blocks have the same degree bounds, and for
every left index some of them has it as its only nonzero left coordinate. A leading system of the
least total degree then cuts out `C`, with invertible left and right top matrices. Composing its
rows on the left with `X ^ p ^ K` for `K` large moves their coefficients into `L`, and composing
row `l` with `X ^ p ^ (D - D l)` gives one degree `D` for all rows.

* `coeff_additiveComp_monomial_one_of_lt`: low coefficients after composing with `X ^ p ^ k`.
* `componentOfCoverGraphZeroLocus`: the statement `ComponentOfCoverGraphZeroLocus`.
* `exists_identityComponent_zeroLocus_common_degree`: the same with one degree for all rows.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w

/-- Composing on the left with `X ^ p ^ k` leaves no coefficient below `k`. -/
theorem coeff_additiveComp_monomial_one_of_lt {κ : Type v} [Field κ] (p : ℕ) {k n : ℕ}
    (hn : n < k) (b : κ[X]) : (additiveComp p (monomial k 1) b).coeff n = 0 := by
  rw [additiveComp_monomial_one_left, Polynomial.sum_def, finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ => by
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun _ => by omega

/-- The identity component of the graph of two equivariant additive covers is the common zero
locus of `e` characters with coefficients in `L` whose top coefficients on the left and on the
right block are the `p ^ D l`-th powers of invertible matrices. -/
theorem componentOfCoverGraphZeroLocus : ComponentOfCoverGraphZeroLocus.{u, v, w} := by
  intro L κ _ _ _ _ p _ _ hinf G _ _ N e h Θ Θ' hequi hhadd hΘ hΘ' hc hc' S hS
  have : ExpChar κ p := .prime Fact.out
  have : ExpChar L p := (algebraMap L κ).expChar (algebraMap L κ).injective p
  have hT := isConnectedSubgroup_identityComponent (isHomogeneousAction_algebraicMatroid hinf)
    hasBoundedSupport_pi S
  have hstab : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (∅ : Set κ), ∀ χ ∈ charAnnihilator p
      (Multiplicative.toAdd '' (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
        S : Set (Multiplicative (Fin e ⊕ Fin e → κ)))),
      (fun j => (χ j).map (τ : κ →+* κ)) ∈ charAnnihilator p (Multiplicative.toAdd ''
        (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S : Set _)) :=
    map_mem_charAnnihilator_image p (MonoidHom.id _) (fun _ _ _ => rfl) fun τ _ _ hx =>
      smul_mem_identityComponent_coverGraph hinf hΘ hΘ' hS τ hx
  obtain ⟨ψ, D, a, b, hψ, ha, hb, hdeg, htop, hzero⟩ := exists_leading_generators p
    (Multiplicative.toAdd '' (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      S : Set (Multiplicative (Fin e ⊕ Fin e → κ))))
    (fun φ => ∀ j k, ∃ n : ℕ, (φ j).coeff k ^ p ^ n ∈ IntermediateField.adjoin L (∅ : Set κ))
    (fun χ hχ d => mem_charDegreeLT_inl_iff_inr p hinf hequi hhadd hΘ hΘ' hc hc' hS hχ d)
    (fun χ hχ d hd => by
      have hN : χ ∈ charAnnihilator p (Multiplicative.toAdd '' (identityComponent (κ ≃ₐ[L] κ)
          (AlgebraicIndependent.matroid L κ) S : Set _)) ⊓ charDegreeLT (Fin e ⊕ Fin e) d :=
        ⟨hχ, hd⟩
      rw [eq_span_pow_mem_adjoin p _ fun τ hτ φ hφ => Submodule.mem_inf.2
        ⟨hstab τ hτ φ (Submodule.mem_inf.1 hφ).1, mem_charDegreeLT.2 fun j k hk => by
          rw [coeff_map, mem_charDegreeLT.1 (Submodule.mem_inf.1 hφ).2 j k hk, map_zero]⟩] at hN
      refine Submodule.span_mono (fun φ hφ => ?_) hN
      exact ⟨⟨(Submodule.mem_inf.1 hφ.1).1, hφ.2⟩, (Submodule.mem_inf.1 hφ.1).2⟩)
    (exists_mem_charAnnihilator_coverGraph_single hinf p hequi hhadd hΘ hΘ' hc hc' hS)
  choose n hn using fun l j k => (hψ l).2 j k
  set K := Finset.univ.sup fun l => Finset.univ.sup fun j => (Finset.range (D l + 1)).sup (n l j)
  have hK : ∀ l j k, (ψ l j).coeff k ^ p ^ K ∈ range (algebraMap L κ) := fun l j k => by
    rw [← IntermediateField.mem_bot, ← IntermediateField.adjoin_empty]
    by_cases hk : k ≤ D l
    · have hle : n l j k ≤ K := (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans
        ((Finset.le_sup (f := fun j => (Finset.range (D l + 1)).sup (n l j))
          (Finset.mem_univ j)).trans (Finset.le_sup (f := fun l => Finset.univ.sup fun j =>
            (Finset.range (D l + 1)).sup (n l j)) (Finset.mem_univ l)))
      rw [← Nat.add_sub_cancel' hle, pow_add, pow_mul]
      exact pow_mem (hn l j k) _
    · rw [coeff_eq_zero_of_natDegree_lt ((hdeg l j).trans_lt (not_le.1 hk)),
        zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
      exact zero_mem _
  refine ⟨fun l j => additiveComp p (monomial K 1) (ψ l j), fun l => K + D l, a, b,
    fun l j m => ?_, ha, hb, fun l j => (natDegree_additiveComp_monomial_one_le p K _).trans
      (Nat.add_le_add_left (hdeg l j) K), fun l j => ⟨?_, ?_⟩, fun z => ?_⟩
  · by_cases hm : K ≤ m
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [coeff_additiveComp_monomial_one]
      exact hK l j m
    · rw [coeff_additiveComp_monomial_one_of_lt p (not_le.1 hm)]
      exact ⟨0, map_zero _⟩
  · rw [coeff_additiveComp_monomial_one, (htop l j).1, ← pow_mul, ← pow_add, Nat.add_comm (D l) K]
  · rw [coeff_additiveComp_monomial_one, (htop l j).2, ← pow_mul, ← pow_add, Nat.add_comm (D l) K]
  · simp only [characterEval_pow_frobenius, pow_eq_zero_iff (pow_ne_zero K
      (Fact.out : p.Prime).ne_zero)]
    refine ⟨fun h0 => (mem_iff_forall_characterEval_eq_zero p hinf hT _).2 fun χ hχ =>
      hzero z h0 χ ?_, fun hz l => (hψ l).1 _ ⟨_, hz, rfl⟩⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hχ c hc

/-- The identity component of the graph of two equivariant additive covers is the common zero
locus of `e` characters with coefficients in `L` of one degree `D`, whose coefficients of index
`D` on the left and on the right block are the `p ^ D`-th powers of invertible matrices. -/
theorem exists_identityComponent_zeroLocus_common_degree {L : Type u} {κ : Type v} [Field L]
    [Field κ] [Algebra L κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {G : Type w} [Group G]
    [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N e : ℕ} {h : (Fin N → κ) → κ → G}
    {Θ Θ' : (Fin e → κ) → G}
    (hequi : ∀ (σ : κ ≃ₐ[L] κ) α s, Words.IsGenericTupleOver L ∅ α →
      σ • h α s = h (fun i => σ (α i)) (σ s))
    (hhadd : ∀ α, Words.IsGenericTupleOver L ∅ α → ∀ s t, h α (s + t) = h α s * h α t)
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun l => σ (s l))
    (hΘ' : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ' s = Θ' fun l => σ (s l))
    (hc : IsAdditiveCover p L h Θ) (hc' : IsAdditiveCover p L h Θ')
    (S : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ)))
    (hS : ∀ z, z ∈ S ↔ Θ' (fun l => z.toAdd (Sum.inl l)) = Θ fun l => z.toAdd (Sum.inr l)) :
    ∃ (ψ : Fin e → Fin e ⊕ Fin e → κ[X]) (D : ℕ) (a b : Matrix (Fin e) (Fin e) κ),
      (∀ l i, CoeffsMem (range (algebraMap L κ)) (ψ l i)) ∧ IsUnit a ∧ IsUnit b ∧
      (∀ l i, (ψ l i).natDegree ≤ D) ∧
      (∀ l i, (ψ l (Sum.inl i)).coeff D = a l i ^ p ^ D ∧
        (ψ l (Sum.inr i)).coeff D = b l i ^ p ^ D) ∧
      ∀ z : Fin e ⊕ Fin e → κ, (∀ l, characterEval p (ψ l) z = 0) ↔
        Multiplicative.ofAdd z ∈
          identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S := by
  obtain ⟨ψ, D, a, b, hψ, ha, hb, hdeg, htop, hzero⟩ := componentOfCoverGraphZeroLocus L κ p hinf
    G N e h Θ Θ' hequi hhadd hΘ hΘ' hc hc' S hS
  have hle : ∀ l, D l ≤ Finset.univ.sup D := fun l => Finset.le_sup (Finset.mem_univ l)
  have hp : ∀ m, p ^ m ≠ 0 := fun m => pow_ne_zero m (Fact.out : p.Prime).ne_zero
  have htop' : ∀ l (c : κ[X]) (x : κ), c.coeff (D l) = x ^ p ^ D l →
      (additiveComp p (monomial (Finset.univ.sup D - D l) 1) c).coeff (Finset.univ.sup D) =
        x ^ p ^ Finset.univ.sup D := fun l c x hc => by
    calc (additiveComp p (monomial (Finset.univ.sup D - D l) 1) c).coeff (Finset.univ.sup D)
        = (additiveComp p (monomial (Finset.univ.sup D - D l) 1) c).coeff
            (Finset.univ.sup D - D l + D l) := by rw [Nat.sub_add_cancel (hle l)]
      _ = x ^ p ^ Finset.univ.sup D := by
        rw [coeff_additiveComp_monomial_one, hc, ← pow_mul, ← pow_add,
          Nat.add_sub_cancel' (hle l)]
  refine ⟨fun l j => additiveComp p (monomial (Finset.univ.sup D - D l) 1) (ψ l j),
    Finset.univ.sup D, a, b, fun l j m => ?_, ha, hb, fun l j =>
      (natDegree_additiveComp_monomial_one_le p _ _).trans
        (by have := hdeg l j; have := hle l; omega),
    fun l j => ⟨htop' l _ _ (htop l j).1, htop' l _ _ (htop l j).2⟩, fun z => ?_⟩
  · by_cases hm : Finset.univ.sup D - D l ≤ m
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [coeff_additiveComp_monomial_one]
      obtain ⟨x, hx⟩ := hψ l j m
      exact ⟨x ^ p ^ (Finset.univ.sup D - D l), by rw [map_pow, hx]⟩
    · rw [coeff_additiveComp_monomial_one_of_lt p (not_le.1 hm)]
      exact ⟨0, map_zero _⟩
  · simp only [characterEval_pow_frobenius, pow_eq_zero_iff (hp _)]
    exact hzero z

end Singularity.Charts.Letter
