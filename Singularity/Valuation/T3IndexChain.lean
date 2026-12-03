/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3ClosurePDegree

/-!
# The chain of index `p` steps and the value group sandwich

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D11 of the plan for (UP_m) when the value group is not finitely generated. It proves the algebra of link L11 of the note A11: the chain of Proposition R4.8, the analytic regime of its fields (Volume 9, Lemma 6.2.1), and the value group sandwich.

## Main results

* `Singularity.T3IndexChain.relfinrank_closure_insert_eq`: if `a ∉ E` and `a ^ p ∈ E`, then `[E(a) : E] = p`.
* `Singularity.T3IndexChain.exists_chain`: the chain of Proposition R4.8. Let `E ≤ L` be subfields with `L^p ⊆ E` and `[L : E]` finite. Then `[L : E] = p ^ r`, and there is a chain `L = E_0 ⊇ E_1 ⊇ ... ⊇ E_r = E` with `[E_{s-1} : E_s] = p` and `E_{s-1}^p ⊆ E_s`.
* `Singularity.T3IndexChain.pDegree_eq_of_le_of_le`: Volume 9, Lemma 6.2.1, in the form of L11. Each field `K` with `E ≤ K ≤ L` and `[L : E]` finite has `[K : K^p] = [L : L^p]`.
* `Singularity.T3IndexChain.pDegree_top`: the `p`-degree of the subfield `⊤` of `G` is the `p`-degree of `G`.
* `Singularity.T3IndexChain.exists_chain_of_isAnalyticRegime`: link L11 for a field `G` of the analytic regime and a subfield `E` with `G^p ⊆ E`. There is such a chain from `G` down to `E`, with `r ≤ m + 1` steps, and each field of the chain is of the analytic regime.
* `Singularity.T3IndexChain.not_fg_of_pow_mem`: the sandwich lemma. Let `Γ` and `H` be subgroups of a commutative group with no `p`-torsion, with `x ^ p ∈ H` for each `x ∈ Γ`. If `Γ` is not finitely generated, then `H` is not finitely generated. In additive notation: `pΓ ⊆ H` and `Γ` not finitely generated give `H` not finitely generated.
* `Singularity.T3IndexChain.not_fg_valueGroup_comap`: the sandwich for value groups. Let `v` be a valuation of `G` whose value group is not finitely generated, and let `K` be a subfield with `G^p ⊆ K`. Then the value group of the restriction of `v` to `K` is not finitely generated.

## The proof

The chain is built from the bottom. If `E ≠ L`, choose `a ∈ L` with `a ∉ E`. Then `a ^ p ∈ E`, and `X ^ p - a ^ p` is irreducible over `E`: a root `b ∈ E` would give `(b - a) ^ p = 0`, so `a = b ∈ E`. So `[E(a) : E] = p`, and `[L : E(a)] = [L : E] / p`. Induction on `[L : E]` gives the chain from `E(a)` up to `L`. The condition `E_{s-1}^p ⊆ E_s` holds since `E_{s-1}^p ⊆ L^p ⊆ E ⊆ E_s`. The handbook builds the chain from a relative `p`-basis; the result is the same.

Lemma 6.2.1 is `Singularity.T3ClosurePDegree.pDegree_eq_of_relfinrank_ne_zero`: a finite extension has the same `p`-degree. Here `[L : K]` divides `[L : E]`, so it is finite.

For the sandwich, the map `x ↦ x ^ p` from `Γ` to `H` is injective, since there is no `p`-torsion. If `H` is finitely generated, then it is a noetherian `ℤ`-module, so its submodule `Γ ^ p ≅ Γ` is finitely generated. For a field `K` with `G^p ⊆ K ⊆ G`, the value group `Γ_K` contains `Γ_G ^ p`, since `v(x) ^ p = v(x ^ p)` with `x ^ p ∈ K`.

## The scope

* The fields are subfields of one field (`Ω` or `G`). The isomorphism `G^p ≅ F` of link L10 (box D10) is not used here.
* The rationality of the fields of the chain (the induction with Part I of Theorem A11.1) is not proved here. It needs box D12.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Chapter 6, Lemma 6.2.1 (Chapter 7 cites it with the same number, for example in Section 7.2) and Remark 6.9.17.
* The research notes on Target T3, R4 (Proposition R4.8), A11 (link L11) and the blueprint L2 (box C11).
-/

open Polynomial Module Singularity.T3CompletionDegree Singularity.T3ClosurePDegree

namespace Singularity

namespace T3IndexChain

section Chain

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **A step of degree `p`.** Let `E` be a subfield of `Ω`, and let `a ∉ E` with `a ^ p ∈ E`. Then `[E(a) : E] = p`. The polynomial `X ^ p - a ^ p` is irreducible over `E`, since its only root in `Ω` is `a`. -/
theorem relfinrank_closure_insert_eq {E : Subfield Ω} {a : Ω} (ha : a ∉ E) (hap : a ^ p ∈ E) :
    E.relfinrank (Subfield.closure (insert a (E : Set Ω))) = p := by
  set c : E := ⟨a ^ p, hap⟩ with hc
  have hq : aeval a (X ^ p - C c) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr rfl
  have hirr : Irreducible (X ^ p - C c) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => ha ?_
    have h : (b : Ω) ^ p = a ^ p := congrArg Subtype.val hb
    have hba : (b : Ω) = a := frobenius_inj Ω p (by rw [frobenius_def, frobenius_def, h])
    rw [← hba]
    exact b.2
  have hmon : (X ^ p - C c).Monic := monic_X_pow_sub_C c hp.out.ne_zero
  have hne : (X ^ p - C c : E[X]) ≠ 0 := X_pow_sub_C_ne_zero hp.out.pos c
  have hint : IsIntegral E a := isAlgebraic_iff_isIntegral.mp ⟨_, hne, hq⟩
  rw [relfinrank_closure_insert hint, ← minpoly.eq_of_irreducible_of_monic hirr hq hmon,
    natDegree_X_pow_sub_C]

/-- The chain from the bottom, by induction on the degree `[L : E] = d`. -/
theorem exists_chain_up_aux {L : Subfield Ω} (d : ℕ) :
    ∀ E : Subfield Ω, E ≤ L → (∀ x ∈ L, x ^ p ∈ E) → E.relfinrank L = d → d ≠ 0 →
      ∃ (r : ℕ) (F : ℕ → Subfield Ω), F 0 = E ∧ F r = L ∧ p ^ r = d ∧
        (∀ s ≤ r, E ≤ F s ∧ F s ≤ L) ∧
        ∀ s < r, F s ≤ F (s + 1) ∧ (F s).relfinrank (F (s + 1)) = p := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro E hEL hpow hd hd0
  by_cases hLE : L ≤ E
  · have hEq : E = L := le_antisymm hEL hLE
    subst hEq
    refine ⟨0, fun _ => E, rfl, rfl, ?_, fun s _ => ⟨le_rfl, le_rfl⟩, fun s hs => absurd hs
      (Nat.not_lt_zero _)⟩
    rw [← hd, Subfield.relfinrank_self, pow_zero]
  · obtain ⟨a, haL, haE⟩ := Set.not_subset.mp hLE
    set E' := Subfield.closure (insert a (E : Set Ω)) with hE'
    have hEE' : E ≤ E' := fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem a hx)
    have hE'L : E' ≤ L := by
      rw [hE', Subfield.closure_le]
      rintro x (rfl | hx)
      · exact haL
      · exact hEL hx
    have hstep : E.relfinrank E' = p := relfinrank_closure_insert_eq haE (hpow a haL)
    have hmul := Subfield.relfinrank_mul_relfinrank hEE' hE'L
    rw [hstep, hd] at hmul
    have hx0 : E'.relfinrank L ≠ 0 := fun h => hd0 (by rw [← hmul, h, mul_zero])
    have hlt : E'.relfinrank L < d := by
      rw [← hmul]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hx0) hp.out.one_lt
    obtain ⟨r, F, h0, hr, hpr, hbet, hsteps⟩ :=
      ih _ hlt E' hE'L (fun x hx => hEE' (hpow x hx)) rfl hx0
    refine ⟨r + 1, fun s => match s with
      | 0 => E
      | t + 1 => F t, rfl, hr, ?_, ?_, ?_⟩
    · rw [pow_succ, hpr, mul_comm, hmul]
    · intro s hs
      match s, hs with
      | 0, _ => exact ⟨le_rfl, hEL⟩
      | t + 1, hs =>
        obtain ⟨h1, h2⟩ := hbet t (by omega)
        exact ⟨hEE'.trans h1, h2⟩
    · intro s hs
      match s, hs with
      | 0, _ =>
        refine ⟨?_, ?_⟩
        · change E ≤ F 0
          rw [h0]
          exact hEE'
        · change E.relfinrank (F 0) = p
          rw [h0]
          exact hstep
      | t + 1, hs => exact hsteps t (by omega)

/-- **The chain of Proposition R4.8.** Let `E ≤ L` be subfields of `Ω` with `x ^ p ∈ E` for each `x ∈ L` (that is, `L^p ⊆ E`), and with `[L : E]` finite. Then there are `r` and a chain `L = E_0 ⊇ E_1 ⊇ ... ⊇ E_r = E` with `[L : E] = p ^ r`, `[E_s : E_{s+1}] = p`, `E ⊆ E_s ⊆ L`, and `E_s^p ⊆ E_{s+1}`. This is the chain of Proposition R4.8 and of Remark 6.9.17 of Volume 9. -/
theorem exists_chain {E L : Subfield Ω} (hEL : E ≤ L) (hpow : ∀ x ∈ L, x ^ p ∈ E)
    (hfin : E.relfinrank L ≠ 0) :
    ∃ (r : ℕ) (K : ℕ → Subfield Ω), K 0 = L ∧ K r = E ∧ p ^ r = E.relfinrank L ∧
      (∀ s ≤ r, E ≤ K s ∧ K s ≤ L) ∧
      ∀ s < r, K (s + 1) ≤ K s ∧ (K (s + 1)).relfinrank (K s) = p ∧
        ∀ x ∈ K s, x ^ p ∈ K (s + 1) := by
  obtain ⟨r, F, h0, hr, hpr, hbet, hsteps⟩ :=
    exists_chain_up_aux (L := L) _ E hEL hpow rfl hfin
  refine ⟨r, fun s => F (r - s), by simpa using hr, by simpa using h0, hpr,
    fun s _ => hbet (r - s) (Nat.sub_le r s), fun s hs => ?_⟩
  have hrs : r - s = r - (s + 1) + 1 := by omega
  obtain ⟨h1, h2⟩ := hsteps (r - (s + 1)) (by omega)
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · change F (r - (s + 1)) ≤ F (r - s)
    rw [hrs]
    exact h1
  · change (F (r - (s + 1))).relfinrank (F (r - s)) = p
    rw [hrs]
    exact h2
  · exact (hbet (r - (s + 1)) (by omega)).1 (hpow x ((hbet (r - s) (by omega)).2 hx))

omit [CharP Ω p] in
/-- **The `p`-degree in a finite extension.** Volume 9, Lemma 6.2.1, of the handbook, in the form of link L11 of A11. Let `E ≤ K ≤ L` be subfields of `Ω` with `[L : E]` finite. Then `[K : K^p] = [L : L^p]`. So if `L` is of the analytic regime, then `K` is of the analytic regime. -/
theorem pDegree_eq_of_le_of_le [CharP Ω p] {E K L : Subfield Ω} (hEK : E ≤ K) (hKL : K ≤ L)
    (hfin : E.relfinrank L ≠ 0) : pDegree K p = pDegree L p := by
  have h := Subfield.relfinrank_mul_relfinrank hEK hKL
  have hK : K.relfinrank L ≠ 0 := fun h0 => hfin (by rw [← h, h0, mul_zero])
  exact (pDegree_eq_of_relfinrank_ne_zero hKL hK).symm

/-- **The `p`-degree of `⊤`.** The `p`-degree of the subfield `⊤` of `Ω` is the `p`-degree of `Ω`. -/
theorem pDegree_top : pDegree (⊤ : Subfield Ω) p = pDegree Ω p := by
  rw [pDegree_eq_relfinrank]
  have h : (⊤ : Subfield Ω).map (frobenius Ω p) = pthPowers Ω p := by
    apply SetLike.coe_injective
    rw [coe_pthPowers_eq_range]
    ext x
    simp [frobenius_def]
  rw [h, Subfield.relfinrank_top_right]
  rfl

/-- **The chain of link L11.** Let `G` be a field of characteristic `p` of the analytic regime of rank `m` (`[G : G^p] = p ^ (m + 1)`), and let `E` be a subfield with `G^p ⊆ E`. Then `[G : E] = p ^ r` with `r ≤ m + 1`, and there is a chain `G = E_0 ⊇ E_1 ⊇ ... ⊇ E_r = E` with `[E_s : E_{s+1}] = p` and `E_s^p ⊆ E_{s+1}`. Each field `E_s` contains `E` and is of the analytic regime of rank `m` (Lemma 6.2.1). This is the chain of Proposition R4.8, as used in link L11 of A11. -/
theorem exists_chain_of_isAnalyticRegime {m : ℕ} (hG : IsAnalyticRegime Ω p m) (E : Subfield Ω)
    (hE : pthPowers Ω p ≤ E) :
    ∃ (r : ℕ) (K : ℕ → Subfield Ω), K 0 = ⊤ ∧ K r = E ∧ p ^ r = E.relfinrank ⊤ ∧ r ≤ m + 1 ∧
      (∀ s ≤ r, E ≤ K s ∧ IsAnalyticRegime (K s) p m) ∧
      ∀ s < r, K (s + 1) ≤ K s ∧ (K (s + 1)).relfinrank (K s) = p ∧
        ∀ x ∈ K s, x ^ p ∈ K (s + 1) := by
  have hpow : ∀ x ∈ (⊤ : Subfield Ω), x ^ p ∈ E := fun x _ =>
    hE (Subfield.subset_closure ⟨x, rfl⟩)
  -- `[G : G^p] = [G : E] [E : G^p]`.
  have hmul := Subfield.relfinrank_mul_relfinrank hE (le_top : E ≤ ⊤)
  have htop : (pthPowers Ω p).relfinrank ⊤ = p ^ (m + 1) := by
    rw [Subfield.relfinrank_top_right]
    exact hG
  rw [htop] at hmul
  have hfin : E.relfinrank ⊤ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmul
    exact pow_ne_zero _ hp.out.ne_zero hmul.symm
  obtain ⟨r, K, h0, hr, hpr, hbet, hsteps⟩ := exists_chain le_top hpow hfin
  refine ⟨r, K, h0, hr, hpr, ?_, fun s hs => ⟨(hbet s hs).1, ?_⟩, hsteps⟩
  · have hle : p ^ r ≤ p ^ (m + 1) := by
      rw [hpr, ← hmul]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_mul] at hmul
        exact pow_ne_zero _ hp.out.ne_zero hmul.symm)
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
  · rw [isAnalyticRegime_iff, pDegree_eq_of_le_of_le (hbet s hs).1 (hbet s hs).2 hfin,
      pDegree_top]
    exact hG

end Chain

section Sandwich

variable {A : Type*} [CommGroup A]

/-- **The sandwich lemma.** Let `Γ` and `H` be subgroups of a commutative group `A` with no `p`-torsion (`x ^ p = 1` gives `x = 1`), and assume `x ^ p ∈ H` for each `x ∈ Γ`. If `Γ` is not finitely generated, then `H` is not finitely generated. In additive notation: if `pΓ ⊆ H` and `Γ` is not finitely generated, then `H` is not finitely generated. This is the value group part of link L11 of A11. -/
theorem not_fg_of_pow_mem {p : ℕ} (htf : ∀ x : A, x ^ p = 1 → x = 1) {Γ H : Subgroup A}
    (hΓ : ¬ Γ.FG) (hH : ∀ x ∈ Γ, x ^ p ∈ H) : ¬ H.FG := by
  intro hfg
  apply hΓ
  rw [← Group.fg_iff_subgroup_fg] at hfg ⊢
  let f : Γ →* H :=
    { toFun := fun x => ⟨(x : A) ^ p, hH x x.2⟩
      map_one' := by
        ext
        simp
      map_mul' := fun x y => by
        ext
        simp [mul_pow] }
  have hf : Function.Injective f := by
    intro x y hxy
    have hxy' : (x : A) ^ p = (y : A) ^ p := congrArg Subtype.val hxy
    have h : ((x : A) * (y : A)⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, hxy', mul_inv_cancel]
    exact Subtype.ext (mul_inv_eq_one.mp (htf _ h))
  have hH' : Module.Finite ℤ (Additive H) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp hfg)
  have hΓ' : Module.Finite ℤ (Additive Γ) :=
    Module.Finite.of_injective (MonoidHom.toAdditive f).toIntLinearMap hf
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hΓ')

/-- **The sandwich for value groups.** Let `v` be a valuation of a field `G` of characteristic `p`, with a value group that is not finitely generated, and let `K` be a subfield of `G` with `x ^ p ∈ K` for each `x ∈ G` (that is, `G^p ⊆ K`). Then the value group of the restriction of `v` to `K` is not finitely generated. It lies between `Γ_G ^ p` and `Γ_G`. By `exists_chain_of_isAnalyticRegime`, this applies to each field of the chain of link L11. -/
theorem not_fg_valueGroup_comap {G Γ₀ : Type*} [Field G] [LinearOrderedCommGroupWithZero Γ₀]
    {p : ℕ} (hp0 : p ≠ 0) (v : Valuation G Γ₀) (hv : ¬ (v : G →*₀ Γ₀).valueGroup.FG)
    (K : Subfield G) (hK : ∀ x : G, x ^ p ∈ K) :
    ¬ ((v.comap K.subtype : Valuation K Γ₀) : K →*₀ Γ₀).valueGroup.FG := by
  refine not_fg_of_pow_mem (p := p) (fun x hx => (pow_eq_one_iff_left hp0).mp hx) hv
    fun u hu => ?_
  rw [← SetLike.mem_coe, ← MonoidWithZeroHom.valueMonoid_eq_valueGroup'] at hu ⊢
  obtain ⟨x, hx⟩ := hu
  refine ⟨⟨x ^ p, hK x⟩, ?_⟩
  change v (x ^ p) = ((u ^ p : Γ₀ˣ) : Γ₀)
  rw [map_pow, Units.val_pow_eq_pow_val]
  exact congrArg (· ^ p) hx

end Sandwich

end T3IndexChain

end Singularity
