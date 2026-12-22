/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GenericFrame
import Singularity.Flows.Proof.Large.Defs
import Singularity.Flows.Proof.Large.GaussPoint
import Singularity.Flows.Proof.Large.StabBoxPow

/-!
# Orthonormal boxes

Let `K'` be a spherically complete subfield of a valued field `Ω` with every value, `s = (s_1, …, s_e)` a Gauss point
over `K'` and `t ∈ Ω` such that `1, t, …, t ^ (n - 1)` are linearly independent over `K'(s)`. For a finite set `D` of
exponents, the box `s ^ I t ^ k` with `I ∈ D` and `k < n` is linearly independent over `K'`
(`linearIndependent_prod_pow_mul_pow` in `Large/StabBoxPow.lean`). Its span over `K'` has an orthonormal basis of
elements of absolute value `1` whose residues are linearly independent over the residue field of `K'`
(`exists_unitBox_res_linearIndependent`). Each member is `∑_k A_k(s) t ^ k` with the exponents of the `A_k` in `D`. For
`D` the exponents of total degree at most `m`, this gives `n · N(m)` elements with independent residues, which is the
count that bounds the residue degree from below.

The orthonormal basis comes from `Arc.exists_orthonormal_span_combination`. Its size is the dimension of the
span, so it equals the size of the box (`exists_unitOrthonormal_of_linearIndependent`). Residues of an orthonormal
family are independent (`linearIndependent_res_of_sum_eq_sup`): lift a relation `∑ ḡ_j ȳ_j = 0` to `c_j ∈ K'` with
`|c_j| ≤ 1`. The sum `∑ c_j y_j` has residue `0`, so absolute value `< 1`, while orthonormality makes it `max |c_j|`,
which is `1` unless every `ḡ_j` is `0`.

Example: for `e = 1`, `D = {0, 1}` and `n = 2`, the box is `1, s, t, s t`.

## Source

The orthonormal boxes and the count of their residues follow the anonymous Lean proof of resolution of singularities
posted by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal MvPolynomial

namespace Singularity.LargeField.Stab

variable {Ω : Type*} [Field Ω] {v : Valuation Ω ℝ≥0} {K' : Subfield Ω}

section Orthonormal

variable {ι : Type*} [Fintype ι]

/-- A member of a family that is orthonormal over `K'` has absolute value `1`. -/
theorem unit_valuation_of_sum_eq_sup {y : ι → Ω}
    (hy : ∀ a : ι → K', v (∑ i, (a i : Ω) * y i) = Finset.univ.sup fun i => v (a i : Ω)) (j : ι) :
    v (y j) = 1 := by
  classical
  have h := hy (Pi.single j 1)
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij])
    (fun hj => (hj (Finset.mem_univ j)).elim)] at h
  rw [Pi.single_eq_same, OneMemClass.coe_one, one_mul] at h
  rw [h]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  · have h1 : v (((Pi.single j (1 : K') : ι → K') j : K') : Ω) = 1 := by simp
    exact h1.symm.trans_le
      (Finset.le_sup (f := fun i => v (((Pi.single j (1 : K') : ι → K') i : K') : Ω)) (Finset.mem_univ j))

/-- **Residues of an orthonormal family.** A family that is orthonormal over `K'` has residues linearly independent
over the residue field of `K'`. -/
theorem linearIndependent_res_of_sum_eq_sup {y : ι → Ω}
    (hy : ∀ a : ι → K', v (∑ i, (a i : Ω) * y i) = Finset.univ.sup fun i => v (a i : Ω)) :
    LinearIndependent (resSubfield v K') fun i => res v (y i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  have hlift : ∀ j, ∃ c ∈ K', v c ≤ 1 ∧ res v c = (g j : ResidueField v) := fun j => (g j).2
  choose c hcK hc1 hcres using hlift
  have hy1 := unit_valuation_of_sum_eq_sup hy
  have hterm : ∀ j, v (c j * y j) ≤ 1 := fun j => by
    rw [map_mul, hy1 j, mul_one]
    exact hc1 j
  have hsum1 : v (∑ j, c j * y j) ≤ 1 := Valuation.map_sum_le _ fun j _ => hterm j
  have hres : res v (∑ j, c j * y j) = 0 := by
    rw [res_sum _ fun j _ => hterm j]
    simp_rw [res_mul (hc1 _) (hy1 _).le, hcres]
    exact hg
  have hci : v (c i) = 1 :=
    (res_ne_zero_iff (hc1 i)).1 (by rw [hcres]; exact fun h => hgi (by exact_mod_cast h))
  have hlt := (res_eq_zero_iff hsum1).1 hres
  have hle := Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  rw [show (Finset.univ.sup fun j => v (c j)) = v (∑ j, c j * y j) from (hy fun j => ⟨c j, hcK j⟩).symm,
    hci] at hle
  exact absurd hlt (not_lt.2 hle)

/-- **Orthonormal bases of finite spans.** Over a spherically complete `K'` with every value, the span of a family `x`
linearly independent over `K'` has an orthonormal basis `y` indexed by the same type, each `y_j` a combination of the
`x_i`. -/
theorem exists_unitOrthonormal_of_linearIndependent (hsc : IsSphericallyComplete (v.comap K'.subtype))
    (hval : ∀ r : ℝ≥0, ∃ x ∈ K', v x = r) {x : ι → Ω} (hx : LinearIndependent K' x) :
    ∃ y : ι → Ω, (∀ j, ∃ a : ι → K', y j = ∑ i, (a i : Ω) * x i) ∧
      ∀ a : ι → K', v (∑ j, (a j : Ω) * y j) = Finset.univ.sup fun j => v (a j : Ω) := by
  classical
  have hw : Function.Surjective (v.comap K'.subtype) := fun r => by
    obtain ⟨z, hz, hzr⟩ := hval r
    exact ⟨⟨z, hz⟩, hzr⟩
  obtain ⟨r, e, hcomb, horth, hspan⟩ :=
    Arc.exists_orthonormal_span_combination K'.subtype (w' := v) (fun _ => rfl) hsc hw (Finset.univ.image x)
  have hcomb' : ∀ i, ∃ a : ι → K', e i = ∑ j, (a j : Ω) * x j := fun i => by
    obtain ⟨a, ha⟩ := hcomb i
    refine ⟨fun j => a (x j), ?_⟩
    rw [ha, Finset.sum_image fun j _ k _ h => hx.injective h]
    rfl
  have he : LinearIndependent K' e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h := horth a
    rw [show ∑ i, K'.subtype (a i) * e i = 0 from ha, map_zero] at h
    have hi := Model.valuation_le_rowNorm (w := v.comap K'.subtype) a i
    rw [← h, nonpos_iff_eq_zero, Valuation.comap_apply, map_eq_zero] at hi
    simpa using hi
  have hspanEq : Submodule.span K' (Set.range e) = Submodule.span K' (Set.range x) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      obtain ⟨a, ha⟩ := hcomb' i
      rw [ha]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (a j) (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      obtain ⟨a, ha⟩ := hspan (x j) (Finset.mem_image_of_mem x (Finset.mem_univ j))
      rw [ha]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)
  -- The size step: both families are independent with the same span, so `card ι = r`.
  have hcard : Fintype.card ι = r := by
    rw [← finrank_span_eq_card hx, ← hspanEq, finrank_span_eq_card he, Fintype.card_fin]
  let σ : ι ≃ Fin r := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => e (σ j), fun j => hcomb' (σ j), fun a => ?_⟩
  calc v (∑ j, (a j : Ω) * e (σ j)) = v (∑ i, K'.subtype (a (σ.symm i)) * e i) := by
        rw [← Equiv.sum_comp σ.symm]
        simp
    _ = Model.rowNorm (v.comap K'.subtype) fun i => a (σ.symm i) := horth _
    _ = Finset.univ.sup fun j => v (a j : Ω) := by
        refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
        · exact Finset.le_sup (f := fun j => v (a j : Ω)) (Finset.mem_univ _)
        · simpa using Model.valuation_le_rowNorm (w := v.comap K'.subtype) (fun i => a (σ.symm i)) (σ j)

end Orthonormal

section Box

variable {e n : ℕ} {s : Fin e → Ω} {t : Ω}

/-- **Orthonormal boxes.** Let `K'` be spherically complete with every value, `s` a Gauss point over `K'`, and
`1, t, …, t ^ (n - 1)` linearly independent over `K'(s)`. For a finite set `D` of exponents there are `|D| · n`
elements `y_j = ∑_k A_k(s) t ^ k`, with the exponents of the `A_k` in `D`, that are orthonormal over `K'`, have
absolute value `1`, and have residues linearly independent over the residue field of `K'`.

The hypothesis `ht` is discharged by the primitive element step: the minimal polynomial of `t` over the closure `Kc` of
`K'(s)` has degree `n`, so the powers of `t` below `n` are independent over `Kc`, hence over `K'(s) ≤ Kc`. -/
theorem exists_unitBox_res_linearIndependent (H : IsGaussPoint v K' s)
    (hsc : IsSphericallyComplete (v.comap K'.subtype)) (hval : ∀ r : ℝ≥0, ∃ x ∈ K', v x = r)
    (ht : LinearIndependent (K' ⊔ Subfield.closure (Set.range s) : Subfield Ω) fun k : Fin n => t ^ (k : ℕ))
    (D : Finset (Fin e →₀ ℕ)) :
    ∃ y : D × Fin n → Ω,
      (∀ j, ∃ A : Fin n → MvPolynomial (Fin e) K', (∀ k, (A k).support ⊆ D) ∧
        y j = ∑ k, aeval s (A k) * t ^ (k : ℕ)) ∧
      (∀ a : D × Fin n → K', v (∑ j, (a j : Ω) * y j) = Finset.univ.sup fun j => v (a j : Ω)) ∧
      (∀ j, v (y j) = 1) ∧
      LinearIndependent (resSubfield v K') fun j => res v (y j) := by
  classical
  obtain ⟨y, hcomb, horth⟩ :=
    exists_unitOrthonormal_of_linearIndependent hsc hval (linearIndependent_prod_pow_mul_pow H ht D)
  refine ⟨y, fun j => ?_, horth, unit_valuation_of_sum_eq_sup horth,
    linearIndependent_res_of_sum_eq_sup horth⟩
  obtain ⟨a, ha⟩ := hcomb j
  refine ⟨fun k => ∑ I : D, monomial (I : Fin e →₀ ℕ) (a (I, k)), fun k d hd => ?_, ?_⟩
  · obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum hd)
    rw [Finset.mem_singleton.1 (support_monomial_subset hI)]
    exact I.2
  · rw [ha, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [aeval_boxPoly_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    dsimp only
    ring

end Box

end Singularity.LargeField.Stab
