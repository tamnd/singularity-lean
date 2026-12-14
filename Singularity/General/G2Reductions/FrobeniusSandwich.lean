/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G3Known.KnownInputs
import Singularity.General.G4LayerI.Parts
import Singularity.Valuation.T7Tower
import Singularity.Valuation.DefectOneFinitelyGenerated

/-!
# The Frobenius sandwich

This file proves the parts of sub-target G2.3 of the target tree that are true: note 08, Proposition 4.2.1, and the corrected form of Corollary 4.2.2. Local uniformization on a cell `(r, s)` follows from the theorem of Temkin (the field `inseparable` of `Singularity.General.KnownInputs`, G3.6) and the ascent along one `p`-th root on the same cell, in the form with a regular center. With the theorem of Temkin, the two are equivalent.

* Target: G2.3.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 2 (Reductions) and Section 5.1, the tower equivalence (Theorem 5.1.11, Remark 5.1.13); Volume 9, Section 2.8; the textbook, Section 11.1 (Remark 11.1.9).
* Status: proved, with the theorem of Temkin as a hypothesis. The form of Corollary 4.2.2 of note 08 with the ascent in the form with local uniformization is not proved. See the section on the gap.
* Source: note 08, Section 4.2; note 20, Sections 3 (G2.3) and 6 (G5); note 34; issue G2.3-1; tracking issues #1233 and #1236.

## The setting

Let `k` be an algebraically closed field of characteristic `p`. A valuation subring `V` of a field `K/k` is in the cell `(r, s)` (`Singularity.General.InCell k r s V`) if `trdeg_k K = r + s`, `V` has rank 1, the residue field of `V` is algebraic over `k`, and the rational rank of `V` is `r`. Local uniformization on the cell is `Singularity.LocalUniformizationCellAlgClosed p r s`.

The ascent on the cell has two forms. Both are definitions of propositions in this file, not axioms.

* `PthRootAscentCell p r s` (the form with a regular center, note 02 G5, `T7^rc`, the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Definition 5.1.5 (the ascent, the descent and their weaker forms)). Let `(K, V)` be in the cell, let `a ∈ K` not be a `p`-th power, let `L = K(z)` with `z ^ p = a`, and let `W` be a valuation subring of `L` over `V`. For each finite set `t`: if `V` has a regular center on an affine model of `K/k` that contains `t`, then `W` has a regular center on an affine model of `L/k` that contains `t`. This is `Singularity.RegularCenterPthRootStep p (r + s)` with the extra condition that `V` is in the cell `(r, s)`.
* `PthRootAscentCellLU p r s` (the form with local uniformization, note 20 G5 as written). With the same data: if `V` has local uniformization, then `W` has local uniformization.

## The paper proof

Step 1 (`cell_eq_of_algebraic`). Let `L/K` be a finite extension of fields over `k`, let `W` be a valuation subring of `L`, and let `V = W ∩ K`. Then `trdeg_k L = trdeg_k K`, because `L/K` is algebraic. The value group of `V` is a subgroup of the value group of `W` of index at most `[L : K]`. So the quotient is torsion and the two groups have the same rational rank (`Singularity.T7ClassGeneral.rationalRank_comap_eq_of_finiteDimensional`). For the same reason, `V` has rank 1 if and only if `W` has rank 1. The residue field of `W` is finite over the residue field of `V`, of degree at most `[L : K]` (`Singularity.finiteDimensional_residueField_of_finiteDimensional`). So the two residue fields have the same transcendence degree over `k` (`residueTrdeg_comap_eq_of_finiteDimensional`). Thus `V` is in the cell `(r, s)` if and only if `W` is in the cell `(r, s)` (`inCell_comap_iff`).

Step 2 (`lu_transport_frobenius`). Let `k` be perfect of exponential characteristic `p`, let `q = p ^ m`, and let `L ^ q ⊆ L` be the field of `q`-th powers. The map `φ : L → L ^ q`, `y ↦ y ^ q`, is an isomorphism of rings (`frobeniusFieldEquiv`). It is not `k`-linear: it is semilinear over the automorphism `c ↦ c ^ q` of `k`. Since `k` is perfect, `φ` maps the image of `k` onto the image of `k`. So for an affine model `A = k[g]` of `L/k`, the ring `φ(A) = k[φ(g)]` is an affine model of `L ^ q / k`. The valuation subring `W ∩ L ^ q` corresponds to `W`, because `y ^ q ∈ W` if and only if `y ∈ W`. The isomorphism maps the local ring of `A` at the center of `W` onto the local ring of `φ(A)` at the center of `W ∩ L ^ q`, so it keeps regularity. A finite set `t ⊆ W` corresponds to `φ(t)`. Thus `W` has local uniformization if and only if `W ∩ L ^ q` has local uniformization. The proof works for each isomorphism of rings that maps the image of `k` onto the image of `k` (`HasRegularCenter.map_ringEquiv` and `hasLocalUniformization_iff_of_ringEquiv`). For `L = K ^ (1 / q)` this is the case `K ^ (1 / q) ≅ K` of note 20.

Step 3 (note 08, Proposition 4.2.1, `lu_of_lu_purelyInseparable_of_ascentLU`). Let `(F, V)` be in the cell, let `L/F` be finite and purely inseparable, and let `W` be the valuation subring of `L` over `V`. Assume that `W` has local uniformization. Let `q = p ^ N` be the exponent of `L/F`, so `y ^ q ∈ F` for each `y ∈ L`. Let `K₀ ⊆ F` be the image of `y ↦ y ^ q`. By Step 2, applied to the isomorphism `L ≅ K₀`, the restriction `V ∩ K₀` has local uniformization. The extension `F/K₀` is finite and purely inseparable, so it is a tower `K₀ = E₀ ⊆ E₁ ⊆ ... ⊆ E_t = F` of steps `E_{j+1} = E_j(c_j ^ (1/p))` with `c_j ∉ E_j ^ p` (`Singularity.exists_purelyInseparable_tower_from`). Each `F/E_j` is finite, so by Step 1 each `(E_j, V ∩ E_j)` is in the cell of `(F, V)`. If the ascent in the form with local uniformization holds on the cell, then an induction on `j` gives local uniformization of `V`. This step was checked as written in note 08 and is correct.

Step 4 (the theorem of Temkin, the gap and the fix). Corollary 4.2.2 of note 08 says that the theorem of Temkin and the ascent on the cell give local uniformization on the cell, by Step 3. The theorem of Temkin (`Singularity.localUniformization_inseparable`, [Tem13, Theorem 1.3.2]) gives, for each finite set `s ⊆ V`, a finite purely inseparable extension `L_s` and a regular center of `W_s` on one affine model of `L_s` that contains `s`. The field `L_s` depends on `s`, and `W_s` gets one regular center, not local uniformization. So the hypothesis of Step 3 does not hold. Step 3 for `K' = L_s` would need local uniformization of `(L_s, W_s)`, which is in the same cell as `(F, V)` by Step 1, so that argument is circular. The Frobenius descent of the one regular center gives one regular center of `V ∩ K₀` that contains `s ^ q`, not local uniformization of `V ∩ K₀`. The ascent in the form with local uniformization needs local uniformization at the bottom of the tower, so it cannot start. This is the gap. Remark 11.1.9 of the textbook records the same gap for Target T7, and the handbook records it in the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Remark 5.1.13 (the statements of the plan).

The fix is the ascent in the form with a regular center, with the finite set fixed through the tower (`lu_cell_of_inseparableLU_of_ascent`). Let `s ⊆ V` be finite. The theorem of Temkin and the Frobenius descent give `q = p ^ N`, a field `K₀ ⊆ F` with `F ^ q ⊆ K₀`, and a regular center of `V ∩ K₀` that contains `s ^ q` (`Singularity.IsInT7Class.exists_pthRoot_tower`). Each field `E_j` of the tower from `K₀` to `F` is in the cell, by Step 1. The ascent with a regular center moves the regular center up one step at a time, with the same finite set, to a regular center of `V` on an affine model `A` of `F/k` that contains `s ^ q` (`hasRegularCenter_of_pthRootAscentCell`). The local ring `T_A` of `A` at the center is regular, so it is integrally closed. It contains `x ^ q` for `x ∈ s`, so it contains `x`. So the model `k[A, s]` has the same local ring at the center, and it contains `s` (`Singularity.HasRegularCenter.union_of_pow_mem`). This gives local uniformization on the cell.

Step 5 (the converse, `pthRootAscentCell_of_lu_cell`). Assume local uniformization on the cell. Let `(K, V)`, `L = K(z)`, `W` and `t` be as in the ascent. The extension `L/K` is finite, so `L/k` is a function field and `(L, W)` is in the cell, by Step 1. The set `t` lies in the model, so in `V`, and its image lies in `W`. Local uniformization of `W` gives a regular center that contains the image of `t`. With Step 4, the theorem of Temkin gives the equivalence `lu_cell_iff_ascent`. The form with a regular center also gives the form with local uniformization (`pthRootAscentCellLU_of_pthRootAscentCell`, as in Exercise 11.1.2 of the textbook).

## Main definitions

* `PthRootAscentCell p r s`: the ascent along one `p`-th root on the cell `(r, s)`, in the form with a regular center.
* `PthRootAscentCellLU p r s`: the same ascent in the form with local uniformization.
* `frobeniusFieldEquiv m`: the isomorphism of rings `L ≅ L ^ (p ^ m)`, `y ↦ y ^ p ^ m`.

## Main results

* `residueTrdeg_comap_eq_of_finiteDimensional`, `cell_eq_of_algebraic` and `inCell_comap_iff`: Step 1. The cell data do not change under a finite extension.
* `HasRegularCenter.map_ringEquiv` and `hasLocalUniformization_iff_of_ringEquiv`: a regular center and local uniformization move along an isomorphism of rings that maps the image of `k` onto the image of `k`.
* `lu_transport_frobenius`: Step 2. `W` has local uniformization if and only if `W ∩ L ^ q` has local uniformization.
* `lu_of_lu_purelyInseparable_of_ascentLU`: Step 3, note 08, Proposition 4.2.1.
* `hasRegularCenter_of_pthRootAscentCell`: the ascent with a regular center moves a regular center up a finite purely inseparable tower in the cell.
* `lu_cell_of_inseparableLU_of_ascent`: Step 4. The theorem of Temkin and the ascent with a regular center on the cell give local uniformization on the cell.
* `pthRootAscentCell_of_lu_cell` and `lu_cell_iff_ascent`: Step 5. With the theorem of Temkin, local uniformization on the cell is equivalent to the ascent with a regular center on the cell.
* `pthRootAscentCellLU_of_pthRootAscentCell`: the form with a regular center gives the form with local uniformization.

## What is not proved

* The theorem of Temkin is a hypothesis: the field `inseparable` of `Singularity.General.KnownInputs`. The ascent on the cell is a hypothesis. It is open for `r + s ≥ 4` in the open parts of the cell (target G5).
* The file does not prove that the theorem of Temkin and `PthRootAscentCellLU p r s` give local uniformization on the cell. This is the claim of note 08, Corollary 4.2.2, and of note 20, G2.3 (ii) and G5, in the form with local uniformization. Step 4 explains why the proof of note 08 does not give it.
* The descent form (iii) of note 20, G2.3, is not in this file.

## References

* Note 08, Section 4.2 (Proposition 4.2.1, Corollary 4.2.2).
* The archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 5.1, the tower equivalence (Theorem 5.1.11, Proposition 5.1.12, Remark 5.1.13), and Volume 9, Section 2.8.
* The textbook, Section 11.1 (Remark 11.1.9, Exercise 11.1.2).
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
-/

open IntermediateField Module IsLocalRing

universe u

namespace Singularity.General

open Singularity.T7ClassGeneral Singularity.T7Tower

section Cell

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L] [FiniteDimensional K L] (W : ValuationSubring L) [Algebra k W]
  [IsScalarTower k W L] [Algebra k (W.comap (algebraMap K L))]
  [IsScalarTower k (W.comap (algebraMap K L)) K]

/-- **The residue transcendence degree does not change under a finite extension.** Let `L/K` be finite, let `W` be a valuation subring of `L`, and let `V = W ∩ K`. Then the residue field of `W` is finite over the residue field of `V`, so the two residue fields have the same transcendence degree over `k`. -/
theorem residueTrdeg_comap_eq_of_finiteDimensional :
    residueTrdeg k (W.comap (algebraMap K L)) = residueTrdeg k W := by
  let φ := ValuationSubring.residueFieldComapMap K W
  have hφ : ∀ c : k, φ (algebraMap k (ResidueField (W.comap (algebraMap K L))) c) =
      algebraMap k (ResidueField W) c := fun c => by
    rw [IsScalarTower.algebraMap_apply k (W.comap (algebraMap K L))
        (ResidueField (W.comap (algebraMap K L))), ResidueField.algebraMap_eq,
      ValuationSubring.residueFieldComapMap_residue,
      IsScalarTower.algebraMap_apply k W (ResidueField W), ResidueField.algebraMap_eq]
    congr 1
    apply Subtype.ext
    rw [ValuationSubring.coe_restrictAlgebraMap_apply]
    have h1 : ((algebraMap k (W.comap (algebraMap K L)) c : W.comap (algebraMap K L)) : K) =
        algebraMap k K c :=
      (IsScalarTower.algebraMap_apply k (W.comap (algebraMap K L)) K c).symm
    rw [h1, ← IsScalarTower.algebraMap_apply k K L c, IsScalarTower.algebraMap_apply k W L c]
    rfl
  let _ : Algebra (ResidueField (W.comap (algebraMap K L))) (ResidueField W) := φ.toAlgebra
  have : IsScalarTower k (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
    IsScalarTower.of_algebraMap_eq fun c => (hφ c).symm
  have : FiniteDimensional (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
    finiteDimensional_residueField_of_finiteDimensional (K := K) W fun c hc =>
      ⟨residue (W.comap (algebraMap K L)) ⟨c, ValuationSubring.mem_comap.2 hc⟩, by
        change φ (residue (W.comap (algebraMap K L)) ⟨c, _⟩) = _
        rw [ValuationSubring.residueFieldComapMap_residue]
        rfl⟩
  exact (trdeg_eq_of_finiteDimensional (K := ResidueField (W.comap (algebraMap K L)))
    (M := ResidueField W)).symm

/-- **The cell data do not change under a finite extension** (note 08, Proposition 4.2.1, part 2). Let `L/K` be finite, let `W` be a valuation subring of `L`, and let `V = W ∩ K`. Then `K` and `L` have the same transcendence degree over `k`, `V` has rank 1 if and only if `W` has rank 1, and `V` and `W` have the same rational rank and the same residue transcendence degree. A finite purely inseparable extension is a special case. -/
theorem cell_eq_of_algebraic :
    Algebra.trdeg k K = Algebra.trdeg k L ∧
      (ringKrullDim (W.comap (algebraMap K L)) = 1 ↔ ringKrullDim W = 1) ∧
      rationalRank (W.comap (algebraMap K L)) = rationalRank W ∧
      residueTrdeg k (W.comap (algebraMap K L)) = residueTrdeg k W :=
  ⟨(trdeg_eq_of_finiteDimensional (K := K) (M := L)).symm,
    ⟨ringKrullDim_eq_one_of_finiteDimensional W,
      ringKrullDim_comap_eq_one_of_finiteDimensional W⟩,
    rationalRank_comap_eq_of_finiteDimensional W, residueTrdeg_comap_eq_of_finiteDimensional W⟩

/-- **A finite extension stays in the cell.** Let `L/K` be finite and let `W` be a valuation subring of `L`. Then `W ∩ K` is in the cell `(r, s)` if and only if `W` is in the cell `(r, s)`. -/
theorem inCell_comap_iff {r s : ℕ} :
    InCell k r s (W.comap (algebraMap K L)) ↔ InCell k r s W := by
  obtain ⟨htr, hdim, hrr, hres⟩ := cell_eq_of_algebraic (k := k) (K := K) W
  unfold InCell
  rw [htr, hdim, hrr, hres]

end Cell

section Transport

variable {k K K' : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

/-- **A regular center moves along an isomorphism of rings that keeps `k`.** Let `e : K ≅ K'` be an isomorphism of rings that maps the image of `k` onto the image of `k`. It need not be `k`-linear. Let `V'` be a valuation subring of `K'`. If `V' ∘ e` has a regular center on an affine model of `K/k` that contains `S`, then `V'` has a regular center on an affine model of `K'/k` that contains `e(S)`. For an affine model `A = k[g]`, the image `e(A)` is the affine model `k[e(g)]`, and `e` maps the local ring at the center onto the local ring at the center. -/
theorem HasRegularCenter.map_ringEquiv (e : K ≃+* K')
    (he : ∀ c : k, ∃ d : k, e (algebraMap k K c) = algebraMap k K' d)
    (he' : ∀ d : k, ∃ c : k, e (algebraMap k K c) = algebraMap k K' d)
    {V' : ValuationSubring K'} {S : Set K} (h : HasRegularCenter k (V'.comap e.toRingHom) S) :
    HasRegularCenter k V' (e '' S) := by
  classical
  obtain ⟨A, hAV, ⟨⟨g, hg⟩, hfrac⟩, hSA, hreg⟩ := h
  set A' : Subalgebra k K' := Algebra.adjoin k ((g.image e : Finset K') : Set K')
  have hR : ∀ d : k, algebraMap k K' d ∈ A.toSubring.map e.toRingHom := fun d => by
    obtain ⟨c, hc⟩ := he' d
    exact ⟨algebraMap k K c, A.algebraMap_mem c, hc⟩
  have h1 : A'.toSubring ≤ A.toSubring.map e.toRingHom := by
    let RA : Subalgebra k K' := { A.toSubring.map e.toRingHom with algebraMap_mem' := hR }
    have hle : A' ≤ RA := by
      refine Algebra.adjoin_le fun z hz => ?_
      rw [Finset.coe_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hxA : x ∈ A := by
        rw [← hg]
        exact Algebra.subset_adjoin hx
      exact ⟨x, hxA, rfl⟩
    exact fun z hz => hle hz
  have h2 : A.toSubring.map e.toRingHom ≤ A'.toSubring := by
    let P : Subalgebra k K :=
      { A'.toSubring.comap e.toRingHom with
        algebraMap_mem' := fun c => by
          obtain ⟨d, hd⟩ := he c
          change e (algebraMap k K c) ∈ A'
          rw [hd]
          exact A'.algebraMap_mem d }
    have hle : A ≤ P := by
      rw [← hg]
      refine Algebra.adjoin_le fun x hx => ?_
      change e x ∈ A'
      exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem e hx))
    rintro _ ⟨y, hy, rfl⟩
    exact hle hy
  have hA' : A'.toSubring = A.toSubring.map e.toRingHom := le_antisymm h1 h2
  have hA'V : ∀ a : A', (a : K') ∈ V' := by
    rintro ⟨a, ha⟩
    obtain ⟨y, hy, rfl⟩ := h1 ha
    exact hAV ⟨y, hy⟩
  refine ⟨A', hA'V, ⟨⟨g.image e, rfl⟩, ?_⟩, ?_, ?_⟩
  · refine IsFractionRing.of_field A' K' fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := A) (e.symm z)
    refine ⟨⟨e a, h2 ⟨a, a.2, rfl⟩⟩, ⟨e b, h2 ⟨b, b.2, rfl⟩⟩, ?_⟩
    change z = e a / e b
    rw [← map_div₀]
    change z = e (algebraMap A K a / algebraMap A K b)
    rw [hab, RingEquiv.apply_symm_apply]
  · rintro _ ⟨y, hy, rfl⟩
    exact h2 ⟨y, hSA hy, rfl⟩
  · rw [isRegularLocalRing_localization_iff A hAV] at hreg
    rw [isRegularLocalRing_localization_iff A' hA'V, hA', centerSubring_map]
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.subringMap e)

/-- **Local uniformization moves along an isomorphism of rings that keeps `k`.** Let `e : K ≅ K'` be an isomorphism of rings that maps the image of `k` onto the image of `k`, and let `V = V' ∘ e`. Then `V` has local uniformization over `k` if and only if `V'` has local uniformization over `k`. -/
theorem hasLocalUniformization_iff_of_ringEquiv (e : K ≃+* K')
    (he : ∀ c : k, ∃ d : k, e (algebraMap k K c) = algebraMap k K' d)
    (he' : ∀ d : k, ∃ c : k, e (algebraMap k K c) = algebraMap k K' d)
    {V : ValuationSubring K} {V' : ValuationSubring K'} (hV : V'.comap e.toRingHom = V) :
    HasLocalUniformization k V ↔ HasLocalUniformization k V' := by
  classical
  subst hV
  have hs : ∀ d : k, ∃ c : k, e.symm (algebraMap k K' d) = algebraMap k K c := fun d => by
    obtain ⟨c, hc⟩ := he' d
    exact ⟨c, by rw [← hc, RingEquiv.symm_apply_apply]⟩
  have hs' : ∀ c : k, ∃ d : k, e.symm (algebraMap k K' d) = algebraMap k K c := fun c => by
    obtain ⟨d, hd⟩ := he c
    exact ⟨d, by rw [← hd, RingEquiv.symm_apply_apply]⟩
  have hV' : (V'.comap e.toRingHom).comap e.symm.toRingHom = V' := by
    ext x
    change e (e.symm x) ∈ V' ↔ x ∈ V'
    rw [RingEquiv.apply_symm_apply]
  constructor
  · intro h t ht
    have hts : ∀ x ∈ t.image e.symm, x ∈ V'.comap e.toRingHom := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      change e (e.symm y) ∈ V'
      rw [RingEquiv.apply_symm_apply]
      exact ht y hy
    refine (HasRegularCenter.map_ringEquiv e he he' (h _ hts)).mono fun y hy => ?_
    exact ⟨e.symm y, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy), e.apply_symm_apply y⟩
  · intro h t ht
    have hts : ∀ x ∈ t.image e, x ∈ V' := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact ht y hy
    have h1 := h _ hts
    rw [← hV'] at h1
    refine (HasRegularCenter.map_ringEquiv e.symm hs hs' h1).mono fun y hy => ?_
    exact ⟨e y, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy), e.symm_apply_apply y⟩

end Transport

section Frobenius

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {p : ℕ} [ExpChar k p] [ExpChar L p]
  [PerfectRing k p] (m : ℕ)

/-- **The Frobenius isomorphism** `L ≅ L ^ q` for `q = p ^ m`, `y ↦ y ^ q`, onto the field `L ^ q` of `q`-th powers (`Singularity.T7ClassGeneral.frobeniusField`). It is an isomorphism of rings. It is not `k`-linear. -/
noncomputable def frobeniusFieldEquiv : L ≃+* frobeniusField k L p m :=
  RingEquiv.ofBijective
    ((iterateFrobenius L p m).codRestrict (frobeniusField k L p m) fun y => by
      rw [mem_frobeniusField, iterateFrobenius_def]
      exact ⟨y, rfl⟩)
    ⟨fun a b hab => (iterateFrobenius L p m).injective (congrArg Subtype.val hab), fun z => by
      obtain ⟨y, hy⟩ := mem_frobeniusField.1 z.2
      refine ⟨y, Subtype.ext ?_⟩
      change iterateFrobenius L p m y = z
      rw [iterateFrobenius_def, hy]⟩

theorem coe_frobeniusFieldEquiv_apply (y : L) :
    (frobeniusFieldEquiv (k := k) (p := p) m y : L) = y ^ p ^ m := by
  change iterateFrobenius L p m y = _
  rw [iterateFrobenius_def]

/-- **Local uniformization moves along the Frobenius map** (note 08, Proposition 4.2.1, part 1, and note 20, G2.3). Let `k` be perfect of exponential characteristic `p`, let `q = p ^ m`, and let `W` be a valuation subring of `L`. Then `W` has local uniformization over `k` if and only if its restriction to the field `L ^ q` of `q`-th powers has local uniformization over `k`. The isomorphism `y ↦ y ^ q` from `L` to `L ^ q` maps `W` to `W ∩ L ^ q`, and it maps the image of `k` onto the image of `k`, because `k` is perfect. -/
theorem lu_transport_frobenius (W : ValuationSubring L) :
    HasLocalUniformization k W ↔
      HasLocalUniformization k (W.comap (algebraMap (frobeniusField k L p m) L)) := by
  refine hasLocalUniformization_iff_of_ringEquiv (frobeniusFieldEquiv m) (fun c => ?_)
    (fun d => ?_) ?_
  · refine ⟨c ^ p ^ m, Subtype.ext ?_⟩
    rw [coe_frobeniusFieldEquiv_apply, IntermediateField.coe_algebraMap_apply, map_pow]
  · have h := (iterateFrobeniusEquiv k p m).apply_symm_apply d
    rw [iterateFrobeniusEquiv_def] at h
    refine ⟨(iterateFrobeniusEquiv k p m).symm d, Subtype.ext ?_⟩
    rw [coe_frobeniusFieldEquiv_apply, IntermediateField.coe_algebraMap_apply, ← map_pow, h]
  · ext y
    change ((frobeniusFieldEquiv (k := k) (p := p) m y : frobeniusField k L p m) : L) ∈ W ↔
      y ∈ W
    rw [coe_frobeniusFieldEquiv_apply,
      valuationSubring_pow_mem_iff W (pow_ne_zero _ (expChar_pos L p).ne')]

end Frobenius

section Ascent

/-- **The ascent along one `p`-th root on the cell `(r, s)`, in the form with a regular center** (note 02 G5, `T7^rc`, restricted to one cell; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Definition 5.1.5 (the ascent, the descent and their weaker forms)). Let `k` be algebraically closed with `CharP k p`, let `K/k` be a function field, and let `V` be a valuation subring of `K` in the cell `(r, s)`. Let `a ∈ K` not be a `p`-th power, let `L` be an extension of `K` and of `k` with `z ∈ L`, `z ^ p = a` and `L = K[z]`, and let `W` be a valuation subring of `L` over `V`. Let `t ⊆ K` be finite. If `V` has a regular center on an affine model of `K/k` that contains `t`, then `W` has a regular center on an affine model of `L/k` that contains the image of `t`.

This is `Singularity.RegularCenterPthRootStep p (r + s)` with the extra hypothesis that `V` is in the cell `(r, s)`. It is a definition of a proposition, not an axiom. -/
def PthRootAscentCell (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      InCell k r s V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
        ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
          z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
            ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
              ∀ t : Finset K, HasRegularCenter k V (t : Set K) →
                HasRegularCenter k W (algebraMap K L '' (t : Set K))

/-- **The ascent along one `p`-th root on the cell `(r, s)`, in the form with local uniformization** (note 20, G5, restricted to one cell; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Proposition 5.1.12 (the function field forms)). With the data of `PthRootAscentCell`: if `V` has local uniformization over `k`, then `W` has local uniformization over `k`. It is a definition of a proposition, not an axiom. The file does not prove that it gives local uniformization on the cell with the theorem of Temkin (see the module docstring). -/
def PthRootAscentCellLU (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      InCell k r s V → HasLocalUniformization k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
        ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
          z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
            ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
              HasLocalUniformization k W

attribute [local instance] isScalarTower_intermediateField

variable {p r s : ℕ} [hp : Fact p.Prime]

/-- **The form with a regular center gives the form with local uniformization** (Exercise 11.1.2 of the textbook, on one cell). Let `L = K(z)` with `z ^ p = a`, and let `t ⊆ W` be finite. Each `y ∈ L` has `y ^ p ∈ K`. Local uniformization of `V` gives a regular center that contains these `p`-th powers for `y ∈ t`. The ascent moves it to `L`, and the center takes in `t`, because a regular local ring is integrally closed. -/
theorem pthRootAscentCellLU_of_pthRootAscentCell (h : PthRootAscentCell.{u} p r s) :
    PthRootAscentCellLU.{u} p r s := by
  classical
  intro k K _ _ _ _ _ hK V _ _ hV hLU a ha L _ _ _ _ z hz hL W hW t ht
  have : ExpChar k p := ExpChar.prime hp.out
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have hq := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL
  choose c hc using fun y => RingHom.mem_fieldRange.1 (hq y)
  have hsV : ∀ x ∈ t.image c, x ∈ V := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [← hW, ValuationSubring.mem_comap, hc y]
    exact pow_mem (ht y hy) _
  have h1 := h k K hK V hV a ha L z hz hL W hW _ (hLU _ hsV)
  have h2 := h1.union_of_pow_mem t fun y hy => by
    refine ⟨p ^ 1, pow_ne_zero _ hp.out.ne_zero, ?_⟩
    exact ⟨c y, Finset.mem_coe.2 (Finset.mem_image_of_mem c hy), hc y⟩
  exact h2.mono Set.subset_union_right

variable {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  {V : ValuationSubring F} [Algebra k V] [IsScalarTower k V F]

/-- **One step of degree `p` in the cell.** Let `(F, V)` be in the cell `(r, s)`, and let `K ⊆ M` be fields between `k` and `F` with `[F : K] < ∞`, where `M/K` is purely inseparable of degree `p`. Assume the ascent with a regular center on the cell. If `V ∩ K` has a regular center that contains `t`, then `V ∩ M` has a regular center that contains the image of `t`. The pair `(K, V ∩ K)` is in the cell by `inCell_comap_iff`, and `M = K(θ)` with `θ ^ p ∈ K`. -/
theorem hasRegularCenter_step_of_pthRootAscentCell (hstep : PthRootAscentCell.{u} p r s)
    (hF : IsFunctionField k F) (hV : InCell k r s V) {K M : Type u} [Field K] [Field M]
    [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M] [Algebra K F] [Algebra M F]
    [IsScalarTower k K F] [IsScalarTower K M F] [FiniteDimensional K F] [IsPurelyInseparable K M]
    (hfin : finrank K M = p) {t : Finset K}
    (h : HasRegularCenter k (V.comap (algebraMap K F)) (t : Set K)) :
    HasRegularCenter k (V.comap (algebraMap M F)) (algebraMap K M '' (t : Set K)) := by
  let _ := comapAlgebra (k := k) (V := V) K
  have : IsScalarTower k (V.comap (algebraMap K F)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK : InCell k r s (V.comap (algebraMap K F)) := (inCell_comap_iff V).2 hV
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨a, θ, ha, hθ, hadj⟩ := exists_adjoin_eq_top_not_pow_of_finrank_eq (p := p) hfin
  have hW : (V.comap (algebraMap M F)).comap (algebraMap K M) = V.comap (algebraMap K F) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  exact hstep k K (isFunctionField_of_isScalarTower hF) _ hK a ha M θ hθ hadj _ hW t h

/-- **The ascent with a regular center moves a regular center up a tower in the cell.** Let `(F, V)` be in the cell `(r, s)`, and let `K` be a field between `k` and `F` such that `F/K` is finite and purely inseparable. Assume the ascent with a regular center on the cell. If `V ∩ K` has a regular center that contains `t`, then `V` has a regular center that contains the image of `t`. The finite set stays the same through the tower. The proof is an induction on `[F : K]`, one step of degree `p` at a time. -/
theorem hasRegularCenter_of_pthRootAscentCell (hstep : PthRootAscentCell.{u} p r s)
    (hF : IsFunctionField k F) (hV : InCell k r s V) {K : Type u} [Field K] [Algebra k K]
    [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F]
    (t : Finset K) (h : HasRegularCenter k (V.comap (algebraMap K F)) (t : Set K)) :
    HasRegularCenter k V (algebraMap K F '' (t : Set K)) := by
  classical
  suffices H : ∀ d : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra K F]
      [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F], finrank K F = d →
        ∀ t : Finset K, HasRegularCenter k (V.comap (algebraMap K F)) (t : Set K) →
          HasRegularCenter k V (algebraMap K F '' (t : Set K)) from H _ K rfl t h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ _ _ _ hd t h
  by_cases hbot : (⊥ : IntermediateField K F) = ⊤
  · exact hasRegularCenter_of_bot_eq_top hbot V h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨n, E, θ, hE0, hEn, hstepE⟩ := exists_purelyInseparable_tower_from (K := K) p V ⊥
  have hn : n ≠ 0 := by
    rintro rfl
    exact hbot (hE0.symm.trans hEn)
  set M := E 1
  have hM : finrank K M = p := by
    obtain ⟨-, -, -, hrel, -⟩ := hstepE 0 (by omega)
    rwa [hE0, IntermediateField.relfinrank_bot_left] at hrel
  have hlt : finrank M F < d := by
    rw [← hd, ← Module.finrank_mul_finrank K M F, hM]
    exact lt_mul_of_one_lt_left Module.finrank_pos hp.out.one_lt
  have hWM := hasRegularCenter_step_of_pthRootAscentCell hstep hF hV hM h
  rw [← Finset.coe_image] at hWM
  have h' := ih _ hlt M rfl _ hWM
  have hcomp : (fun x => algebraMap M F (algebraMap K M x)) = algebraMap K F :=
    funext fun x => (IsScalarTower.algebraMap_apply K M F x).symm
  rwa [Finset.coe_image, Set.image_image, hcomp] at h'

/-- **The form with local uniformization moves local uniformization up a tower in the cell.** Let `(F, V)` be in the cell `(r, s)`, and let `K` be a field between `k` and `F` such that `F/K` is finite and purely inseparable. Assume the ascent with local uniformization on the cell. If `V ∩ K` has local uniformization, then `V` has local uniformization. This is note 08, Proposition 4.2.1, part 3. -/
theorem hasLocalUniformization_of_pthRootAscentCellLU (hstep : PthRootAscentCellLU.{u} p r s)
    (hF : IsFunctionField k F) (hV : InCell k r s V) {K : Type u} [Field K] [Algebra k K]
    [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F]
    (h : HasLocalUniformization k (V.comap (algebraMap K F))) : HasLocalUniformization k V := by
  classical
  suffices H : ∀ d : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra K F]
      [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F], finrank K F = d →
        HasLocalUniformization k (V.comap (algebraMap K F)) → HasLocalUniformization k V from
    H _ K rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ _ _ _ hd h
  by_cases hbot : (⊥ : IntermediateField K F) = ⊤
  · exact hasLocalUniformization_of_bot_eq_top hbot V h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨n, E, θ, hE0, hEn, hstepE⟩ := exists_purelyInseparable_tower_from (K := K) p V ⊥
  have hn : n ≠ 0 := by
    rintro rfl
    exact hbot (hE0.symm.trans hEn)
  set M := E 1
  have hM : finrank K M = p := by
    obtain ⟨-, -, -, hrel, -⟩ := hstepE 0 (by omega)
    rwa [hE0, IntermediateField.relfinrank_bot_left] at hrel
  have hlt : finrank M F < d := by
    rw [← hd, ← Module.finrank_mul_finrank K M F, hM]
    exact lt_mul_of_one_lt_left Module.finrank_pos hp.out.one_lt
  refine ih _ hlt M rfl ?_
  let _ := comapAlgebra (k := k) (V := V) K
  have : IsScalarTower k (V.comap (algebraMap K F)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK : InCell k r s (V.comap (algebraMap K F)) := (inCell_comap_iff V).2 hV
  obtain ⟨a, z, ha, hz, hadj⟩ := exists_adjoin_eq_top_not_pow_of_finrank_eq (p := p) hM
  have hW : (V.comap (algebraMap M F)).comap (algebraMap K M) = V.comap (algebraMap K F) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  exact hstep k K (isFunctionField_of_isScalarTower hF) _ hK h a ha M z hz hadj _ hW

/-- **Note 08, Proposition 4.2.1.** Let `k` be algebraically closed of characteristic `p`, let `F/k` be a function field, and let `V` be a valuation subring of `F` in the cell `(r, s)`. Let `L/F` be finite and purely inseparable, and let `W` be a valuation subring of `L` over `V` with local uniformization. Assume the ascent with local uniformization on the cell. Then `V` has local uniformization.

Let `q = p ^ N` be the exponent of `L/F`, and let `K₀ ⊆ F` be the image of `y ↦ y ^ q`. The map `L → K₀` is an isomorphism of rings that maps the image of `k` onto the image of `k`, so `V ∩ K₀` has local uniformization (`hasLocalUniformization_iff_of_ringEquiv`). The extension `F/K₀` is finite and purely inseparable, and the tower from `K₀` to `F` stays in the cell. The theorem of Temkin does not give the hypothesis on `W`: it gives one regular center for each finite set. -/
theorem lu_of_lu_purelyInseparable_of_ascentLU (hstep : PthRootAscentCellLU.{u} p r s)
    (hF : IsFunctionField k F) (hV : InCell k r s V) {L : Type u} [Field L] [Algebra F L]
    [Algebra k L] [IsScalarTower k F L] [FiniteDimensional F L] [IsPurelyInseparable F L]
    {W : ValuationSubring L} (hW : W.comap (algebraMap F L) = V)
    (hLU : HasLocalUniformization k W) :
    HasLocalUniformization k V := by
  classical
  have : ExpChar k p := ExpChar.prime hp.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : ExpChar F p := ExpChar.prime hp.out
  set N := IsPurelyInseparable.exponent F L
  set φ := IsPurelyInseparable.iterateFrobenius F L p (le_refl N)
  have hφ : ∀ y, algebraMap F L (φ y) = y ^ p ^ N :=
    IsPurelyInseparable.algebraMap_iterateFrobenius F p (le_refl N)
  have hφF : ∀ x, φ (algebraMap F L x) = x ^ p ^ N :=
    IsPurelyInseparable.iterateFrobenius_algebraMap L p (le_refl N)
  have hroot : ∀ c : k, ∃ d : k, d ^ p ^ N = c := fun c =>
    ⟨(iterateFrobeniusEquiv k p N).symm c, by
      rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]⟩
  have hφk : ∀ c : k, φ (algebraMap k L c) = algebraMap k F (c ^ p ^ N) := fun c => by
    apply (algebraMap F L).injective
    rw [hφ, map_pow, map_pow, ← IsScalarTower.algebraMap_apply]
  have hk : ∀ c : k, algebraMap k F c ∈ φ.fieldRange := fun c => by
    obtain ⟨d, rfl⟩ := hroot c
    exact RingHom.mem_fieldRange.2 ⟨algebraMap k L d, hφk d⟩
  set K₀ : IntermediateField k F := φ.fieldRange.toIntermediateField hk
  have hmem : ∀ y, φ y ∈ K₀ := fun y => RingHom.mem_fieldRange.2 ⟨y, rfl⟩
  let e : L ≃+* K₀ := RingEquiv.ofBijective (φ.codRestrict K₀ hmem)
    ⟨fun a b hab => φ.injective (congrArg Subtype.val hab), fun z => by
      obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 z.2
      exact ⟨y, Subtype.ext hy⟩⟩
  have hecoe : ∀ y, (e y : F) = φ y := fun _ => rfl
  have he : ∀ c : k, ∃ d : k, e (algebraMap k L c) = algebraMap k K₀ d := fun c =>
    ⟨c ^ p ^ N, Subtype.ext (by rw [hecoe, hφk, IntermediateField.coe_algebraMap_apply])⟩
  have he' : ∀ d : k, ∃ c : k, e (algebraMap k L c) = algebraMap k K₀ d := fun d => by
    obtain ⟨c, rfl⟩ := hroot d
    exact ⟨c, Subtype.ext (by rw [hecoe, hφk, IntermediateField.coe_algebraMap_apply])⟩
  have hcomap : (V.comap (algebraMap K₀ F)).comap e.toRingHom = W := by
    ext y
    change (e y : F) ∈ V ↔ y ∈ W
    rw [hecoe, ← hW, ValuationSubring.mem_comap, hφ,
      valuationSubring_pow_mem_iff W (pow_ne_zero _ hp.out.ne_zero)]
  have h₀ : HasLocalUniformization k (V.comap (algebraMap K₀ F)) :=
    (hasLocalUniformization_iff_of_ringEquiv e he he' hcomap).1 hLU
  have : ExpChar K₀ p := expChar_of_injective_algebraMap (algebraMap k K₀).injective p
  have hpi₀ : IsPurelyInseparable K₀ F :=
    (isPurelyInseparable_iff_pow_mem K₀ p).2 fun x =>
      ⟨N, ⟨⟨_, ⟨algebraMap F L x, hφF x⟩⟩, rfl⟩⟩
  have : FiniteDimensional K₀ F := finiteDimensional_of_isFunctionField hF K₀
  exact hasLocalUniformization_of_pthRootAscentCellLU hstep hF hV h₀

/-- **The theorem of Temkin and the ascent with a regular center give local uniformization on the cell** (note 08, Corollary 4.2.2, corrected; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Theorem 5.1.11 (the tower equivalence)). Let `p` be prime. Assume the known inputs (`Singularity.General.KnownInputs`; only the field `inseparable`, the theorem of Temkin, is used) and the ascent along one `p`-th root on the cell `(r, s)` in the form with a regular center (`PthRootAscentCell p r s`). Then each valuation of the cell `(r, s)` over an algebraically closed field of characteristic `p` has local uniformization.

Let `s ⊆ V` be finite. The theorem of Temkin and the Frobenius descent give `q = p ^ N`, a field `K₀` with `F ^ q ⊆ K₀ ⊆ F`, and a regular center of `V ∩ K₀` that contains `s ^ q`. The ascent moves this regular center up the tower from `K₀` to `F`, with the same finite set. Each field of the tower is in the cell, by `inCell_comap_iff`. Then the center takes in `s`, because a regular local ring is integrally closed. -/
theorem lu_cell_of_inseparableLU_of_ascent (KI : KnownInputs.{u})
    (hstep : PthRootAscentCell.{u} p r s) : LocalUniformizationCellAlgClosed.{u} p r s := by
  classical
  intro k K _ _ _ _ _ hK htr V _ _ hdim hres hrr t ht
  have hV : IsInT7Class k (r + s) V :=
    ⟨hK, htr, hdim, (surjective_algebraMap_residueField_iff V).2 hres⟩
  have hcell : InCell k r s V := ⟨htr, hdim, hres, hrr⟩
  obtain ⟨N, K₀, hK₀, _, _, h₀, -, -⟩ := hV.exists_pthRoot_tower KI.inseparable t ht
  have h₁ := hasRegularCenter_of_pthRootAscentCell hstep hK hcell _ h₀
  have h₂ := h₁.union_of_pow_mem t fun x hx => ⟨p ^ N, pow_ne_zero _ hp.out.ne_zero, by
    rw [Finset.coe_image, Set.image_image]
    exact ⟨x, hx, rfl⟩⟩
  exact h₂.mono Set.subset_union_right

/-- **Local uniformization on the cell gives the ascent with a regular center on the cell** (note 08, Corollary 4.2.2, the converse). The extension `L = K(z)` is finite over `K`, so `(L, W)` is in the cell by `inCell_comap_iff`, and `L/k` is a function field. The finite set `t` lies in the model, so in `V`, and its image lies in `W`. Local uniformization of `W` gives a regular center that contains the image of `t`. -/
theorem pthRootAscentCell_of_lu_cell (h : LocalUniformizationCellAlgClosed.{u} p r s) :
    PthRootAscentCell.{u} p r s := by
  classical
  intro k K _ _ _ _ _ hK V _ _ hV a ha L _ _ _ _ z hz hL W hW t ht
  have : FiniteDimensional K L :=
    T7ClassClosure.finiteDimensional_of_adjoin_eq_top hp.out.ne_zero hz hL
  subst hW
  have hkW : ∀ c : k, algebraMap k L c ∈ W := fun c => by
    rw [IsScalarTower.algebraMap_apply k K L]
    change algebraMap k K c ∈ W.comap (algebraMap K L)
    rw [IsScalarTower.algebraMap_apply k (W.comap (algebraMap K L)) K]
    exact (algebraMap k (W.comap (algebraMap K L)) c).2
  let _ : Algebra k W := ((algebraMap k L).codRestrict W hkW).toAlgebra
  have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨htr, hdim, hres, hrr⟩ := (inCell_comap_iff W).1 hV
  have hLU := h k L (T7ClassClosure.isFunctionField_of_finiteDimensional hK) htr W hdim hres hrr
  obtain ⟨A, hA, -, htA, -⟩ := ht
  rw [← Finset.coe_image]
  refine hLU _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  exact hA ⟨y, htA hy⟩

/-- **The Frobenius sandwich** (note 20, G2.3, the equivalence of (i) and (ii) in the form with a regular center; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Theorem 5.1.11 (the tower equivalence)). Let `p` be prime. With the theorem of Temkin, local uniformization on the cell `(r, s)` over algebraically closed fields of characteristic `p` is equivalent to the ascent along one `p`-th root on the cell, in the form with a regular center. -/
theorem lu_cell_iff_ascent (KI : KnownInputs.{u}) :
    LocalUniformizationCellAlgClosed.{u} p r s ↔ PthRootAscentCell.{u} p r s :=
  ⟨pthRootAscentCell_of_lu_cell, lu_cell_of_inseparableLU_of_ascent KI⟩

end Ascent

end Singularity.General
