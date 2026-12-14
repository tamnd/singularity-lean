/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PIndependence
import Singularity.Monomialization.Wild.AlmostOrthogonal

/-!
# Expansions in a degree `p` step of a `p`-basis tower

A step towards the inside case of Statement 16.6.4 of Volume 10 of the handbook. Let `l ⊆ Ω` be a field over `k`, with `k` of characteristic `p`, let `E` be a field between `k l^p` and `l`, and let `z ∈ l`. Every element `t` of `E(z)` has an expansion `t = ∑_{j < p} c_j (z - h)^j` with `c_j ∈ E`, for every centre `h ∈ E`. For finitely many such `t` and `μ > 1`, one centre `h ∈ E` makes all these expansions almost orthogonal: `|c_j| |z - h|^j ≤ μ^(p-1) |t|` for every `j`.

This is `exists_taylor_almostOrthogonal` read inside `l`. A field `E` between `k l^p` and `l` is a field over `k l^p`, not over `k`, so we pass to its image `ambientField E` in `Ω`, a field over `k`.

## Main definitions

* `ambientField E`: the image in `Ω` of a field `E` between `k l^p` and `l`, as a field over `k`.

## Main results

* `mem_adjoin_simple_of_mem_adjoin_insert`: `L(T ∪ {z}) = L(T)(z)` for `L = k l^p`, at the level of elements.
* `exists_natDegree_lt_aeval_eq`: an element of `E(z)` is `P(z)` with `deg P < p`.
* `aeval_eq_sum_taylor`: the expansion `P(z) = ∑_{j < p} c_j (z - h)^j` from the Taylor coefficients of `P` at `h`.
* `exists_expansion_almostOrthogonal`: the almost orthogonal expansions in `E(z)` around one centre `h ∈ E`.
-/

open Polynomial Singularity.Algebra

open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {l : IntermediateField k (HahnSeries ℝ κ)} {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- The image of `k` in `l` lies in `k l^p`. -/
theorem algebraMap_mem_pSubring (c : k) : algebraMap k l c ∈ pSubring (K := l) k p :=
  Subring.subset_closure (Or.inl ⟨c, rfl⟩)

/-- The image in `Ω` of a field `E` between `k l^p` and `l`, as a field over `k`. -/
noncomputable def ambientField (E : IntermediateField (pSubring (K := l) k p) l) :
    IntermediateField k (HahnSeries ℝ κ) :=
  Subfield.toIntermediateField (E.toSubfield.map (IntermediateField.val l).toRingHom) fun c =>
    Subfield.mem_map.2 ⟨algebraMap k l c,
      E.algebraMap_mem ⟨algebraMap k l c, algebraMap_mem_pSubring c⟩, rfl⟩

theorem mem_ambientField {E : IntermediateField (pSubring (K := l) k p) l}
    {y : HahnSeries ℝ κ} : y ∈ ambientField E ↔ ∃ x ∈ E, (x : HahnSeries ℝ κ) = y :=
  Subfield.mem_map

theorem coe_mem_ambientField {E : IntermediateField (pSubring (K := l) k p) l} {x : l} :
    (x : HahnSeries ℝ κ) ∈ ambientField E ↔ x ∈ E :=
  ⟨fun h => by
    obtain ⟨x', hx', hxx'⟩ := mem_ambientField.1 h
    exact Subtype.ext hxx' ▸ hx', fun h => mem_ambientField.2 ⟨x, h, rfl⟩⟩

/-- The isomorphism from `E` onto its image `ambientField E` in `Ω`, as a ring map. -/
noncomputable def toAmbientField (E : IntermediateField (pSubring (K := l) k p) l) : E →+* ambientField E where
  toFun x := ⟨((x : l) : HahnSeries ℝ κ), coe_mem_ambientField.2 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_toAmbientField (E : IntermediateField (pSubring (K := l) k p) l) (x : E) :
    ((toAmbientField E x : ambientField E) : HahnSeries ℝ κ) = ((x : l) : HahnSeries ℝ κ) :=
  rfl

theorem aeval_map_toAmbientField (E : IntermediateField (pSubring (K := l) k p) l) (z : l)
    (P : E[X]) :
    aeval (z : HahnSeries ℝ κ) (P.map (toAmbientField E)) = ((aeval z P : l) : HahnSeries ℝ κ) := by
  rw [aeval_def, eval₂_map, aeval_def]
  exact (hom_eval₂ P (algebraMap E l) (IntermediateField.val l).toRingHom z).symm

/-- `L(T ∪ {z}) = L(T)(z)` for `L = k l^p`, at the level of elements. -/
theorem mem_adjoin_simple_of_mem_adjoin_insert [DecidableEq l] {T : Finset l} {z t : l}
    (ht : t ∈ IntermediateField.adjoin (pSubring (K := l) k p) ((insert z T : Finset l) : Set l)) :
    t ∈ IntermediateField.adjoin
      (IntermediateField.adjoin (pSubring (K := l) k p) (T : Set l)) {z} := by
  rw [Finset.coe_insert, Set.insert_eq, Set.union_comm,
    ← IntermediateField.adjoin_adjoin_left] at ht
  exact ht

/-- An element of `E(z)`, with `z^p ∈ E`, is `P(z)` for a polynomial `P` over `E` of degree less than `p`. -/
theorem exists_natDegree_lt_aeval_eq (E : IntermediateField (pSubring (K := l) k p) l) {z t : l}
    (hzp : z ^ p ∈ E) (ht : t ∈ IntermediateField.adjoin E {z}) :
    ∃ P : E[X], P.natDegree < p ∧ aeval z P = t := by
  have hp : p.Prime := Fact.out
  let G : E[X] := X ^ p - C ⟨z ^ p, hzp⟩
  have hGm : G.Monic := monic_X_pow_sub_C _ hp.ne_zero
  have hGz : aeval z G = 0 := by simp [G]
  have hG1 : G ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact hp.ne_zero this
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.isAlgebraic ⟨G, hGm, hGz⟩),
    Algebra.adjoin_singleton_eq_range_aeval] at ht
  obtain ⟨Q, rfl⟩ := ht
  refine ⟨Q %ₘ G, ?_, aeval_modByMonic_eq_self_of_root hGz⟩
  have := natDegree_modByMonic_lt Q hGm hG1
  rwa [natDegree_X_pow_sub_C] at this

/-- A polynomial `P` over `E` of degree less than `p` is `∑_{j < p} c_j (z - h)^j` at `z`, with `c_j` the coefficients of its Taylor expansion at `h ∈ E`. -/
theorem aeval_eq_sum_taylor (E : IntermediateField (pSubring (K := l) k p) l) (z : l) (h : E)
    {P : E[X]} (hP : P.natDegree < p) :
    aeval z P = ∑ j ∈ Finset.range p, ((taylor h P).coeff j : l) * (z - h) ^ j := by
  have hQ : ((taylor h P).map (algebraMap E l)).natDegree < p :=
    natDegree_map_le.trans_lt (by rw [natDegree_taylor]; exact hP)
  calc aeval z P = ((taylor h P).map (algebraMap E l)).eval (z - h) := by
        rw [map_taylor, taylor_eval, aeval_def, eval_map, IntermediateField.algebraMap_apply,
          sub_add_cancel]
    _ = _ := by
        rw [eval_eq_sum_range' hQ]
        simp only [coeff_map, IntermediateField.algebraMap_apply]

/-- The bound of `exists_taylor_almostOrthogonal` for `P` transported to `ambientField E`, read back in `l`. -/
theorem absVal_taylor_coeff_le_of_map (E : IntermediateField (pSubring (K := l) k p) l) (z : l)
    (h : E) (P : E[X]) {μ : ℝ≥0} (j : ℕ)
    (hb : absVal ((taylor (toAmbientField E h) (P.map (toAmbientField E))).coeff j :
        HahnSeries ℝ κ) * absVal ((z : HahnSeries ℝ κ) - (toAmbientField E h : HahnSeries ℝ κ)) ^ j ≤
      μ ^ (P.map (toAmbientField E)).natDegree *
        absVal (aeval (z : HahnSeries ℝ κ) (P.map (toAmbientField E)))) :
    absVal (((taylor h P).coeff j : l) : HahnSeries ℝ κ) *
        absVal ((z - h : l) : HahnSeries ℝ κ) ^ j ≤
      μ ^ P.natDegree * absVal ((aeval z P : l) : HahnSeries ℝ κ) := by
  rw [← map_taylor P h (toAmbientField E), coeff_map, natDegree_map_eq_of_injective
    (toAmbientField E).injective, aeval_map_toAmbientField] at hb
  exact hb

/-- **Almost orthogonal expansions in a degree `p` step.** Let `E` be a field between `k l^p` and `l`, let `z ∈ l`, let `F` be a finite subset of `E(z)`, and let `μ > 1`. Then there is a centre `h ∈ E` such that every `t ∈ F` has an expansion `t = ∑_{j < p} c_j (z - h)^j` with `c_j ∈ E` and `|c_j| |z - h|^j ≤ μ^(p-1) |t|` for every `j`. -/
theorem exists_expansion_almostOrthogonal [CharP k p] [IsAlgClosed (HahnSeries ℝ κ)]
    (E : IntermediateField (pSubring (K := l) k p) l)
    (z : l) (F : Finset l) (hF : ∀ t ∈ F, t ∈ IntermediateField.adjoin E {z}) {μ : ℝ≥0}
    (hμ : 1 < μ) :
    ∃ h ∈ E, ∀ t ∈ F, ∃ c : ℕ → l, (∀ j, c j ∈ E) ∧
      t = ∑ j ∈ Finset.range p, c j * (z - h) ^ j ∧
      ∀ j, absVal (c j : HahnSeries ℝ κ) * absVal ((z - h : l) : HahnSeries ℝ κ) ^ j ≤
        μ ^ (p - 1) * absVal (t : HahnSeries ℝ κ) := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar k p := ExpChar.prime hp
  have hzp : z ^ p ∈ E := E.algebraMap_mem ⟨z ^ p, pow_mem_pSubring z⟩
  choose P hP using fun t (ht : t ∈ F) => exists_natDegree_lt_aeval_eq E hzp (hF t ht)
  let FΩ : Finset (ambientField E)[X] :=
    F.attach.image fun t => (P t.1 t.2).map (toAmbientField E)
  have hFΩ : ∀ Q ∈ FΩ, Q.natDegree < p := by
    intro Q hQ
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [natDegree_map_eq_of_injective (toAmbientField E).injective]
    exact (hP t.1 t.2).1
  have hzΩ : (z : HahnSeries ℝ κ) ^ p ∈ ambientField E := by
    rw [← IntermediateField.coe_pow]
    exact coe_mem_ambientField.2 hzp
  obtain ⟨h', hh'⟩ := exists_taylor_almostOrthogonal p hzΩ FΩ hFΩ hμ
  obtain ⟨h, hhE, hhh'⟩ := mem_ambientField.1 h'.2
  obtain rfl : toAmbientField E ⟨h, hhE⟩ = h' := Subtype.ext hhh'
  refine ⟨h, hhE, fun t ht => ⟨fun j => ((taylor ⟨h, hhE⟩ (P t ht)).coeff j : l),
    fun j => ((taylor ⟨h, hhE⟩ (P t ht)).coeff j).2, ?_, fun j => ?_⟩⟩
  · exact (hP t ht).2.symm.trans (aeval_eq_sum_taylor E z ⟨h, hhE⟩ (hP t ht).1)
  · have hb := absVal_taylor_coeff_le_of_map E z ⟨h, hhE⟩ (P t ht) j
      (hh' _ (Finset.mem_image.2 ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩) j)
    rw [(hP t ht).2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hμ.le
      (Nat.le_sub_one_of_lt (hP t ht).1)) zero_le)

end Singularity.Monomialization
