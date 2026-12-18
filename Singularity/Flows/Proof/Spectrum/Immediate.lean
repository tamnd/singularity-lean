/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Singularity.Flows.Proof.Hensel.Completion
import Singularity.Flows.Proof.Spectrum.Bijective
import Singularity.Flows.Proof.Spectrum.FiniteAdjoin
import Singularity.Flows.Proof.Spectrum.Inseparable
import Singularity.Valuation.StepByPthRoot

/-!
# Connected tensor spectra of an immediate algebraic extension

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `C` be algebraically closed of characteristic `p`, complete for its valuation and
not trivially valued, and let `N` be an immediate extension of `C` that is algebraic over `C(a)`
for one element `a`. Then `N` has connected tensor spectra over `C`.

If `a` lies in `C`, then `N = C` and the spectrum is a point. Otherwise `a` keeps a positive
distance `δ` from `C`, as `C` is complete. Embed `N` in an algebraically closed valued field `Ω`
keeping the valuation. It is enough to treat each subfield `C(s)` with `s` finite. For `x ∈ s`
some `x ^ p ^ n` is separable over `C(a)`, and its minimal polynomial gives a separable polynomial
over `C(a)` for its image in `Ω`. An intermediate field `H` holding `a` and these powers, with
connected tensor spectra, is a hypothesis here (`Singularity.Spectrum.SimpleExtensionConnected`),
to be met from Temkin's theorem on type-four points. Adjoining `s` to `H` is purely inseparable,
so connectedness passes up to `H(s)`, and down to `C(s)` along the isometric map `C(s) → H(s)`.

## Main definitions

* `Singularity.Spectrum.SimpleExtensionConnected p`: the intermediate field hypothesis.

## Main results

* `Singularity.Spectrum.exists_pos_le_sub_of_notMem_range`: the distance to a complete base.
* `Singularity.Spectrum.exists_separable_pow`: separable powers over `C(a)`.
* `Singularity.Spectrum.IsConnectedSpectrum.of_immediate`: the immediate case.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct IntermediateField Polynomial

universe u

namespace Singularity.Spectrum

/-- **Connected intermediate fields.** Let `C ⊆ S` be algebraically closed of characteristic `p`,
with `C` complete and not trivially valued, and let `T ∈ S` keep a positive distance from `C`. If
each element of a finite set `s` is a root of a separable polynomial with coefficients in `C(T)`,
and every nonzero element of `C(T, s)` has a closer element of `C`, then `S` embeds, keeping the
valuation, in a valued field with an intermediate field `H` over `C` that holds `T` and `s` and
has connected tensor spectra. -/
def SimpleExtensionConnected (p : ℕ) : Prop :=
  ∀ (C S : Type u) [Field C] [Field S] [Algebra C S] [IsAlgClosed C] [CharP C p] [IsAlgClosed S]
    (v : Valuation S ℝ≥0) (T : S) (s : Finset S),
    IsSequentiallyComplete (v.comap (algebraMap C S)) →
    (∃ c : C, v (algebraMap C S c) ≠ 0 ∧ v (algebraMap C S c) ≠ 1) →
    (∃ δ : ℝ≥0, 0 < δ ∧ ∀ c : C, δ ≤ v (T - algebraMap C S c)) →
    (∀ x ∈ s, ∃ P : S[X], P.Separable ∧ P.eval x = 0 ∧ ∀ i, P.coeff i ∈ C⟮T⟯) →
    (∀ y ∈ adjoin C (insert T (s : Set S)), y ≠ 0 → ∃ c : C, v (y - algebraMap C S c) < v y) →
    ∃ (S₂ : Type u) (_ : Field S₂) (_ : Algebra C S₂) (v₂ : Valuation S₂ ℝ≥0) (ι : S →ₐ[C] S₂),
      (∀ x, v₂ (ι x) = v x) ∧ ∃ H : IntermediateField C S₂, ι T ∈ H ∧ (∀ x ∈ s, ι x ∈ H) ∧
        IsConnectedSpectrum C H (v₂.comap (algebraMap H S₂))

variable {C N : Type u} [Field C] [Field N] [Algebra C N] {w : Valuation N ℝ≥0}

/-- **Distance to a complete base.** If `C` is complete for the valuation of `N` and `a` is not
in `C`, then `a` keeps a positive distance from `C`: a sequence in `C` tending to `a` would be
Cauchy, and its limit would be `a`. -/
theorem exists_pos_le_sub_of_notMem_range
    (hcpl : IsSequentiallyComplete (w.comap (algebraMap C N))) {a : N}
    (ha : a ∉ Set.range (algebraMap C N)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ c : C, δ ≤ w (a - algebraMap C N c) := by
  by_contra hcon
  have hsmall : ∀ n : ℕ, ∃ c : C, w (a - algebraMap C N c) < 1 / (n + 1) := fun n => by
    by_contra hn
    exact hcon ⟨1 / (n + 1), by positivity, fun c => not_lt.1 fun hc => hn ⟨c, hc⟩⟩
  choose c hc using hsmall
  have hlim : ∀ ε : ℝ≥0, 0 < ε → ∃ M : ℕ, ∀ i, M ≤ i → w (a - algebraMap C N (c i)) < ε :=
    fun ε hε => by
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M, fun i hi => (hc i).trans_le ((one_div_le_one_div_of_le (α := ℝ≥0) (by positivity)
        (add_le_add (Nat.cast_le.2 hi) le_rfl)).trans hM.le)⟩
  have hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ M : ℕ, ∀ i j : ℕ, M ≤ i → M ≤ j →
      w.comap (algebraMap C N) (c i - c j) < ε := fun ε hε => by
    obtain ⟨M, hM⟩ := hlim ε hε
    refine ⟨M, fun i j hi hj => ?_⟩
    have heq : algebraMap C N (c i - c j) =
        (a - algebraMap C N (c j)) - (a - algebraMap C N (c i)) := by
      rw [map_sub]
      ring
    show w (algebraMap C N (c i - c j)) < ε
    rw [heq]
    exact (w.map_sub _ _).trans_lt (max_lt (hM j hj) (hM i hi))
  obtain ⟨b, hb⟩ := hcpl c hcauchy
  have hzero : w (a - algebraMap C N b) = 0 := by
    by_contra hne
    have hpos : 0 < w (a - algebraMap C N b) := pos_iff_ne_zero.2 hne
    obtain ⟨M₁, hM₁⟩ := hlim _ hpos
    obtain ⟨M₂, hM₂⟩ := hb _ hpos
    have hsplit : a - algebraMap C N b = (a - algebraMap C N (c (max M₁ M₂))) +
        algebraMap C N (c (max M₁ M₂) - b) := by
      rw [map_sub]
      ring
    have h₁ : w (a - algebraMap C N (c (max M₁ M₂))) < w (a - algebraMap C N b) :=
      hM₁ _ (le_max_left _ _)
    have h₂ : w (algebraMap C N (c (max M₁ M₂) - b)) < w (a - algebraMap C N b) :=
      hM₂ _ (le_max_right _ _)
    have hlt := (w.map_add _ _).trans_lt (max_lt h₁ h₂)
    rw [← hsplit] at hlt
    exact lt_irrefl _ hlt
  exact ha ⟨b, (sub_eq_zero.1 ((Valuation.zero_iff w).1 hzero)).symm⟩

/-- **Separable powers.** In characteristic `p`, if `x` is algebraic over `C(a)`, some `x ^ p ^ n`
is separable over `C(a)`. Its minimal polynomial, carried along `φ : N →ₐ[C] S`, is a separable
polynomial with coefficients in `C(φ a)` and the root `φ (x ^ p ^ n)`. -/
theorem exists_separable_pow {p : ℕ} [Fact p.Prime] [CharP C p] {S : Type u} [Field S]
    [Algebra C S] (φ : N →ₐ[C] S) (a : N) (halg : ∀ x : N, IsAlgebraic C⟮a⟯ x) (x : N) :
    ∃ (n : ℕ) (P : S[X]), P.Separable ∧ P.eval (φ (x ^ p ^ n)) = 0 ∧ ∀ i, P.coeff i ∈ C⟮φ a⟯ := by
  have hN : CharP N p := charP_of_injective_algebraMap (algebraMap C N).injective p
  have : Algebra.IsAlgebraic C⟮a⟯ N := ⟨halg⟩
  have hL : CharP (separableClosure C⟮a⟯ N) p :=
    (algebraMap (separableClosure C⟮a⟯ N) N).charP
      (algebraMap (separableClosure C⟮a⟯ N) N).injective p
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure C⟮a⟯ N) p x
  have hsep : IsSeparable C⟮a⟯ (x ^ p ^ n) := by
    rw [← hy]
    exact mem_separableClosure_iff.1 y.2
  refine ⟨n, (minpoly C⟮a⟯ (x ^ p ^ n)).map (φ.toRingHom.comp (algebraMap C⟮a⟯ N)),
    Polynomial.Separable.map hsep, ?_, fun i => ?_⟩
  · have h0 : φ.toRingHom
        (eval₂ (algebraMap C⟮a⟯ N) (x ^ p ^ n) (minpoly C⟮a⟯ (x ^ p ^ n))) = 0 := by
      rw [← aeval_def, minpoly.aeval, map_zero]
    rw [hom_eval₂] at h0
    rw [eval_map]
    exact h0
  · have hmap : C⟮a⟯.map φ = C⟮φ a⟯ := by
      rw [adjoin_map, Set.image_singleton]
    rw [coeff_map, ← hmap]
    exact (IntermediateField.mem_map _).2 ⟨_, ((minpoly C⟮a⟯ (x ^ p ^ n)).coeff i).2, rfl⟩

/-- **The immediate case.** Under amalgamation of valued fields and
`Singularity.Spectrum.SimpleExtensionConnected p`: if `C` is algebraically closed of
characteristic `p`, complete for the valuation `w` of `N` and not trivially valued, if every
nonzero `x ∈ N` has an element of `C` closer to it than `0`, and if `N` is algebraic over `C(a)`,
then `N` has connected tensor spectra over `C`. -/
theorem IsConnectedSpectrum.of_immediate {p : ℕ} [Fact p.Prime] (ham : ValuedAmalgamation.{u})
    (hsc : SimpleExtensionConnected.{u} p) [IsAlgClosed C] [CharP C p]
    (hcpl : IsSequentiallyComplete (w.comap (algebraMap C N)))
    (hnt : ∃ c : C, w (algebraMap C N c) ≠ 0 ∧ w (algebraMap C N c) ≠ 1) (a : N)
    (him : ∀ x : N, x ≠ 0 → ∃ c : C, w (x - algebraMap C N c) < w x)
    (halg : ∀ x : N, IsAlgebraic C⟮a⟯ x) : IsConnectedSpectrum C N w := by
  classical
  by_cases ha : a ∈ Set.range (algebraMap C N)
  · intro N' _ _ w' hw'
    exact isConnected_pairSpectrum_of_bijective (bijective_algebraMap_of_mem_range ha halg)
      fun c => DFunLike.congr_fun hw' c
  obtain ⟨δ, hδ, hδa⟩ := exists_pos_le_sub_of_notMem_range hcpl ha
  obtain ⟨Ω, _, _, v, ι, hι⟩ := Hensel.exists_isAlgClosed_extension w
  let _ : Algebra C Ω := (ι.comp (algebraMap C N)).toAlgebra
  let φ : N →ₐ[C] Ω := { ι with commutes' := fun c => rfl }
  have hφ : ∀ x, v (φ x) = w x := hι
  refine IsConnectedSpectrum.of_adjoin fun s => ?_
  choose n P hPs hPx hPc using fun x : N => exists_separable_pow (p := p) φ a halg x
  let s' : Finset Ω := s.image fun x => φ (x ^ p ^ n x)
  have hcomap : v.comap (algebraMap C Ω) = w.comap (algebraMap C N) :=
    Valuation.ext fun c => hι (algebraMap C N c)
  have hcpl' : IsSequentiallyComplete (v.comap (algebraMap C Ω)) := by
    rw [hcomap]
    exact hcpl
  have hnt' : ∃ c : C, v (algebraMap C Ω c) ≠ 0 ∧ v (algebraMap C Ω c) ≠ 1 := by
    obtain ⟨c, hc⟩ := hnt
    exact ⟨c, by rw [show algebraMap C Ω c = φ (algebraMap C N c) from rfl, hφ]; exact hc⟩
  have hδ' : ∀ c : C, δ ≤ v (φ a - algebraMap C Ω c) := fun c => by
    rw [← φ.commutes c, ← map_sub, hφ]
    exact hδa c
  have hsep : ∀ y ∈ s', ∃ Q : Polynomial Ω,
      Q.Separable ∧ Q.eval y = 0 ∧ ∀ i, Q.coeff i ∈ C⟮φ a⟯ := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨P x, hPs x, hPx x, hPc x⟩
  have hsub : adjoin C (insert (φ a) (s' : Set Ω)) ≤ φ.fieldRange := by
    rw [adjoin_le_iff]
    rintro _ (rfl | hy)
    · exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have him' : ∀ y ∈ adjoin C (insert (φ a) (s' : Set Ω)), y ≠ 0 →
      ∃ c : C, v (y - algebraMap C Ω c) < v y := by
    intro y hy hy0
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 (hsub hy)
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (map_zero φ)
    obtain ⟨c, hc⟩ := him x hx0
    exact ⟨c, by rw [← φ.commutes c, ← map_sub, hφ, hφ]; exact hc⟩
  obtain ⟨S₂, _, _, v₂, ι₂, hι₂, H, -, hsH, hconn⟩ :=
    hsc C Ω v (φ a) s' hcpl' hnt' ⟨δ, hδ, hδ'⟩ hsep him'
  let ψ : N →ₐ[C] S₂ := ι₂.comp φ
  have hψ : ∀ x, v₂ (ψ x) = w x := fun x => (hι₂ (φ x)).trans (hφ x)
  have hS₂ : CharP S₂ p := charP_of_injective_algebraMap (algebraMap C S₂).injective p
  have hH : CharP H p := (algebraMap H S₂).charP (algebraMap H S₂).injective p
  obtain ⟨A, hA⟩ : ∃ A : IntermediateField H S₂, A = adjoin H (ψ '' (s : Set N)) := ⟨_, rfl⟩
  have hpi : IsPurelyInseparable H A := by
    rw [hA, isPurelyInseparable_adjoin_iff_pow_mem (F := H) (E := S₂) p]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨n x, RingHom.mem_range.2
      ⟨⟨ψ (x ^ p ^ n x), hsH _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)⟩, ?_⟩⟩
    show ψ (x ^ p ^ n x) = ψ x ^ p ^ n x
    rw [map_pow]
  let H' : IntermediateField C S₂ := A.restrictScalars C
  have hle : H ≤ H' := fun y hy => A.algebraMap_mem ⟨y, hy⟩
  have hp : ∀ l : H', ∃ (m : ℕ) (k : H), inclusion hle k = l ^ p ^ m := fun l => by
    obtain ⟨m, k, hk⟩ := IsPurelyInseparable.pow_mem H p (⟨l.1, l.2⟩ : A)
    refine ⟨m, k, Subtype.ext ?_⟩
    have hv := congrArg Subtype.val hk
    rw [SubmonoidClass.coe_pow] at hv
    show k.1 = (l ^ p ^ m).1
    rw [SubmonoidClass.coe_pow]
    exact hv
  have hH' : IsConnectedSpectrum C H' (v₂.comap (algebraMap H' S₂)) :=
    IsConnectedSpectrum.of_pow_mem_range (p := p) ham (inclusion hle) (fun _ => rfl) hp hconn
  have hmap : (adjoin C (s : Set N)).map ψ ≤ H' := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    show ψ x ∈ A
    rw [hA]
    exact subset_adjoin H _ ⟨x, hx, rfl⟩
  exact IsConnectedSpectrum.of_isometry ham
    ((inclusion hmap).comp (equivMap (adjoin C (s : Set N)) ψ).toAlgHom) (fun x => hψ x) hH'

end Singularity.Spectrum
