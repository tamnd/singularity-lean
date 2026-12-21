/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Topology.Order.Monotone
import Singularity.Flows.Proof.Spectrum.LeftMap

/-!
# The tensor spectrum of a simple extension: the base distance

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET, the case of a field `C(a)` with `a` transcendental over an algebraically closed `C`.
It holds the first half of that case: three facts that do not use the radius path.

* Under amalgamation of valued fields the spectrum of two valued fields over `C` that agree on
  `C` is not empty: a common valued field `M` over both receives `N ⊗[C] N'`.
* Let `E : N'[X] → N ⊗[C] N'` evaluate at `b ⊗ 1`. When every element of `N` is a fraction
  `P(b) / Q(b)` with `P` and `Q` over `C`, every tensor `t` has a base denominator: some `Q` over
  `C` with `Q(b) ≠ 0` and `(Q(b) ⊗ 1) t = E(f)`. This holds for `N = C(a)` and `b = a`.
* The distance `d = inf_c |b - c|` from `b` to `C`. Two continuous functions of a radius that
  agree at every `|b - c|` agree at `d`, since `d` is in the closure of these values.

## Main definitions

* `Singularity.Spectrum.evalGenTensor C b`: evaluation of polynomials over `N'` at `b ⊗ 1`.
* `Singularity.Spectrum.baseDist C w b`: the distance from `b` to `C`.

## Main results

* `Singularity.Spectrum.pairSpectrum_nonempty`: under amalgamation the spectrum is not empty.
* `Singularity.Spectrum.exists_mul_eq_evalGenTensor`: base denominators of tensors.
* `Singularity.Spectrum.exists_mul_eq_evalGenTensor_adjoin`: the case `N = C(a)`.
* `Singularity.Spectrum.apply_baseDist_eq`: continuous functions that agree at every `|b - c|`
  agree at the distance from `b` to `C`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct IntermediateField Polynomial

universe u

namespace Singularity.Spectrum

variable {C N N' : Type u} [Field C] [Field N] [Field N'] [Algebra C N] [Algebra C N']
  {w : Valuation N ℝ≥0} {w' : Valuation N' ℝ≥0}

/-- **The spectrum is not empty.** Under amalgamation of valued fields, if `w` and `w'` agree on
`C`, the tensor spectrum of `N` and `N'` has a point. -/
theorem pairSpectrum_nonempty (ham : ValuedAmalgamation.{u})
    (h : w'.comap (algebraMap C N') = w.comap (algebraMap C N)) :
    (pairSpectrum C N N' w w').Nonempty := by
  obtain ⟨M, _, v, f₁, f₂, h₁, h₂, hc⟩ :=
    ham C N N' w w' (algebraMap C N) (algebraMap C N') h.symm
  let : Algebra C M := (f₁.comp (algebraMap C N)).toAlgebra
  let F₁ : N →ₐ[C] M := { f₁ with commutes' := fun _ => rfl }
  let F₂ : N' →ₐ[C] M := { f₂ with commutes' := fun c => (RingHom.congr_fun hc c).symm }
  refine ⟨_, comp_mem_pairSpectrum v (Algebra.TensorProduct.productMap F₁ F₂).toRingHom
    fun n n' => ?_⟩
  show v (Algebra.TensorProduct.productMap F₁ F₂ (n ⊗ₜ n')) = w n * w' n'
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, ← h₁, ← h₂]
  rfl

section Eval

variable (C) in
/-- Evaluation of a polynomial over `N'` at `b ⊗ 1` in `N ⊗[C] N'`. -/
noncomputable def evalGenTensor (b : N) : N'[X] →+* N ⊗[C] N' :=
  eval₂RingHom (Algebra.TensorProduct.includeRight : N' →ₐ[C] N ⊗[C] N').toRingHom
    (b ⊗ₜ (1 : N'))

@[simp]
theorem evalGenTensor_C (b : N) (n' : N') :
    evalGenTensor C b (Polynomial.C n') = (1 : N) ⊗ₜ[C] n' := by
  simp [evalGenTensor]

@[simp]
theorem evalGenTensor_X (b : N) : evalGenTensor C b (X : N'[X]) = b ⊗ₜ[C] (1 : N') := by
  simp [evalGenTensor]

/-- On polynomials over `C`, evaluation at `b ⊗ 1` is `Q(b) ⊗ 1`. -/
theorem evalGenTensor_map (b : N) (Q : C[X]) :
    evalGenTensor C b (Q.map (algebraMap C N')) = aeval b Q ⊗ₜ[C] (1 : N') := by
  have h : (Algebra.TensorProduct.includeRight : N' →ₐ[C] N ⊗[C] N').toRingHom.comp
      (algebraMap C N') = Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap C N) :=
    RingHom.ext fun c => by
      show (1 : N) ⊗ₜ[C] algebraMap C N' c = algebraMap C N c ⊗ₜ[C] (1 : N')
      rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  rw [evalGenTensor, coe_eval₂RingHom, eval₂_map, h, aeval_def]
  exact (hom_eval₂ Q (algebraMap C N) Algebra.TensorProduct.includeLeftRingHom b).symm

/-- **Base denominators.** If every element of `N` is `P(b) / Q(b)` with `P` and `Q` over `C`,
then every tensor `t` has some `Q` over `C` with `Q(b) ≠ 0` and `(Q(b) ⊗ 1) t = f(b ⊗ 1)` for a
polynomial `f` over `N'`. -/
theorem exists_mul_eq_evalGenTensor {b : N}
    (hb : ∀ n : N, ∃ P Q : C[X], aeval b Q ≠ 0 ∧ aeval b Q * n = aeval b P)
    (t : N ⊗[C] N') : ∃ Q : C[X], aeval b Q ≠ 0 ∧ ∃ f : N'[X],
      (aeval b Q ⊗ₜ[C] (1 : N')) * t = evalGenTensor C b f := by
  induction t using TensorProduct.inductionOn with
  | tmul n n' =>
    obtain ⟨P, Q, hQ, hPQ⟩ := hb n
    refine ⟨Q, hQ, Polynomial.C n' * P.map (algebraMap C N'), ?_⟩
    simp only [map_mul, evalGenTensor_C, evalGenTensor_map, Algebra.TensorProduct.tmul_mul_tmul,
      hPQ, one_mul, mul_one]
  | add s t hs ht =>
    obtain ⟨Q₁, hQ₁, f₁, h₁⟩ := hs
    obtain ⟨Q₂, hQ₂, f₂, h₂⟩ := ht
    have hm : ∀ x y : N, (x * y) ⊗ₜ[C] (1 : N') = (x ⊗ₜ 1) * (y ⊗ₜ 1) := fun x y => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    refine ⟨Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂,
      Q₂.map (algebraMap C N') * f₁ + Q₁.map (algebraMap C N') * f₂, ?_⟩
    simp only [map_add, map_mul, evalGenTensor_map, hm]
    rw [← h₁, ← h₂]
    ring

/-- In `C(a)` every element is `P(a) / Q(a)` with `Q(a) ≠ 0`. -/
theorem exists_mul_eq_aeval_gen {S : Type u} [Field S] [Algebra C S] {a : S} (n : C⟮a⟯) :
    ∃ P Q : C[X], aeval (AdjoinSimple.gen C a) Q ≠ 0 ∧
      aeval (AdjoinSimple.gen C a) Q * n = aeval (AdjoinSimple.gen C a) P := by
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff C (n : S)).1 n.2
  by_cases hQ : aeval a Q = 0
  · refine ⟨0, 1, by simp, Subtype.ext ?_⟩
    simp [hPQ, hQ]
  refine ⟨P, Q, fun h => hQ ?_, Subtype.ext ?_⟩
  · simpa using congrArg (fun z : C⟮a⟯ => (z : S)) h
  · simp only [IntermediateField.coe_mul, AdjoinSimple.coe_aeval_gen_apply]
    rw [hPQ, mul_div_cancel₀ _ hQ]

/-- **Base denominators in `C(a)`.** Every tensor `t` over `C(a)` has some `Q` over `C` with
`Q(a) ≠ 0` and `(Q(a) ⊗ 1) t = f(a ⊗ 1)` for a polynomial `f` over `N'`. -/
theorem exists_mul_eq_evalGenTensor_adjoin {S : Type u} [Field S] [Algebra C S] {a : S}
    (t : C⟮a⟯ ⊗[C] N') : ∃ Q : C[X], aeval (AdjoinSimple.gen C a) Q ≠ 0 ∧ ∃ f : N'[X],
      (aeval (AdjoinSimple.gen C a) Q ⊗ₜ[C] (1 : N')) * t =
        evalGenTensor C (AdjoinSimple.gen C a) f :=
  exists_mul_eq_evalGenTensor (N := C⟮a⟯) (b := AdjoinSimple.gen C a)
    (fun n => exists_mul_eq_aeval_gen (S := S) (a := a) n) t

end Eval

section BaseDist

variable (C) in
/-- **The distance to the base.** `inf_c |b - c|` over `c` in `C`. -/
noncomputable def baseDist (w : Valuation N ℝ≥0) (b : N) : ℝ≥0 :=
  ⨅ c : C, w (b - algebraMap C N c)

variable {b : N}

theorem baseDist_le (c : C) : baseDist C w b ≤ w (b - algebraMap C N c) :=
  ciInf_le (OrderBot.bddBelow _) c

theorem baseDist_mem_closure :
    baseDist C w b ∈ closure (Set.range fun c : C => w (b - algebraMap C N c)) :=
  csInf_mem_closure (Set.range_nonempty _) (OrderBot.bddBelow _)

/-- **Agreement at the base distance.** Continuous functions of the radius that agree at every
`|b - c|` agree at `inf_c |b - c|`. -/
theorem apply_baseDist_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {G H : ℝ≥0 → Y}
    (hG : Continuous G) (hH : Continuous H)
    (h : ∀ c : C, G (w (b - algebraMap C N c)) = H (w (b - algebraMap C N c))) :
    G (baseDist C w b) = H (baseDist C w b) :=
  closure_minimal (Set.range_subset_iff.2 h) (isClosed_eq hG hH) baseDist_mem_closure

end BaseDist

end Singularity.Spectrum
