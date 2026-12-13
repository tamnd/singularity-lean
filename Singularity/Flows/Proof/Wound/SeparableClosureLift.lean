/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Singularity.Statements.Flow
import Singularity.Flows.Proof.Wound.SeparableHom

/-!
# Separable lifts to separable closures

This file is part of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of Statement F (issue #1434). The canonical subgroup is built over a separable closure of the residue field and compared along a ring map `T : κ → E` of residue fields. This file proves that if `T` carries a finite absolute `p`-basis of `κ` to a finite absolute `p`-basis of `E`, then `T` extends to a separable ring map of the separable closures.

## Main results

* `Singularity.eq_zero_of_sum_prod_mul_pow_eq_zero`: if the monomials `u^α` with exponents below `p` are linearly independent over `K^p`, then `∑_α u^α a_α^p = 0` forces every `a_α = 0`.
* `Singularity.IsAbsolutePBasis.exists_eq_sum_mul_pow`: every element of `K` is `∑_α u^α a_α^p` for an absolute `p`-basis `u`.
* `Singularity.isAbsolutePBasis_of_forall`: the converse, an absolute `p`-basis from these two facts.
* `Singularity.IsAbsolutePBasis.algebraMap_of_isSeparable`: an absolute `p`-basis of `K` stays one in a separable algebraic extension `L` of `K`.
* `Singularity.Wound.isSeparableHom_of_isAbsolutePBasis`: if `u` is an absolute `p`-basis of `κ` and the monomials of `T ∘ u` are linearly independent over `E^p`, then `T` is separable.
* `Singularity.Wound.exists_isSeparableHom_separableClosure`: if `T ∘ u` is again an absolute `p`-basis, then `T` extends to a separable ring map of the separable closures.

## The proof

Write `u^α = ∏_i u_i^(α_i)` for `α : ι → Fin p`. An element of `K^p` is `a^p`, so a `K^p`-linear relation among the `u^α` is a sum `∑_α u^α a_α^p`, and the two facts on sums are the two halves of the definition of an absolute `p`-basis.

For a separable algebraic extension `L` of `K`, the `p`-th powers of `L` span `L` over `K`, and `p`-th powers of `K`-linearly independent elements stay independent (Mathlib's `Field.span_map_pow_expChar_pow_eq_top_of_isSeparable` and `LinearIndependent.map_pow_expChar_pow_of_isSeparable`). For existence, write `z = ∑_j k_j w_j^p` and expand each `k_j` in `K`; then `z = ∑_α u^α (∑_j a_(jα) w_j)^p` since `x ↦ x^p` is additive. For uniqueness, write the finitely many `c_α` in a basis `e` of the `K`-span they generate, `c_α = ∑_k b_(αk) e_k`. Then `∑_α u^α c_α^p = ∑_k (∑_α u^α b_(αk)^p) e_k^p`, the `e_k^p` are independent, and uniqueness in `K` gives `b = 0`.

For the separability of `T`, let `s` be a finite `κ`-linearly independent subset of `E` and `∑_(y ∈ s) g_y y^p = 0`. Expand `g_y = ∑_α u^α a_(yα)^p` in `κ`. Then `0 = ∑_α T(u)^α (∑_y T(a_(yα)) y)^p`, so the `p`-independence of `T ∘ u` gives `∑_y a_(yα) y = 0` for each `α`, hence all `a_(yα) = 0` and all `g_y = 0`.

For the separable closures, `IsSepClosed.lift` extends the composite `κ → E → E^sep` to `κ^sep`. The images of `u` in `κ^sep` and of `T ∘ u` in `E^sep` are absolute `p`-bases by the second step, so the extension is separable by the third.
-/

open Polynomial

namespace Singularity

section PBasis

variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the monomials `u^α` with exponents below `p` are linearly independent over `K^p`, then
`∑_α u^α a_α^p = 0` forces `a = 0`. -/
theorem eq_zero_of_sum_prod_mul_pow_eq_zero {u : ι → K}
    (hu : LinearIndependent (frobenius K p).fieldRange
      (fun α : ι → Fin p => ∏ i, u i ^ (α i : ℕ)))
    (a : (ι → Fin p) → K) (ha : ∑ α, (∏ i, u i ^ (α i : ℕ)) * a α ^ p = 0) : a = 0 := by
  funext α
  have h := Fintype.linearIndependent_iff.mp hu
    (fun β => ⟨a β ^ p, RingHom.mem_fieldRange.mpr ⟨a β, rfl⟩⟩)
    (by
      rw [← ha]
      exact Finset.sum_congr rfl fun β _ => mul_comm (a β ^ p) (∏ i, u i ^ (β i : ℕ))) α
  exact (pow_eq_zero_iff (expChar_ne_zero K p)).mp (congrArg Subtype.val h)

/-- Every element of `K` is `∑_α u^α a_α^p` for an absolute `p`-basis `u`. -/
theorem IsAbsolutePBasis.exists_eq_sum_mul_pow {u : ι → K} (hu : IsAbsolutePBasis p u) (y : K) :
    ∃ a : (ι → Fin p) → K, y = ∑ α, (∏ i, u i ^ (α i : ℕ)) * a α ^ p := by
  have hy : y ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range fun α : ι → Fin p => ∏ i, u i ^ (α i : ℕ)) := by
    rw [hu.2]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, hc⟩ := hy
  choose a ha using fun α => RingHom.mem_fieldRange.mp (c α).2
  refine ⟨a, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h : a α ^ p = c α := ha α
  rw [h]
  exact mul_comm ((c α : K)) (∏ i, u i ^ (α i : ℕ))

/-- A family `u` is an absolute `p`-basis if `∑_α u^α a_α^p = 0` forces `a = 0` and every
element of `K` is such a sum. -/
theorem isAbsolutePBasis_of_forall {u : ι → K}
    (h0 : ∀ a : (ι → Fin p) → K, ∑ α, (∏ i, u i ^ (α i : ℕ)) * a α ^ p = 0 → a = 0)
    (hex : ∀ y : K, ∃ a : (ι → Fin p) → K, y = ∑ α, (∏ i, u i ^ (α i : ℕ)) * a α ^ p) :
    IsAbsolutePBasis p u := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg α => ?_, ?_⟩
  · choose b hb using fun β => RingHom.mem_fieldRange.mp (g β).2
    have hb' : ∀ β, b β ^ p = g β := hb
    have hz := congrFun (h0 b (by
      rw [← hg]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hb' β]
      exact mul_comm (∏ i, u i ^ (β i : ℕ)) (g β : K))) α
    apply Subtype.ext
    rw [← hb' α, hz, Pi.zero_apply, zero_pow (expChar_ne_zero K p), ZeroMemClass.coe_zero]
  · rw [eq_top_iff]
    rintro y -
    obtain ⟨a, rfl⟩ := hex y
    refine Submodule.sum_mem _ fun α _ => ?_
    have h : (∏ i, u i ^ (α i : ℕ)) * a α ^ p =
        (⟨a α ^ p, RingHom.mem_fieldRange.mpr ⟨a α, rfl⟩⟩ : (frobenius K p).fieldRange) •
          ∏ i, u i ^ (α i : ℕ) :=
      mul_comm _ _
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

end PBasis

/-- The `p`-th power map is additive on finite sums. -/
private theorem sum_pow_of_expChar {L β : Type*} [Field L] {p : ℕ} [ExpChar L p] (s : Finset β)
    (x : β → L) : (∑ j ∈ s, x j) ^ p = ∑ j ∈ s, x j ^ p := by
  simpa only [frobenius_def] using map_sum (frobenius L p) x s

/-- A finite family in a `K`-algebra `L` is a combination of a finite `K`-linearly independent
family. -/
private theorem exists_linearIndependent_eq_sum_smul (K : Type*) {L β : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype β] (c : β → L) :
    ∃ (n : ℕ) (e : Fin n → L) (b : β → Fin n → K),
      LinearIndependent K e ∧ ∀ x, c x = ∑ k, b x k • e k := by
  let W := Submodule.span K (Set.range c)
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range c)
  let B := Module.finBasis K W
  refine ⟨_, fun k => (B k : L), fun x => B.repr ⟨c x, Submodule.subset_span ⟨x, rfl⟩⟩,
    B.linearIndependent.map' W.subtype (Submodule.ker_subtype W), fun x => ?_⟩
  have h := congrArg Subtype.val (B.sum_repr ⟨c x, Submodule.subset_span ⟨x, rfl⟩⟩)
  rw [Submodule.coe_sum] at h
  exact h.symm

/-- An absolute `p`-basis of `K` stays an absolute `p`-basis in a separable algebraic extension
`L` of `K`. -/
theorem IsAbsolutePBasis.algebraMap_of_isSeparable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] {p : ℕ} [ExpChar K p] [ExpChar L p] {ι : Type*} [Fintype ι]
    {u : ι → K} (hu : IsAbsolutePBasis p u) : IsAbsolutePBasis p (algebraMap K L ∘ u) := by
  classical
  have hmono : ∀ α : ι → Fin p,
      ∏ i, (algebraMap K L ∘ u) i ^ (α i : ℕ) = algebraMap K L (∏ i, u i ^ (α i : ℕ)) :=
    fun α => by simp only [map_prod, map_pow, Function.comp_apply]
  refine isAbsolutePBasis_of_forall (fun c hc => ?_) (fun z => ?_)
  · simp only [hmono] at hc
    obtain ⟨n, e, b, he, hce⟩ := exists_linearIndependent_eq_sum_smul K c
    have he' : LinearIndependent K (fun k => e k ^ p) := by
      simpa only [pow_one] using he.map_pow_expChar_pow_of_isSeparable p 1
    have hsum : ∑ k, (∑ α, (∏ i, u i ^ (α i : ℕ)) * b α k ^ p) • e k ^ p = 0 := by
      rw [← hc]
      calc _ = ∑ k, ∑ α, algebraMap K L (∏ i, u i ^ (α i : ℕ)) * (b α k • e k) ^ p := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun α _ => ?_
            simp only [Algebra.smul_def, map_mul, map_pow, mul_pow]
            ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [hce α, sum_pow_of_expChar, Finset.mul_sum]
    have hb : ∀ α k, b α k = 0 := fun α k =>
      congrFun (eq_zero_of_sum_prod_mul_pow_eq_zero hu.1 (fun α => b α k)
        (Fintype.linearIndependent_iff.mp he' _ hsum k)) α
    funext α
    rw [hce α]
    simp [hb]
  · have hspan : Submodule.span K (Set.range fun x : L => x ^ p) = ⊤ := by
      simpa only [id, pow_one] using
        Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := K) p 1 (v := (id : L → L))
          (by rw [Set.range_id, Submodule.span_univ])
    have hz : z ∈ Submodule.span K (Set.range fun x : L => x ^ p) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hz
    choose w hw using fun j => (g j).2
    choose a ha using fun j => hu.exists_eq_sum_mul_pow (f j)
    refine ⟨fun α => ∑ j, algebraMap K L (a j α) * w j, ?_⟩
    simp only [hmono]
    rw [← hfg]
    simp only [sum_pow_of_expChar, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hw j, Algebra.smul_def, ha j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [map_mul, map_pow, mul_pow]
    ring

namespace Wound

variable {κ E : Type*} [Field κ] [Field E]

/-- If `u` is an absolute `p`-basis of `κ` and the monomials of `T ∘ u` with exponents below `p`
are linearly independent over `E^p`, then `T` is separable. -/
theorem isSeparableHom_of_isAbsolutePBasis {p : ℕ} [ExpChar κ p] [ExpChar E p] (T : κ →+* E)
    {ι : Type*} [Fintype ι] {u : ι → κ} (hu : IsAbsolutePBasis p u)
    (hTu : LinearIndependent (frobenius E p).fieldRange
      (fun α : ι → Fin p => ∏ i, (T ∘ u) i ^ (α i : ℕ))) :
    IsSeparableHom p T := by
  classical
  let := T.toAlgebra
  intro s hs
  rw [linearIndepOn_finset_iff] at hs ⊢
  intro g hg x hx
  choose a ha using fun y : E => hu.exists_eq_sum_mul_pow (g y)
  have key : ∀ y, g y • y ^ p = ∑ α, (∏ i, (T ∘ u) i ^ (α i : ℕ)) * (a y α • y) ^ p := by
    intro y
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ha y, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, map_pow, map_prod,
      Function.comp_apply, mul_pow]
    ring
  have hz : ∑ α, (∏ i, (T ∘ u) i ^ (α i : ℕ)) * (∑ y ∈ s, a y α • y) ^ p = 0 := by
    rw [← hg]
    simp only [sum_pow_of_expChar, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (key y).symm
  have h0 := eq_zero_of_sum_prod_mul_pow_eq_zero hTu _ hz
  have hax : ∀ α, a x α = 0 := fun α =>
    hs (fun y => a y α) (by simpa using congrFun h0 α) x hx
  rw [ha x]
  exact Finset.sum_eq_zero fun α _ => by rw [hax α, zero_pow (expChar_ne_zero κ p), mul_zero]

/-- If a ring map `T : κ → E` carries a finite absolute `p`-basis of `κ` to a finite absolute
`p`-basis of `E`, then `T` extends to a separable ring map of the separable closures. -/
theorem exists_isSeparableHom_separableClosure {p : ℕ} [ExpChar κ p] [ExpChar E p]
    (T : κ →+* E) {ι : Type*} [Fintype ι] {u : ι → κ} (hu : IsAbsolutePBasis p u)
    (hTu : IsAbsolutePBasis p (T ∘ u)) :
    ∃ T' : SeparableClosure κ →+* SeparableClosure E, IsSeparableHom p T' ∧
      ∀ x, T' (algebraMap κ _ x) = algebraMap E _ (T x) := by
  let : Algebra κ (SeparableClosure E) := ((algebraMap E (SeparableClosure E)).comp T).toAlgebra
  let f : SeparableClosure κ →ₐ[κ] SeparableClosure E := IsSepClosed.lift
  have : ExpChar (SeparableClosure κ) p :=
    expChar_of_injective_algebraMap (algebraMap κ (SeparableClosure κ)).injective p
  have : ExpChar (SeparableClosure E) p :=
    expChar_of_injective_algebraMap (algebraMap E (SeparableClosure E)).injective p
  refine ⟨f.toRingHom, ?_, fun x => f.commutes x⟩
  have h1 : IsAbsolutePBasis p (algebraMap κ (SeparableClosure κ) ∘ u) :=
    hu.algebraMap_of_isSeparable
  have h2 : IsAbsolutePBasis p (algebraMap E (SeparableClosure E) ∘ (T ∘ u)) :=
    hTu.algebraMap_of_isSeparable
  have hf : f.toRingHom ∘ (algebraMap κ (SeparableClosure κ) ∘ u) =
      algebraMap E (SeparableClosure E) ∘ (T ∘ u) :=
    funext fun i => f.commutes (u i)
  refine isSeparableHom_of_isAbsolutePBasis f.toRingHom h1 ?_
  rw [hf]
  exact h2.1

end Wound

end Singularity
