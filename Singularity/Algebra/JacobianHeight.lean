/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CotangentHeight
import Singularity.Scheme.ToricSncChart

/-!
# The Jacobian criterion with a bound on the height

Let `A` be a Noetherian ring, `I ⊆ q` primes of `A` with `A_q` regular, and let `F_i ∈ I`,
`i ∈ ι`, be finitely many elements with derivations `D_i` of `A` such that `D_i F_j = 0` for
`j ≠ i` and `D_i F_i ∉ q`. If `ht I ≤ |ι|`, then `A_q / I A_q` is a regular local ring.

This is the easy direction of the Jacobian criterion of Theorem 3.3.6 of Volume 10 of the
handbook, in the form where the equations `F_i` need not generate `I`: the bound on the height
says that they cut out `I` near `q`.

## The proof

Let `κ` be the residue field of `A_q` and `ev : A → κ` the evaluation at `q`. The map
`f ↦ (ev(D_i f) / ev(D_i F_i))_i` is a derivation at `ev` that sends `F_j` to the `j`-th basis
vector. So the classes of the `F_i` in the cotangent space of `A_q` are linearly independent
(`Singularity.Toric.linearIndependent_toCotangent_of_deriv`), and the image of `I A_q` in the
cotangent space has dimension at least `|ι|`. This dimension is at most `ht I A_q = ht I`
(`Singularity.Algebra.finrank_cotangentImage_le_height`), so it equals `ht I A_q`, and
`A_q / I A_q` is regular by
`Singularity.Algebra.isRegularLocalRing_quotient_iff_finrank_cotangentImage_eq_height`.

## Main results

* `Singularity.Algebra.isRegularLocalRing_quotient_of_derivations_of_height_le`: the criterion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing Module

universe u v

namespace Singularity.Algebra

variable {k : Type v} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- **The Jacobian criterion with a bound on the height.** Let `A` be a Noetherian ring, let
`I ⊆ q` be primes of `A` with `A_q` regular, and let `F_i ∈ I`, `i ∈ ι`, be finitely many
elements. Let `D_i` be derivations of `A` with `D_i F_j = 0` for `j ≠ i` and `D_i F_i ∉ q`. If
`ht I ≤ |ι|`, then `A_q / I A_q` is a regular local ring. -/
theorem isRegularLocalRing_quotient_of_derivations_of_height_le [IsNoetherianRing A]
    (q : Ideal A) [q.IsPrime] [IsRegularLocalRing (Localization.AtPrime q)] (I : Ideal A)
    [I.IsPrime] (hIq : I ≤ q) {ι : Type*} [Fintype ι] (F : ι → A) (hF : ∀ i, F i ∈ I)
    (D : ι → Derivation k A A) (hD0 : ∀ i j, j ≠ i → D i (F j) = 0) (hD : ∀ i, D i (F i) ∉ q)
    (hh : I.height ≤ Fintype.card ι) :
    IsRegularLocalRing
      (Localization.AtPrime q ⧸ I.map (algebraMap A (Localization.AtPrime q))) := by
  classical
  set R := Localization.AtPrime q
  set J := I.map (algebraMap A R)
  set κ := ResidueField R
  let ev : A →+* κ := (residue R).comp (algebraMap A R)
  have hev : ∀ f, f ∈ q ↔ ev f = 0 := fun f => by
    rw [RingHom.comp_apply, residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R q f).symm
  have hu : ∀ i, ev (D i (F i)) ≠ 0 := fun i h => hD i ((hev _).2 h)
  let δ : A →+ (ι → κ) :=
    { toFun := fun f i => ev (D i f) * (ev (D i (F i)))⁻¹
      map_zero' := by
        ext i
        simp
      map_add' := fun f g => by
        ext i
        simp [add_mul] }
  have hδ : ∀ a b, δ (a * b) = ev a • δ b + ev b • δ a := by
    intro a b
    ext i
    simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Derivation.leibniz, map_add, map_mul]
    ring
  have hδF : ∀ j, δ (F j) = Pi.single j 1 := by
    intro j
    ext i
    simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, mul_inv_cancel₀ (hu i)]
    · rw [hD0 i j (Ne.symm h), map_zero, zero_mul, Pi.single_eq_of_ne h]
  have hlin := Singularity.Toric.linearIndependent_toCotangent_of_deriv q ev hev F
    (fun i => hIq (hF i)) δ hδ hδF
  have hJm : J ≤ maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hIq
  -- the classes of the `F_i` lie in the image of `J`
  let v : ι → cotangentImage J := fun i =>
    ⟨_, ⟨⟨algebraMap A R (F i), (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2
      (hIq (hF i))⟩, Ideal.mem_map_of_mem _ (hF i), rfl⟩⟩
  have hv : LinearIndependent κ v := LinearIndependent.of_comp (cotangentImage J).subtype hlin
  have hle : Fintype.card ι ≤ finrank κ (cotangentImage J) := hv.fintype_card_le_finrank
  have hJ : J.height = I.height :=
    IsLocalization.height_map_of_disjoint q.primeCompl I
      (Set.disjoint_left.mpr fun x hx hxI => hx (hIq hxI))
  refine (isRegularLocalRing_quotient_iff_finrank_cotangentImage_eq_height hJm).2 ?_
  refine le_antisymm (finrank_cotangentImage_le_height J) ?_
  rw [hJ]
  exact hh.trans (by exact_mod_cast hle)

end Singularity.Algebra
