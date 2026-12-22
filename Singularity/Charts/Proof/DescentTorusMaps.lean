/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.GroupLawNear
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Tower.TowerData

/-!
# Torus moves and the ring `H(C, a)`

A torus move of the descent chart fixes `K` and `a` and multiplies each entry of `(u, b)` by
`1`, by `1 + a l` or by `(1 + a l)⁻¹`. This file collects what is needed to see that such a move
maps the ring of `C₁` with `(u, b)` adjoined into `H(C, a)`.

## Main statements

* `IsGaussTuple.absVal_one_add`: for a Gauss tuple `a` of radius `1`, `|1 + a l| = 1`.
* `one_add_mem_chartHensel`, `inv_one_add_mem_chartHensel`: `1 + a l` lies in
  `H(C, a)`, and so does its inverse when `|1 + a l| = 1`.
* `Descent.map_mem_chartHensel_of_fixes`: a ring automorphism of `Ω` that fixes `K` and
  maps each `T i` into `H(C, a)` maps `C₁.ring ⊔ k[T]` into `H(C, a)`, when the ring of `C₂` lies
  in that of `C`.

## The proofs

The first is the case `c = 1` of `IsGaussTuple.absVal_one_add_mul`. The inverse lies in
`H(C, a)` since a Hensel closed ring holds the inverses of its elements of absolute value `1`.
For the last, the elements `x` with `g x ∈ H(C, a)` form a `k`-subalgebra, as `g` fixes `k ⊆ K`.
It holds the ring of `C₁`: that ring lies in `K`, where `g` is the identity, and in the ring of
`C`, through the ring of `C₂`. It holds each `T i` by hypothesis.

This is part of step S13 of the corank step (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A Gauss tuple of radius `1` has `|1 + a l| = 1`. -/
theorem IsGaussTuple.absVal_one_add {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}
    {a : ι → HahnSeries ℝ κ} (ha : IsGaussTuple L a fun _ => 1) (l : ι) :
    absVal (1 + a l) = 1 := by
  have h := ha.absVal_one_add_mul (one_mem L) (map_one absVal).le l
  rwa [one_mul] at h

variable {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- `1 + a l` lies in `H(C, a)`. -/
theorem one_add_mem_chartHensel (C : Chart k κ) (l : Fin N) : 1 + a l ∈ chartHensel C a :=
  (chartHenselSubring C a).add_mem (chartHenselSubring C a).one_mem
    (mem_chartHenselSubring_apply l)

/-- If `|1 + a l| = 1`, then `(1 + a l)⁻¹` lies in `H(C, a)`. -/
theorem inv_one_add_mem_chartHensel (C : Chart k κ) {l : Fin N} (h1 : absVal (1 + a l) = 1) :
    (1 + a l)⁻¹ ∈ chartHensel C a :=
  (isHenselClosed_hensClosure _).1 _ (one_add_mem_chartHensel C l) h1

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA}

/-- A ring automorphism of `Ω` that fixes `K` and maps each `T i` into `H(C, a)` maps the
algebra `C₁.ring ⊔ k[T]` into `H(C, a)`, when the ring of `C₂` lies in the ring of `C`. -/
theorem map_mem_chartHensel_of_fixes {C : Chart k κ} (hC₂ : R.C₂.ring ≤ C.ring) {m : ℕ}
    {T : Fin m → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hK : ∀ f ∈ K, g f = f) (hT : ∀ i, g (T i) ∈ chartHensel C a) :
    ∀ x ∈ R.C₁.ring ⊔ Algebra.adjoin k (Set.range T), g x ∈ chartHensel C a := by
  let S : Subalgebra k (HahnSeries ℝ κ) :=
    { (chartHenselSubring C a).comap (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) with
      algebraMap_mem' := fun c => by
        change g (algebraMap k _ c) ∈ chartHenselSubring C a
        rw [hK _ (K.algebraMap_mem c)]
        exact mem_chartHenselSubring_of_mem_ring (C.ring.algebraMap_mem c) }
  have hC₁ : R.C₁.ring ≤ S := fun f hf => by
    obtain ⟨b, hb, s, hs, -, rfl⟩ := mem_localRing.1 hf
    have hmod := R.mono.1.toIsRegularLocalChart.model.2.1
    change g (b / s) ∈ chartHenselSubring C a
    rw [hK _ (div_mem (hmod hb) (hmod hs))]
    exact mem_chartHenselSubring_of_mem_ring ((R.h₂ true).ring_le.trans hC₂ hf)
  have hTS : Algebra.adjoin k (Set.range T) ≤ S := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact hT i)
  exact fun x hx => sup_le hC₁ hTS hx

end Descent

end Singularity.Charts
