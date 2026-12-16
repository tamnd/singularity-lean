/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogBlowupChartAt

/-!
# The vertex ideal of a monoid algebra over a local ring

Let `R` be a local ring that is an algebra over a field `k`, let `Q ⊆ ℤ^r` be a submonoid, and let `e : Q → R`,
`a ↦ e^a`, be a monoid map with `e^a` not a unit for `a ≠ 0`. Write `I_Q` for the ideal of the `e^a`, `a ≠ 0`
(`boundaryIdeal`), `ψ : k[Q] → R` for the map `t^a ↦ e^a` (`monoAlgHom`), and `𝔪` for the preimage under `ψ` of the
maximal ideal of `R` (`vertexIdeal`). This file proves the facts about `𝔪` that the lower bound
`dim R ≤ dim R / I_Q + r` of `Singularity.Frames.Bridge.VertexDimensionQuotient` uses. It is the first part of step ii
of the bridge item B6b of item A1 of the plan for Statement P (issue #1432): the dimension fields of a log chart built
from log coordinates.

## Main results

* `Singularity.Bridge.VertexDimension.isMaximal_vertexIdeal`: `𝔪` is a maximal ideal of `k[Q]`, as
  `LogBlowup.isMaximal_chartAtMonoIdeal`.
* `Singularity.Bridge.VertexDimension.map_vertexIdeal_le`: `ψ` maps `𝔪` into `I_Q`.
* `Singularity.Bridge.VertexDimension.isUnit_monoAlgHom_of_notMem`: `ψ` maps the elements outside `𝔪` to units of `R`.
* `Singularity.Bridge.VertexDimension.exists_mul_pow_mem_of_mem_minimalPrimes`: if a prime `𝔪` is minimal over `J`,
  every `x ∈ 𝔪` has `u x ^ n ∈ J` for some `u ∉ 𝔪`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

namespace Bridge.VertexDimension

open IsLocalRing AddMonoidAlgebra

/-! ### A minimal prime is primary after localization -/

/-- If a prime `𝔪` is minimal over `J`, every `x ∈ 𝔪` has a power with `u x ^ n ∈ J` for some
`u ∉ 𝔪`. From `IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes`. -/
theorem exists_mul_pow_mem_of_mem_minimalPrimes {A : Type*} [CommRing A] {J 𝔪 : Ideal A}
    (h : 𝔪 ∈ J.minimalPrimes) {x : A} (hx : x ∈ 𝔪) :
    ∃ u ∉ 𝔪, ∃ n : ℕ, u * x ^ n ∈ J := by
  haveI : 𝔪.IsPrime := h.1.1
  have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
    (Localization.AtPrime 𝔪) 𝔪 J h
  have hx' : algebraMap A (Localization.AtPrime 𝔪) x ∈
      (J.map (algebraMap A (Localization.AtPrime 𝔪))).radical := by
    rw [hrad]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨n, hn⟩ := hx'
  rw [← map_pow, IsLocalization.mem_map_algebraMap_iff (M := 𝔪.primeCompl)
    (S := Localization.AtPrime 𝔪)] at hn
  obtain ⟨⟨⟨j, hj⟩, ⟨m, hm⟩⟩, he⟩ := hn
  rw [← map_mul, IsLocalization.eq_iff_exists (M := 𝔪.primeCompl)
    (S := Localization.AtPrime 𝔪)] at he
  obtain ⟨⟨c, hc⟩, hc'⟩ := he
  -- `c * (x ^ n * m) = c * j` with `c, m ∉ 𝔪`.
  refine ⟨c * m, 𝔪.primeCompl.mul_mem hc hm, n, ?_⟩
  rw [show c * m * x ^ n = c * (x ^ n * m) by ring, hc']
  exact J.mul_mem_left c hj

variable {R : Type*} [CommRing R] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

/-! ### The boundary ideal and the monoid algebra map -/

/-- The boundary ideal `I_Q` of `R`: the span of the `e^a`, `a ≠ 0`. It is the ideal in the field
`LogChart.ringKrullDim_quotient`. -/
def boundaryIdeal (mono : Q → R) : Ideal R :=
  Ideal.span (Set.range fun a : {a : Q // a ≠ 0} => mono a)

/-- `I_Q` lies in the maximal ideal. -/
theorem boundaryIdeal_le_maximalIdeal [IsLocalRing R] (mono : Q → R)
    (not_isUnit : ∀ a, a ≠ 0 → ¬ IsUnit (mono a)) : boundaryIdeal mono ≤ maximalIdeal R := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  exact (mem_maximalIdeal _).2 (not_isUnit a.1 a.2)

/-- `a ↦ e^a` as a monoid map `Q → R`. -/
def monoHom (mono : Q → R) (mono_zero : mono 0 = 1)
    (mono_add : ∀ a b, mono (a + b) = mono a * mono b) : Multiplicative Q →* R where
  toFun a := mono a.toAdd
  map_one' := mono_zero
  map_mul' a b := mono_add a.toAdd b.toAdd

variable (k : Type*) [Field k] [Algebra k R]

/-- The map `ψ : k[Q] → R`, `t^a ↦ e^a`. -/
noncomputable def monoAlgHom (mono : Q → R) (mono_zero : mono 0 = 1)
    (mono_add : ∀ a b, mono (a + b) = mono a * mono b) : AddMonoidAlgebra k Q →ₐ[k] R :=
  AddMonoidAlgebra.lift k R Q (monoHom mono mono_zero mono_add)

theorem monoAlgHom_single (mono : Q → R) (mono_zero : mono 0 = 1)
    (mono_add : ∀ a b, mono (a + b) = mono a * mono b) (a : Q) :
    monoAlgHom k mono mono_zero mono_add (single a 1) = mono a := by
  rw [monoAlgHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- `ψ(x)` is `ψ` of the constant coefficient of `x` modulo `I_Q`
(as `LogBlowup.chartAtMonoMap_sub_mem`). -/
theorem monoAlgHom_sub_mem (mono : Q → R) (mono_zero : mono 0 = 1)
    (mono_add : ∀ a b, mono (a + b) = mono a * mono b) (x : AddMonoidAlgebra k Q) :
    monoAlgHom k mono mono_zero mono_add x -
      monoAlgHom k mono mono_zero mono_add (single 0 (x.coeff 0)) ∈ boundaryIdeal mono := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [coeff_zero, Finsupp.zero_apply, single_zero, map_zero, sub_zero]; exact zero_mem _
  | add x y hx hy =>
    rw [coeff_add, Finsupp.add_apply, single_add, map_add, map_add, ← sub_add_sub_comm]
    exact add_mem hx hy
  | single a b =>
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with ha
    · rw [ha, sub_self]
      exact zero_mem _
    · rw [single_zero, map_zero, sub_zero,
        show single a b = single 0 b * single a (1 : k) by
          rw [single_mul_single, zero_add, mul_one],
        map_mul, monoAlgHom_single]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩)

/-- A nonzero constant is a unit of `k[Q]`. -/
theorem isUnit_single_zero {c : k} (hc : c ≠ 0) : IsUnit (single 0 c : AddMonoidAlgebra k Q) :=
  isUnit_iff_exists_inv.2 ⟨single 0 c⁻¹, by
    rw [single_mul_single, add_zero, mul_inv_cancel₀ hc]
    exact one_def.symm⟩

/-! ### The vertex ideal of `k[Q]` -/

/-- The preimage `𝔪` under `ψ` of the maximal ideal of `R`. -/
noncomputable def vertexIdeal [IsLocalRing R] (mono : Q → R) (mono_zero : mono 0 = 1)
    (mono_add : ∀ a b, mono (a + b) = mono a * mono b) : Ideal (AddMonoidAlgebra k Q) :=
  (maximalIdeal R).comap (monoAlgHom k mono mono_zero mono_add)

section Vertex

variable [IsLocalRing R] (mono : Q → R) (mono_zero : mono 0 = 1)
  (mono_add : ∀ a b, mono (a + b) = mono a * mono b)
  (not_isUnit : ∀ a, a ≠ 0 → ¬ IsUnit (mono a))

include not_isUnit

/-- `x ∈ 𝔪` forces the constant coefficient of `x` to vanish
(as `LogBlowup.coeff_zero_eq_zero_of_mem_chartAtMonoIdeal`). -/
theorem coeff_zero_eq_zero_of_mem_vertexIdeal {x : AddMonoidAlgebra k Q}
    (hx : x ∈ vertexIdeal k mono mono_zero mono_add) : x.coeff 0 = 0 := by
  by_contra hc
  have hx' : monoAlgHom k mono mono_zero mono_add x ∈ maximalIdeal R := hx
  have h := Ideal.sub_mem _ hx' (boundaryIdeal_le_maximalIdeal mono not_isUnit
    (monoAlgHom_sub_mem k mono mono_zero mono_add x))
  rw [sub_sub_cancel] at h
  exact (mem_maximalIdeal _).1 h ((isUnit_single_zero k hc).map _)

/-- **`𝔪` is a maximal ideal of `k[Q]`** (as `LogBlowup.isMaximal_chartAtMonoIdeal`). -/
theorem isMaximal_vertexIdeal : (vertexIdeal k mono mono_zero mono_add).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · rw [vertexIdeal, Ideal.mem_comap, map_one] at h
    exact (mem_maximalIdeal _).1 h isUnit_one
  · have hc : x.coeff 0 ≠ 0 := fun h0 => hx (by
      have h := monoAlgHom_sub_mem k mono mono_zero mono_add x
      rw [h0, single_zero, map_zero, sub_zero] at h
      exact boundaryIdeal_le_maximalIdeal mono not_isUnit h)
    have h1 : x - single 0 (x.coeff 0) ∈ J := hle (by
      rw [vertexIdeal, Ideal.mem_comap, map_sub]
      exact boundaryIdeal_le_maximalIdeal mono not_isUnit
        (monoAlgHom_sub_mem k mono mono_zero mono_add x))
    have h2 := J.sub_mem hxJ h1
    rw [sub_sub_cancel] at h2
    exact (Ideal.eq_top_iff_one J).1 (Ideal.eq_top_of_isUnit_mem J h2 (isUnit_single_zero k hc))

/-- `ψ` maps `𝔪` into `I_Q`. -/
theorem map_vertexIdeal_le :
    (vertexIdeal k mono mono_zero mono_add).map (monoAlgHom k mono mono_zero mono_add) ≤
      boundaryIdeal mono := by
  refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
  have h := monoAlgHom_sub_mem k mono mono_zero mono_add x
  rw [coeff_zero_eq_zero_of_mem_vertexIdeal k mono mono_zero mono_add not_isUnit hx, single_zero,
    map_zero, sub_zero] at h
  exact h

/-- `t^a ∈ 𝔪` for `a ≠ 0`. -/
theorem single_mem_vertexIdeal {a : Q} (ha : a ≠ 0) :
    single a (1 : k) ∈ vertexIdeal k mono mono_zero mono_add := by
  rw [vertexIdeal, Ideal.mem_comap, monoAlgHom_single, mem_maximalIdeal]
  exact not_isUnit a ha

/-- Elements of `k[Q]` outside `𝔪` go to units of `R`. This is the definition of `𝔪`. -/
theorem isUnit_monoAlgHom_of_notMem {x : AddMonoidAlgebra k Q}
    (hx : x ∉ vertexIdeal k mono mono_zero mono_add) :
    IsUnit (monoAlgHom k mono mono_zero mono_add x) := by
  by_contra h
  exact hx (Ideal.mem_comap.2 ((mem_maximalIdeal _).2 h))

end Vertex

end Bridge.VertexDimension

end Singularity
