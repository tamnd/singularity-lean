/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Bridge.VertexDimension
import Singularity.Frames.WallDimension

/-!
# The dimension of `R / I_Q` from log coordinates

Let `R` be a Noetherian local ring that is an algebra over a field `k`, let `Q ⊆ ℤ^r` be a toric monoid, and let
`e : Q → R`, `a ↦ e^a`, be a monoid map with `e^a` not a unit for `a ≠ 0`. Write `I_Q` for the ideal of the `e^a`,
`a ≠ 0`. If the maximal ideal of `R` is `I_Q + (y_1, …, y_c)` and `dim R = c + r`, then `dim R / I_Q = c`. This is the
field `LogChart.ringKrullDim_quotient` for a chart built from log coordinates, which carry no such clause. It is the
second part of step ii of the bridge item B6b of item A1 of the plan for Statement P (issue #1432).

* Upper bound. The maximal ideal of `R / I_Q` is spanned by the images of the `y_i`, so `dim R / I_Q ≤ c` by
  `ringKrullDim_le_spanFinrank_maximalIdeal`.
* Lower bound. Let `ψ : k[Q] → R`, `t^a ↦ e^a`, and let `𝔪` be the preimage of the maximal ideal of `R`
  (`Singularity.Frames.Bridge.VertexDimension`). It has height `r` (`IsToricMonoid.height_eq_of_isMaximal`), and `k[Q]`
  is Noetherian, so `𝔪` is minimal over `r` elements `g_1, …, g_r`
  (`Ideal.exists_finset_card_eq_height_of_isNoetherianRing`). Elements of `k[Q]` outside `𝔪` go to units of `R`, so
  `(ψ g_1, …, ψ g_r)` and `I_Q` have the same radical. Krull's bound `ringKrullDim_le_ringKrullDim_quotient_add_card`
  then gives `dim R ≤ dim R / I_Q + r`.

## Main results

* `Singularity.Bridge.VertexDimension.ringKrullDim_quotient_le`: `dim R / I_Q ≤ c`.
* `Singularity.Bridge.VertexDimension.ringKrullDim_le_quotient_add`: `dim R ≤ dim R / I_Q + r`.
* `Singularity.Bridge.VertexDimension.ringKrullDim_quotient_eq`: `dim R / I_Q = c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

namespace Bridge.VertexDimension

open IsLocalRing AddMonoidAlgebra

variable {R : Type*} [CommRing R] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

variable (k : Type*) [Field k] [Algebra k R]

/-! ### The lower bound -/

section Vertex

variable [IsLocalRing R] (mono : Q → R) (mono_zero : mono 0 = 1)
  (mono_add : ∀ a b, mono (a + b) = mono a * mono b)
  (not_isUnit : ∀ a, a ≠ 0 → ¬ IsUnit (mono a))

include not_isUnit

/-- **`𝔪` has height `r`**, by `IsToricMonoid.height_eq_of_isMaximal`. -/
theorem height_vertexIdeal (hQ : IsToricMonoid Q) :
    (vertexIdeal k mono mono_zero mono_add).height = r := by
  haveI := isMaximal_vertexIdeal k mono mono_zero mono_add not_isUnit
  exact hQ.height_eq_of_isMaximal k _

omit not_isUnit in
/-- `k[Q]` is Noetherian, from `AddMonoidAlgebra.finiteType_of_fg` and
`Algebra.FiniteType.isNoetherianRing`. -/
theorem isNoetherianRing_addMonoidAlgebra (hQ : IsToricMonoid Q) :
    IsNoetherianRing (AddMonoidAlgebra k Q) := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg _).2 hQ.fg
  exact Algebra.FiniteType.isNoetherianRing k _

/-- **`𝔪` is minimal over `r` elements**, by
`Ideal.exists_finset_card_eq_height_of_isNoetherianRing`. -/
theorem exists_finset_mem_minimalPrimes (hQ : IsToricMonoid Q) :
    ∃ s : Finset (AddMonoidAlgebra k Q),
      vertexIdeal k mono mono_zero mono_add ∈
        (Ideal.span (s : Set (AddMonoidAlgebra k Q))).minimalPrimes ∧ s.card = r := by
  haveI := isMaximal_vertexIdeal k mono mono_zero mono_add not_isUnit
  haveI := isNoetherianRing_addMonoidAlgebra k hQ
  obtain ⟨s, hs, hcard⟩ :=
    (vertexIdeal k mono mono_zero mono_add).exists_finset_card_eq_height_of_isNoetherianRing
  rw [height_vertexIdeal k mono mono_zero mono_add not_isUnit hQ] at hcard
  exact ⟨s, hs, by exact_mod_cast hcard⟩

/-- **The radicals agree.** If `𝔪` is minimal over `s`, the images of `s` in `R` generate an
ideal with the radical of `I_Q`. -/
theorem radical_span_image_eq {s : Finset (AddMonoidAlgebra k Q)}
    (hs : vertexIdeal k mono mono_zero mono_add ∈
      (Ideal.span (s : Set (AddMonoidAlgebra k Q))).minimalPrimes) :
    (Ideal.span (monoAlgHom k mono mono_zero mono_add '' (s : Set (AddMonoidAlgebra k Q)))).radical
      = (boundaryIdeal mono).radical := by
  refine le_antisymm (Ideal.radical_mono (Ideal.span_le.2 ?_))
    (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 ?_))
  · -- `s ⊆ 𝔪` and `ψ 𝔪 ⊆ I_Q`.
    rintro _ ⟨g, hg, rfl⟩
    exact map_vertexIdeal_le k mono mono_zero mono_add not_isUnit
      (Ideal.mem_map_of_mem _ (hs.1.2 (Ideal.subset_span hg)))
  · -- `t^a ∈ 𝔪`, so `u (t^a)^n ∈ (s)` with `u ∉ 𝔪`, and `ψ u` is a unit.
    rintro _ ⟨a, rfl⟩
    obtain ⟨u, hu, n, hn⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hs
      (single_mem_vertexIdeal k mono mono_zero mono_add not_isUnit a.2)
    have h := Ideal.mem_map_of_mem (monoAlgHom k mono mono_zero mono_add) hn
    rw [Ideal.map_span, map_mul, map_pow, monoAlgHom_single, Ideal.unit_mul_mem_iff_mem _
      (isUnit_monoAlgHom_of_notMem k mono mono_zero mono_add not_isUnit hu)] at h
    exact ⟨n, h⟩

/-- **Lower bound.** `dim R ≤ dim R / I_Q + r`, by
`ringKrullDim_le_ringKrullDim_quotient_add_card` with `Ring.jacobson R = maximalIdeal R`, and
`WallQuotient.ringKrullDim_quotient_eq_of_radical_eq`. -/
include k mono_zero mono_add in
theorem ringKrullDim_le_quotient_add [IsNoetherianRing R] (hQ : IsToricMonoid Q) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ boundaryIdeal mono) + r := by
  classical
  obtain ⟨s, hs, hcard⟩ := exists_finset_mem_minimalPrimes k mono mono_zero mono_add not_isUnit hQ
  have ht : ((s.image (monoAlgHom k mono mono_zero mono_add) : Finset R) : Set R) ⊆
      Ring.jacobson R := by
    rw [ringJacobson_eq_maximalIdeal, Finset.coe_image]
    rintro _ ⟨g, hg, rfl⟩
    exact boundaryIdeal_le_maximalIdeal mono not_isUnit
      (map_vertexIdeal_le k mono mono_zero mono_add not_isUnit
        (Ideal.mem_map_of_mem _ (hs.1.2 (Ideal.subset_span hg))))
  have hK := ringKrullDim_le_ringKrullDim_quotient_add_card _ ht
  rw [Finset.coe_image, WallQuotient.ringKrullDim_quotient_eq_of_radical_eq
    (radical_span_image_eq k mono mono_zero mono_add not_isUnit hs)] at hK
  refine hK.trans ?_
  gcongr
  exact_mod_cast Finset.card_image_le.trans hcard.le

end Vertex

/-! ### The upper bound and the dimension of `R / I_Q` -/

/-- **Upper bound.** If the maximal ideal of `R` is `I_Q + (y_1, …, y_c)`, then
`dim R / I_Q ≤ c`, by `ringKrullDim_le_spanFinrank_maximalIdeal` on `R / I_Q` and
`Submodule.spanFinrank_span_le_ncard_of_finite`. -/
theorem ringKrullDim_quotient_le [IsLocalRing R] [IsNoetherianRing R] (mono : Q → R) {c : ℕ}
    (y : Fin c → R) (hmax : maximalIdeal R = boundaryIdeal mono ⊔ Ideal.span (Set.range y)) :
    ringKrullDim (R ⧸ boundaryIdeal mono) ≤ c := by
  have hle : boundaryIdeal mono ≤ maximalIdeal R := hmax ▸ le_sup_left
  have : Nontrivial (R ⧸ boundaryIdeal mono) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hle)
  have : IsLocalRing (R ⧸ boundaryIdeal mono) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  -- The maximal ideal of `R / I_Q` is the image of `m_R = I_Q + (y)`, spanned by the `y_i`.
  have hmq : maximalIdeal (R ⧸ boundaryIdeal mono) =
      Ideal.span (Ideal.Quotient.mk (boundaryIdeal mono) '' Set.range y) := by
    have hm : ((maximalIdeal R).map (Ideal.Quotient.mk (boundaryIdeal mono))).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hle)
    rw [← (IsLocalRing.isMaximal_iff (R := R ⧸ boundaryIdeal mono)).1 hm, hmax, Ideal.map_sup,
      Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R ⧸ boundaryIdeal mono)
    ((Set.finite_range y).image (Ideal.Quotient.mk (boundaryIdeal mono)))
  have h2 : (Ideal.Quotient.mk (boundaryIdeal mono) '' Set.range y).ncard ≤ c := by
    refine (Set.ncard_image_le (Set.finite_range y)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  refine (ringKrullDim_le_spanFinrank_maximalIdeal _).trans ?_
  rw [hmq]
  exact_mod_cast h1.trans h2

/-- **`dim R / I_Q = c`**, in the form of the field `LogChart.ringKrullDim_quotient`, from the two
bounds and `c + r = dim R` (the field `LogChart.ringKrullDim_eq`). -/
include k in
theorem ringKrullDim_quotient_eq [IsLocalRing R] [IsNoetherianRing R] (hQ : IsToricMonoid Q)
    (mono : Q → R) (mono_zero : mono 0 = 1) (mono_add : ∀ a b, mono (a + b) = mono a * mono b)
    (not_isUnit : ∀ a, a ≠ 0 → ¬ IsUnit (mono a)) {c : ℕ} (y : Fin c → R)
    (hmax : maximalIdeal R = Ideal.span (Set.range fun a : {a : Q // a ≠ 0} => mono a) ⊔
      Ideal.span (Set.range y))
    (hdim : ((c + r : ℕ) : WithBot ℕ∞) = ringKrullDim R) :
    ringKrullDim (R ⧸ Ideal.span (Set.range fun a : {a : Q // a ≠ 0} => mono a)) = c := by
  change ringKrullDim (R ⧸ boundaryIdeal mono) = c
  have hup := ringKrullDim_quotient_le mono y hmax
  have hlow := ringKrullDim_le_quotient_add k mono mono_zero mono_add not_isUnit hQ
  rw [← hdim] at hlow
  generalize ringKrullDim (R ⧸ boundaryIdeal mono) = d at hup hlow ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact absurd hlow (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      refine absurd hup ?_
      rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
      exact (ENat.natCast_lt_top c).not_ge
    | coe m =>
      have h1 : m ≤ c := by exact_mod_cast hup
      have h2 : c + r ≤ m + r := by exact_mod_cast hlow
      exact_mod_cast (by omega : m = c)

end Bridge.VertexDimension

end Singularity
