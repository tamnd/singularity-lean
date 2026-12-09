/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnComplete
import Singularity.Monomialization.Examples.KuhlmannBase
import Singularity.Monomialization.OneVariable.Henselian

/-!
# The field `H = k((u^{ℤ[1/p]}))` and the henselization of Kuhlmann's base field

Example 16.1.2 of Volume 10 of the handbook, fact 3: the henselization `E_0^h` of Kuhlmann's base field `E_0 = k(u, w)` lies in the Hahn field `H = k((u^{ℤ[1/p]}))`. The set `H` of `Examples/KuhlmannBase.lean` is the image of the Hahn field `k((t^{ℤ[1/p]}))` in `Ω` (`kuhlmannEmbedding`), so it is a subfield of `Ω` (`kuhlmannField`). A series of `Ω` lies in `H` exactly when each of its non-zero coefficients sits at an exponent in `ℤ[1/p]` and lies in `k` (`mem_kuhlmannH_iff`). Two series closer than `|t^γ|` have the same coefficient at `γ`, so a limit in `Ω` of elements of `H` lies in `H` (`mem_kuhlmannH_of_forall_exists`). So `H` is closed in `Ω`, hence henselian by (H2) of Proposition 13.3.2 (`isHenselianIn_kuhlmannField`). It contains `u` and `w` (fact 1), so it contains `E_0`, and by the minimality of the henselization it contains `E_0^h` (`kuhlmannBaseHenselization`).

## Main definitions

* `kuhlmannEmbedding k κ p`: the embedding `k((t^{ℤ[1/p]})) → Ω`.
* `kuhlmannField k κ p`: the field `H`, the image of `kuhlmannEmbedding`.

## Main results

* `mem_kuhlmannH_iff` and `mem_kuhlmannField_iff`: the series of `H` are those with exponents in `ℤ[1/p]` and coefficients in `k`, and `H` is the image of `kuhlmannEmbedding`.
* `mem_kuhlmannH_of_forall_exists` and `isHenselianIn_kuhlmannField`: `H` is closed in `Ω`, so henselian.
* `kuhlmannBase_le_kuhlmannField`: `E_0 ⊆ H`.
* `kuhlmannBaseHenselization`: fact 3 of Example 16.1.2, `E_0^h ⊆ H`, when `Ω` is algebraically closed.

## Choices

The henselization `E_0^h` is the one inside `Ω` (`henselizationIn`), and its minimality among henselian subfields of `Ω` needs `Ω` algebraically closed, as in `OneVariable/Henselian.lean`. The book argues with the completeness of `H`; inside `Ω` the closedness of `H` is the form that Proposition 13.3.2 (H2) uses.
-/

open HahnSeries NNReal

universe u

namespace Singularity.Monomialization

namespace KuhlmannBase

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

/-- A series of `Ω` lies in `H = k((u^{ℤ[1/p]}))` if and only if each of its non-zero coefficients sits at an exponent in `ℤ[1/p]` and is the image of an element of `k`. -/
theorem mem_kuhlmannH_iff {z : HahnSeries ℝ κ} :
    z ∈ kuhlmannH k κ p ↔
      ∀ γ, z.coeff γ ≠ 0 → γ ∈ zInvP p ∧ z.coeff γ ∈ Set.range (algebraMap k κ) := by
  constructor
  · rintro ⟨h, hh, rfl⟩ γ hγ
    rw [coeff_mapCoeff] at hγ ⊢
    exact ⟨hh ((mem_support _ _).2 fun h0 => hγ (by rw [h0, map_zero])), _, rfl⟩
  · intro hz
    have hr : ∀ γ, z.coeff γ ∈ Set.range (algebraMap k κ) := fun γ => by
      by_cases h0 : z.coeff γ = 0
      · exact ⟨0, by rw [h0, map_zero]⟩
      · exact (hz γ h0).2
    choose a ha using hr
    have hs : ∀ γ, a γ ≠ 0 → z.coeff γ ≠ 0 := fun γ hγ => by
      rw [← ha]
      exact (map_ne_zero _).2 hγ
    refine ⟨⟨a, z.isPWO_support.mono fun γ hγ => (mem_support _ _).2 (hs γ hγ)⟩,
      fun γ hγ => (hz γ (hs γ hγ)).1, ?_⟩
    ext γ
    rw [coeff_mapCoeff]
    exact ha γ

/-- `H` is closed in `Ω`: if every `ε > 0` has `c ∈ H` with `|z - c| < ε`, then `z ∈ H`. Indeed for `|z - c| < |t^γ|` the series `z` and `c` have the same coefficient at `γ`. -/
theorem mem_kuhlmannH_of_forall_exists {z : HahnSeries ℝ κ}
    (hz : ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ kuhlmannH k κ p, absVal (z - c) < ε) :
    z ∈ kuhlmannH k κ p := by
  refine mem_kuhlmannH_iff.2 fun γ hγ => ?_
  obtain ⟨c, hc, hzc⟩ := hz _ (absVal_single_pos (κ := κ) γ)
  rw [coeff_eq_of_absVal_sub_lt hzc le_rfl] at hγ ⊢
  exact mem_kuhlmannH_iff.1 hc γ hγ

variable (k κ p) in
/-- The embedding `k((t^{ℤ[1/p]})) → Ω = κ((t^ℝ))`: exponents in `ℤ[1/p]` are read in `ℝ` and coefficients are mapped by `k → κ`. -/
noncomputable def kuhlmannEmbedding : HahnSeries (zInvP p) k →+* HahnSeries ℝ κ :=
  (mapCoeff (algebraMap k κ)).comp
    (embDomainRingHom (zInvP p).subtype (zInvP p).subtype_injective fun _ _ => id Iff.rfl)

/-- The coefficient of `t^g`, `g ∈ ℤ[1/p]`, of the image of `x` is the image of the coefficient of `x` at `g`. -/
theorem coeff_kuhlmannEmbedding (x : HahnSeries (zInvP p) k) (g : zInvP p) :
    (kuhlmannEmbedding k κ p x).coeff g = algebraMap k κ (x.coeff g) := by
  change algebraMap k κ ((embDomainRingHom (zInvP p).subtype _ _ x).coeff
    ((zInvP p).subtype g)) = _
  rw [embDomainRingHom_apply, embDomain_mk_coeff]

/-- The image of `x` is supported in `ℤ[1/p]`. -/
theorem coeff_kuhlmannEmbedding_of_notMem (x : HahnSeries (zInvP p) k) {γ : ℝ}
    (hγ : γ ∉ zInvP p) : (kuhlmannEmbedding k κ p x).coeff γ = 0 := by
  change algebraMap k κ ((embDomainRingHom (zInvP p).subtype _ _ x).coeff γ) = 0
  rw [embDomainRingHom_apply, embDomain_of_notMem_range fun ⟨g, hg⟩ => hγ (hg ▸ g.2), map_zero]

/-- The image of `kuhlmannEmbedding` is `H`. -/
theorem exists_kuhlmannEmbedding_eq_iff {z : HahnSeries ℝ κ} :
    (∃ x, kuhlmannEmbedding k κ p x = z) ↔ z ∈ kuhlmannH k κ p := by
  constructor
  · rintro ⟨x, rfl⟩
    refine mem_kuhlmannH_iff.2 fun γ hγ => ?_
    by_cases hγ' : γ ∈ zInvP p
    · exact ⟨hγ', x.coeff ⟨γ, hγ'⟩, (coeff_kuhlmannEmbedding x ⟨γ, hγ'⟩).symm⟩
    · exact (hγ (coeff_kuhlmannEmbedding_of_notMem x hγ')).elim
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨fun g => h.coeff g, Set.isPWO_iff_exists_monotone_subseq.2 fun f hf => ?_⟩, ?_⟩
    · obtain ⟨g, hg⟩ :=
        Set.isPWO_iff_exists_monotone_subseq.1 h.isPWO_support (fun n => (f n : ℝ)) hf
      exact ⟨g, fun a b hab => hg hab⟩
    · ext γ
      rw [coeff_mapCoeff]
      by_cases hγ : γ ∈ zInvP p
      · exact coeff_kuhlmannEmbedding _ ⟨γ, hγ⟩
      · have h0 : h.coeff γ = 0 := by
          by_contra h0
          exact hγ (hh ((mem_support _ _).2 h0))
        rw [coeff_kuhlmannEmbedding_of_notMem _ hγ, h0, map_zero]

variable (k κ p) in
/-- The field `H = k((u^{ℤ[1/p]}))` as a subfield of `Ω`, the image of `kuhlmannEmbedding`. -/
noncomputable def kuhlmannField : IntermediateField k (HahnSeries ℝ κ) :=
  { (kuhlmannEmbedding k κ p).fieldRange with
    algebraMap_mem' := fun c => ⟨HahnSeries.C c, by
      simp only [kuhlmannEmbedding, RingHom.comp_apply, embDomainRingHom_C, mapCoeff_C,
        HahnSeries.algebraMap_apply]⟩ }

/-- The elements of the field `kuhlmannField k κ p` are the series of `H`. -/
theorem mem_kuhlmannField_iff {z : HahnSeries ℝ κ} :
    z ∈ kuhlmannField k κ p ↔ z ∈ kuhlmannH k κ p :=
  exists_kuhlmannEmbedding_eq_iff

/-- **Example 16.1.2 of Volume 10, fact 3, completeness.** Let `Ω` be algebraically closed. The field `H` is closed in `Ω`, so it is henselian (Proposition 13.3.2 (H2)). -/
theorem isHenselianIn_kuhlmannField [IsAlgClosed (HahnSeries ℝ κ)] :
    IsHenselianIn absVal (kuhlmannField k κ p) :=
  isHenselianIn_of_isClosed fun z hz => mem_kuhlmannField_iff.2
    (mem_kuhlmannH_of_forall_exists fun ε hε => by
      obtain ⟨c, hc, hzc⟩ := hz ε hε
      exact ⟨c, mem_kuhlmannField_iff.1 hc, hzc⟩)

variable [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- `E_0 = k(u, w) ⊆ H`, since `u` and `w` lie in `H` (fact 1 of Example 16.1.2). -/
theorem kuhlmannBase_le_kuhlmannField : kuhlmannBase k κ p ≤ kuhlmannField k κ p := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ (rfl | rfl)
  · refine mem_kuhlmannField_iff.2 ⟨single 1 1, fun r hr => ?_, rfl⟩
    rw [Set.mem_singleton_iff.1 (support_single_subset hr)]
    simpa using natCast_add_one_mem_zInvP (p := p) 0
  · exact mem_kuhlmannField_iff.2 (mapCoeff_kuhlmannW_mem κ)

/-- **Example 16.1.2 of Volume 10, fact 3** (Volume 9, Example 14.27.3, part 4): let `Ω` be algebraically closed. The henselization `E_0^h` of `E_0 = k(u, w)` lies in `H = k((u^{ℤ[1/p]}))`, since `H` is a henselian subfield of `Ω` that contains `E_0`. -/
theorem kuhlmannBaseHenselization [IsAlgClosed (HahnSeries ℝ κ)] :
    KuhlmannBaseHenselization k κ p := fun _ hz =>
  mem_kuhlmannField_iff.1 (henselizationIn_le_of_isHenselianIn isHenselianIn_kuhlmannField
    kuhlmannBase_le_kuhlmannField hz)

end KuhlmannBase

end Singularity.Monomialization
