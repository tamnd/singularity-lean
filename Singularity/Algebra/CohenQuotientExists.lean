/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMapExists
import Singularity.Algebra.CohenWittQuotient
import Singularity.Algebra.CompleteUniversallyCatenary

/-!
# A complete local ring is a quotient of a power series ring over a Cohen ring

This file proves the second sentence of Volume 1, Theorem 4.4.9, part 2 of the handbook, for each residue field of characteristic `p`. The residue field need not be perfect. Let `(R, m)` be a Noetherian local ring that is complete for the `m`-adic topology, and let its residue field have characteristic `p`. Let `n = spanFinrank m`. Then there is a Cohen ring `C` for the residue field of `R` and a surjective ring map `φ : C[[X_1, ..., X_n]] → R`. The map `φ` sends each `X_i` into `m`, and on the constants it is a local homomorphism `C → R` that induces an isomorphism of residue fields.

The file also proves Volume 1, Proposition 5.2.6 of the handbook in full: each complete Noetherian local ring is universally catenary. The proof follows the handbook. The ring `C[[X_1, ..., X_n]]` is a regular local ring, so it is universally catenary by Theorem 5.2.5, and `R` is a quotient of it.

The proof of the structure theorem combines two results. The file `Singularity/Algebra/CohenMapExists.lean` gives the Cohen ring `C` and the local homomorphism `ψ : C → R` (`Singularity.Algebra.exists_isCohenRing_isLocalHom`). The file `Singularity/Algebra/CohenWittQuotient.lean` gives the surjection `C[[X_1, ..., X_n]] → R` for each coefficient ring `C` such that `C → R/m` is surjective (`Singularity.Algebra.exists_cohenMap_of_commRing`).

## Main results

* `Singularity.Algebra.exists_isCohenRing_surjective_mvPowerSeries`: Volume 1, Theorem 4.4.9, part 2, second sentence of the handbook, for each residue field of characteristic `p`.
* `Singularity.Algebra.isRegularLocalRing_mvPowerSeries_of_maximalIdeal_eq_span`: `C[[X_1, ..., X_n]]` is a regular local ring for each discrete valuation ring `C` with maximal ideal `(p)`.
* `Singularity.Algebra.isUniversallyCatenary_of_isAdicComplete`: Volume 1, Proposition 5.2.6 of the handbook. Each complete Noetherian local ring is universally catenary.

## What is not proved

Part 3 of Theorem 4.4.9 is in the file `Singularity/Algebra/CohenRegularStructure.lean`.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings, Trans. Amer. Math. Soc. 59 (1946).
* [Mat] H. Matsumura, Commutative ring theory, Theorem 29.4 and Section 31.
-/

open IsLocalRing

namespace Singularity.Algebra

universe u

variable (p : ℕ) [Fact p.Prime]

/-- Volume 1, Theorem 4.4.9, part 2, second sentence of the handbook, for each residue field of characteristic `p`. Let `(R, m)` be a Noetherian local ring that is complete for the `m`-adic topology, and let its residue field have characteristic `p`. Let `n = spanFinrank m`. Then there is a Cohen ring `C` for the residue field of `R`, that is, a complete discrete valuation ring of characteristic `0` with maximal ideal `(p)` and residue field isomorphic to that of `R`, a local homomorphism `ψ : C → R`, and a surjective ring map `φ : C[[X_1, ..., X_n]] → R` with `φ (C a) = ψ a` that sends each `X_i` into `m`. The residue field need not be perfect. -/
theorem exists_isCohenRing_surjective_mvPowerSeries (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p] :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : IsDiscreteValuationRing C),
      CharZero C ∧ maximalIdeal C = Ideal.span {(p : C)} ∧ IsAdicComplete (maximalIdeal C) C ∧
        Nonempty (ResidueField C ≃+* ResidueField R) ∧
        ∃ (ψ : C →+* R) (_ : IsLocalHom ψ)
          (φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) C →+* R),
          Function.Surjective φ ∧ (∀ i, φ (MvPowerSeries.X i) ∈ maximalIdeal R) ∧
            ∀ a : C, φ (MvPowerSeries.C a) = ψ a := by
  obtain ⟨C, _, _, _, h1, h2, h3, e, ψ, hψ, hres, -⟩ := exists_isCohenRing_isLocalHom p R
  let : Algebra C R := ψ.toAlgebra
  obtain ⟨x, hx⟩ := exists_maximalIdeal_eq_span_range_fin (R := R)
  have hmem : ∀ i, x i ∈ maximalIdeal R := by
    intro i
    rw [hx]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hsurj : Function.Surjective fun a : C => residue R (algebraMap C R a) := by
    intro b
    obtain ⟨y, hy⟩ := residue_surjective (e.symm b)
    refine ⟨y, ?_⟩
    change residue R (ψ y) = b
    rw [hres, hy, RingEquiv.apply_symm_apply]
  obtain ⟨φ, hφX, -, hφ⟩ := exists_cohenMap_of_commRing (A := C) x hmem
  refine ⟨C, inferInstance, inferInstance, inferInstance, h1, h2, h3, ⟨e⟩, ψ, hψ, φ.toRingHom,
    hφ hx hsurj, fun i => ?_, fun a => ?_⟩
  · change φ (MvPowerSeries.X i) ∈ _
    rw [hφX i]
    exact hmem i
  · have h := φ.commutes a
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h

/-- Let `C` be a discrete valuation ring whose maximal ideal is `(π)`. Then `C[[X_1, ..., X_n]]` is a regular local ring of dimension `n + 1`. Its maximal ideal is generated by `π` and the `n` variables, and its dimension is at least `dim C + n = n + 1`. -/
theorem isRegularLocalRing_mvPowerSeries_of_maximalIdeal_eq_span {C : Type*} [CommRing C]
    [IsDomain C] [IsDiscreteValuationRing C] {π : C} (hπ : maximalIdeal C = Ideal.span {π})
    (n : ℕ) : IsRegularLocalRing (MvPowerSeries (Fin n) C) := by
  have hs : maximalIdeal (MvPowerSeries (Fin n) C) =
      Ideal.span (Set.range (Option.elim · (MvPowerSeries.C π) (MvPowerSeries.X (R := C)))) := by
    rw [maximalIdeal_mvPowerSeries_eq_span_insert hπ, Option.range_elim]
  have h1 : (maximalIdeal (MvPowerSeries (Fin n) C)).spanFinrank ≤ n + 1 := by
    rw [hs]
    exact (spanFinrank_span_range_le_card _).trans_eq (by rw [Fintype.card_option, Fintype.card_fin])
  have h2 := ringKrullDim_add_le_ringKrullDim_mvPowerSeries C n
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h2
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  have h3 : ((n + 1 : ℕ) : WithBot ℕ∞) = 1 + n := by
    push_cast
    exact add_comm _ _
  exact (by exact_mod_cast h1 : ((maximalIdeal (MvPowerSeries (Fin n) C)).spanFinrank :
    WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞)).trans (h3 ▸ h2)

/-- Volume 1, Proposition 5.2.6 of the handbook. Let `(R, m, κ)` be a Noetherian local ring that is complete for the `m`-adic topology. Then `R` is universally catenary. The residue field `κ` need not be perfect. If `κ` has characteristic `0`, the result is `Singularity.Algebra.isUniversallyCatenary_of_charZero_residueField`. If `κ` has characteristic `p`, then `R` is a quotient of `C[[X_1, ..., X_n]]` for a Cohen ring `C`, and this ring is regular. -/
theorem isUniversallyCatenary_of_isAdicComplete (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] : IsUniversallyCatenary R := by
  rcases CharP.char_is_prime_or_zero (ResidueField R) (ringChar (ResidueField R)) with hq | hq
  · have : Fact (ringChar (ResidueField R)).Prime := ⟨hq⟩
    obtain ⟨C, _, _, _, -, h2, -, -, -, -, φ, hφ, -, -⟩ :=
      exists_isCohenRing_surjective_mvPowerSeries (ringChar (ResidueField R)) R
    have := isRegularRing_of_isRegularLocalRing
      (isRegularLocalRing_mvPowerSeries_of_maximalIdeal_eq_span h2 (maximalIdeal R).spanFinrank)
    exact isUniversallyCatenary_of_surjective_of_isRegularRing φ hφ
  · have : CharP (ResidueField R) 0 := ringChar.of_eq hq
    have : CharZero (ResidueField R) := CharP.charP_to_charZero (ResidueField R)
    exact isUniversallyCatenary_of_charZero_residueField

end Singularity.Algebra
