/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Algebra.T6DimensionFormula

/-!
# The `p`-degree of a local ring of finite type

Theorem 3.2.4(d) of Volume 10 of the handbook. Let `k` be an F-finite field, `X` an integral scheme of finite type over `k` with function field `K`, and `x ∈ X`. Then `pdeg K = dim O_{X,x} + pdeg κ(x)`.

The local ring `R = O_{X,x}` is a local domain essentially of finite type over `k`, its fraction field is `K` and its residue field is `κ(x)`. So we state the theorem for such a ring `R`. The proof is the one of the book: the dimension formula `trdeg_k K = dim R + trdeg_k κ(x)` (Lemma 3.43.2, the formula D1, `Singularity.Algebra.exists_ringKrullDim_eq_and_trdeg_eq_add`) and part (c), `pdeg L = trdeg_k L + pdeg k`, applied to `K` and to `κ(x)`.

## Main results

* `Singularity.pDegree_eq_ringKrullDim_add`: Theorem 3.2.4(d), `pdeg K = dim R + pdeg κ` for a local domain `R` essentially of finite type over an F-finite field, with fraction field `K` and residue field `κ`.
* `Singularity.pDegree_fractionRing_eq_ringKrullDim_add`: the same with `K = FractionRing R`.
* `Singularity.finrank_frobenius_fractionRing_eq_pow`: `[K : K^p] = p^(d + s)` when `b_1, …, b_s` lift an absolute `p`-basis of the residue field.
-/

open IsLocalRing

namespace Singularity

universe u

variable {p : ℕ}

/-- **Theorem 3.2.4(d)** of Volume 10 of the handbook. Let `k` be an F-finite field and `R` a local domain essentially of finite type over `k`, of dimension `d`, with fraction field `K` and residue field `κ`. Then `pdeg K = d + pdeg κ`. For `R = O_{X,x}`, the local ring of an integral scheme `X` of finite type over `k` at a point `x`, this is `pdeg K(X) = dim O_{X,x} + pdeg κ(x)`. -/
theorem pDegree_eq_ringKrullDim_add [Fact p.Prime] {k R : Type u} [Field k] [CommRing R]
    [IsDomain R] [IsLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R] [CharP k p]
    (hk : IsFFiniteField k p) (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra k K] [IsScalarTower k R K] {d : ℕ} (hd : ringKrullDim R = d) :
    pDegree K p = d + pDegree (ResidueField R) p := by
  obtain ⟨d', t, hd', ht, hK⟩ :=
    Singularity.Algebra.exists_ringKrullDim_eq_and_trdeg_eq_add k (R := R) K
  have hdd : d = d' := by
    rw [hd] at hd'
    exact_mod_cast hd'
  subst hdd
  have : CharP K p := (Algebra.charP_iff k K p).mp inferInstance
  have : CharP (ResidueField R) p := (Algebra.charP_iff k (ResidueField R) p).mp inferInstance
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
  have : Algebra.EssFiniteType k (ResidueField R) :=
    inferInstanceAs (Algebra.EssFiniteType k (R ⧸ maximalIdeal R))
  rw [pDegree_eq_trdeg_add hk, pDegree_eq_trdeg_add hk (L := ResidueField R), hK, ht,
    Cardinal.toNat_natCast, Cardinal.toNat_natCast, Nat.cast_add, add_assoc]

/-- **Theorem 3.2.4(d)** of Volume 10 of the handbook, with the fraction field `FractionRing R`: for a local domain `R` of dimension `d` essentially of finite type over an F-finite field, `pdeg Frac(R) = d + pdeg κ`. -/
theorem pDegree_fractionRing_eq_ringKrullDim_add [Fact p.Prime] {k R : Type u} [Field k]
    [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R] [CharP k p]
    (hk : IsFFiniteField k p) {d : ℕ} (hd : ringKrullDim R = d) :
    pDegree (FractionRing R) p = d + pDegree (ResidueField R) p :=
  pDegree_eq_ringKrullDim_add hk (FractionRing R) hd

/-- **`[K : K^p]` for a local ring essentially of finite type.** Let `k` be an F-finite field and `R` a local domain essentially of finite type over `k`, of dimension `d`, with fraction field `K`, and let `b_1, …, b_s ∈ R` lift an absolute `p`-basis of the residue field. Then `[K : K^p] = p^(d + s)`: by Theorem 3.2.4(d), `pdeg K = d + pdeg κ = d + s`, and `[K : K^p] = p^(pdeg K)` (Theorem 3.2.3(c)). -/
theorem finrank_frobenius_fractionRing_eq_pow [Fact p.Prime] {k R : Type u} [Field k]
    [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R] [CharP k p]
    [CharP R p] (hk : IsFFiniteField k p) {d : ℕ} (hd : ringKrullDim R = d) {s : ℕ} (b : Fin s → R)
    [ExpChar (ResidueField R) p] (hb : IsAbsolutePBasis p fun m => residue R (b m)) :
    Module.finrank (frobenius (FractionRing R) p).fieldRange (FractionRing R) = p ^ (d + s) := by
  have : CharP (ResidueField R) p := (Algebra.charP_iff k (ResidueField R) p).mp inferInstance
  have hK : pDegree (FractionRing R) p = ((d + s : ℕ) : ℕ∞) := by
    rw [pDegree_fractionRing_eq_ringKrullDim_add hk hd, pDegree_eq_of_isAbsolutePBasis hb,
      Fintype.card_fin, Nat.cast_add]
  rw [finrank_frobenius_fieldRange_eq_pow (pDegree_lt_top_iff.mp (hK ▸ ENat.natCast_lt_top _)), hK,
    ENat.toNat_natCast]

end Singularity
