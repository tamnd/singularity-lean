/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.GenericPoints
import Singularity.Scheme.StalkGeneralization

/-!
# The primes over the stalk of an ideal sheaf

For Statement P (node SG0V10110G), item pbad-C, on issue #1432. Let `D` be an ideal sheaf on a scheme `X` and `s` a generization of a point `t`. The stalk of `D` at `t` lies in the prime of `s` in the local ring at `t` exactly when `s` is in the support of `D`: the stalk at `s` is the image of the stalk at `t`, and it is the unit ideal exactly when it meets the units, the images of the elements outside the prime of `s`. So the minimal primes over the stalk at `t` are the primes of the points of the support that are generizations of `t` and have no strict generization in the support. In Lemma 11.1(d) of Volume 10 of the handbook this is how the minimal primes of the bad ideal at a point are seen as bad points that are maximal among the bad generizations.

## Main results

* `Singularity.stalkIdeal_le_generizationPrime_iff`: the stalk at `t` lies in the prime of `s` if and only if `s` is in the support.
* `Singularity.generizationPrime_mem_minimalPrimes_iff`: the prime of `s` is a minimal prime over the stalk at `t` if and only if `s` is in the support and every generization of `s` in the support is `s`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X : Scheme.{u}} (D : X.IdealSheafData)

/-- The stalk of `D` at `t` lies in the prime of a generization `s` of `t` if and only if `s` is in the support of `D`. -/
theorem stalkIdeal_le_generizationPrime_iff {s t : X} (h : s ⤳ t) :
    stalkIdeal D t ≤ generizationPrime h ↔ s ∈ D.support := by
  rw [← stalkIdeal_ne_top_iff, stalkIdeal_eq_map_stalkSpecializes D h]
  constructor
  · intro hle htop
    have hm : (stalkIdeal D t).map (X.presheaf.stalkSpecializes h).hom ≤
        maximalIdeal (X.presheaf.stalk s) :=
      (Ideal.map_le_iff_le_comap (K := maximalIdeal (X.presheaf.stalk s))).2 hle
    rw [htop] at hm
    exact (maximalIdeal.isMaximal (X.presheaf.stalk s)).ne_top (top_le_iff.1 hm)
  · intro hne g hg
    by_contra hgq
    exact hne (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hg)
      ((isUnit_stalkSpecializes_iff h g).2 hgq))

/-- The prime of a generization `s` of `t` is a minimal prime over the stalk of `D` at `t` if and only if `s` is in the support of `D` and is maximal there among the generizations: every generization of `s` in the support is `s`. -/
theorem generizationPrime_mem_minimalPrimes_iff {s t : X} (h : s ⤳ t) :
    generizationPrime h ∈ (stalkIdeal D t).minimalPrimes ↔
      s ∈ D.support ∧ ∀ s' ∈ D.support, s' ⤳ s → s' = s := by
  show Minimal (fun q : Ideal (X.presheaf.stalk t) => q.IsPrime ∧ stalkIdeal D t ≤ q)
    (generizationPrime h) ↔ _
  constructor
  · intro hmin
    refine ⟨(stalkIdeal_le_generizationPrime_iff D h).1 hmin.1.2, fun s' hs' h' => ?_⟩
    have hle : generizationPrime (h'.trans h) ≤ generizationPrime h :=
      (generizationPrime_le_iff (h'.trans h) h).2 h'
    exact eq_of_generizationPrime_eq _ _ (le_antisymm hle
      (hmin.2 ⟨inferInstance, (stalkIdeal_le_generizationPrime_iff D _).2 hs'⟩ hle))
  · rintro ⟨hs, hmax⟩
    refine ⟨⟨inferInstance, (stalkIdeal_le_generizationPrime_iff D h).2 hs⟩, fun p hp hpq => ?_⟩
    have := hp.1
    obtain ⟨s', h', rfl⟩ := exists_generizationPrime_eq t p
    obtain rfl := hmax s' ((stalkIdeal_le_generizationPrime_iff D h').1 hp.2)
      ((generizationPrime_le_iff h' h).1 hpq)
    exact le_rfl

end Singularity
