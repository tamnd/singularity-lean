/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Examples.KuhlmannInvariants
import Singularity.Monomialization.OneVariable.Independent
import Singularity.Monomialization.OneVariable.InsideDefectIrreducible
import Singularity.Monomialization.OneVariable.InsideDefectState
import Singularity.Monomialization.OneVariable.KrasnerValues

/-!
# The three regimes of an Artin-Schreier packet

Example 16.1.4 of Volume 10 of the handbook, with Figure 16.1.1. An Artin-Schreier packet of `p` roots of a polynomial `ψ` can take three positions relative to the disc `B_l(U)` of a state `(l, U)` with `δ = dist(U, l)`, and the three positions lead to three different cases of Definition 15.4.3.

* The ramified regime, Example 16.5.5: `δ` is attained at `0`, `δ ∉ |l^×|`, so `B_l(U)` is the open disc `D^-(U, δ)`; all `p` roots of `ψ` lie in `D^-(U, δ)`, `pot(l, U, ψ) = p`, and `(x^{p-1}, 1)` is a Krasner pair of level `1` in case W-out.
* The independent regime, Proposition 16.1.3: `δ` is not attained, so `B_E(U)` is the closed disc `D(U, δ)`; the root `gϑ` of `ψ` lies in `D^-(U, δ)` and the other `p - 1` roots on the sphere `|z - U| = δ`, `pot(E, U, ψ) = p`, Krasner approximation finds a Krasner pair, and every Krasner pair has level `0`, so the state is in case T.
* The dependent regime, Example 16.6.5: `δ` is not attained, so `B_l(U)` is the closed disc `D(U, δ)`; all `p` roots of `ψ` lie in `D^-(U, δ)`, `pot(l, U, ψ) = p`, `(u^{p-1}, 1)` is a Krasner pair of level `1`, every value `|U - c|` with `c ∈ l` lies in `|l^×|`, the pair is in case W-in, and `l(U) / l` is immediate.

## Main results

* `ramifiedRegime_artinSchreierExample`: the first row of Figure 16.1.1.
* `independentRegime`: the second row of Figure 16.1.1.
* `dependentRegime_defectExample`: the third row of Figure 16.1.1.
* `dependentRegime_irreducible_defectExample`: in the third row, `ψ` is irreducible over `l^h`, so no root of `ψ` is reached by an element of degree less than `p` over `l^h`.
* `not_isArtinSchreierDefect_artinSchreierRoot`: the remark that the ramified regime has no defect.

## Choices

Each row is stated for the data of the result the book cites for it, and is assembled from the Lean form of that result: `OneVariable/OutsideArtinSchreierState.lean` for Example 16.5.5, `OneVariable/Independent.lean` for Proposition 16.1.3 and `OneVariable/InsideDefectState.lean` for Example 16.6.5. So the ramified row is for `x = t`, `l = k(x)`, `U = xτ + xf` and `ψ = Y^p - x^{p-1} Y - x^{p-1}`; the independent row is for any state `(E, U)`, `ϑ^p - ϑ = β ∈ E` generating an independent Artin-Schreier defect extension of `E^h` and `g ∈ E^×` with `|U - gϑ| < |g|`, and `ψ = Y^p - g^{p-1} Y - g^p β`; and the dependent row is for `u = t`, `l = E_0`, `U = u(s + χ)` and `ψ = Y^p - u^p Y - u^{p-1}`. In the dependent row, as in `OneVariable/InsideDefectState.lean`, the facts on `s` from Example 16.1.5 that the book quotes are hypotheses (`s ∈ H`, `s^p = u^{-1} + us`, `ν(s) = -1/p`, `|s - c| > 1` for `c ∈ E_0^h` and `dist(s, E_0^h) = 1`), `χ ∈ H` is transcendental over `E_0` with `ν(χ) ≥ 1`, and case W-in, with the values `|U - c| ∈ |l^×|`, and the immediacy of `l(U) / l` use facts 2 and 3 of Example 16.1.2: fact 2 is `kuhlmannBaseInvariants` and fact 3 is `kuhlmannBaseHenselization`, since `Ω` is algebraically closed. The position of a root `z` relative to the disc is stated through `|U - z|` compared with `δ`, and the closed and open discs through `disc_eq_of_not_attained` and `disc_eq_of_attained`. That the ramified regime has no defect is stated for the extension `l^h(τ) / l^h`, which every root `x(τ + n)` of `ψ` generates: it is not immediate, so it is not an Artin-Schreier defect extension in the sense of `IsArtinSchreierDefect`. The roots of `ψ` are the roots in `Ω` of the image of `ψ`.

In the dependent row, that no root of `ψ` is reached by an element of degree less than `p` over `l^h` is the irreducibility of `ψ` over `l^h`, `irreducible_defectExamplePoly` of `OneVariable/InsideDefectIrreducible.lean`. As there, the input the book takes from Example 16.1.5, step 3, that `s` has degree `p` over `l^h`, is a hypothesis. Proposition 15.4.7(c), which the remarks quote, is `IsKrasnerPair.isCaseWIn_of_isImmediate`.

## What is not proved

Nothing of the rows. The facts on `s` are hypotheses here, see above; for the series `s` of Example 16.1.5 they are proved, and the dependent row without them is `dependentRegime_kuhlmannS` and `dependentRegime_irreducible_kuhlmannS` of `OneVariable/DependentDefectExample.lean`. The series `χ` is data, as in the book.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

section Ramified

variable [hp : Fact p.Prime] [CharP κ p] {x U f : HahnSeries ℝ κ}

open scoped Classical in
/-- **Example 16.1.4 of Volume 10, the ramified regime** (first row of Figure 16.1.1, Example 16.5.5). For `x = t`, `l = k(x)`, `U = xτ + xf` and `ψ = Y^p - x^{p-1} Y - x^{p-1}`: the distance `δ` is attained at `0` and `δ ∉ |l^×|`, the disc `B_l(U)` is the open disc `D^-(U, δ)`, all `p` roots of `ψ` lie in `D^-(U, δ)`, `pot(l, U, ψ) = p`, and `(x^{p-1}, 1)` is a Krasner pair of level `1` in case W-out. -/
theorem ramifiedRegime_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    absVal (U - 0) = distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U ∧
      distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U ∉
        valueSet (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) ∧
      disc (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U =
        {z | absVal (U - z) < distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U} ∧
      (∀ z ∈ (X ^ p - (Polynomial.C (x ^ (p - 1)) * X + Polynomial.C (x ^ (p - 1)))).roots,
        absVal (U - z) < distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U) ∧
      pot (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
        (X ^ p - (Polynomial.C ⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩ * X +
          Polynomial.C ⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩)) = p ∧
      IsKrasnerPair p (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U (x ^ (p - 1)) 1 ∧
      IsCaseWOut (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U (x ^ (p - 1)) 1 := by
  have hδ := distance_artinSchreierExample (k := k) hx hU hf
  have hxU := absVal_x_lt_artinSchreierExample hx hU hf
  refine ⟨by rw [sub_zero, hδ], distance_not_mem_valueSet_artinSchreierExample hx hU hf,
    disc_eq_of_attained ⟨0, zero_mem _, by rw [sub_zero, hδ]⟩, fun z hz => ?_,
    pot_artinSchreierExample hx hU hf, isKrasnerPair_artinSchreierExample hx hU hf hfk hft,
    isCaseWOut_artinSchreierExample hx hU hf⟩
  rw [roots_artinSchreierExample hx] at hz
  obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hz
  refine lt_of_le_of_lt ?_ (hδ ▸ hxU)
  rw [sub_mul_add_eq_mul_sub hU, map_mul]
  refine mul_le_of_le_one_right zero_le ((absVal.map_sub _ _).trans
    (max_le (absVal_lt_one_of_order_pos hf).le ?_))
  rw [← map_natCast HahnSeries.C n]
  exact absVal_C_le_one _

omit [CharP κ p] in
/-- `|τ| ∉ |l^×|` for `x = t` and `l = k(x)`: the order `-1/p` of `τ` is not an integer, while every nonzero element of `k(x)` has integer order. -/
theorem absVal_artinSchreierRoot_not_mem_valueSet (hx : x = single 1 1) :
    absVal (artinSchreierRoot κ p) ∉
      valueSet (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) := by
  rintro ⟨c, hc, hc0, hcτ⟩
  rw [hx] at hc
  obtain ⟨n, hn⟩ := exists_order_eq_intCast_of_mem_adjoinOne hc hc0
  have h := order_eq_of_absVal_eq hc0 artinSchreierRoot_ne_zero hcτ
  rw [hn, order_artinSchreierRoot] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hi0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h0 : (n : ℝ) < 0 := by
    rw [h]
    linarith
  have h1 : (-1 : ℝ) < n := by
    rw [h]
    linarith
  have h0' : n < 0 := by exact_mod_cast h0
  have h1' : -1 < n := by exact_mod_cast h1
  omega

omit [CharP κ p] in
/-- `dist(τ, l^h) = |τ|` for `x = t` and `l = k(x)`: by Lemma 16.5.1 the value `|τ - 0| ∉ |l^×|` is the distance from `l`, and `l^h` has the same distance. -/
theorem distance_henselizationIn_artinSchreierRoot [IsAlgClosed (HahnSeries ℝ κ)]
    (hx : x = single 1 1) :
    distance (henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x))
      (artinSchreierRoot κ p) = absVal (artinSchreierRoot κ p) := by
  rw [distance_henselizationIn]
  have h := absVal_sub_eq_distance_of_not_mem_valueSet
    (F := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (U := artinSchreierRoot κ p)
    (zero_mem _) (by rw [sub_zero]; exact absVal_artinSchreierRoot_not_mem_valueSet hx)
  rw [sub_zero] at h
  exact h.symm

/-- **Example 16.1.4 of Volume 10, the ramified regime has no defect** (the remark after Figure 16.1.1). For `x = t` and `l = k(x)`, the root `τ` of `Y^p - Y - x^{-1}` gives an Artin-Schreier extension `l^h(τ) / l^h`, `τ ∉ l^h` and `τ^p - τ ∈ l^h`, which is not immediate: since `ν(τ) = -1/p` is not in the value group, the value `|τ| = dist(τ, l^h)` is not improved by any element of `l^h`, while an immediate extension improves every value `|τ - c|` (Theorem 4.6.4(a)). So `l^h(τ) / l^h` is not an Artin-Schreier defect extension. The extensions of degree `p` of `l^h` in Example 16.5.5, step 2, are generated by the roots `x(τ + n)` of `ψ`, so they are all `l^h(τ)`. -/
theorem not_isArtinSchreierDefect_artinSchreierRoot [IsAlgClosed (HahnSeries ℝ κ)]
    (hx : x = single 1 1) :
    artinSchreierRoot κ p ∉
        henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) ∧
      artinSchreierRoot κ p ^ p - artinSchreierRoot κ p ∈
        henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) ∧
      ¬ IsImmediate (henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x))
        (absVal.valuationSubring.comap (IntermediateField.adjoin
          (henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x))
          {artinSchreierRoot κ p}).val.toRingHom) ∧
      ¬ IsArtinSchreierDefect p
        (henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x))
        (artinSchreierRoot κ p) := by
  have hd := distance_henselizationIn_artinSchreierRoot (k := k) (p := p) hx
  have hnm : artinSchreierRoot κ p ∉
      henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) := fun hm => by
    have h := distance_le (U := artinSchreierRoot κ p) hm
    rw [hd, sub_self, map_zero] at h
    exact lt_irrefl _ (one_lt_absVal_artinSchreierRoot.trans_le (h.trans zero_le_one))
  have hni : ¬ IsImmediate
      (henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x))
      (absVal.valuationSubring.comap (IntermediateField.adjoin
        (henselizationIn (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x))
        {artinSchreierRoot κ p}).val.toRingHom) := fun hI => by
    obtain ⟨c', hc', hlt⟩ := exists_absVal_sub_lt_of_isImmediate hI hnm (zero_mem _)
    rw [sub_zero, ← hd] at hlt
    exact (distance_le hc').not_gt hlt
  refine ⟨hnm, ?_, hni, fun hD => hni hD.isImmediate⟩
  rw [pow_sub_artinSchreierRoot_eq_inv hx]
  exact le_henselizationIn _ (inv_mem mem_adjoinOne_self)

end Ramified

section Independent

variable [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime] [CharP k p]
  {E : IntermediateField k (HahnSeries ℝ κ)} {U ϑ : HahnSeries ℝ κ} {g β : E}

/-- **Example 16.1.4 of Volume 10, the independent regime** (second row of Figure 16.1.1, Proposition 16.1.3). Let `(E, U)` be a state, let `ϑ^p - ϑ = β ∈ E` with `E^h(ϑ) / E^h` an independent Artin-Schreier defect extension, let `g ∈ E^×` have `|U - gϑ| < |g|`, and put `ψ = Y^p - g^{p-1} Y - g^p β`. Then `δ` is not attained and `B_E(U)` is the closed disc `D(U, δ)`, the root `gϑ` of `ψ` lies in `D^-(U, δ)` and the other `p - 1` roots `g(ϑ + n)` on the sphere `|z - U| = δ`, `pot(E, U, ψ) = p`, Krasner approximation gives a Krasner pair, and every Krasner pair `(a, j)` has level `j = 0`, so it is in case T, with `E^h(a) = E^h(ϑ)`. -/
theorem independentRegime (hϑ : IsIndependentDefect p (henselizationIn E) ϑ)
    (hβ : ϑ ^ p - ϑ = β) (hg0 : g ≠ 0)
    (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ)) (hE : IsState E U) :
    (∀ c ∈ E, absVal (U - c) ≠ distance E U) ∧
      disc E U = {z | absVal (U - z) ≤ distance E U} ∧
      absVal (U - (g : HahnSeries ℝ κ) * ϑ) < distance E U ∧
      (∀ n : ℕ, 0 < n → n < p →
        absVal (U - (g : HahnSeries ℝ κ) * (ϑ + (n : HahnSeries ℝ κ))) = distance E U) ∧
      pot E U (X ^ p - (Polynomial.C (g ^ (p - 1)) * X + Polynomial.C (g ^ p * β))) = p ∧
      (∃ a, IsKrasnerPair p E U a 0) ∧
      ∀ a j, IsKrasnerPair p E U a j →
        IsCaseT j ∧ adjoinOne (henselizationIn E) a = adjoinOne (henselizationIn E) ϑ := by
  obtain ⟨hd, hna, -, hdisc⟩ := isIndependentDefect_disc hϑ hg0 hU hE
  obtain ⟨-, hsph, hpot⟩ := isIndependentDefect_roots hϑ hβ hg0 hU hE
  exact ⟨hna, hdisc, hd ▸ hU, fun n hn0 hnp => (hsph n hn0 hnp).trans hd.symm, hpot,
    exists_isKrasnerPair_of_isIndependentDefect hϑ hβ hg0 hU hE,
    fun _ _ hK => hK.of_isIndependentDefect hϑ hβ hg0 hU⟩

end Independent

section Dependent

variable [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP κ p] [IsAlgClosed (HahnSeries ℝ κ)]
  {u s χ U : HahnSeries ℝ κ}

omit [CharP κ p] in
/-- **Example 16.6.5 of Volume 10, step 4, the case.** Let `Ω` be algebraically closed, so that `E_0^h ⊆ H` (fact 3 of Example 16.1.2, `kuhlmannBaseHenselization`). The value group of `E_0` is `ℤ[1/p]` (fact 2, `valueGroup_kuhlmannBase`), so the Krasner pair `(u^{p-1}, 1)` is in case W-in: for `c ∈ l(u^{p-1}) = l`, `U - c` is a non-zero element of `H`, so its order lies in `ℤ[1/p]` and `|U - c| ∈ |l^×|`. -/
theorem isCaseWIn_defectExample (hu : u = single 1 1) (hsH : s ∈ kuhlmannH k κ p)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hU : U = u * (s + χ)) (hχ : 0 < χ.order) (hχH : χ ∈ kuhlmannH k κ p) :
    IsCaseWIn (kuhlmannBase k κ p) U (u ^ (p - 1)) 1 := by
  have ha : u ^ (p - 1) ∈ kuhlmannBase k κ p := pow_mem (hu ▸ single_one_mem_kuhlmannBase) _
  refine ⟨le_rfl, fun c hc => ?_⟩
  rw [le_antisymm (adjoinOne_le le_rfl ha) (le_adjoinOne _ _)] at hc ⊢
  have hne : U - c ≠ 0 := fun h => by
    have := absVal_lt_absVal_sub_defectExample hu hsc hU hχ c hc
    rw [h, map_zero] at this
    exact zero_le.not_gt this
  have hUH : U ∈ kuhlmannH k κ p := by
    rw [hU, hu]
    exact mul_mem_kuhlmannH single_one_mem_kuhlmannH (add_mem_kuhlmannH hsH hχH)
  have hD := sub_mem_kuhlmannH hUH
    (kuhlmannBaseHenselization (k := k) (κ := κ) (p := p) (le_henselizationIn _ hc))
  generalize U - c = D at hne hD ⊢
  obtain ⟨h, hh, rfl⟩ := hD
  have hc0 := mt coeff_order_eq_zero.1 hne
  rw [coeff_mapCoeff] at hc0
  have hm := hh ((mem_support _ _).2 fun h0 => hc0 (by rw [h0, map_zero]))
  rw [← valueGroup_kuhlmannBase (k := k) (κ := κ), SetLike.mem_coe, mem_valueGroup] at hm
  obtain ⟨f, hf, hf0, hfo⟩ := hm
  exact ⟨f, hf, hf0, by rw [absVal_of_ne_zero hf0, absVal_of_ne_zero hne, hfo]⟩

omit [CharP κ p] in
/-- **Example 16.6.5 of Volume 10, step 4, immediacy.** Let `Ω` be algebraically closed, so that `E_0^h ⊆ H` (fact 3 of Example 16.1.2, `kuhlmannBaseHenselization`), and the value group of `E_0` is `ℤ[1/p]` (fact 2, `valueGroup_kuhlmannBase`). Then `l(U) / l` is immediate for `l = E_0` and `U = u(s + χ)`. Indeed `l(U) ⊆ H`, since `l ⊆ H` and `U ∈ H`, and a simple extension inside `H` of a subfield of `H` with value group `ℤ[1/p]` is immediate (`isImmediate_adjoin_of_subset_kuhlmannH`). -/
theorem isImmediate_defectExample (hu : u = single 1 1) (hsH : s ∈ kuhlmannH k κ p)
    (hU : U = u * (s + χ)) (hχH : χ ∈ kuhlmannH k κ p) :
    IsImmediate (kuhlmannBase k κ p) (absVal.valuationSubring.comap
      (IntermediateField.adjoin (kuhlmannBase k κ p) {U}).val.toRingHom) := by
  have hUH : U ∈ kuhlmannH k κ p := by
    rw [hU, hu]
    exact mul_mem_kuhlmannH single_one_mem_kuhlmannH (add_mem_kuhlmannH hsH hχH)
  exact isImmediate_adjoin_of_subset_kuhlmannH
    (fun c hc => kuhlmannBaseHenselization (k := k) (κ := κ) (p := p) (le_henselizationIn _ hc))
    valueGroup_kuhlmannBase hUH

open scoped Classical in
/-- **Example 16.1.4 of Volume 10, the dependent regime** (third row of Figure 16.1.1, Example 16.6.5). For `u = t`, `l = E_0`, `s` as in Example 16.1.5, `U = u(s + χ)` and `ψ = Y^p - u^p Y - u^{p-1}`: the distance `δ = |u|` is not attained and `B_l(U)` is the closed disc `D(U, δ)`, all `p` roots of `ψ` lie in `D^-(U, δ)`, `pot(l, U, ψ) = p`, and `(u^{p-1}, 1)` is a Krasner pair of level `1`. By facts 2 and 3 of Example 16.1.2 (`valueGroup_kuhlmannBase` and `kuhlmannBaseHenselization`, as `Ω` is algebraically closed), every value `|U - c|` with `c ∈ l` lies in `|l^×|`, the pair is in case W-in, and `l(U) / l` is immediate, as the remark after the figure says. -/
theorem dependentRegime_defectExample (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hso : s.order = -(p : ℝ)⁻¹) (hsH : s ∈ kuhlmannH k κ p)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hsd : distance (henselizationIn (kuhlmannBase k κ p)) s = 1) (hU : U = u * (s + χ))
    (hχ : 1 ≤ χ.order) (hχH : χ ∈ kuhlmannH k κ p)
    (hχt : Transcendental (kuhlmannBase k κ p) χ) :
    distance (kuhlmannBase k κ p) U = absVal u ∧
      (∀ c ∈ kuhlmannBase k κ p, absVal (U - c) ≠ distance (kuhlmannBase k κ p) U) ∧
      disc (kuhlmannBase k κ p) U = {z | absVal (U - z) ≤ distance (kuhlmannBase k κ p) U} ∧
      (∀ z ∈ (X ^ p - (Polynomial.C (u ^ p) * X + Polynomial.C (u ^ (p - 1)))).roots,
        absVal (U - z) < distance (kuhlmannBase k κ p) U) ∧
      pot (kuhlmannBase k κ p) U (defectExamplePoly k κ p) = p ∧
      IsKrasnerPair p (kuhlmannBase k κ p) U (u ^ (p - 1)) 1 ∧
      (∀ c ∈ kuhlmannBase k κ p, absVal (U - c) ∈ valueSet (kuhlmannBase k κ p)) ∧
      IsCaseWIn (kuhlmannBase k κ p) U (u ^ (p - 1)) 1 ∧
      IsImmediate (kuhlmannBase k κ p) (absVal.valuationSubring.comap
        (IntermediateField.adjoin (kuhlmannBase k κ p) {U}).val.toRingHom) := by
  have hχ0 : 0 < χ.order := lt_of_lt_of_le one_pos hχ
  have hδ := distance_defectExample hu hsc hsd hU hχ0
  have hlt := absVal_lt_absVal_sub_defectExample hu hsc hU hχ0
  have hna : ∀ c ∈ kuhlmannBase k κ p, absVal (U - c) ≠ distance (kuhlmannBase k κ p) U :=
    fun c hc => by
      rw [hδ]
      exact (hlt c hc).ne'
  have hW := isCaseWIn_defectExample hu hsH hsc hU hχ0 hχH
  have hl : adjoinOne (kuhlmannBase k κ p) (u ^ (p - 1)) = kuhlmannBase k κ p :=
    le_antisymm (adjoinOne_le le_rfl (pow_mem (hu ▸ single_one_mem_kuhlmannBase) _))
      (le_adjoinOne _ _)
  refine ⟨hδ, hna, disc_eq_of_not_attained hna, fun z hz => ?_, pot_defectExample hu hs hsc hU hχ0,
    isKrasnerPair_defectExample hu hs hso hsH hsc hsd hU hχ hχH hχt,
    fun c hc => ?_, hW, isImmediate_defectExample hu hsH hU hχH⟩
  · rw [roots_defectExample hu hs rfl] at hz
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hz
    rw [hδ]
    exact absVal_sub_root_lt_defectExample hu hU rfl hχ0 n
  · have h := hW.2 c (by rw [hl]; exact hc)
    rwa [hl] at h

omit [IsAlgClosed (HahnSeries ℝ κ)] in
/-- **Example 16.1.4 of Volume 10, the dependent regime, the irreducibility** (third row of Figure 16.1.1, Example 16.6.5, step 3). For `u = t`, `l = E_0`, `s` as in Example 16.1.5 and `ψ = Y^p - u^p Y - u^{p-1}`: if `s` has degree `p` over `l^h` (Example 16.1.5, step 3), then `ψ` is irreducible over `l^h`, every root `z` of `ψ` has degree `p` over `l^h`, and no root of `ψ` is reached by an element of degree less than `p`: `z ∉ l^h(b)` when `b` is algebraic of degree less than `p` over `l^h`. -/
theorem dependentRegime_irreducible_defectExample (hu : u = single 1 1)
    (hs : s ^ p = u⁻¹ + u * s)
    (hsdeg : (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree = p) :
    Irreducible ((defectExamplePoly k κ p).map
      (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
        kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p))) ∧
      ∀ z ∈ (X ^ p - (Polynomial.C (u ^ p) * X + Polynomial.C (u ^ (p - 1)))).roots,
        (minpoly (henselizationIn (kuhlmannBase k κ p)) z).natDegree = p ∧
        ∀ b : HahnSeries ℝ κ, IsIntegral (henselizationIn (kuhlmannBase k κ p)) b →
          (minpoly (henselizationIn (kuhlmannBase k κ p)) b).natDegree < p →
            z ∉ IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {b} := by
  refine ⟨irreducible_defectExamplePoly hu hs hsdeg, fun z hz => ?_⟩
  rw [hu, ← map_defectExamplePoly (k := k)] at hz
  have hz' := natDegree_minpoly_root_defectExample hu hs hsdeg hz
  refine ⟨hz', fun b hb hlt hzb => ?_⟩
  have := IntermediateField.adjoin.finiteDimensional hb
  have : Module.Free (henselizationIn (kuhlmannBase k κ p))
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {b}) :=
    Module.Free.of_divisionRing _ _
  have hle := minpoly.natDegree_le (A := henselizationIn (kuhlmannBase k κ p))
    (⟨z, hzb⟩ : IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {b})
  rw [IntermediateField.minpoly_eq, IntermediateField.adjoin.finrank hb] at hle
  exact (hle.trans_lt hlt).ne hz'

end Dependent

end Singularity.Monomialization
