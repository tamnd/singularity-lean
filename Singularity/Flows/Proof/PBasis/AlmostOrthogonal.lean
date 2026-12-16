/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Flows.DerivationBasis
import Singularity.Flows.NearOrthogonal
import Singularity.Valuation.HenselizationClosure
import Singularity.Valuation.DominantIndexPower
import Singularity.Valuation.T1HenselInvariance

/-!
# Almost orthogonal `p`-bases

This file is item F16 of the proof of Statement F (issue #1434). Let `v` be a rank one valuation of a field `K` of characteristic `p`, and assume that `v` is absolutely thick, that is, every derivation of `K` is bounded (`Singularity.IsAbsolutelyThick`). Assume also that `(K, v)` embeds isometrically in an algebraically closed valued field `(L, w)`. Then every finite `p`-basis `σ_1, ..., σ_n` of `K` can be perturbed to a `c`-near-orthogonal one (`Singularity.IsNearOrthogonalPBasis`), for every `c > 1`. The perturbation is unitriangular: `τ_i - σ_i` lies in the level `E_i = K^p(σ_j : j < i)` (`Singularity.pBasisLevel`), so `τ_i` is a polynomial in `σ_1, ..., σ_i` with coefficients in `K^p` and leading term `σ_i`. By Proposition 19.3.3(b) of Volume 10 every finite `p`-basis is `c`-near-orthogonal for some `c` (`Singularity.IsAbsolutePBasis.exists_isNearOrthogonalPBasis`); here `c` is any number larger than `1`.

## Main definitions

* `Singularity.pBasisLevel p σ i`: the level `E_i = K^p(σ_j : j < i)` of the tower of a finite family `σ`.

## Main results

* `Singularity.le_valuation_sub_of_isRoot`: the distance lemma. Let `E` be a subfield of an algebraically closed field `L` of characteristic `p`, and let `t^p ∈ E`. If every element of `E` has distance at least `δ` from `t`, then so has every root of a nonzero polynomial over `E` of degree less than `p`.
* `Singularity.valuation_coeff_mul_pow_le_of_pow_mem`: the coefficient bound. If moreover `|s| ≤ c δ` with `c ≥ 1`, then `|G_j| |s|^j ≤ c^(p - 1) |G(s)|` for each polynomial `G` over `E` of degree less than `p`.
* `Singularity.valuation_pow_mul_prod_le_of_tower`: the coefficient bounds along a tower `E_0 ⊆ E_1 ⊆ ...` combine into the bound of `c`-near-orthogonality.
* `Singularity.IsAbsolutePBasis.exists_isNearOrthogonalPBasis_sub_mem`: the perturbation of a finite `p`-basis to a `c`-near-orthogonal one, for every `c > 1`.

## Proof

The distance lemma. Let `E^h` be the henselization of `E` in `L`. Every element `h` of `E^h` is a limit of elements of `E` (density, `Singularity.henselizationOver_le_valuationClosure`), so `|t - h| ≥ δ` as well; if `t = h` then `t` is separable and purely inseparable over `E`, so `t ∈ E`. Let `r` be a root of `G`. Its minimal polynomial `q` over `E^h` has degree `m < p`, so it is separable, and its roots `r_l` are the conjugates of `r` over the henselian field `E^h`. Hence `|r_l^p - t^p| = |r^p - t^p|` (`Singularity.valuation_aeval_eq_of_isConjRoot`), that is, `|t - r_l| = |t - r|`. The mean `h = (∑_l r_l) / m` lies in `E^h`, and `|m| = 1` since `m` is a nonzero element of the prime field (`Singularity.valuation_natCast_eq_one`). So `δ ≤ |t - h| = |∑_l (t - r_l)| ≤ |t - r|`.

The coefficient bound. Write `G = a ∏_l (X - r_l)` over `L`. Each root satisfies `|s| ≤ c |s - r_l|` and `|r_l| ≤ max (|s|, |s - r_l|) ≤ c |s - r_l|`. An induction on the number of factors gives `|G_j| |s|^j ≤ |a| ∏_l c |s - r_l| = c^m |G(s)|`.

The perturbation. Let `E_i = K^p(σ_j : j < i)`. The derivation `∂_i` of the `p`-basis kills `E_i` and has `∂_i σ_i = 1`. It is bounded, `|∂_i g| ≤ C |g|`, so `|σ_i - e| ≥ 1 / C` for all `e ∈ E_i`. Let `ρ_i > 0` be the infimum of these distances, choose `e_i ∈ E_i` with `|σ_i - e_i| < c' ρ_i` and put `τ_i = σ_i - e_i`. Then `τ_i^p ∈ E_i`, every element of `E_i` has distance at least `ρ_i` from `τ_i`, and `|τ_i| ≤ c' ρ_i`. Transported to `L`, the coefficient bound applies to each level. An element `∑_α a_α^p τ^α` with exponents in the first `i + 1` variables is `G(τ_i)` for a polynomial `G` over `E_i` of degree less than `p`, whose coefficients are elements of the same form in the first `i` variables. Induction on `i` gives `|a_α^p τ^α| ≤ c'^((p - 1) n) |∑_β a_β^p τ^β|`, and `c'^((p - 1) n) ≤ c` for a suitable `c' > 1`. This bound gives the linear independence of the monomials `τ^α`, and there are `p^n = [K : K^p]` of them, so `τ` is a `p`-basis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity

section Distance

variable {L : Type*} [Field L] (w : Valuation L ℝ≥0)

/-- The values of `w` in `ℝ≥0` form an archimedean group, stated for the valuation of the valuation subring of `w`, in the form used by `Singularity.henselizationOver_le_valuationClosure`. -/
theorem exists_valuationSubring_pow_lt (e y : L) (he : w.valuationSubring.valuation e < 1)
    (hy : y ≠ 0) : ∃ n : ℕ, w.valuationSubring.valuation e ^ n < w.valuationSubring.valuation y := by
  have hW := Valuation.isEquiv_valuation_valuationSubring w
  rw [← map_one w.valuationSubring.valuation, ← hW.lt_iff_lt, map_one] at he
  obtain ⟨n, hn⟩ :=
    NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy)) he
  refine ⟨n, ?_⟩
  rw [← map_pow, ← hW.lt_iff_lt, map_pow]
  exact hn

/-- Let `S` be a multiset of elements of `L` and `b r` a bound with `|s| ≤ b r` and `|r| ≤ b r` for each `r ∈ S`. Then the coefficients of `∏_{r ∈ S} (X - r)` satisfy `|P_j| |s|^j ≤ ∏_{r ∈ S} b r`. -/
theorem valuation_coeff_prod_X_sub_C_mul_pow_le (s : L) (b : L → ℝ≥0) (S : Multiset L)
    (hS : ∀ r ∈ S, w s ≤ b r ∧ w r ≤ b r) (j : ℕ) :
    w ((S.map fun r => X - C r).prod.coeff j) * w s ^ j ≤ (S.map b).prod := by
  induction S using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | cons a S ih =>
    have ha := hS a (Multiset.mem_cons_self a S)
    have ih' := ih fun r hr => hS r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_comm (X - C a), mul_comm (b a)]
    set P := (S.map fun r => X - C r).prod
    rcases j with _ | j
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg,
        Valuation.map_neg, pow_zero, mul_one, map_mul]
      have h0 := ih' 0
      rw [pow_zero, mul_one] at h0
      exact mul_le_mul' h0 ha.2
    · rw [coeff_mul_X_sub_C]
      calc w (P.coeff j - P.coeff (j + 1) * a) * w s ^ (j + 1)
          ≤ max (w (P.coeff j)) (w (P.coeff (j + 1) * a)) * w s ^ (j + 1) :=
            _root_.mul_le_mul_left (w.map_sub _ _) _
        _ = max (w (P.coeff j) * w s ^ j * w s) (w (P.coeff (j + 1)) * w s ^ (j + 1) * w a) := by
            rw [max_mul_of_nonneg _ _ zero_le, map_mul, pow_succ]
            congr 1 <;> ring
        _ ≤ (S.map b).prod * b a :=
            max_le (mul_le_mul' (ih' j) ha.1) (mul_le_mul' (ih' (j + 1)) ha.2)

variable [IsAlgClosed L] {p : ℕ} [Fact p.Prime] [CharP L p]

/-- Let `E` be a subfield of `L`. An element `t` of the henselization of `E` whose `p`-th power lies in `E` lies in `E`: it is separable and purely inseparable over `E`. -/
theorem mem_of_mem_henselizationOver_of_pow_mem (E : Subfield L) {t : L}
    (ht : t ∈ henselizationOver (F := E) w.valuationSubring) (htp : t ^ p ∈ E) : t ∈ E := by
  have : CharP E p := (algebraMap E L).charP (algebraMap E L).injective p
  have h1 : t ∈ separableClosure E L := henselizationOver_le_separableClosure _ ht
  have h2 : t ∈ perfectClosure E L :=
    (mem_perfectClosure_iff_pow_mem p).2 ⟨1, ⟨t ^ p, htp⟩, by rw [pow_one]; rfl⟩
  have h3 : t ∈ (⊥ : IntermediateField E L) := by
    rw [← separableClosure_inf_perfectClosure]
    exact ⟨h1, h2⟩
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.1 h3
  exact x.2

/-- Let `E` be a subfield of `L` and `t^p ∈ E`. If every element of `E` has distance at least `δ` from `t`, then so has every element of the henselization of `E`. -/
theorem le_valuation_sub_of_mem_henselizationOver (E : Subfield L) {t h : L} (htp : t ^ p ∈ E)
    {δ : ℝ≥0} (hδ : ∀ e ∈ E, δ ≤ w (t - e))
    (hh : h ∈ henselizationOver (F := E) w.valuationSubring) : δ ≤ w (t - h) := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne t h with rfl | hth
  · have h0 := hδ t (mem_of_mem_henselizationOver_of_pow_mem w E hh htp)
    rw [sub_self, map_zero] at h0 hlt
    exact absurd h0 (not_le.2 hlt)
  · have hW := Valuation.isEquiv_valuation_valuationSubring w
    obtain ⟨c, hc⟩ := henselizationOver_le_valuationClosure (F := E) w.valuationSubring
      (exists_valuationSubring_pow_lt w) hh (t - h) (sub_ne_zero.2 hth)
    have hc' : w (h - algebraMap E L c) < w (t - h) := hW.lt_iff_lt.2 hc
    have h1 : δ ≤ w (t - algebraMap E L c) := hδ _ c.2
    have h2 : w (t - algebraMap E L c) ≤ max (w (t - h)) (w (h - algebraMap E L c)) := by
      rw [← sub_add_sub_cancel t h]
      exact w.map_add _ _
    exact absurd (h1.trans (h2.trans (max_le le_rfl hc'.le))) (not_le.2 hlt)

/-- **The distance lemma.** Let `E` be a subfield of `L` and `t^p ∈ E`. If every element of `E` has distance at least `δ` from `t`, then so has every root `r` of a nonzero polynomial `G` over `E` of degree less than `p`. -/
theorem le_valuation_sub_of_isRoot (E : Subfield L) {t r : L} (htp : t ^ p ∈ E) {δ : ℝ≥0}
    (hδ : ∀ e ∈ E, δ ≤ w (t - e)) {G : L[X]} (hG : G ≠ 0) (hGE : ∀ j, G.coeff j ∈ E)
    (hdeg : G.natDegree < p) (hr : G.IsRoot r) : δ ≤ w (t - r) := by
  classical
  set W := w.valuationSubring
  set H := henselizationOver (F := E) W
  have := henselianLocalRing_henselizationOver (F := E) W
  obtain ⟨G', hG'⟩ := (mem_lifts G).1 ((lifts_iff_coeff_lifts (f := algebraMap H L) G).2
    fun j => ⟨⟨G.coeff j, H.algebraMap_mem (⟨G.coeff j, hGE j⟩ : E)⟩, rfl⟩)
  have hG'0 : G' ≠ 0 := by
    rintro rfl
    exact hG (by rw [← hG', Polynomial.map_zero])
  have hdeg' : G'.natDegree < p := by
    rwa [← natDegree_map_eq_of_injective (algebraMap H L).injective, hG']
  have hr' : aeval r G' = 0 := by
    rw [aeval_def, ← eval_map, hG']
    exact hr
  have hint : IsIntegral H r := (isAlgebraic_iff_isIntegral).1 ⟨G', hG'0, hr'⟩
  set q := minpoly H r with hq
  have hqm : q.Monic := minpoly.monic hint
  have hqdeg : q.natDegree < p :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd H r hr') hG'0).trans_lt hdeg'
  set m := q.natDegree with hm
  have hm0 : 0 < m := minpoly.natDegree_pos hint
  have hmL : (m : L) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff L p]
    exact Nat.not_dvd_of_pos_of_lt hm0 hqdeg
  have hmH : (m : H) ≠ 0 := fun h => hmL (by simpa using congrArg (algebraMap H L) h)
  have hsep : IsSeparable H r := by
    change q.Separable
    rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h
    have h1 := congrArg (fun P => P.coeff (m - 1)) h
    have h2 : ((m - 1 : ℕ) : H) + 1 = m := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (show 1 ≤ m from hm0)]
    simp only [coeff_derivative, coeff_zero] at h1
    rw [Nat.sub_add_cancel (show 1 ≤ m from hm0), hqm.coeff_natDegree, one_mul, h2] at h1
    exact hmH h1
  have hsp : (q.map (algebraMap H L)).Splits := IsAlgClosed.splits _
  set s := (q.map (algebraMap H L)).roots with hs
  have hcard : Multiset.card s = (q.map (algebraMap H L)).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hcard' : Multiset.card s = m := by rw [hcard, natDegree_map]
  -- The roots of `q` are at the same distance from `t`.
  have hdist : ∀ r' ∈ s, w (t - r') = w (t - r) := by
    intro r' hr'
    have hconj : IsConjRoot H r r' := isConjRoot_of_aeval_eq_zero hint (by
      rw [aeval_def]
      exact (mem_roots_map (minpoly.ne_zero hint)).1 hr')
    have htH : t ^ p ∈ H := H.algebraMap_mem (⟨t ^ p, htp⟩ : E)
    have h1 := valuation_aeval_eq_of_isConjRoot w hsep hsp hconj (X ^ p - C ⟨t ^ p, htH⟩)
    simp only [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at h1
    rw [← sub_pow_char, ← sub_pow_char, map_pow, map_pow] at h1
    rw [w.map_sub_swap, w.map_sub_swap t r]
    exact (pow_left_inj₀ zero_le zero_le (Fact.out : p.Prime).ne_zero).1 h1
  -- The mean of the roots.
  have hsum : (q.map (algebraMap H L)).nextCoeff = -s.sum := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hqm.map _) hcard]
    exact multiset_prod_X_sub_C_nextCoeff s
  set h₀ : H := -q.nextCoeff / m
  have hh₀ : (m : L) * (t - algebraMap H L h₀) = (s.map fun x => t - x).sum := by
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard',
      Multiset.map_id', nsmul_eq_mul]
    simp only [h₀, map_div₀, map_neg, map_natCast]
    rw [← nextCoeff_map (algebraMap H L).injective, hsum]
    field_simp
  have hle : ∀ S : Multiset L, (∀ x ∈ S, w (t - x) = w (t - r)) →
      w ((S.map fun x => t - x).sum) ≤ w (t - r) := by
    intro S
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      intro hS
      rw [Multiset.map_cons, Multiset.sum_cons]
      exact (w.map_add _ _).trans (max_le (hS a (Multiset.mem_cons_self a S)).le
        (ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)))
  have hδh := le_valuation_sub_of_mem_henselizationOver w E htp hδ (h := algebraMap H L h₀) h₀.2
  calc δ ≤ w (t - algebraMap H L h₀) := hδh
    _ = w ((m : L) * (t - algebraMap H L h₀)) := by
      rw [map_mul, valuation_natCast_eq_one w (Fact.out : p.Prime)
        (Nat.not_dvd_of_pos_of_lt hm0 hqdeg), one_mul]
    _ ≤ w (t - r) := by
      rw [hh₀]
      exact hle s hdist

/-- **The coefficient bound.** Let `E` be a subfield of `L`, let `s^p ∈ E`, and assume that every element of `E` has distance at least `δ` from `s` and that `|s| ≤ c δ` with `c ≥ 1`. Then every polynomial `G` over `E` of degree less than `p` satisfies `|G_j| |s|^j ≤ c^(p - 1) |G(s)|`. -/
theorem valuation_coeff_mul_pow_le_of_pow_mem (E : Subfield L) {s : L} (hsp : s ^ p ∈ E)
    {δ c : ℝ≥0} (hδ : ∀ e ∈ E, δ ≤ w (s - e)) (hs : w s ≤ c * δ) (hc : 1 ≤ c) {G : L[X]}
    (hGE : ∀ j, G.coeff j ∈ E) (hdeg : G.natDegree < p) (j : ℕ) :
    w (G.coeff j) * w s ^ j ≤ c ^ (p - 1) * w (G.eval s) := by
  rcases eq_or_ne G 0 with rfl | hG
  · simp
  have hroot : ∀ r ∈ G.roots, w s ≤ c * w (s - r) ∧ w r ≤ c * w (s - r) := by
    intro r hr
    have hδr := le_valuation_sub_of_isRoot w E hsp hδ hG hGE hdeg ((mem_roots hG).1 hr)
    have h1 : w s ≤ c * w (s - r) := hs.trans (_root_.mul_le_mul_right hδr c)
    refine ⟨h1, ?_⟩
    calc w r = w (s - (s - r)) := by rw [sub_sub_cancel]
      _ ≤ max (w s) (w (s - r)) := w.map_sub _ _
      _ ≤ c * w (s - r) := max_le h1 (le_mul_of_one_le_left zero_le hc)
  have hcard : Multiset.card G.roots = G.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hb := valuation_coeff_prod_X_sub_C_mul_pow_le w s (fun r => c * w (s - r)) G.roots hroot j
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard] at hb
  have hev : w (G.eval s) = w G.leadingCoeff * (G.roots.map fun r => w (s - r)).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, map_mul, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    simp [Function.comp_def]
  conv_lhs => rw [← hfac]
  rw [coeff_C_mul, map_mul, mul_assoc, hev]
  calc w G.leadingCoeff * (w ((G.roots.map fun r => X - C r).prod.coeff j) * w s ^ j)
      ≤ w G.leadingCoeff * (c ^ G.natDegree * (G.roots.map fun r => w (s - r)).prod) :=
        _root_.mul_le_mul_right hb _
    _ ≤ w G.leadingCoeff * (c ^ (p - 1) * (G.roots.map fun r => w (s - r)).prod) :=
        _root_.mul_le_mul_right
          (_root_.mul_le_mul_left (pow_le_pow_right₀ hc (Nat.le_sub_one_of_lt hdeg)) _) _
    _ = c ^ (p - 1) * (w G.leadingCoeff * (G.roots.map fun r => w (s - r)).prod) := by ring

end Distance

section Tower

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {v : Valuation K ℝ≥0}

/-- **The tower estimate.** Let `E_0, E_1, ...` be subfields of `K` containing `K^p`, with `τ_j ∈ E_i` for `j < i`, and assume that each polynomial `G` over `E_i` of degree less than `p` satisfies `|G_k| |τ_i|^k ≤ c |G(τ_i)|` for `i < N`. Then `|a_α^p τ^α| ≤ c^i |∑_β a_β^p τ^β|` for the exponents `α, β` in the first `i ≤ N` variables. -/
theorem valuation_pow_mul_prod_le_of_tower (τ : ℕ → K) (E : ℕ → Subfield K) {c : ℝ≥0} {N : ℕ}
    (hp : ∀ i (x : K), x ^ p ∈ E i) (hmem : ∀ i j, j < i → τ j ∈ E i)
    (hG : ∀ i < N, ∀ G : K[X], (∀ k, G.coeff k ∈ E i) → G.natDegree < p →
      ∀ k, v (G.coeff k) * v (τ i) ^ k ≤ c * v (G.eval (τ i))) :
    ∀ i ≤ N, ∀ (a : (Fin i → Fin p) → K) (α : Fin i → Fin p),
      v (a α ^ p * ∏ j : Fin i, τ j ^ (α j : ℕ)) ≤
        c ^ i * v (∑ β, a β ^ p * ∏ j : Fin i, τ j ^ (β j : ℕ)) := by
  intro i
  induction i with
  | zero =>
    intro _ a α
    refine le_of_eq ?_
    rw [Fintype.sum_unique, pow_zero, one_mul]
    exact congrArg (fun β : Fin 0 → Fin p => v (a β ^ p * ∏ j : Fin 0, τ j ^ (β j : ℕ)))
      (Subsingleton.elim _ _)
  | succ i ih =>
    intro hi a α
    have hiN : i < N := hi
    set g : Fin p → K := fun k =>
      ∑ β : Fin i → Fin p, a (Fin.snoc β k) ^ p * ∏ j : Fin i, τ j ^ (β j : ℕ) with hg
    have hgE : ∀ k, g k ∈ E i := fun k =>
      sum_mem fun β _ => mul_mem (hp i _) (prod_mem fun j _ => pow_mem (hmem i j j.2) _)
    have hsum : ∑ γ : Fin (i + 1) → Fin p, a γ ^ p * ∏ j : Fin (i + 1), τ j ^ (γ j : ℕ) =
        ∑ k : Fin p, g k * τ i ^ (k : ℕ) := by
      rw [← (Fin.snocEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      have e : (Fin.snocEquiv fun _ => Fin p) (k, β) = Fin.snoc β k := rfl
      simp only [e, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, Fin.val_last]
      ring
    set G : K[X] := ∑ k : Fin p, C (g k) * X ^ (k : ℕ) with hGdef
    have hGcoeff : ∀ n, G.coeff n = ∑ k : Fin p, if n = k then g k else 0 := fun n => by
      simp only [hGdef, finsetSum_coeff, coeff_C_mul_X_pow]
    have hcoeff : ∀ k : Fin p, G.coeff k = g k := fun k => by
      rw [hGcoeff, Finset.sum_eq_single k (fun k' _ hk' => if_neg fun h => hk' (Fin.ext h).symm)
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
    have hGE : ∀ n, G.coeff n ∈ E i := fun n => by
      rw [hGcoeff]
      refine sum_mem fun k _ => ?_
      split_ifs
      exacts [hgE k, zero_mem _]
    have hGdeg : G.natDegree < p := by
      refine (natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (natDegree_C_mul_X_pow_le (g k) (k : ℕ)).trans (Nat.le_sub_one_of_lt k.2)).trans_lt ?_
      exact Nat.sub_lt (Fact.out : p.Prime).pos one_pos
    have hGeval : G.eval (τ i) = ∑ k : Fin p, g k * τ i ^ (k : ℕ) := by
      simp [hGdef, eval_finsetSum]
    have h1 := hG i hiN G hGE hGdeg (α (Fin.last i))
    rw [hcoeff, hGeval, ← hsum] at h1
    have h2 := ih hiN.le (fun β => a (Fin.snoc β (α (Fin.last i)))) (Fin.init α)
    simp only [Fin.snoc_init_self] at h2
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc v (a α ^ p * ((∏ j : Fin i, τ j ^ (α (Fin.castSucc j) : ℕ)) *
          τ i ^ (α (Fin.last i) : ℕ)))
        = v (a α ^ p * ∏ j : Fin i, τ j ^ (Fin.init α j : ℕ)) * v (τ i) ^ (α (Fin.last i) : ℕ) := by
          rw [← mul_assoc, map_mul, map_pow]
          rfl
      _ ≤ c ^ i * v (g (α (Fin.last i))) * v (τ i) ^ (α (Fin.last i) : ℕ) :=
          _root_.mul_le_mul_left h2 _
      _ ≤ c ^ (i + 1) * v (∑ γ : Fin (i + 1) → Fin p,
            a γ ^ p * ∏ j : Fin (i + 1), τ j ^ (γ j : ℕ)) := by
          rw [mul_assoc, pow_succ, mul_assoc]
          exact _root_.mul_le_mul_right h1 _

variable (p) in
/-- The level `E_i = K^p(σ_j : j < i)` of the tower of a finite family `σ`: the subfield of `K` generated by the `p`-th powers and the `σ_j` with `j < i`. -/
def pBasisLevel {n : ℕ} (σ : Fin n → K) (i : ℕ) : Subfield K :=
  Subfield.closure (Set.range (fun y : K => y ^ p) ∪ {x | ∃ j : Fin n, (j : ℕ) < i ∧ σ j = x})

variable {n : ℕ} {σ : Fin n → K}

omit [Fact p.Prime] [CharP K p] in
theorem pow_mem_pBasisLevel (i : ℕ) (x : K) : x ^ p ∈ pBasisLevel p σ i :=
  Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

omit [Fact p.Prime] [CharP K p] in
theorem mem_pBasisLevel {i : ℕ} {j : Fin n} (h : (j : ℕ) < i) : σ j ∈ pBasisLevel p σ i :=
  Subfield.subset_closure (Or.inr ⟨j, h, rfl⟩)

omit [Fact p.Prime] [CharP K p] in
theorem pBasisLevel_mono {i i' : ℕ} (h : i ≤ i') : pBasisLevel p σ i ≤ pBasisLevel p σ i' :=
  Subfield.closure_mono (Set.union_subset_union_right _ fun _ ⟨j, hj, hx⟩ => ⟨j, hj.trans_le h, hx⟩)

/-- **The levels are at positive distance.** If `v` is absolutely thick, then the distance from `σ_i` to the level `E_i = K^p(σ_j : j < i)` is positive. The derivation `∂_i` of the `p`-basis kills `E_i` and has `∂_i σ_i = 1`, and it is bounded, `|∂_i g| ≤ C |g|`, so `|σ_i - e| ≥ 1 / C` for `e ∈ E_i`. -/
theorem IsAbsolutePBasis.exists_pos_le_valuation_sub (hv : IsAbsolutelyThick v)
    (hσ : IsAbsolutePBasis p σ) (i : Fin n) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ e ∈ pBasisLevel p σ i, ρ ≤ v (σ i - e) := by
  classical
  set D := hσ.isRingPBasis.derivation IsRingPBasis.exists_pow_eq_algebraMap_int i
  let N : Subfield K :=
    { carrier := {x | D x = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, Derivation.leibniz] at ha hb ⊢
        rw [ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq, map_neg] at ha ⊢
        rw [ha, neg_zero]
      inv_mem' := fun a ha => by
        simp only [Set.mem_setOf_eq, Derivation.leibniz_inv] at ha ⊢
        rw [ha, smul_zero] }
  have hle : pBasisLevel p σ i ≤ N := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, rfl⟩
      change D (y ^ p) = 0
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    · rintro _ ⟨j, hj, rfl⟩
      change D (σ j) = 0
      rw [IsRingPBasis.derivation_coord, if_neg]
      rintro rfl
      exact lt_irrefl _ hj
  obtain ⟨C, hC⟩ := hv D
  have hD : ∀ e ∈ pBasisLevel p σ i, 1 ≤ C * v (σ i - e) := fun e he => by
    have h := hC (σ i - e)
    rwa [map_sub, IsRingPBasis.derivation_coord, if_pos rfl, show D e = 0 from hle he, sub_zero,
      map_one] at h
  have hC0 : C ≠ 0 := by
    rintro rfl
    have := hD 0 (zero_mem _)
    rw [zero_mul] at this
    exact absurd this (not_le.2 one_pos)
  exact ⟨C⁻¹, inv_pos.2 (pos_iff_ne_zero.2 hC0), fun e he => (NNReal.inv_le hC0).2 (hD e he)⟩

/-- **Almost nearest points.** If `v` is absolutely thick and `c > 1`, there is `τ_i` with `τ_i - σ_i ∈ E_i` and `ρ > 0` such that every element of `E_i` has distance at least `ρ` from `τ_i` and `|τ_i| ≤ c ρ`. Here `ρ` is the distance from `σ_i` to `E_i` and `τ_i = σ_i - e` for an almost nearest point `e ∈ E_i`. -/
theorem IsAbsolutePBasis.exists_sub_mem_valuation_le (hv : IsAbsolutelyThick v)
    (hσ : IsAbsolutePBasis p σ) (i : Fin n) {c : ℝ≥0} (hc : 1 < c) :
    ∃ τ : K, τ - σ i ∈ pBasisLevel p σ i ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧
      (∀ e ∈ pBasisLevel p σ i, ρ ≤ v (τ - e)) ∧ v τ ≤ c * ρ := by
  obtain ⟨ρ₀, hρ₀, hρ₀le⟩ := hσ.exists_pos_le_valuation_sub hv i
  set S := Set.range fun e : pBasisLevel p σ i => v (σ i - e)
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  have hρ : ρ₀ ≤ sInf S := le_csInf hne (by rintro _ ⟨e, rfl⟩; exact hρ₀le e e.2)
  have hρpos : 0 < sInf S := hρ₀.trans_le hρ
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_mul_of_one_lt_left hρpos hc)
  refine ⟨σ i - e, by rw [sub_sub_cancel_left]; exact neg_mem e.2, sInf S, hρpos,
    fun e' he' => ?_, he.le⟩
  rw [sub_sub]
  exact csInf_le (OrderBot.bddBelow S) ⟨⟨e + e', add_mem e.2 he'⟩, rfl⟩

/-- **Almost orthogonal `p`-bases.** Let `v` be absolutely thick, and let `(K, v)` embed isometrically in an algebraically closed valued field `(L, w)`. Then for every `c > 1` each finite `p`-basis `σ` of `K` can be perturbed to a `c`-near-orthogonal `p`-basis `τ` with `τ_i - σ_i ∈ E_i = K^p(σ_j : j < i)`. -/
theorem IsAbsolutePBasis.exists_isNearOrthogonalPBasis_sub_mem (hv : IsAbsolutelyThick v)
    (hσ : IsAbsolutePBasis p σ) {L : Type*} [Field L] [IsAlgClosed L] (w : Valuation L ℝ≥0)
    (f : K →+* L) (hf : ∀ a, w (f a) = v a) {c : ℝ≥0} (hc : 1 < c) :
    ∃ τ : Fin n → K, IsNearOrthogonalPBasis p v c τ ∧ ∀ i : Fin n, τ i - σ i ∈ pBasisLevel p σ i := by
  classical
  have : CharP L p := charP_of_injective_ringHom f.injective p
  obtain ⟨c', hc'1, hc'c⟩ : ∃ c' : ℝ≥0, 1 < c' ∧ (c' ^ (p - 1)) ^ n ≤ c := by
    rcases Nat.eq_zero_or_pos ((p - 1) * n) with h0 | hpos
    · refine ⟨2, one_lt_two, ?_⟩
      rw [← pow_mul, h0, pow_zero]
      exact hc.le
    · refine ⟨c ^ ((((p - 1) * n : ℕ) : ℝ)⁻¹), NNReal.one_lt_rpow hc (by positivity), ?_⟩
      rw [← pow_mul, NNReal.rpow_inv_natCast_pow _ hpos.ne']
  choose τ hτσ ρ hρ hρle hτρ using fun i => hσ.exists_sub_mem_valuation_le hv i hc'1
  have hτeq : ∀ j, τ j = (τ j - σ j) + σ j := fun j => (sub_add_cancel _ _).symm
  have hτmem : ∀ (j : Fin n) (i : ℕ), (j : ℕ) < i → τ j ∈ pBasisLevel p σ i := fun j i h => by
    rw [hτeq]
    exact add_mem (pBasisLevel_mono h.le (hτσ j)) (mem_pBasisLevel h)
  have hτp : ∀ j : Fin n, τ j ^ p ∈ pBasisLevel p σ j := fun j => by
    rw [hτeq, add_pow_char]
    exact add_mem (pow_mem (hτσ j) p) (pow_mem_pBasisLevel _ _)
  set τs : ℕ → K := fun j => if h : j < n then τ ⟨j, h⟩ else 1 with hτs_def
  have hτs : ∀ j : Fin n, τs j = τ j := fun j => dif_pos j.2
  have hT := valuation_pow_mul_prod_le_of_tower (v := v) τs (pBasisLevel p σ) (N := n)
    (c := c' ^ (p - 1)) pow_mem_pBasisLevel
    (fun i j hj => by
      by_cases h : j < n
      · rw [hτs_def]
        simp only [dif_pos h]
        exact hτmem ⟨j, h⟩ i hj
      · rw [hτs_def]
        simp only [dif_neg h]
        exact one_mem _)
    (fun i hi G hGE hdeg k => by
      have hτi : τs i = τ ⟨i, hi⟩ := dif_pos hi
      rw [hτi]
      have h := valuation_coeff_mul_pow_le_of_pow_mem w ((pBasisLevel p σ i).map f)
        (s := f (τ ⟨i, hi⟩)) (δ := ρ ⟨i, hi⟩) (c := c')
        (by rw [← map_pow]; exact Subfield.mem_map.2 ⟨_, hτp ⟨i, hi⟩, rfl⟩)
        (fun x hx => by
          obtain ⟨e, he, rfl⟩ := Subfield.mem_map.1 hx
          rw [← map_sub, hf]
          exact hρle ⟨i, hi⟩ e he)
        (by rw [hf]; exact hτρ ⟨i, hi⟩) hc'1.le (G := G.map f)
        (fun j => by rw [coeff_map]; exact Subfield.mem_map.2 ⟨_, hGE j, rfl⟩)
        (by rwa [natDegree_map]) k
      rwa [coeff_map, hf, hf, eval_map, eval₂_at_apply, hf] at h)
    n le_rfl
  have hbound : ∀ (a : (Fin n → Fin p) → K) (α : Fin n → Fin p),
      v (a α ^ p * ∏ i, τ i ^ (α i : ℕ)) ≤ c * v (∑ β, a β ^ p * ∏ i, τ i ^ (β i : ℕ)) := by
    intro a α
    have h := hT a α
    simp only [hτs] at h
    exact h.trans (_root_.mul_le_mul_left hc'c _)
  have hτ0 : ∀ j, τ j ≠ 0 := fun j h => by
    have h0 := hρle j 0 (zero_mem _)
    rw [h, sub_zero, map_zero] at h0
    exact (hρ j).ne' (nonpos_iff_eq_zero.1 h0)
  have hli : LinearIndependent (frobenius K p).fieldRange
      (fun α : Fin n → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg α
    choose b hb using fun β => RingHom.mem_fieldRange.1 (g β).2
    have hsum : ∑ β, b β ^ p * ∏ i, τ i ^ (β i : ℕ) = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, ← hb β, frobenius_def]
    have h := hbound b α
    rw [hsum, map_zero, mul_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h
    rcases mul_eq_zero.1 h with h | h
    · apply Subtype.ext
      rw [← hb α, frobenius_def, h]
      rfl
    · exact absurd h (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hτ0 i))
  let bσ := Module.Basis.mk hσ.1 hσ.2.ge
  have : FiniteDimensional (frobenius K p).fieldRange K := Module.Finite.of_basis bσ
  have hcard : Fintype.card (Fin n → Fin p) = Module.finrank (frobenius K p).fieldRange K :=
    (Module.finrank_eq_card_basis bσ).symm
  exact ⟨τ, ⟨⟨hli, hli.span_eq_top_of_card_eq_finrank' hcard⟩, hbound⟩, hτσ⟩

end Tower

end Singularity
