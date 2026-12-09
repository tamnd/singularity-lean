/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Examples.TerminalPair
import Singularity.Monomialization.Abhyankar.Henselization
import Singularity.Monomialization.Examples.KuhlmannField
import Singularity.Monomialization.Induction.Krasner
import Singularity.Monomialization.OneVariable.InsideDefectState

/-!
# The invariants of Kuhlmann's base field

Example 16.1.2 of Volume 10 of the handbook, fact 2, after Volume 9, Example 14.27.3, part 4: `w` is transcendental over `k(u)`, the value group of `E_0 = k(u, w)` is `ℤ[1/p]`, its residue field is `k`, and so `trdeg_k E_0 = 2`, `rr(E_0) = 1`, `s(E_0) = 0` and `cork(E_0) = 1`.

The proof is the one of Volume 9. Put `r_n = u^{-n} (w - ∑_{j < n} u^{j+1} a_{j+1})` (`kuhlmannR`). The terms `u^{j+1} a_{j+1}` of `w` have their exponents in `(j, j + 1)` (`lt_of_coeff_wFamily_ne_zero`), so `|r_n| < 1` (`absVal_kuhlmannR_lt_one`), and `r_{n+1} = u^{-1} r_n - a_{n+1}` (`kuhlmannR_succ`). So `u^{-1} r_n` is closer to `a_{n+1}` than `1`, while the other roots `a_{n+1} + i`, `i ∈ 𝔽_p^×`, of `X^p - X + a_n` are at distance `1` from `a_{n+1}`. By Krasner's lemma (Proposition 14.1.4 (H4)) in the henselian field `E_0^h`, `a_{n+1} ∈ E_0^h` once `a_n, r_n ∈ E_0^h` (`mapCoeff_kuhlmannA_succ_mem`), and by induction every `a_n` lies in `E_0^h` (`kuhlmannR_mem_and_kuhlmannA_mem`). The values `-p^{-n}` of the `a_n` generate `ℤ[1/p]`, and `E_0^h` has the value group of `E_0` (Proposition 13.3.2 (H1)), while `E_0 ⊆ H` has values in `ℤ[1/p]`; so the value group of `E_0` is `ℤ[1/p]` (`valueGroup_kuhlmannBase`). If `w` were algebraic over `k(u)`, of degree `d`, an element of `E_0` of value `p^{-d}` would have a multiple `m p^{-d}`, `1 ≤ m ≤ d`, in the value group `ℤ` of `k(u)`, which is impossible as `d < p^d` (`transcendental_kuhlmannW`). The residues of `E_0 ⊆ H` lie in `k` (`residueField_kuhlmannBase`), and the remaining invariants are those of `k(x, y)` for `y` with rational exponents and coefficients in `k`, transcendental over `k(x)` (`corank_adjoin_pair`, `trdeg_adjoin_pair`).

## Main definitions

* `kuhlmannR k p n`: the series `r_n = u^{-n} (w - ∑_{j < n} u^{j+1} a_{j+1})`.

## Main results

* `kuhlmannR_mem_and_kuhlmannA_mem`: `a_n ∈ E_0^h` for every `n`.
* `valueGroup_kuhlmannBase`: the value group of `E_0` is `ℤ[1/p]`.
* `transcendental_kuhlmannW`: `w` is transcendental over `k(u)`.
* `residueField_kuhlmannBase`: the residue field of `E_0` is `k`.
* `kuhlmannBaseInvariants`: fact 2 of Example 16.1.2, when `Ω` is algebraically closed.

## Choices

The henselization `E_0^h` is the one inside `Ω` (`henselizationIn`), and Krasner's lemma and the value group of `E_0^h` need `Ω` algebraically closed, as in `Induction/Krasner.lean` and `Abhyankar/Henselization.lean`. The book shows `a_n ∈ E_0^h` for the value group alone; the same induction is used here.
-/

open HahnSeries NNReal Polynomial

universe u

namespace Singularity.Monomialization

namespace KuhlmannBase

open Charts Charts.CorankOnePoint

section Tail

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- The term `u^{j+1} a_{j+1}` of `w` has its exponents in `(j, ∞)`, since those of `a_{j+1}` lie in `(-1, 0)`. -/
theorem lt_of_coeff_wFamily_ne_zero {j : ℕ} {g : ℝ} (h : (wFamily k p j).coeff g ≠ 0) :
    (j : ℝ) < g := by
  have hg : g ∈ (single ((j : ℝ) + 1) (1 : k) * kuhlmannA k p (j + 1)).support :=
    (mem_support _ _).2 h
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_mul_subset hg)
  obtain rfl := Set.mem_singleton_iff.1 (support_single_subset ha)
  obtain ⟨m, hm, rfl⟩ := support_kuhlmannA _ hb
  have h1 := kExp_strictMono (p := p) (show 0 < m by have := Set.mem_Ici.1 hm; omega)
  rw [kExp_zero] at h1
  linarith

/-- `w - ∑_{j < n} u^{j+1} a_{j+1}` has no terms at the exponents `g ≤ n`. -/
theorem coeff_kuhlmannW_sub_sum {n : ℕ} {g : ℝ} (hg : g ≤ n) :
    (kuhlmannW k p - ∑ j ∈ Finset.range n, wFamily k p j).coeff g = 0 := by
  have hs : {j | (wFamily k p j).coeff g ≠ 0} ⊆ (Finset.range n : Set ℕ) := fun j hj => by
    rw [Finset.coe_range, Set.mem_Iio]
    exact_mod_cast (lt_of_coeff_wFamily_ne_zero hj).trans_le hg
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, kuhlmannW,
    SummableFamily.coeff_hsum_eq_sum_of_subset hs, sub_self]

variable (k p) in
/-- The remainder `r_n = u^{-n} (w - ∑_{j < n} u^{j+1} a_{j+1})`. -/
noncomputable def kuhlmannR (n : ℕ) : HahnSeries ℝ k :=
  single (-(n : ℝ)) 1 * (kuhlmannW k p - ∑ j ∈ Finset.range n, wFamily k p j)

/-- `r_0 = w`. -/
theorem kuhlmannR_zero : kuhlmannR k p 0 = kuhlmannW k p := by
  simp [kuhlmannR]

/-- `r_{n+1} = u^{-1} r_n - a_{n+1}`. -/
theorem kuhlmannR_succ (n : ℕ) :
    kuhlmannR k p (n + 1) = single (-1 : ℝ) 1 * kuhlmannR k p n - kuhlmannA k p (n + 1) := by
  have h1 : single (-((n + 1 : ℕ) : ℝ)) (1 : k) = single (-1 : ℝ) 1 * single (-(n : ℝ)) 1 := by
    rw [single_mul_single, one_mul,
      show (-1 : ℝ) + -(n : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring]
  have h2 : single (-1 : ℝ) (1 : k) * single (-(n : ℝ)) 1 * single ((n : ℝ) + 1) 1 = 1 := by
    rw [single_mul_single, single_mul_single, one_mul, one_mul,
      show (-1 : ℝ) + -(n : ℝ) + ((n : ℝ) + 1) = 0 by ring, single_zero_one]
  have h3 : wFamily k p n = single ((n : ℝ) + 1) 1 * kuhlmannA k p (n + 1) := rfl
  unfold kuhlmannR
  rw [Finset.sum_range_succ, h3, h1]
  linear_combination (-kuhlmannA k p (n + 1)) * h2

/-- `|r_n| < 1`: the terms of `w - ∑_{j < n} u^{j+1} a_{j+1}` sit at exponents `> n`. -/
theorem absVal_kuhlmannR_lt_one (n : ℕ) : absVal (kuhlmannR k p n) < 1 := by
  set D := kuhlmannW k p - ∑ j ∈ Finset.range n, wFamily k p j with hD
  by_cases hD0 : D = 0
  · rw [kuhlmannR, ← hD, hD0, mul_zero, map_zero]
    exact zero_lt_one
  refine absVal_lt_one_of_order_pos ?_
  have hlt : (n : ℝ) < D.order :=
    not_le.1 fun h => mt coeff_order_eq_zero.1 hD0 (coeff_kuhlmannW_sub_sum h)
  rw [kuhlmannR, ← hD, HahnSeries.order_mul (single_ne_zero one_ne_zero) hD0,
    HahnSeries.order_single one_ne_zero]
  linarith

end Tail

section Fields

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

omit [Algebra k κ] in
/-- Applying a field embedding to the coefficients keeps the order. -/
theorem order_mapCoeff (ι : k →+* κ) {f : HahnSeries ℝ k} (hf : f ≠ 0) :
    (mapCoeff ι f).order = f.order := by
  have hf' : mapCoeff ι f ≠ 0 := (_root_.map_ne_zero _).2 hf
  have h := orderTop_mapCoeff ι f
  rw [← order_eq_orderTop_of_ne_zero hf', ← order_eq_orderTop_of_ne_zero hf] at h
  exact WithTop.coe_injective h

/-- The value group of `k(u)` lies in `ℤ`, since `k(u)` consists of Laurent series in `u`. -/
theorem exists_intCast_of_mem_valueGroup_adjoin_x {γ : ℝ}
    (hγ : γ ∈ valueGroup (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)})) :
    ∃ n : ℤ, γ = n := by
  obtain ⟨f, hf, hf0, rfl⟩ := mem_valueGroup.1 hγ
  obtain ⟨a, rfl⟩ := exists_embed_eq_of_mem_adjoin_x hf
  have h : ∀ r ∈ (CorankOne.embed κ a).support, ∃ n : ℤ, r * ((1 : ℕ) : ℝ) = n :=
    CorankOne.embed_mem_lattice a 1
  obtain ⟨n, hn⟩ := h _ ((mem_support _ _).2 (mt coeff_order_eq_zero.1 hf0))
  exact ⟨n, by simpa using hn⟩

variable [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- `u^{-1} ∈ E_0`. -/
theorem mapCoeff_single_neg_one_mem :
    mapCoeff (algebraMap k κ) (single (-1 : ℝ) (1 : k)) ∈ kuhlmannBase k κ p := by
  have h : mapCoeff (algebraMap k κ) (single (-1 : ℝ) (1 : k)) =
      (mapCoeff (algebraMap k κ) (single (1 : ℝ) (1 : k)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, single_mul_single, one_mul, neg_add_cancel, single_zero_one, map_one]
  rw [h]
  exact (kuhlmannBase k κ p).inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))

/-- The residue field of `E_0` is `k`: the series of `E_0 ⊆ H` have their coefficients in `k`. -/
theorem residueField_kuhlmannBase : residueField (kuhlmannBase k κ p) = ⊥ := by
  refine le_bot_iff.1 fun x hx => ?_
  have hx' : x ∈ residueSet (kuhlmannBase k κ p) := hx
  obtain ⟨f, ⟨hf, -⟩, rfl⟩ := hx'
  by_cases h0 : f.coeff 0 = 0
  · rw [show residue f = 0 from h0]
    exact zero_mem _
  · obtain ⟨a, ha⟩ := (mem_kuhlmannH_iff.1
      (mem_kuhlmannField_iff.1 (kuhlmannBase_le_kuhlmannField hf)) 0 h0).2
    exact IntermediateField.mem_bot.2 ⟨a, ha⟩

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Krasner's lemma for `a_{n+1}`.** Let `F` be a henselian subfield of `Ω` with `a_n ∈ F`, and let `β ∈ F` with `|β - a_{n+1}| < 1`. Then `a_{n+1} ∈ F`: the other roots `a_{n+1} + i`, `i ∈ 𝔽_p^×`, of `X^p - X + a_n` are at distance `1` from `a_{n+1}`. -/
theorem mapCoeff_kuhlmannA_succ_mem {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : IsHenselianIn absVal F) {n : ℕ}
    (hA : mapCoeff (algebraMap k κ) (kuhlmannA k p n) ∈ F) {β : HahnSeries ℝ κ} (hβ : β ∈ F)
    (hβA : absVal (β - mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1))) < 1) :
    mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1)) ∈ F := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  set α := mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1)) with hα
  set a : F := ⟨-mapCoeff (algebraMap k κ) (kuhlmannA k p n), F.neg_mem hA⟩
  have hev : ∀ x : HahnSeries ℝ κ,
      aeval x (artinSchreierPoly p a) = x ^ p - x - algebraMap F (HahnSeries ℝ κ) a :=
    fun x => by simp [artinSchreierPoly]
  have hroot : aeval α (artinSchreierPoly p a) = 0 := by
    rw [hev, IntermediateField.algebraMap_apply, hα, ← map_pow, ← map_sub,
      kuhlmannA_succ_pow_sub, map_neg]
    exact sub_self _
  have hsep : (artinSchreierPoly p a).Separable := by
    have hd : derivative (artinSchreierPoly p a) = -1 := by
      simp [artinSchreierPoly, derivative_X_pow, CharP.cast_eq_zero]
    rw [Separable, hd]
    exact isCoprime_one_right.neg_right
  refine mem_of_absVal_sub_lt hF le_rfl hβ (hsep.of_dvd (minpoly.dvd F α hroot))
    fun α' hα' hne => ?_
  have hroot' : aeval α' (artinSchreierPoly p a) = 0 := by
    obtain ⟨q, hq⟩ := minpoly.dvd F α hroot
    rw [hq, map_mul, hα', zero_mul]
  rw [hev] at hroot hroot'
  have hc := sub_pow_eq_sub_of_artinSchreier p hroot hroot'
  have hpos : 0 < absVal (α - α') := absVal.pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have h := congrArg absVal hc
  rw [map_pow, ← pow_sub_one_mul hp.out.ne_zero] at h
  have h1 : absVal (α - α') ^ (p - 1) = 1 :=
    mul_right_cancel₀ hpos.ne' (h.trans (one_mul _).symm)
  rw [(pow_eq_one_iff_of_nonneg hpos.le
    (Nat.sub_ne_zero_of_lt hp.out.one_lt)).1 h1]
  exact hβA

/-- `r_n` and `a_n` lie in `E_0^h`, by induction on `n`: `r_0 = w`, `a_0 = -u^{-1}`, and `a_{n+1} ∈ E_0^h` by Krasner's lemma with `β = u^{-1} r_n`, as `|u^{-1} r_n - a_{n+1}| = |r_{n+1}| < 1`; then `r_{n+1} = u^{-1} r_n - a_{n+1} ∈ E_0^h`. -/
theorem kuhlmannR_mem_and_kuhlmannA_mem (n : ℕ) :
    mapCoeff (algebraMap k κ) (kuhlmannR k p n) ∈ henselizationIn (kuhlmannBase k κ p) ∧
      mapCoeff (algebraMap k κ) (kuhlmannA k p n) ∈ henselizationIn (kuhlmannBase k κ p) := by
  have hE := le_henselizationIn (kuhlmannBase k κ p)
  have hv := hE mapCoeff_single_neg_one_mem
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [kuhlmannR_zero]
      exact hE (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
    · rw [kuhlmannA, map_neg]
      exact neg_mem hv
  | succ n ih =>
    have hβ : mapCoeff (algebraMap k κ) (single (-1 : ℝ) (1 : k)) *
        mapCoeff (algebraMap k κ) (kuhlmannR k p n) ∈ henselizationIn (kuhlmannBase k κ p) :=
      mul_mem hv ih.1
    have hdiff : mapCoeff (algebraMap k κ) (single (-1 : ℝ) (1 : k)) *
        mapCoeff (algebraMap k κ) (kuhlmannR k p n) -
          mapCoeff (algebraMap k κ) (kuhlmannA k p (n + 1)) =
        mapCoeff (algebraMap k κ) (kuhlmannR k p (n + 1)) := by
      rw [kuhlmannR_succ, map_sub, map_mul]
    have hA := mapCoeff_kuhlmannA_succ_mem (isHenselianIn_henselizationIn _) ih.2 hβ
      (by rw [hdiff, absVal_mapCoeff]; exact absVal_kuhlmannR_lt_one (n + 1))
    refine ⟨?_, hA⟩
    rw [← hdiff]
    exact sub_mem hβ hA

/-- **Example 16.1.2 of Volume 10, fact 2**, the value group (Volume 9, Example 14.27.3, part 4): let `Ω` be algebraically closed. The value group of `E_0` is `ℤ[1/p]`. It lies in `ℤ[1/p]` as `E_0 ⊆ H`, and it is the value group of `E_0^h`, which contains the series `a_n` of value `-p^{-n}`. -/
theorem valueGroup_kuhlmannBase : valueGroup (kuhlmannBase k κ p) = zInvP p := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨f, hf, hf0, rfl⟩
    exact (order_mem_zInvP_of_mem_kuhlmannH
      (mem_kuhlmannField_iff.1 (kuhlmannBase_le_kuhlmannField hf)) hf0).1
  · rintro _ ⟨m, rfl⟩
    show ((p : ℝ) ^ m)⁻¹ ∈ valueGroup (kuhlmannBase k κ p)
    rw [← valueGroup_henselizationIn]
    have hA0 : kuhlmannA k p m ≠ 0 := kuhlmannA_ne_zero m
    refine neg_mem_iff.1 (mem_valueGroup.2 ⟨_, (kuhlmannR_mem_and_kuhlmannA_mem m).2,
      (_root_.map_ne_zero _).2 hA0, ?_⟩)
    rw [order_mapCoeff _ hA0, order_kuhlmannA]
    rfl

/-- **Example 16.1.2 of Volume 10, fact 2**, the transcendence (Volume 9, Example 14.27.3, part 4): let `Ω` be algebraically closed. The series `w` is transcendental over `k(u)`. If it were algebraic, of degree `d`, every element of `E_0 = k(u)(w)` would have degree at most `d` over `k(u)`. An element of `E_0` of value `p^{-d}` would then have a multiple `m p^{-d}`, `1 ≤ m ≤ d`, in the value group `ℤ` of `k(u)`, which is impossible as `d < p^d`. -/
theorem transcendental_kuhlmannW :
    Transcendental (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)})
      (mapCoeff (algebraMap k κ) (kuhlmannW k p)) := by
  set K := IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}
  set W := mapCoeff (algebraMap k κ) (kuhlmannW k p)
  intro hW
  have hWi : IsIntegral K W := hW.isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K {W}) :=
    IntermediateField.adjoin.finiteDimensional hWi
  set d := Module.finrank K (IntermediateField.adjoin K {W})
  have hle : kuhlmannBase k κ p ≤ (IntermediateField.adjoin K {W}).restrictScalars k := by
    rw [kuhlmannBase_eq k κ p]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (rfl | rfl)
    · exact (IntermediateField.adjoin K {W}).algebraMap_mem
        ⟨_, IntermediateField.subset_adjoin k _ rfl⟩
    · exact IntermediateField.subset_adjoin K _ rfl
  have hγ : ((p : ℝ) ^ d)⁻¹ ∈ valueGroup (kuhlmannBase k κ p) := by
    rw [valueGroup_kuhlmannBase]
    exact AddSubgroup.subset_closure ⟨d, rfl⟩
  obtain ⟨g, hg, hg0, hgo⟩ := mem_valueGroup.1 hγ
  have hgL : g ∈ IntermediateField.adjoin K {W} := hle hg
  have hgi : IsIntegral K g := IntermediateField.isIntegral_iff.1
    (IsIntegral.of_finite K (⟨g, hgL⟩ : IntermediateField.adjoin K {W}))
  have hdeg : (minpoly K g).natDegree ≤ d := by
    have : Module.Free K (IntermediateField.adjoin K {W}) := Module.Free.of_divisionRing _ _
    have h := minpoly.natDegree_le (A := K) (⟨g, hgL⟩ : IntermediateField.adjoin K {W})
    rw [IntermediateField.minpoly_eq] at h
    exact h
  obtain ⟨m, hm0, hmd, hmem⟩ :=
    exists_nsmul_order_mem_valueGroup hg0 (minpoly.ne_zero hgi) (minpoly.aeval K g)
  obtain ⟨n, hn⟩ := exists_intCast_of_mem_valueGroup_adjoin_x hmem
  rw [hgo, nsmul_eq_mul] at hn
  have hpos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hp.out.pos) d
  have hpd : (m : ℝ) < (p : ℝ) ^ d := by
    exact_mod_cast (hmd.trans hdeg).trans_lt (Nat.lt_pow_self hp.out.one_lt)
  have h1 : (0 : ℝ) < n := by
    rw [← hn]
    exact mul_pos (Nat.cast_pos.2 hm0) (inv_pos.2 hpos)
  have h2 : (n : ℝ) < 1 := by
    rw [← hn, ← div_eq_mul_inv, div_lt_one hpos]
    exact hpd
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

/-- **Example 16.1.2 of Volume 10, fact 2** (Volume 9, Example 14.27.3, part 4): let `Ω` be algebraically closed. The series `w` is transcendental over `k(u)`, so `trdeg_k E_0 = 2`; the value group of `E_0` is `ℤ[1/p]` and its residue field is `k`; so `rr(E_0) = 1`, `s(E_0) = 0` and `cork(E_0) = 1`. -/
theorem kuhlmannBaseInvariants : KuhlmannBaseInvariants k κ p := by
  have hu : mapCoeff (algebraMap k κ) (single (1 : ℝ) (1 : k)) = single 1 1 := by
    ext r
    rw [coeff_mapCoeff]
    by_cases h : r = 1 <;> simp [h]
  have hW : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)))
      (mapCoeff (algebraMap k κ) (kuhlmannW k p)) := by
    rw [Set.range_const]
    exact IntermediateField.transcendental_adjoin_iff.1 transcendental_kuhlmannW
  obtain ⟨hr, hs, hc⟩ :=
    corank_adjoin_pair (kuhlmannH_subset_ratSeries (mapCoeff_kuhlmannW_mem κ)) hW
  rw [← kuhlmannBase_eq k κ p] at hr hs hc
  unfold KuhlmannBaseInvariants
  refine ⟨?_, ?_, valueGroup_kuhlmannBase, residueField_kuhlmannBase, hr, hs, hc⟩
  · rw [hu]
    exact transcendental_kuhlmannW
  · rw [kuhlmannBase_eq k κ p]
    exact trdeg_adjoin_pair transcendental_x hW

end Fields

end KuhlmannBase

end Singularity.Monomialization
