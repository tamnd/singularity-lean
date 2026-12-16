/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankZeroCase
import Singularity.Charts.Proof.FlowFamilyLaw
import Singularity.Charts.Ascent
import Singularity.Flows.Terminal.Ranks

/-!
# The corank drops under a push past the radius

The proof of Statement C (Volume 10, Chapter 21) needs, in Section 21.3, Part 6, that a formal flow which is not tight at its radius can be used to push the field to one of smaller corank (item SC-drop of the plan of #1435). Let `α` be a formal flow of `L` with a polynomial model `L = k(t, θ)` (`Charts.FormalFlow.HasPolynomialModel`), whose radius `r` is below its cap and which is not tight at `r`. Then there is `c₀ > r` such that for every `c ∈ (r, c₀)` with `-log c` outside the `ℚ`-span of the values of `L`, and every Gauss element `u` of radius `c` over `L`, the push `Q_u : a ↦ Σ_e coeff_e α(a) u^e` extends to a `k`-embedding of `L` with `cork Q_u(L) < cork L`.

**The proof.** On the local ring `O` of `k[t, θ]` the coefficients of `α` stay in `O` (Hensel lifting, `Charts.rescaled_mem_ring_of_adjoin_roots`), so they have size at most `1` and the series `Q_u(a)` converges for `c < 1`. Then `Q_u` is a ring map on `O`, injective since its constant term is `a`, and it extends to `L`, the fraction field of `O`. The radius is the largest `ρ ≤ cap` at which `α` is norm-nonincreasing. Since `α` is not tight at `r`, every coefficient of a fixed finite set of elements of `k[t, θ]` satisfies `|coeff_e α(a)| r^e < |a|` for `e ≥ 1`, and this persists for `c` near `r`. That set contains numerators and denominators of finitely many elements of `L` whose approximations keep the rational rank and the residue transcendence degree (`Charts.exists_finset_ratRank_lt`), so `Q_u(L)` keeps them too. Since `α` is not norm-nonincreasing at `c > r`, some `g ∈ k[t, θ]` has `|Q_u(g)| > |g|`. By the Gauss property the value of `Q_u(g)` is that of a term `coeff_i α(g) u^i` with `i ≥ 1`, so it is a value of `L` plus `i (-log c)`, outside the `ℚ`-span of the values of `L`. The rational rank of `Q_u(L)` goes up by at least `1`, the residue transcendence degree does not go down, and the transcendence degree is unchanged, so the corank drops.

## Main results

* `Charts.FormalFlow.corank_push_lt_of_model`: the corank drop for a formal flow with an explicit polynomial model, with `Q_u` given by the series on the local ring of the model and moving each of its elements by at most `c`.
* `Charts.FormalFlow.corank_push_lt`: the corank drop for a formal flow with a polynomial model.
* `Charts.exists_finset_corank_lt`: finitely many elements of a finitely generated `L` such that every embedding moving each of them by less than its size, with a value outside the `ℚ`-span of the values of `L`, lowers the corank.
* `Charts.corank_lt_of_isMonomialChart`: the corank drops under an embedding that moves each monomial coordinate of a monomial chart by less than its size and each residue coordinate by less than `1`, with a value outside the `ℚ`-span of the values of `L`.
* `Charts.isGaussTuple_div`: dividing a Gauss tuple `(u, s)` of radii `(r, 1, …, 1)` by `u` gives a Gauss tuple of radii `r⁻¹`.
* `Charts.exists_finset_ratRank_lt`: finitely many elements of a finitely generated `L` whose approximations, together with a value outside the `ℚ`-span of the values of `L`, raise the rational rank and keep the residue transcendence degree.

## The choices

The plan asks for `r = hsRadius < 1` and `c ∉ √|L^×|`. Here the hypotheses are `r < cap`, which is the form used by `Charts.CorankZeroTight`, and `-log c` outside the `ℚ`-span of the orders of the nonzero elements of `L`, which is the additive form of `c ∉ √|L^×|`. The embedding is only claimed to exist, without the algebraicity of `L(u)` over `Q_u(L)(u)`, which Statement C does not need at this step.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Topology

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

section Summable

variable {κ : Type*} [Field κ] {a : ℕ → HahnSeries ℝ κ}

/-- If every term of a summable family is smaller than `M > 0`, so is its sum. -/
theorem absVal_hsum_lt {α : Type*} (s : HahnSeries.SummableFamily ℝ κ α) {M : ℝ≥0}
    (hM : 0 < M) (h : ∀ i, absVal (s i) < M) : absVal s.hsum < M := by
  by_cases h0 : s.hsum = 0
  · rwa [h0, map_zero]
  obtain ⟨i, hi⟩ := exists_absVal_hsum_le s h0
  exact hi.trans_lt (h i)

/-- A summable family on `ℕ` whose terms vanish from `N` on sums to its first `N` terms. -/
theorem hsum_eq_sum_range {s : HahnSeries.SummableFamily ℝ κ ℕ} {N : ℕ}
    (h : ∀ e, N ≤ e → s e = 0) : s.hsum = ∑ e ∈ Finset.range N, s e := by
  ext γ
  have hsub : {e | (s e).coeff γ ≠ 0} ⊆ ↑(Finset.range N) := by
    intro e he
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hN
    exact he (by rw [h e (not_lt.1 hN), HahnSeries.coeff_zero])
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hsub, HahnSeries.coeff_sum]

/-- The sum of a sequence tending to `0` is the sum of its first `N` terms plus the sum of the
tail. -/
theorem AbsValTendsToZero.hsum_eq_sum_add (ha : AbsValTendsToZero a) (N : ℕ) :
    ∃ ht : AbsValTendsToZero (fun e => if e < N then 0 else a e),
      ha.family.hsum = ∑ e ∈ Finset.range N, a e + ht.family.hsum := by
  have ht : AbsValTendsToZero (fun e => if e < N then 0 else a e) := by
    intro ε hε
    obtain ⟨M, hM⟩ := ha ε hε
    refine ⟨M, fun e he => ?_⟩
    dsimp only
    split_ifs
    · rwa [map_zero]
    · exact hM e he
  have hh : AbsValTendsToZero (fun e => if e < N then a e else 0) := fun ε hε =>
    ⟨N, fun e he => by simpa only [not_lt.2 he, ↓reduceIte, map_zero] using hε⟩
  have hfam : ha.family = hh.family + ht.family := by
    ext e : 1
    simp only [AbsValTendsToZero.family_apply, HahnSeries.SummableFamily.add_apply]
    split_ifs <;> simp
  refine ⟨ht, ?_⟩
  rw [hfam, HahnSeries.SummableFamily.hsum_add, hsum_eq_sum_range (N := N)]
  · congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [AbsValTendsToZero.family_apply, Finset.mem_range.1 he, ↓reduceIte]
  · intro e he
    simp only [AbsValTendsToZero.family_apply, not_lt.2 he, ↓reduceIte]

end Summable

/-- If `|x' - x| < |x|` and `|y' - y| < |y|`, then `|x'/y' - x/y| < |x/y|`. -/
theorem absVal_div_sub_lt {κ : Type*} [Field κ] {x y x' y' : HahnSeries ℝ κ}
    (hx : absVal (x' - x) < absVal x) (hy : absVal (y' - y) < absVal y) :
    absVal (x' / y' - x / y) < absVal (x / y) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hy'eq : absVal y' = absVal y := absVal_eq_of_absVal_sub_lt hy
  have hy'0 : y' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy'eq
    exact hy0 ((Valuation.zero_iff _).1 hy'eq.symm)
  have hpos : 0 < absVal y := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0)
  have hxpos : 0 < absVal x := zero_le.trans_lt hx
  have key : x' / y' - x / y = ((x' - x) * y - x * (y' - y)) / (y' * y) := by
    rw [div_sub_div _ _ hy'0 hy0]
    congr 1
    ring
  have hnum : absVal ((x' - x) * y - x * (y' - y)) < absVal x * absVal y := by
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact mul_lt_mul_of_pos_right hx hpos
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left hy hxpos
  rw [key, map_div₀, map_div₀, map_mul, hy'eq]
  calc _ < absVal x * absVal y / (absVal y * absVal y) :=
        (div_lt_div_iff_of_pos_right (mul_pos hpos hpos)).2 hnum
    _ = absVal x / absVal y := mul_div_mul_right _ _ hpos.ne'

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- For `u` a Gauss element of radius `c` over `L`, each term of `Σ_{d < N} a_d u^d` with
`a_d ∈ L` is bounded by the sum: `|a_e| c^e ≤ |Σ_{d < N} a_d u^d|`. -/
theorem IsGaussTuple.le_absVal_sum {u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) (a : ℕ → L) {N e : ℕ} (he : e < N) :
    absVal (a e : HahnSeries ℝ κ) * c ^ e ≤
      absVal (∑ d ∈ Finset.range N, (a d : HahnSeries ℝ κ) * u ^ d) := by
  classical
  set P : MvPolynomial (Fin 1) L :=
    ∑ d ∈ Finset.range N, MvPolynomial.monomial (Finsupp.single 0 d) (a d) with hPdef
  have hP : MvPolynomial.aeval (fun _ : Fin 1 => u) P =
      ∑ d ∈ Finset.range N, (a d : HahnSeries ℝ κ) * u ^ d := by
    simp only [hPdef, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_single_index, pow_zero]
    rfl
  have hc : P.coeff (Finsupp.single 0 e) = a e := by
    simp only [hPdef, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro d _ hd
      have h : Finsupp.single (0 : Fin 1) d ≠ Finsupp.single 0 e := fun h =>
        hd (Finsupp.single_injective 0 h)
      simp only [h, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_range.2 he) h
  have h := coeff_mul_le_gaussNorm P (fun _ => c) (Finsupp.single 0 e)
  rw [hc, Finsupp.prod_single_index (by simp)] at h
  rw [← hP, hu P]
  exact h

/-- **Dividing a Gauss tuple by its first entry.** If `(u, s_1, …, s_e)` is a Gauss tuple of radii
`(r, 1, …, 1)` over `F` with `r > 0`, then `(s_1 / u, …, s_e / u)` is a Gauss tuple of radii `r⁻¹`
over `F`. For `P` of total degree at most `N`, `u^N P(s / u)` is the value at `(u, s)` of the
polynomial with the coefficient `P_d` at the exponent `(N - |d|, d)`. -/
theorem isGaussTuple_div {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {u : HahnSeries ℝ κ}
    {s : Fin e → HahnSeries ℝ κ} {r : ℝ≥0} (hr : 0 < r)
    (h : IsGaussTuple F (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s)
      (Fin.cons (α := fun _ => ℝ≥0) r 1)) :
    IsGaussTuple F (fun i => s i / u) fun _ => r⁻¹ := by
  classical
  have hu : absVal u = r := by simpa using h.absVal_eq 0
  have hs (i : Fin e) : absVal (s i) = 1 := by simpa using h.absVal_eq i.succ
  have hu0 : u ≠ 0 := fun h0 => hr.ne' (by rw [← hu, h0, map_zero])
  intro P
  refine le_antisymm (absVal_aeval_le_gaussNorm (fun i => le_of_eq (by
    rw [map_div₀, hs, hu, one_div])) P) (Finset.sup_le fun d hd => ?_)
  set N := P.totalDegree
  have hdeg (d : Fin e →₀ ℕ) (hd : d ∈ P.support) : ∑ i, d i ≤ N := by
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  set H : MvPolynomial (Fin (e + 1)) F := ∑ d ∈ P.support,
    MvPolynomial.monomial (Finsupp.cons (N - ∑ i, d i) d) (P.coeff d) with hH
  have hval : MvPolynomial.aeval (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s) H =
      u ^ N * MvPolynomial.aeval (fun i => s i / u) P := by
    conv_rhs => rw [P.as_sum]
    rw [hH, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hN : u ^ N = u ^ (N - ∑ i, d i) * u ^ (∑ i, d i) := by
      rw [← pow_add, Nat.sub_add_cancel (hdeg d hd)]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod_pow,
      Finsupp.prod_pow, Fin.prod_univ_succ, hN]
    simp only [Fin.cons_zero, Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ, div_pow,
      Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hu' : u ^ (∑ i, d i) ≠ 0 := pow_ne_zero _ hu0
    field_simp
  have hcoeff : H.coeff (Finsupp.cons (N - ∑ i, d i) d) = P.coeff d := by
    rw [hH, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
    · simp [MvPolynomial.coeff_monomial]
    · intro d' _ hd'
      simp only [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun heq => absurd (Finsupp.cons_injective2 heq).2 hd'
    · exact fun h' => absurd hd h'
  have hG := coeff_mul_le_gaussNorm H (Fin.cons (α := fun _ => ℝ≥0) r 1)
    (Finsupp.cons (N - ∑ i, d i) d)
  rw [hcoeff, Finsupp.prod_pow, Fin.prod_univ_succ] at hG
  simp only [Fin.cons_zero, Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ, Pi.one_apply,
    one_pow, Finset.prod_const_one, mul_one] at hG
  have hGH : gaussNorm H (Fin.cons (α := fun _ => ℝ≥0) r 1) =
      absVal (MvPolynomial.aeval (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s) H) := (h H).symm
  have hrN : r ^ N = r ^ (∑ i, d i) * r ^ (N - ∑ i, d i) := by
    rw [← pow_add, Nat.add_sub_of_le (hdeg d hd)]
  rw [hGH, hval, map_mul, map_pow, hu, hrN] at hG
  have h1 : absVal (P.coeff d : HahnSeries ℝ κ) * r ^ (N - ∑ i, d i) ≤
      (r ^ (∑ i, d i) * absVal (MvPolynomial.aeval (fun i => s i / u) P)) *
        r ^ (N - ∑ i, d i) :=
    hG.trans_eq (by ring)
  have h2 := le_of_mul_le_mul_right h1 (pow_pos hr _)
  simp only [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum]
  calc absVal (P.coeff d : HahnSeries ℝ κ) * r⁻¹ ^ (∑ i, d i)
      ≤ (r ^ (∑ i, d i) * absVal (MvPolynomial.aeval (fun i => s i / u) P)) *
          r⁻¹ ^ (∑ i, d i) := by gcongr
    _ = absVal (MvPolynomial.aeval (fun i => s i / u) P) := by
      rw [inv_pow, mul_comm (r ^ _), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]

/-- A variant of `Monomialization.exists_finset_determining_ranks_of_fg`. For `L` finitely
generated over `k` there is a finite set `S` of nonzero elements of `L` such that every subfield
`l` that has, for each `s ∈ S`, an element `t` with `|t - s| < |s|`, and an element `g ≠ 0` whose
value is not in the `ℚ`-span of the values of `L`, has `rr(l) ≥ rr(L) + 1` and `s(l) ≥ s(L)`. -/
theorem exists_finset_ratRank_lt {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG) :
    ∃ S : Finset L, 0 ∉ S ∧ ∀ l : IntermediateField k (HahnSeries ℝ κ),
      (∀ s ∈ S, ∃ t ∈ l, absVal (t - (s : HahnSeries ℝ κ)) < absVal (s : HahnSeries ℝ κ)) →
      ∀ g ∈ l, g ≠ 0 →
        g.order ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} →
        ratRank L + 1 ≤ ratRank l ∧ residueTrdeg L ≤ residueTrdeg l := by
  obtain ⟨hr, hs, -⟩ := ratRank_add_residueTrdeg_le hL
  obtain ⟨B, hBL, hBi, hB⟩ := exists_linearIndependent_ratRank L
  obtain ⟨T, w, hwL, hwi, hT⟩ := exists_algebraicIndependent_residueTrdeg L
  have : Finite B := lt_aleph0_iff_finite.1 (hB ▸ hr)
  have : Finite T := lt_aleph0_iff_finite.1 (hT ▸ hs)
  choose x hxL hx0 hxo using fun γ : B => hBL γ γ.2
  choose W hW hWw using hwL
  have hW0 (t : T) : W t ≠ 0 := fun h => hwi.ne_zero t (by simp [← hWw t, h, residue])
  set S : Set L := Set.range (fun γ => (⟨x γ, hxL γ⟩ : L)) ∪
    Set.range (fun t => (⟨W t, (hW t).1⟩ : L)) with hSdef
  have hSf : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  refine ⟨hSf.toFinset, ?_, fun l hlS g hgl hg0 hgo => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    rintro (⟨γ, hγ⟩ | ⟨t, ht⟩)
    · exact hx0 γ (by simpa using congrArg Subtype.val hγ)
    · exact hW0 t (by simpa using congrArg Subtype.val ht)
  have happrox (s : L) (hs : s ∈ S) :
      ∃ t ∈ l, absVal (t - (s : HahnSeries ℝ κ)) < absVal (s : HahnSeries ℝ κ) :=
    hlS s (hSf.mem_toFinset.2 hs)
  refine ⟨?_, ?_⟩
  · have hBsub : B ⊆ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} := fun γ hγ => hBL γ hγ
    have hgB : g.order ∉ B := fun h => hgo (Submodule.subset_span (hBsub h))
    have hBg : LinearIndependent ℚ ((↑) : ↥(insert g.order B) → ℝ) :=
      LinearIndepOn.id_insert (s := B) hBi fun h => hgo (Submodule.span_mono hBsub h)
    rw [hB, ← Cardinal.mk_insert hgB]
    refine cardinalMk_le_ratRank hBg fun γ hγ => ?_
    rcases hγ with rfl | hγ
    · exact ⟨g, hgl, hg0, rfl⟩
    obtain ⟨t, htl, hlt⟩ := happrox _ (Or.inl ⟨⟨γ, hγ⟩, rfl⟩)
    have hteq : absVal t = absVal (x ⟨γ, hγ⟩) := absVal_eq_of_absVal_sub_lt hlt
    have ht0 : t ≠ 0 := fun h0 => hx0 ⟨γ, hγ⟩ ((Valuation.zero_iff _).1 (by rw [← hteq, h0,
      Valuation.map_zero]))
    exact ⟨t, htl, ht0, (order_eq_of_absVal_eq ht0 (hx0 _) hteq).trans (hxo _)⟩
  · rw [hT]
    refine cardinalMk_le_residueTrdeg hwi fun t => ?_
    obtain ⟨u, hul, hlt⟩ := happrox _ (Or.inr ⟨t, rfl⟩)
    have hlt1 : absVal (u - W t) < 1 := hlt.trans_le (hW t).2
    refine ⟨u, ⟨hul, ?_⟩, (residue_eq_of_absVal_sub_lt_one hlt1).trans (hWw t)⟩
    calc absVal u = absVal (W t + (u - W t)) := by rw [add_sub_cancel]
      _ ≤ max (absVal (W t)) (absVal (u - W t)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (hW t).2 hlt1.le

/-- **The corank drops under an embedding that keeps a monomial chart.** Let `C` be a monomial
chart of `L`, finitely generated over `k`, and `Q` a `k`-embedding of `L` that moves each monomial
coordinate `z_i` by less than `|z_i|` and each residue coordinate `w_l` by less than `1`. If `Q`
sends some `g` to an element whose value is not in the `ℚ`-span of the values of `L`, then
`cork Q(L) < cork L`. The values of `Q(z)` are those of `z`, `ℚ`-independent and `rr(L)` in number,
and together with the value of `Q(g)` they raise the rational rank; the residues of `Q(w)` are those
of `w`, so the residue transcendence degree does not go down. -/
theorem corank_lt_of_isMonomialChart {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG)
    {C : Chart k κ} (hC : IsMonomialChart L C) (Q : L →ₐ[k] HahnSeries ℝ κ)
    (hz : ∀ i (h : C.z i ∈ L), absVal (Q ⟨C.z i, h⟩ - C.z i) < absVal (C.z i))
    (hw : ∀ l (h : C.w l ∈ L), absVal (Q ⟨C.w l, h⟩ - C.w l) < 1)
    (g : L) (hg0 : Q g ≠ 0)
    (hgo : (Q g).order ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x}) :
    corank Q.fieldRange < corank L := by
  have hRL : ∀ f ∈ C.ring, f ∈ L := by
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact div_mem (hC.model.2.1 ha) (hC.model.2.1 hb)
  have hzL (i : Fin C.r) : C.z i ∈ L := hRL _ (hC.z_mem i)
  have hwL (l : Fin C.s) : C.w l ∈ L := hRL _ (hC.w_mem l)
  have hQL (f : L) : Q f ∈ Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
  -- The rational rank goes up by one.
  have hv : LinearIndependent ℚ fun i => (C.z i).order :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hC.order_linearIndependent
  have hBsub : Set.range (fun i => (C.z i).order) ⊆ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨C.z i, hzL i, hC.z_ne_zero i, rfl⟩
  have hgB : (Q g).order ∉ Set.range (fun i => (C.z i).order) := fun h =>
    hgo (Submodule.subset_span (hBsub h))
  have hBg : LinearIndepOn ℚ id (insert (Q g).order (Set.range fun i => (C.z i).order)) :=
    LinearIndepOn.id_insert ((linearIndepOn_id_range_iff hv.injective).2 hv)
      fun h => hgo (Submodule.span_mono hBsub h)
  have hrr : ratRank L + 1 ≤ ratRank Q.fieldRange := by
    rw [← hC.r_eq, ← Cardinal.mk_fin C.r,
      ← Cardinal.mk_range_eq (fun i => (C.z i).order) hv.injective,
      ← Cardinal.mk_insert hgB]
    refine cardinalMk_le_ratRank hBg fun γ hγ => ?_
    rcases hγ with rfl | ⟨i, rfl⟩
    · exact ⟨Q g, hQL g, hg0, rfl⟩
    have heq : absVal (Q ⟨C.z i, hzL i⟩) = absVal (C.z i) :=
      absVal_eq_of_absVal_sub_lt (hz i (hzL i))
    have h0 : Q ⟨C.z i, hzL i⟩ ≠ 0 := fun h0 => hC.z_ne_zero i
      ((Valuation.zero_iff _).1 (by rw [← heq, h0, map_zero]))
    exact ⟨_, hQL _, h0, order_eq_of_absVal_eq h0 (hC.z_ne_zero i) heq⟩
  -- The residue transcendence degree does not go down.
  have hres (l : Fin C.s) : residue (C.w l) ∈ residueSet Q.fieldRange := by
    have hw1 : absVal (C.w l) ≤ 1 :=
      absVal_le_one_of_mem_localRing hC.model.2.2.2 (hC.w_mem l)
    have hlt := hw l (hwL l)
    refine ⟨Q ⟨C.w l, hwL l⟩, ⟨hQL _, ?_⟩, residue_eq_of_absVal_sub_lt_one hlt⟩
    calc absVal (Q ⟨C.w l, hwL l⟩) = absVal (C.w l + (Q ⟨C.w l, hwL l⟩ - C.w l)) := by
          rw [add_sub_cancel]
      _ ≤ max (absVal (C.w l)) (absVal (Q ⟨C.w l, hwL l⟩ - C.w l)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hw1 hlt.le
  have hrt : residueTrdeg L ≤ residueTrdeg Q.fieldRange := by
    rw [← hC.s_eq]
    have hW : AlgebraicIndependent k fun l => (⟨residue (C.w l),
        IntermediateField.subset_adjoin k _ (hres l)⟩ :
          IntermediateField.adjoin k (residueSet Q.fieldRange)) :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin k (residueSet Q.fieldRange)).val
        hC.residue_algebraicIndependent
    have h : (C.s : Cardinal) ≤
        Algebra.trdeg k (IntermediateField.adjoin k (residueSet Q.fieldRange)) := by
      simpa using hW.lift_cardinalMk_le_trdeg
    exact h
  obtain ⟨hr', hs', hle'⟩ := ratRank_add_residueTrdeg_le (fg_fieldRange hL Q)
  obtain ⟨hr0, -, -⟩ := ratRank_add_residueTrdeg_le hL
  have h1 : (ratRank L).toNat + 1 ≤ (ratRank Q.fieldRange).toNat := by
    have := Cardinal.toNat_le_toNat hrr hr'
    rwa [Cardinal.toNat_add hr0 Cardinal.one_lt_aleph0, Cardinal.one_toNat] at this
  have h2 := Cardinal.toNat_le_toNat hrt hs'
  unfold Monomialization.corank
  rw [trdeg_fieldRange Q] at hle' ⊢
  omega

/-- **The corank drops under an embedding that keeps a finite set.** For `L` finitely generated
over `k` there is a finite set `S` of nonzero elements of `L` such that every `k`-embedding
`Q : L → Ω` that moves each `s ∈ S` by less than `|s|`, and sends some `g` to an element whose
value is not in the `ℚ`-span of the values of `L`, has `cork Q(L) < cork L`. -/
theorem exists_finset_corank_lt {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG) :
    ∃ S : Finset L, 0 ∉ S ∧ ∀ Q : L →ₐ[k] HahnSeries ℝ κ,
      (∀ s ∈ S, absVal (Q s - (s : HahnSeries ℝ κ)) < absVal (s : HahnSeries ℝ κ)) →
      ∀ g : L, Q g ≠ 0 →
        (Q g).order ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} →
        corank Q.fieldRange < corank L := by
  obtain ⟨S, hS0, hS⟩ := exists_finset_ratRank_lt hL
  refine ⟨S, hS0, fun Q hQS g hg0 hgo => ?_⟩
  obtain ⟨hrr, hrt⟩ := hS Q.fieldRange (fun s hs => ⟨Q s, AlgHom.mem_fieldRange.2 ⟨s, rfl⟩,
    hQS s hs⟩) (Q g) (AlgHom.mem_fieldRange.2 ⟨g, rfl⟩) hg0 hgo
  obtain ⟨hr', hs', hle'⟩ := ratRank_add_residueTrdeg_le (fg_fieldRange hL Q)
  obtain ⟨hr0, -, -⟩ := ratRank_add_residueTrdeg_le hL
  have h1 : (ratRank L).toNat + 1 ≤ (ratRank Q.fieldRange).toNat := by
    have := Cardinal.toNat_le_toNat hrr hr'
    rwa [Cardinal.toNat_add hr0 Cardinal.one_lt_aleph0, Cardinal.one_toNat] at this
  have h2 := Cardinal.toNat_le_toNat hrt hs'
  unfold Monomialization.corank
  rw [trdeg_fieldRange Q] at hle' ⊢
  omega

namespace FormalFlow

variable (F : FormalFlow L)

/-- Realization is additive at `b` when the three series converge. -/
theorem realize_add_of {b : HahnSeries ℝ κ} {f g : L} (hf : AbsValTendsToZero (F.realizeTerm b f))
    (hg : AbsValTendsToZero (F.realizeTerm b g))
    (hfg : AbsValTendsToZero (F.realizeTerm b (f + g))) :
    F.realize b (f + g) = F.realize b f + F.realize b g := by
  rw [realize_eq hf, realize_eq hg, realize_eq hfg, ← HahnSeries.SummableFamily.hsum_add]
  congr 1
  ext e : 1
  simp only [AbsValTendsToZero.family_apply, HahnSeries.SummableFamily.add_apply, realizeTerm,
    map_add, AddMemClass.coe_add, add_mul]

/-- Realization is multiplicative at `b` when the three series converge. -/
theorem realize_mul_of {b : HahnSeries ℝ κ} {f g : L} (hf : AbsValTendsToZero (F.realizeTerm b f))
    (hg : AbsValTendsToZero (F.realizeTerm b g))
    (hfg : AbsValTendsToZero (F.realizeTerm b (f * g))) :
    F.realize b (f * g) = F.realize b f * F.realize b g := by
  rw [realize_eq hf, realize_eq hg, realize_eq hfg, ← HahnSeries.SummableFamily.hsum_mul]
  refine hsum_eq_of_antidiagonal _ _ fun e => ?_
  rw [AbsValTendsToZero.family_apply, F.realizeTerm_mul]
  rfl

/-- If `|b| ≤ c < 1` and the coefficients of `α(f)` lie in the unit ball, the terms of the
realization of `f` at `b` tend to `0`. -/
theorem absValTendsToZero_realizeTerm_of_le_one {b : HahnSeries ℝ κ} {c : ℝ≥0}
    (hb : absVal b ≤ c) (hc : c < 1) {f : L}
    (hf : ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) ≤ 1) :
    AbsValTendsToZero (F.realizeTerm b f) := by
  refine absValTendsToZero_of_le (C := 1) hc fun e => ?_
  rw [realizeTerm, map_mul, map_pow, one_mul]
  exact (mul_le_mul_of_nonneg_right (hf e) zero_le).trans
    (by rw [one_mul]; exact pow_le_pow_left₀ zero_le hb e)

variable {F}

/-- At a Gauss element `u` of radius `c` over `L`, each term of a convergent realization is
bounded by the realization: `|coeff_e α(f) u^e| ≤ |Q_u(f)|`. -/
theorem absVal_realizeTerm_le_realize {u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) {f : L}
    (hf : AbsValTendsToZero (F.realizeTerm u f)) (e : ℕ) :
    absVal (F.realizeTerm u f e) ≤ absVal (F.realize u f) := by
  have huc : absVal u = c := hu.absVal_eq 0
  rcases eq_or_ne (absVal (F.realizeTerm u f e)) 0 with h0 | h0
  · rw [h0]
    exact zero_le
  have hpos := pos_iff_ne_zero.2 h0
  obtain ⟨N₀, hN₀⟩ := hf _ hpos
  obtain ⟨ht, hsplit⟩ := hf.hsum_eq_sum_add (max N₀ (e + 1))
  have htail : absVal ht.family.hsum < absVal (F.realizeTerm u f e) := by
    refine absVal_hsum_lt _ hpos fun d => ?_
    simp only [AbsValTendsToZero.family_apply]
    split_ifs with hd
    · rwa [map_zero]
    · exact hN₀ d (le_of_max_le_left (not_lt.1 hd))
  have hhead : absVal (F.realizeTerm u f e) ≤
      absVal (∑ d ∈ Finset.range (max N₀ (e + 1)), F.realizeTerm u f d) := by
    rw [realizeTerm, map_mul, map_pow, huc]
    exact hu.le_absVal_sum (fun d => PowerSeries.coeff d (F.toAlgHom f))
      (lt_max_of_lt_right (Nat.lt_succ_self e))
  rw [realize_eq hf, hsplit, Valuation.map_add_eq_of_lt_left _ (htail.trans_le hhead)]
  exact hhead

/-- At a Gauss element, a nonzero convergent realization has the absolute value of one of its
terms. -/
theorem exists_absVal_realize_eq {u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) {f : L}
    (hf : AbsValTendsToZero (F.realizeTerm u f)) (h0 : F.realize u f ≠ 0) :
    ∃ i, absVal (F.realize u f) = absVal (F.realizeTerm u f i) := by
  rw [realize_eq hf] at h0
  obtain ⟨i, hi⟩ := exists_absVal_hsum_le hf.family h0
  refine ⟨i, le_antisymm ?_ (absVal_realizeTerm_le_realize hu hf i)⟩
  rwa [realize_eq hf]

/-- A flow that is not tight at its radius satisfies the strict inequalities there:
`|coeff_e α(f)| r^e < |f|` for `f ≠ 0` and `e ≥ 1`. -/
theorem absVal_coeff_mul_radius_lt (ht : ¬ IsTightAt L F.toAlgHom F.radius) {f : L} (hf : f ≠ 0)
    {e : ℕ} (he : 1 ≤ e) :
    absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * F.radius ^ e <
      absVal (f : HahnSeries ℝ κ) :=
  lt_of_le_of_ne (F.absVal_coeff_mul_le F.isNormNonincreasingAt_radius f e) fun h =>
    ht ⟨F.isNormNonincreasingAt_radius, f, hf, e, he, by simpa [seriesCoeff, ofAmbient_coe] using h⟩

section Model

variable (F) {D : ℕ} {t : Fin D → HahnSeries ℝ κ} {θ : HahnSeries ℝ κ}

/-- The polynomial model keeps its local ring: if `L = k(t, θ)`, `θ` is a root of a polynomial
over `k[t]` whose derivative at `θ` has absolute value `1`, and the coefficients of each `α(t_i)`
lie in the local ring `O` of `k[t, θ]`, then so do the coefficients of `α(f)` for every
`f ∈ O`. This is Hensel's lemma, `Charts.rescaled_mem_ring_of_adjoin_roots`. -/
theorem seriesCoeff_mem_localRing {P : Polynomial (MvPolynomial (Fin D) k)}
    (hL : L = IntermediateField.adjoin k (insert θ (Set.range t)))
    (hP : P.eval₂ (MvPolynomial.aeval t).toRingHom θ = 0)
    (hP' : absVal (P.derivative.eval₂ (MvPolynomial.aeval t).toRingHom θ) = 1)
    (htα : ∀ i e, seriesCoeff L F.toAlgHom e (t i) ∈
      localRing (Algebra.adjoin k (insert θ (Set.range t))))
    {f : L} (hf : (f : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))))
    (e : ℕ) :
    seriesCoeff L F.toAlgHom e f ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) := by
  set A := Algebra.adjoin k (insert θ (Set.range t)) with hA
  let C : Chart k κ := ⟨A, 0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  have hAL : (A : Set (HahnSeries ℝ κ)) ⊆ L := by
    have : A ≤ L.toSubalgebra :=
      Algebra.adjoin_le (by rw [hL]; exact IntermediateField.subset_adjoin k _)
    exact this
  have hsub : Algebra.adjoin k (Set.range t) ≤ A := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hcoeff : ∀ (Q : Polynomial (MvPolynomial (Fin D) k)) i,
      (Q.map (MvPolynomial.aeval t).toRingHom).coeff i ∈ Algebra.adjoin k (Set.range t) := by
    intro Q i
    rw [Polynomial.coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  have heval : ∀ Q : Polynomial (MvPolynomial (Fin D) k),
      (Q.map (MvPolynomial.aeval t).toRingHom).eval θ ∈ A := by
    intro Q
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hsub (hcoeff Q i))
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
  have h := rescaled_mem_ring_of_adjoin_roots (α := F.toAlgHom.toRingHom) (v := 1) (C := C)
    (fun f => F.constantCoeff_eq f) (fun c => by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, PowerSeries.algebraMap_apply])
    hAL (S := Set.range t)
    (Θ := {θ}) (by rw [Set.union_singleton]) ?_ ?_ hf e
  · simp only [OneMemClass.coe_one, one_pow, one_mul] at h
    exact h
  · rintro _ ⟨i, rfl⟩ e
    show _ ∈ localRing A
    simpa using htα i e
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    refine ⟨P.map (MvPolynomial.aeval t).toRingHom, hcoeff P, by rwa [Polynomial.eval_map], ?_⟩
    have hd : (P.map (MvPolynomial.aeval t).toRingHom).derivative.eval θ =
        P.derivative.eval₂ (MvPolynomial.aeval t).toRingHom θ := by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
    have hmem : (P.map (MvPolynomial.aeval t).toRingHom).derivative.eval θ ∈ C.ring := by
      rw [Polynomial.derivative_map]
      exact mem_localRing_of_mem (heval _)
    have h1 : absVal ((P.map (MvPolynomial.aeval t).toRingHom).derivative.eval θ) = 1 := by
      rw [hd, hP']
    exact ⟨hmem, fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1,
      inv_mem_localRing hmem h1⟩

/-- If the flow is not norm-nonincreasing at `c`, some element `g` of `k[t, θ]` witnesses it:
`|g| < |coeff_m α(g)| c^m` for some `m`. Every element of `L = k(t, θ)` is a quotient of two
elements of `k[t, θ]`, and the bound passes to quotients
(`HasseSchmidtMap.coeff_mul_pow_le_of_mul_eq`). -/
theorem exists_lt_of_not_isNormNonincreasingAt
    (hL : L = IntermediateField.adjoin k (insert θ (Set.range t))) {c : ℝ≥0}
    (hc : ¬ IsNormNonincreasingAt L F.toAlgHom c) :
    ∃ g : L, (g : HahnSeries ℝ κ) ∈ Algebra.adjoin k (insert θ (Set.range t)) ∧ ∃ m : ℕ,
      absVal (g : HahnSeries ℝ κ) <
        absVal ((PowerSeries.coeff m (F.toAlgHom g) : L) : HahnSeries ℝ κ) * c ^ m := by
  by_contra! h
  refine hc ((F.isIsometricAt_iff c).1 fun f m => ?_)
  have hf : (f : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k (insert θ (Set.range t)) :=
    hL ▸ f.2
  have hAL : ∀ a ∈ Algebra.adjoin k (insert θ (Set.range t)), a ∈ L := by
    have : Algebra.adjoin k (insert θ (Set.range t)) ≤ L.toSubalgebra :=
      Algebra.adjoin_le (by rw [hL]; exact IntermediateField.subset_adjoin k _)
    exact fun a ha => this ha
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := exists_div_of_mem_adjoin hf
  refine HasseSchmidtMap.coeff_mul_pow_le_of_mul_eq F.toHasseSchmidtMap (a := ⟨a, hAL a ha⟩)
    (b := ⟨b, hAL b hb⟩)
    (fun h0 => hb0 (congrArg Subtype.val h0)) ?_ (fun m => h _ ha m) (fun m => h _ hb m) m
  apply Subtype.ext
  change b * (f : HahnSeries ℝ κ) = a
  rw [hab, mul_div_cancel₀ _ hb0]

/-- **The corank drops under a push past the radius** (Volume 10, Section 21.3, Part 6, item 6),
with the polynomial model given explicitly. Let `α` be a formal flow of `L = k(t, θ)` as in
`Charts.FormalFlow.HasPolynomialModel`, with radius `r` below its cap and not tight at `r`.
There is `c₀ > r` such that for every `c ∈ (r, c₀)` with `-log c` outside the `ℚ`-span of the
values of `L`, and every Gauss element `u` of radius `c` over `L`, there is a `k`-embedding
`Q : L → Ω` with `cork Q(L) < cork L`. On the local ring `O` of `k[t, θ]`, `Q` is the
realization `Q_u(a) = Σ_e coeff_e α(a) u^e`, and it moves each `a ∈ O` by at most `c`. -/
theorem corank_push_lt_of_model {P : Polynomial (MvPolynomial (Fin D) k)}
    (hL : L = IntermediateField.adjoin k (insert θ (Set.range t)))
    (ht1 : ∀ i, absVal (t i) ≤ 1) (hθ1 : absVal θ ≤ 1)
    (hP : P.eval₂ (MvPolynomial.aeval t).toRingHom θ = 0)
    (hP' : absVal (P.derivative.eval₂ (MvPolynomial.aeval t).toRingHom θ) = 1)
    (htα : ∀ i e, seriesCoeff L F.toAlgHom e (t i) ∈
      localRing (Algebra.adjoin k (insert θ (Set.range t))))
    (hr : F.radius < F.cap) (ht : ¬ IsTightAt L F.toAlgHom F.radius) :
    ∃ c₀ : ℝ≥0, F.radius < c₀ ∧ ∀ c : ℝ≥0, F.radius < c → c < c₀ →
      -Real.log c ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} →
      ∀ u : HahnSeries ℝ κ, IsGaussTuple L (fun _ : Fin 1 => u) (fun _ => c) →
        ∃ Q : L →ₐ[k] HahnSeries ℝ κ, corank Q.fieldRange < corank L ∧
          ∀ a : L,
            (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t))) →
            Q a = F.realize u a ∧ absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c := by
  classical
  set A := Algebra.adjoin k (insert θ (Set.range t)) with hA
  have hAL : ∀ a ∈ A, a ∈ L := by
    have : A ≤ L.toSubalgebra :=
      Algebra.adjoin_le (by rw [hL]; exact IntermediateField.subset_adjoin k _)
    exact fun a ha => this ha
  have hFG : L.FG :=
    ⟨((Set.finite_range t).insert θ).toFinset, by rw [Set.Finite.coe_toFinset, hL]⟩
  have hA1 : ∀ a ∈ A, absVal a ≤ 1 := fun a ha => absVal_le_one_of_mem_adjoin (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [hθ1, ht1 i]) ha
  have hbdd : ∀ f : L, (f : HahnSeries ℝ κ) ∈ localRing A → ∀ e,
      absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) ≤ 1 := fun f hf e => by
    have := absVal_le_one_of_mem_localRing hA1 (F.seriesCoeff_mem_localRing hL hP hP' htα hf e)
    simpa only [seriesCoeff, ofAmbient_coe] using this
  obtain ⟨S, hS0, hS⟩ := exists_finset_corank_lt hFG
  have hfrac : ∀ s : L, ∃ a b : L, (a : HahnSeries ℝ κ) ∈ A ∧ (b : HahnSeries ℝ κ) ∈ A ∧
      b ≠ 0 ∧ s = a / b := by
    intro s
    have hs : (s : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k (insert θ (Set.range t)) :=
      hL ▸ s.2
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := exists_div_of_mem_adjoin hs
    refine ⟨⟨a, hAL a ha⟩, ⟨b, hAL b hb⟩, ha, hb, fun h => hb0 (congrArg Subtype.val h),
      Subtype.ext ?_⟩
    simpa using hab
  choose na nb hna hnb hnb0 hnab using hfrac
  set G : Finset L := S.image na ∪ S.image nb with hGdef
  have hG : ∀ a ∈ G, a ≠ 0 ∧ (a : HahnSeries ℝ κ) ∈ A := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h <;> obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    · refine ⟨fun h0 => hS0 ?_, hna s⟩
      have : s = 0 := by rw [hnab s, h0, zero_div]
      exact this ▸ hs
    · exact ⟨hnb0 s, hnb s⟩
  have hpos : ∀ a ∈ G, 0 < absVal (a : HahnSeries ℝ κ) := fun a ha =>
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (by simpa using (hG a ha).1))
  have hE : ∀ a ∈ G, ∃ E : ℕ, F.cap ^ E < absVal (a : HahnSeries ℝ κ) := fun a ha =>
    NNReal.exists_pow_lt_of_lt_one (hpos a ha) F.cap_lt_one
  choose! E hE using hE
  have hev : ∀ᶠ c in 𝓝 F.radius, c < F.cap ∧ ∀ a ∈ G, ∀ e ∈ Finset.range (G.sup E), 1 ≤ e →
      absVal ((PowerSeries.coeff e (F.toAlgHom a) : L) : HahnSeries ℝ κ) * c ^ e <
        absVal (a : HahnSeries ℝ κ) := by
    refine (eventually_lt_nhds hr).and ?_
    rw [Filter.eventually_all_finset]
    intro a ha
    rw [Filter.eventually_all_finset]
    intro e _
    by_cases he : 1 ≤ e
    · have hcont : Continuous fun c : ℝ≥0 =>
          absVal ((PowerSeries.coeff e (F.toAlgHom a) : L) : HahnSeries ℝ κ) * c ^ e :=
        continuous_const.mul (continuous_pow e)
      exact ((hcont.tendsto _).eventually_lt_const
        (absVal_coeff_mul_radius_lt ht (hG a ha).1 he)).mono fun c hc _ => hc
    · exact Filter.Eventually.of_forall fun c h => absurd h he
  obtain ⟨c₀, hrc₀, hc₀⟩ := exists_Ico_subset_of_mem_nhds hev ⟨F.cap, hr⟩
  refine ⟨c₀, hrc₀, fun c hrc hcc₀ hlog u hu => ?_⟩
  obtain ⟨hccap, hcG⟩ := hc₀ ⟨hrc.le, hcc₀⟩
  have hc1 : c < 1 := hccap.trans F.cap_lt_one
  have huc : absVal u = c := hu.absVal_eq 0
  have hc0 : 0 < c := zero_le.trans_lt hrc
  have hu0 : u ≠ 0 := fun h => by
    rw [h, map_zero] at huc
    exact hc0.ne huc
  have hconv : ∀ f : L, (f : HahnSeries ℝ κ) ∈ localRing A →
      AbsValTendsToZero (F.realizeTerm u f) := fun f hf =>
    F.absValTendsToZero_realizeTerm_of_le_one huc.le hc1 (hbdd f hf)
  -- The realization on the local ring, and its extension to `L`.
  let O : Subalgebra k L := (localRing A).comap L.val
  let Q₀ : O →ₐ[k] HahnSeries ℝ κ :=
    { toFun := fun x => F.realize u x
      map_one' := F.realize_one u
      map_mul' := fun x y => F.realize_mul_of (hconv _ x.2) (hconv _ y.2) (hconv _ (x * y).2)
      map_zero' := F.realize_zero u
      map_add' := fun x y => F.realize_add_of (hconv _ x.2) (hconv _ y.2) (hconv _ (x + y).2)
      commutes' := fun c => F.realize_algebraMap u c }
  have hQ₀ : Function.Injective Q₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := absVal_realizeTerm_le_realize hu (hconv _ x.2) 0
    rw [realizeTerm_zero] at h
    change F.realize u x = 0 at hx
    rw [hx, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h
    exact Subtype.ext (Subtype.ext h)
  have : IsFractionRing O L := IsFractionRing.of_field (R := O) (K := L) fun z =>
    ⟨⟨na z, mem_localRing_of_mem (hna z)⟩, ⟨nb z, mem_localRing_of_mem (hnb z)⟩, hnab z⟩
  let Q : L →ₐ[k] HahnSeries ℝ κ := IsFractionRing.liftAlgHom (K := L) hQ₀
  have hQO : ∀ f : L, (f : HahnSeries ℝ κ) ∈ localRing A → Q f = F.realize u f :=
    fun f hf => IsFractionRing.lift_algebraMap hQ₀ (⟨f, hf⟩ : O)
  have hsubO : ∀ f : L, (hf : (f : HahnSeries ℝ κ) ∈ localRing A) →
      F.realize u f - f = ((hconv f hf).family -
        HahnSeries.SummableFamily.single 0 (f : HahnSeries ℝ κ)).hsum := fun f hf => by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single,
      realize_eq (hconv f hf)]
  -- The elements of `G` move by less than their size.
  have hGclose : ∀ a ∈ G, absVal (Q a - (a : HahnSeries ℝ κ)) < absVal (a : HahnSeries ℝ κ) := by
    intro a ha
    have haO := mem_localRing_of_mem (hG a ha).2
    rw [hQO a haO, hsubO a haO]
    refine absVal_hsum_lt _ (hpos a ha) fun e => ?_
    rw [HahnSeries.SummableFamily.sub_apply, AbsValTendsToZero.family_apply,
      HahnSeries.SummableFamily.single_toFun]
    rcases eq_or_ne e 0 with rfl | he
    · rw [Pi.single_eq_same, realizeTerm_zero, sub_self, map_zero]
      exact hpos a ha
    · rw [Pi.single_eq_of_ne he, sub_zero, realizeTerm, map_mul, map_pow, huc]
      by_cases heE : e < G.sup E
      · exact hcG a ha e (Finset.mem_range.2 heE) (Nat.one_le_iff_ne_zero.2 he)
      · calc _ ≤ 1 * c ^ e := mul_le_mul_of_nonneg_right (hbdd a haO e) zero_le
          _ ≤ F.cap ^ E a := by
            rw [one_mul]
            exact (pow_le_pow_left₀ zero_le hccap.le e).trans (pow_le_pow_of_le_one zero_le
              F.cap_lt_one.le ((Finset.le_sup ha).trans (not_lt.1 heE)))
          _ < _ := hE a ha
  have hSclose : ∀ s ∈ S, absVal (Q s - (s : HahnSeries ℝ κ)) < absVal (s : HahnSeries ℝ κ) := by
    intro s hs
    have h1 := hGclose (na s) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
    have h2 := hGclose (nb s) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
    have hQs : Q s = Q (na s) / Q (nb s) := by rw [← map_div₀, ← hnab s]
    have hs' : (s : HahnSeries ℝ κ) = (na s : HahnSeries ℝ κ) / (nb s : HahnSeries ℝ κ) := by
      rw [← IntermediateField.coe_div, ← hnab s]
    rw [hQs, hs']
    exact absVal_div_sub_lt h1 h2
  -- The witness: an element of `k[t, θ]` whose image has a value outside the span.
  have hnot : ¬ IsNormNonincreasingAt L F.toAlgHom c := fun h =>
    (not_le.2 hrc) ((F.isNormNonincreasingAt_iff hccap.le).1 h)
  obtain ⟨g, hgA, m, hm⟩ := F.exists_lt_of_not_isNormNonincreasingAt hL hnot
  have hgO := mem_localRing_of_mem hgA
  have hfg := hconv g hgO
  have hreal : absVal (g : HahnSeries ℝ κ) < absVal (Q g) := by
    rw [hQO g hgO]
    refine lt_of_lt_of_le ?_ (absVal_realizeTerm_le_realize hu hfg m)
    rwa [realizeTerm, map_mul, map_pow, huc]
  have hQg0 : Q g ≠ 0 := fun h => by
    rw [h, map_zero] at hreal
    exact not_lt_zero hreal
  obtain ⟨i, hi⟩ := exists_absVal_realize_eq hu hfg (by rwa [← hQO g hgO])
  rw [← hQO g hgO] at hi
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [realizeTerm_zero] at hi
    exact hreal.ne' hi
  have hT0 : F.realizeTerm u g i ≠ 0 := fun h =>
    hQg0 ((Valuation.zero_iff _).1 (by rw [hi, h, map_zero]))
  have hcoef0 : ((PowerSeries.coeff i (F.toAlgHom g) : L) : HahnSeries ℝ κ) ≠ 0 :=
    left_ne_zero_of_mul hT0
  have huord : u.order = -Real.log c := by
    have h := absVal_of_ne_zero hu0
    rw [huc] at h
    have h' : (c : ℝ) = Real.exp (-u.order) := by
      rw [h, Real.coe_toNNReal _ (Real.exp_pos _).le]
    rw [h', Real.log_exp, neg_neg]
  have hord : (Q g).order = ((PowerSeries.coeff i (F.toAlgHom g) : L) : HahnSeries ℝ κ).order +
      (i : ℚ) • (-Real.log c) := by
    rw [order_eq_of_absVal_eq hQg0 hT0 hi, realizeTerm,
      HahnSeries.order_mul hcoef0 (pow_ne_zero _ hu0), HahnSeries.order_pow, huord,
      Nat.cast_smul_eq_nsmul ℚ]
  have hgo : (Q g).order ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} := by
    intro hmem
    apply hlog
    have h1 : ((PowerSeries.coeff i (F.toAlgHom g) : L) : HahnSeries ℝ κ).order ∈
        Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} :=
      Submodule.subset_span ⟨_, (PowerSeries.coeff i (F.toAlgHom g)).2, hcoef0, rfl⟩
    have h2 := Submodule.sub_mem _ hmem h1
    rw [hord, add_sub_cancel_left] at h2
    have h3 := Submodule.smul_mem _ ((i : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hi0), one_smul] at h3
  -- The count.
  refine ⟨Q, hS Q hSclose g hQg0 hgo, fun a ha => ⟨hQO a ha, ?_⟩⟩
  rw [hQO a ha, hsubO a ha]
  refine absVal_hsum_le _ fun e => ?_
  rw [HahnSeries.SummableFamily.sub_apply, AbsValTendsToZero.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he
  · rw [Pi.single_eq_same, realizeTerm_zero, sub_self, map_zero]
    exact zero_le
  · rw [Pi.single_eq_of_ne he, sub_zero, realizeTerm, map_mul, map_pow, huc]
    calc _ ≤ 1 * c ^ e := mul_le_mul_of_nonneg_right (hbdd a ha e) zero_le
      _ ≤ c := by
        rw [one_mul]
        exact pow_le_of_le_one zero_le hc1.le he

end Model

/-- **The corank drops under a push past the radius** (Volume 10, Section 21.3, Part 6, item 6).
Let `α` be a formal flow of `L` with a polynomial model, whose radius `r` is below its cap and
which is not tight at `r`. There is `c₀ > r` such that for every `c ∈ (r, c₀)` with `-log c`
outside the `ℚ`-span of the values of `L`, and every Gauss element `u` of radius `c` over `L`,
some `k`-embedding `Q : L → Ω` has `cork Q(L) < cork L`. -/
theorem corank_push_lt (hF : F.HasPolynomialModel) (hr : F.radius < F.cap)
    (ht : ¬ IsTightAt L F.toAlgHom F.radius) :
    ∃ c₀ : ℝ≥0, F.radius < c₀ ∧ ∀ c : ℝ≥0, F.radius < c → c < c₀ →
      -Real.log c ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} →
      ∀ u : HahnSeries ℝ κ, IsGaussTuple L (fun _ : Fin 1 => u) (fun _ => c) →
        ∃ Q : L →ₐ[k] HahnSeries ℝ κ, corank Q.fieldRange < corank L := by
  obtain ⟨D, t, θ, P, -, hL, -, ht1, hθ1, hP, hP', htα⟩ := hF
  obtain ⟨c₀, hc₀, h⟩ :=
    F.corank_push_lt_of_model hL ht1 hθ1 hP hP' (fun i => (htα i).1) hr ht
  exact ⟨c₀, hc₀, fun c h1 h2 h3 u hu => (h c h1 h2 h3 u hu).imp fun Q hQ => hQ.1⟩

end FormalFlow

end

end Singularity.Charts
