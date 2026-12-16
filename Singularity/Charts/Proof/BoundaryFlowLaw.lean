/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.FlowFamilyLaw
import Singularity.Charts.Proof.GroupLawNear

/-!
# The group law of the flow at the boundary of the radius

Item RT-2 of the proof of Statement C (Volume 10, Section 21.3, Part 7). Let `α` be a formal flow of `L` with law `s + t + c s t`, `R ⊆ L` a subalgebra with fraction field `L` on which the coefficients of `α` lie in the unit ball, and `g` an automorphism of `Ω` with `g = Q_{z_l a_0}` on `R` and `g(z) = z`, where `|z_l| ≤ ρ < 1` and `|a_0| ≤ 1`. Then `g` has a group law over `(L(z), a)` (Definition 20.2.7), with constants `c_0 = c z_l` and `c_i = 0` for `i ≠ 0` (`Charts.FormalFlow.hasGroupLaw_of_eq_realize`). The two step move and the composed move agree on `L(z)`, so they are near with ratio `0`.

**The proof.** The flow at the boundary is not near the identity, so the group law does not come from Lemma 20.2.8(b). The law of `α` gives it directly. On `R` the coefficients `coeff_n α(f)` and `coeff_d α(coeff_e α(f))` lie in the unit ball (`Charts.FormalFlow.absVal_coeff_coeff_le_one`), so for `|b'|, |b''| ≤ ρ < 1` the triple family `coeff_n α(f) m_n(e, d) b''^e b'^d` of `Charts.FormalFlow.lawTerm` is small, with terms at most `ρ^n` (`Charts.FormalFlow.isSmall_lawTerm_of_le_one`). This replaces the radius `t > ρ` at which the flow is norm-nonincreasing in `Charts.FormalFlow.map_realize`, which fails at the boundary. Summing it in two ways gives `σ(Q_b(f)) = Q_{b'' + b' + c b'' b'}(f)` for an isometric `σ` with `σ = Q_{b'}` on `R` and `σ(b) = b''` (`Charts.FormalFlow.map_realize_of_le_one`); an embedding that agrees with `Q_{b'}` on `R` agrees with it wherever the realization converges (`Charts.FormalFlow.eq_realize_of_isFractionRing`).

For the moves `j_1`, `j_2`, `j_3` of the group law, `j_3 g = Q_{z_l b_0}` and `j_2 g = Q_{z_l a''_0 + z_l a'_0 + c z_l^2 a''_0 a'_0}` on `R`, with `b_0 = a'_0 + a''_0 + c z_l a'_0 a''_0`, and both fix `z`. Two ring maps that agree on `R` agree on its fraction field `L`, and then on `L(z)`.

## Main results

* `Charts.FormalFlow.map_realize_of_le_one`: the group law of realizations at the boundary, through an isometric automorphism.
* `Charts.FormalFlow.hasGroupLaw_of_eq_realize`: the group law of the flow at the boundary over `(L(z), a)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

namespace FormalFlow

variable {F : FormalFlow L} {b b' b'' : HahnSeries ℝ κ} {ρ : ℝ≥0} {f : L}

/-- If the coefficients of `α(f)` lie in the unit ball, so do those of `α(coeff_e α(f))`. -/
theorem absVal_coeff_coeff_le_one
    (hf : ∀ n, absVal ((PowerSeries.coeff n (F.toAlgHom f) : L) : Ω) ≤ 1) (e d : ℕ) :
    absVal ((PowerSeries.coeff d (F.toAlgHom (PowerSeries.coeff e (F.toAlgHom f))) : L) : Ω) ≤
      1 := by
  rw [F.coeff_coeff_eq_sum, AddSubmonoidClass.coe_finsetSum]
  refine Valuation.map_sum_le _ fun n _ => ?_
  rw [MulMemClass.coe_mul, map_mul]
  exact mul_le_one' (hf n)
    (absVal_map_lawCoeff_le (algebraMap L Ω) F.absVal_lawConst_le_one n e d)

/-- The triple family `T(n, e, d)` is small when the coefficients of `α(f)` lie in the unit ball
and `|b'|, |b''| ≤ ρ < 1`: its terms are at most `ρ^n`. -/
theorem isSmall_lawTerm_of_le_one (hb' : absVal b' ≤ ρ) (hb'' : absVal b'' ≤ ρ) (hρ : ρ < 1)
    (hf : ∀ n, absVal ((PowerSeries.coeff n (F.toAlgHom f) : L) : Ω) ≤ 1) :
    IsSmall (F.lawTerm b' b'' f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hρ
  refine ((Set.finite_lt_nat N).prod ((Set.finite_lt_nat N).prod (Set.finite_lt_nat N))).subset ?_
  rintro ⟨n, e, d⟩ (hi : ε ≤ absVal (F.lawTerm b' b'' f (n, e, d)))
  have hm : lawCoeff F.lawConst n e d ≠ 0 := fun hm => by
    rw [F.lawTerm_eq_zero b' b'' f hm, map_zero] at hi
    exact hε.not_ge hi
  obtain ⟨he, hd, hn⟩ := le_of_lawCoeff_ne_zero hm
  have hle : absVal (F.lawTerm b' b'' f (n, e, d)) ≤ ρ ^ n := by
    rw [lawTerm_apply, MulMemClass.coe_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
    calc _ ≤ 1 * 1 * ρ ^ e * ρ ^ d := mul_le_mul' (mul_le_mul' (mul_le_mul' (hf n)
            (absVal_map_lawCoeff_le (algebraMap L Ω) F.absVal_lawConst_le_one n e d))
            (pow_le_pow_left₀ zero_le hb'' e)) (pow_le_pow_left₀ zero_le hb' d)
      _ = ρ ^ (e + d) := by ring
      _ ≤ ρ ^ n := pow_le_pow_of_le_one zero_le hρ.le hn
  have hnN : n < N := by
    by_contra h'
    exact (hi.trans (hle.trans (pow_le_pow_of_le_one zero_le hρ.le (not_lt.1 h')))).not_gt hN
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  omega

/-- `|b'' + b' + c b'' b'| ≤ ρ` for `|b'|, |b''| ≤ ρ < 1`. -/
theorem absVal_law_le_of_lt_one (hb' : absVal b' ≤ ρ) (hb'' : absVal b'' ≤ ρ) (hρ : ρ < 1) :
    absVal (b'' + b' + (F.lawConst : Ω) * b'' * b') ≤ ρ := by
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le hb'' hb')) ?_)
  rw [map_mul, map_mul]
  calc _ ≤ 1 * ρ * 1 :=
        mul_le_mul' (mul_le_mul' F.absVal_lawConst_le_one hb'') (hb'.trans hρ.le)
    _ = ρ := by ring

/-- `Q_{b'' + b' + c b'' b'}(f)` is the sum of `T` at the boundary. -/
theorem realize_law_eq_hsum_of_le_one (hb' : absVal b' ≤ ρ) (hb'' : absVal b'' ≤ ρ)
    (hρ : ρ < 1) (hf : ∀ n, absVal ((PowerSeries.coeff n (F.toAlgHom f) : L) : Ω) ≤ 1) :
    F.realize (b'' + b' + (F.lawConst : Ω) * b'' * b') f =
      (isSmall_lawTerm_of_le_one hb' hb'' hρ hf).family.hsum := by
  have h := isSmall_lawTerm_of_le_one hb' hb'' hρ hf
  have hμ := F.absValTendsToZero_realizeTerm_of_le_one
    (absVal_law_le_of_lt_one (F := F) hb' hb'' hρ) hρ hf
  rw [realize_eq hμ, ← h.hsum_fiberSum Prod.fst]
  exact (h.isSmall_fiberSum Prod.fst).hsum_congr fun n => (fiberSum_fst_lawTerm h n).symm

/-- Summing the sums of `T` over `n` along `d` gives `Q_{b'}(coeff_e α(f)) b''^e` at the
boundary. -/
theorem realizeCompTerm_eq_fiberSum_of_le_one (hb' : absVal b' ≤ ρ) (hρ : ρ < 1)
    (hf : ∀ n, absVal ((PowerSeries.coeff n (F.toAlgHom f) : L) : Ω) ≤ 1)
    (h : IsSmall (F.lawTerm b' b'' f)) (e : ℕ) :
    F.realizeCompTerm b' b'' f e = (h.isSmall_fiberSum Prod.snd).fiberSum Prod.fst e := by
  have hr := F.absValTendsToZero_realizeTerm_of_le_one hb' hρ (absVal_coeff_coeff_le_one hf e)
  let ι : ℕ ↪ ℕ × ℕ := ⟨fun d => (e, d), fun _ _ h => (Prod.mk.inj h).2⟩
  rw [realizeCompTerm, realize_eq hr, mul_comm _ (b'' ^ e),
    ← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_embDomain (f := ι),
    IsSmall.fiberSum]
  refine congrArg _ (HahnSeries.SummableFamily.ext fun p => ?_)
  obtain ⟨e', d⟩ := p
  rw [IsSmall.family_apply]
  dsimp only
  by_cases he : e' = e
  · subst he
    rw [ite_eq_left rfl, fiberSum_snd_lawTerm, show ((e', d) : ℕ × ℕ) = ι d from rfl,
      HahnSeries.SummableFamily.embDomain_image, HahnSeries.SummableFamily.smul_apply,
      AbsValTendsToZero.family_apply, realizeTerm, HahnSeries.of_symm_smul_of_eq_mul]
    ring
  · rw [HahnSeries.SummableFamily.embDomain_of_notMem_range, ite_eq_right he]
    rintro ⟨d', hd'⟩
    exact he (Prod.mk.inj hd').1.symm

/-- **The group law at the boundary, through an automorphism.** Let the coefficients of `α(f)`
lie in the unit ball, `|b|, |b'|, |b''| ≤ ρ < 1`, and `σ` an isometric automorphism of `Ω` with
`σ = Q_{b'}` at the elements of `L` whose coefficients lie in the unit ball and `σ(b) = b''`.
Then `σ(Q_b(f)) = Q_{b'' + b' + c b'' b'}(f)`. -/
theorem map_realize_of_le_one (hb : absVal b ≤ ρ) (hb' : absVal b' ≤ ρ) (hb'' : absVal b'' ≤ ρ)
    (hρ : ρ < 1) {σ : Ω ≃+* Ω} (hσ : IsIsometric σ)
    (hσL : ∀ x : L, (∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom x) : L) : Ω) ≤ 1) →
      σ x = F.realize b' x) (hσb : σ b = b'')
    (hf : ∀ n, absVal ((PowerSeries.coeff n (F.toAlgHom f) : L) : Ω) ≤ 1) :
    σ (F.realize b f) = F.realize (b'' + b' + (F.lawConst : Ω) * b'' * b') f := by
  have hr := F.absValTendsToZero_realizeTerm_of_le_one hb hρ hf
  have h := isSmall_lawTerm_of_le_one hb' hb'' hρ hf
  have hS := h.isSmall_fiberSum Prod.snd
  rw [realize_law_eq_hsum_of_le_one hb' hb'' hρ hf, ← h.hsum_fiberSum Prod.snd,
    ← hS.hsum_fiberSum Prod.fst, realize_eq hr,
    show hr.family.hsum = hr.isSmall.family.hsum from rfl, ← hr.isSmall.hsum_map hσ]
  refine (hS.isSmall_fiberSum Prod.fst).hsum_congr fun e => ?_
  rw [← realizeCompTerm_eq_fiberSum_of_le_one hb' hρ hf h e]
  show σ (F.realizeTerm b f e) = _
  rw [realizeTerm, realizeCompTerm, map_mul, map_pow, hσb,
    hσL _ (absVal_coeff_coeff_le_one hf e)]

/-- An isometric automorphism of `Ω` that fixes `L` moves the point of a convergent
realization: `σ(Q_b(f)) = Q_{σ(b)}(f)`. -/
theorem map_realize_of_fixes {σ : Ω ≃+* Ω} (hσ : IsIsometric σ) (hσL : ∀ x : L, σ x = x)
    (hf : AbsValTendsToZero (F.realizeTerm b f)) : σ (F.realize b f) = F.realize (σ b) f := by
  have hf' : AbsValTendsToZero (F.realizeTerm (σ b) f) := hf.mono fun e => by
    rw [realizeTerm, realizeTerm, map_mul, map_mul, map_pow, map_pow, hσ b]
  rw [realize_eq hf, realize_eq hf', show hf.family.hsum = hf.isSmall.family.hsum from rfl,
    ← hf.isSmall.hsum_map hσ, show hf'.family.hsum = hf'.isSmall.family.hsum from rfl]
  refine hf'.isSmall.hsum_congr fun e => ?_
  show σ (F.realizeTerm b f e) = F.realizeTerm (σ b) f e
  rw [realizeTerm, realizeTerm, map_mul, map_pow, hσL]

/-- An embedding of `L` that agrees with `Q_b` on a subalgebra `R` with fraction field `L`, on
which the coefficients of `α` lie in the unit ball, agrees with `Q_b` wherever the realization
converges, for `|b| ≤ ρ < 1`. -/
theorem eq_realize_of_isFractionRing {R : Subalgebra k L} [IsFractionRing R L]
    (hR : ∀ f ∈ R, ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : Ω) ≤ 1)
    (hb : absVal b ≤ ρ) (hρ : ρ < 1) (φ : L →+* Ω) (hφ : ∀ f ∈ R, φ f = F.realize b f)
    (hf : AbsValTendsToZero (F.realizeTerm b f)) : φ f = F.realize b f := by
  obtain ⟨x, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  have hconv : ∀ y : R, AbsValTendsToZero (F.realizeTerm b (algebraMap R L y)) := fun y =>
    F.absValTendsToZero_realizeTerm_of_le_one hb hρ (hR (algebraMap R L y) y.2)
  have hs0 : algebraMap R L s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hmul : F.realize b (algebraMap R L x) =
      F.realize b (algebraMap R L x / algebraMap R L s) * F.realize b (algebraMap R L s) := by
    rw [← F.realize_mul_of hf (hconv s) (by rw [div_mul_cancel₀ _ hs0]; exact hconv x),
      div_mul_cancel₀ _ hs0]
  apply mul_right_cancel₀ ((map_ne_zero φ).2 hs0)
  rw [← map_mul, div_mul_cancel₀ _ hs0, hφ (algebraMap R L x) x.2, hmul,
    hφ (algebraMap R L s) s.2]

/-- **The group law of the flow at the boundary.** Let `R ⊆ L` be a subalgebra with fraction
field `L` on which the coefficients of `α` lie in the unit ball, `|z_l| ≤ ρ < 1`, `|a_{i₀}| ≤ 1`,
and `g` an automorphism of `Ω` with `g = Q_{z_l a_{i₀}}` on `R` and `g(z) = z`. Then `g` has a
group law over `(L(z), a)`, with constants `c_{i₀} = c z_l` and `c_i = 0` otherwise. -/
theorem hasGroupLaw_of_eq_realize {R : Subalgebra k L} [IsFractionRing R L]
    (hR : ∀ f ∈ R, ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : Ω) ≤ 1)
    {ι : Type*} {z : ι → Ω} (l : ι) (hzρ : absVal (z l) ≤ ρ) (hρ : ρ < 1) {N : ℕ}
    {a : Fin N → Ω} (i₀ : Fin N) (ha : absVal (a i₀) ≤ 1) {g : Ω ≃+* Ω}
    (hgR : ∀ f ∈ R, g f = F.realize (z l * a i₀) f) (hgz : ∀ i, g (z i) = z i) :
    HasGroupLaw (adjoinTuple L z) a g := by
  classical
  have hLz : ∀ x : L, (x : Ω) ∈ adjoinTuple L z := fun x => le_adjoinTuple L z x.2
  have hz1 : absVal (z l) ≤ 1 := hzρ.trans hρ.le
  have hu : absVal (z l * a i₀) ≤ ρ := by
    rw [map_mul]
    exact (mul_le_mul' hzρ ha).trans_eq (mul_one ρ)
  have hcm : ∀ i, (if i = i₀ then (F.lawConst : Ω) * z l else 0) ∈ adjoinTuple L z := fun i => by
    split_ifs
    exacts [mul_mem (hLz _) (mem_adjoinTuple L z l), zero_mem _]
  have hc1 : ∀ i, absVal (if i = i₀ then (F.lawConst : Ω) * z l else 0) ≤ 1 := fun i => by
    split_ifs
    · rw [map_mul]
      exact mul_le_one' F.absVal_lawConst_le_one hz1
    · rw [map_zero]
      exact zero_le
  refine ⟨fun i => if i = i₀ then (F.lawConst : Ω) * z l else 0, hcm, hc1, ?_⟩
  rintro a' a'' hpair Q₁ Q₂ Q₃ ⟨j₁, hj₁, hj₁L, hj₁a, hQ₁⟩ ⟨j₂, hj₂, hj₂L, hj₂a, hQ₂⟩
    ⟨j₃, hj₃, hj₃L, hj₃a, hQ₃⟩
  have habs : ∀ {x : Fin N → Ω}, IsGaussTuple (adjoinTuple L z) x (fun _ => 1) →
      absVal (z l * x i₀) ≤ ρ := fun hx => by
    rw [map_mul, hx.absVal_eq]
    simpa using hzρ
  have hb' := habs hpair.inl_of_sumElim_one
  have hb'' := habs hpair.inr_of_sumElim_one
  have hfix₁ : ∀ x : L, j₁ x = x := fun x => hj₁L x (hLz x)
  have hfix₃ : ∀ x : L, j₃ x = x := fun x => hj₃L x (hLz x)
  have hconv : ∀ f ∈ R, AbsValTendsToZero (F.realizeTerm (z l * a i₀) f) := fun f hf =>
    F.absValTendsToZero_realizeTerm_of_le_one hu hρ (hR f hf)
  -- `j_2 = Q_{z_l a'_{i₀}}` on the elements of `L` with coefficients in the unit ball.
  have hj₂L' : ∀ x : L, (∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom x) : L) : Ω) ≤ 1) →
      j₂ x = F.realize (z l * a' i₀) x := fun x hx => by
    rw [hj₂L x (hLz x), hQ₁ x (hLz x)]
    exact eq_realize_of_isFractionRing hR hb' hρ
      (((j₁ : Ω ≃+* Ω) : Ω →+* Ω).comp (((g : Ω ≃+* Ω) : Ω →+* Ω).comp (algebraMap L Ω)))
      (fun f hf => by
        show j₁ (g f) = _
        rw [hgR f hf, map_realize_of_fixes hj₁ hfix₁ (hconv f hf), map_mul, hj₁a,
          hj₁L _ (mem_adjoinTuple L z l)]
        try rfl)
      (F.absValTendsToZero_realizeTerm_of_le_one hb' hρ hx)
  have hj₂z : ∀ i, j₂ (z i) = z i := fun i => by
    rw [hj₂L _ (mem_adjoinTuple L z i), hQ₁ _ (mem_adjoinTuple L z i), hgz,
      hj₁L _ (mem_adjoinTuple L z i)]
    try rfl
  -- The two ring maps `j_2 ∘ g` and `j_3 ∘ g` agree on `R`, hence on `L`, and on `z`.
  set φ₂ : Ω →+* Ω := ((j₂ : Ω ≃+* Ω) : Ω →+* Ω).comp (g : Ω →+* Ω)
  set φ₃ : Ω →+* Ω := ((j₃ : Ω ≃+* Ω) : Ω →+* Ω).comp (g : Ω →+* Ω)
  have hR' : ∀ f ∈ R, φ₂ f = φ₃ f := fun f hf => by
    show j₂ (g f) = j₃ (g f)
    have h3 := hj₃a i₀
    simp only [↓reduceIte, eq_self_iff_true, ite_true] at h3
    rw [hgR f hf, map_realize_of_fixes hj₃ hfix₃ (hconv f hf), map_mul, h3,
      hj₃L _ (mem_adjoinTuple L z l),
      map_realize_of_le_one hu hb' hb'' hρ hj₂ hj₂L' (by rw [map_mul, hj₂z, hj₂a]) (hR f hf)]
    refine congrArg (fun b => F.realize b f) ?_
    try simp only [id_eq]
    ring
  have hL' : φ₂.comp (algebraMap L Ω) = φ₃.comp (algebraMap L Ω) :=
    IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun x => hR' _ x.2)
  have hEq : Set.EqOn φ₂ φ₃ (Set.range (algebraMap k Ω) ∪ ((L : Set Ω) ∪ Set.range z)) := by
    rintro x (⟨c, rfl⟩ | hx | ⟨i, rfl⟩)
    · rw [IsScalarTower.algebraMap_apply k L Ω]
      exact RingHom.congr_fun hL' _
    · exact RingHom.congr_fun hL' ⟨x, hx⟩
    · show j₂ (g (z i)) = j₃ (g (z i))
      rw [hgz, hj₂z, hj₃L _ (mem_adjoinTuple L z i)]
      try rfl
  refine ⟨0, zero_lt_one, fun f hf => ?_⟩
  have h := RingHom.eqOn_field_closure hEq
    (show f ∈ Subfield.closure (Set.range (algebraMap k Ω) ∪ ((L : Set Ω) ∪ Set.range z)) from hf)
  rw [hQ₂ f hf, hQ₃ f hf, zero_mul]
  change absVal (φ₂ f - φ₃ f) ≤ 0
  rw [h, sub_self, map_zero]

end FormalFlow

end Singularity.Charts
