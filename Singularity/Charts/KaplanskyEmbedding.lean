/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Singularity.Charts.HahnField
import Singularity.Charts.RadiusPos
import Singularity.Charts.Representatives
import Singularity.Charts.ValueSection
import Singularity.Monomialization.Valuation.MaximalImmediate

/-!
# The embedding into the Hahn field

Step 4 of the proof of Theorem 5.2.5(a) in Volume 10 of the handbook. Let `L` be an algebraically closed field of characteristic `p` with a real valuation `w`, and let `F ⊆ L` be an algebraically closed field of representatives: `w = 1` on `F^×`, and every `y` with `w(y) ≤ 1` is congruent modulo the maximal ideal to an element of `F`. Let `Γ ⊆ ℝ` be the value group of `w`, written additively. Then there is an embedding `φ : L → F((t^ℝ))` over `F` with `|φ(y)| = w(y)` for all `y`.

## Main definitions

* `Charts.hahnVal Γ F`: the absolute value `|f| = e^{-ord f}` of `F((t^Γ))`, for a subgroup `Γ ⊆ ℝ`.
* `Charts.toHahn Γ F`: the embedding of the group algebra `F[Γ]` into `F((t^Γ))`.

## Main results

* `Charts.exists_absVal_eq_of_representatives`: Step 4, the embedding `φ`.

## The proof

As in the book. Step 3 (`Charts.exists_valueSection`) gives a section `s : Γ → L^×` of the valuation. The group algebra `F[Γ]` maps to `L` by `t^γ ↦ s(γ)` and to `F((t^Γ))` by `t^γ ↦ t^γ`. Both maps take `a ≠ 0` to an element of value `e^{-γ_0}`, where `γ_0` is the least exponent of `a`, so they extend to the fraction field `E` of `F[Γ]` and give it one valuation. The extension `L / E` is immediate: every `y ≠ 0` is `c s(γ)` modulo elements of smaller value, for some `c ∈ F` and `γ ∈ Γ`. The extension `F((t^Γ)) / E` is immediate for the same reason, and `F((t^Γ))` is maximally complete (Theorem 5.1.5(a), `Singularity.HahnField.isMaximallyComplete`). The field `E` satisfies hypothesis A: `Γ` is divisible and the residue field `F` is algebraically closed. Kaplansky's Theorem 5.2.4 (`Singularity.Monomialization.KaplanskyUniqueness`) embeds `L` into `F((t^Γ))` over `E` as a valued field. The two values agree on `E`, which has the whole value group `Γ`, so the embedding keeps the real values. Composing with `F((t^Γ)) ⊆ F((t^ℝ))` gives `φ`.
-/

open NNReal Polynomial

universe u

namespace Singularity

namespace Charts

section Hahn

variable (Γ : AddSubgroup ℝ) (F : Type u) [Field F]

/-- The monomials `γ ↦ t^γ` of `F((t^Γ))`, as a homomorphism from `Γ`, written multiplicatively. -/
noncomputable def hahnMonomial : Multiplicative Γ →* HahnSeries Γ F where
  toFun g := HahnSeries.single (Multiplicative.toAdd g) 1
  map_one' := rfl
  map_mul' g h := by
    rw [HahnSeries.single_mul_single, mul_one]
    rfl

/-- The embedding `t^γ ↦ t^γ` of the group algebra `F[Γ]` into the Hahn field `F((t^Γ))`. -/
noncomputable def toHahn : AddMonoidAlgebra F Γ →ₐ[F] HahnSeries Γ F :=
  AddMonoidAlgebra.lift F (HahnSeries Γ F) Γ (hahnMonomial Γ F)

/-- The absolute value `|f| = e^{-ord f}` of `F((t^Γ))` for a subgroup `Γ ⊆ ℝ`: the absolute value of the Hahn field `F((t^ℝ))` (`Charts.absVal`) along the inclusion. -/
noncomputable def hahnVal : Valuation (HahnSeries Γ F) ℝ≥0 :=
  absVal.comap (HahnSeries.embDomainRingHom Γ.subtype Subtype.val_injective fun _ _ => Iff.rfl)

variable {Γ F}

/-- The coefficients of the image of `a ∈ F[Γ]` in `F((t^Γ))` are those of `a`. -/
theorem coeff_toHahn (a : AddMonoidAlgebra F Γ) : (toHahn Γ F a).coeff = a.coeff := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, HahnSeries.coeff_add', ha, hb, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add]
  | single g c =>
    ext g'
    rcases eq_or_ne g g' with rfl | h
    · simp [toHahn, hahnMonomial]
    · simp [toHahn, hahnMonomial, h.symm]

/-- The image of the monomial `c t^γ` of `F[Γ]` in `F((t^Γ))` is `c t^γ`. -/
theorem toHahn_single (g : Γ) (c : F) :
    toHahn Γ F (AddMonoidAlgebra.single g c) = HahnSeries.single g c := by
  ext g'
  rw [coeff_toHahn]
  simp [HahnSeries.coeff_single, Finsupp.single_apply, eq_comm]

/-- The embedding of `F[Γ]` into `F((t^Γ))` is injective. -/
theorem toHahn_injective : Function.Injective (toHahn Γ F) := fun a b h => by
  have := congrArg HahnSeries.coeff h
  rw [coeff_toHahn, coeff_toHahn, DFunLike.coe_fn_eq] at this
  exact AddMonoidAlgebra.coeff_injective this

/-- The order of the image of `a ≠ 0` in `F((t^Γ))` is the least exponent of `a`. -/
theorem order_toHahn {a : AddMonoidAlgebra F Γ} (ha : a.coeff.support.Nonempty) :
    (toHahn Γ F a).order = a.coeff.support.min' ha := by
  have hne : toHahn Γ F a ≠ 0 := fun h => by
    have := congrArg HahnSeries.coeff h
    rw [coeff_toHahn, HahnSeries.coeff_zero'] at this
    exact Finsupp.support_nonempty_iff.1 ha (DFunLike.coe_fn_eq.1 this)
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (Finset.min'_le _ _ ?_)
  · rw [coeff_toHahn]
    exact Finsupp.mem_support_iff.1 (Finset.min'_mem _ _)
  · rw [Finsupp.mem_support_iff, ← coeff_toHahn]
    exact fun h => hne (HahnSeries.coeff_order_eq_zero.1 h)

/-- The absolute value of a nonzero series of order `γ` is `e^{-γ}`. -/
theorem hahnVal_of_ne_zero {f : HahnSeries Γ F} (hf : f ≠ 0) :
    hahnVal Γ F f = (Real.exp (-(f.order : ℝ))).toNNReal := by
  set e : HahnSeries Γ F →+* HahnSeries ℝ F :=
    HahnSeries.embDomainRingHom Γ.subtype Subtype.val_injective fun _ _ => Iff.rfl
  have he : e f ≠ 0 := fun h =>
    hf (HahnSeries.embDomain_injective (h.trans (map_zero e).symm))
  have hord : (e f).order = (f.order : ℝ) := by
    have h := HahnSeries.orderTop_embDomain
      (f := ⟨⟨Γ.subtype, Γ.subtype_injective⟩, Iff.rfl⟩) (x := f)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.map_coe] at h
    rw [← WithTop.coe_inj, HahnSeries.order_eq_orderTop_of_ne_zero he]
    exact h
  rw [hahnVal, Valuation.comap_apply, absVal_of_ne_zero he, hord]

/-- The absolute value of `F((t^Γ))` compares as the order, reversed. -/
theorem hahnVal_le_iff {f g : HahnSeries Γ F} :
    hahnVal Γ F f ≤ hahnVal Γ F g ↔ g.orderTop ≤ f.orderTop := by
  simp only [hahnVal, Valuation.comap_apply, absVal_le_iff]
  erw [HahnSeries.orderTop_embDomain, HahnSeries.orderTop_embDomain]
  exact WithTop.map_le_iff _ fun {_ _} => Subtype.coe_le_coe

/-- The absolute value of `F((t^Γ))` compares as the order, reversed, strictly. -/
theorem hahnVal_lt_iff {f g : HahnSeries Γ F} :
    hahnVal Γ F f < hahnVal Γ F g ↔ g.orderTop < f.orderTop :=
  lt_iff_lt_of_le_iff_le hahnVal_le_iff

/-- Subtracting the term `c t^γ` with `c` the coefficient of `t^γ`, from a series of order at least `γ`, raises the order above `γ`. -/
theorem lt_orderTop_sub_single {f : HahnSeries Γ F} {g : Γ} (hg : (g : WithTop Γ) ≤ f.orderTop) :
    (g : WithTop Γ) < (f - HahnSeries.single g (f.coeff g)).orderTop := by
  refine lt_of_le_of_ne (HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_) fun h => ?_
  · rw [HahnSeries.coeff_sub,
      HahnSeries.coeff_single_of_ne (ne_of_lt (WithTop.coe_lt_coe.1 hj)), sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le hj hg)
  · have h0 : f - HahnSeries.single g (f.coeff g) ≠ 0 := by
      rintro h0
      rw [h0, HahnSeries.orderTop_zero] at h
      exact WithTop.coe_ne_top h
    have := HahnSeries.coeff_orderTop_ne h.symm
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self] at this
    exact this rfl

end Hahn

section Embedding

variable {L : Type u} [Field L] {w : Valuation L ℝ≥0} {F : Type u} [Field F] [Algebra F L]

/-- The map `t^γ ↦ s(γ)` from the group algebra `F[Γ]` to `L`, for a homomorphism `s` from the value group `Γ` of `w` to `L^×`. -/
noncomputable def ofSection (s : Multiplicative (valueGroup w) →* Lˣ) :
    AddMonoidAlgebra F (valueGroup w) →ₐ[F] L :=
  AddMonoidAlgebra.lift F L (valueGroup w) ((Units.coeHom L).comp s)

variable {s : Multiplicative (valueGroup w) →* Lˣ}

/-- If `s` is a section of the valuation and `w = 1` on `F^×`, then the value of the image of `a ≠ 0` in `L` is `e^{-γ_0}`, where `γ_0` is the least exponent of `a`. -/
theorem valuation_ofSection
    (hs : ∀ γ, (w (s γ : L) : ℝ) = Real.exp (-((Multiplicative.toAdd γ : valueGroup w) : ℝ)))
    (hF1 : ∀ c : F, c ≠ 0 → w (algebraMap F L c) = 1) {a : AddMonoidAlgebra F (valueGroup w)}
    (ha : a.coeff.support.Nonempty) :
    w (ofSection s a) = (Real.exp (-(a.coeff.support.min' ha : ℝ))).toNNReal := by
  classical
  have hterm : ∀ g ∈ a.coeff.support, w (algebraMap F L (a.coeff g) * (s (.ofAdd g) : L)) =
      (Real.exp (-(g : ℝ))).toNNReal := fun g hg => by
    rw [map_mul, hF1 _ (Finsupp.mem_support_iff.1 hg), one_mul]
    exact NNReal.eq ((hs _).trans (Real.coe_toNNReal _ (Real.exp_pos _).le).symm)
  rw [ofSection, AddMonoidAlgebra.lift_apply', Finsupp.sum]
  simp only [MonoidHom.comp_apply, Units.coeHom_apply]
  rw [w.map_sum_eq_of_lt (Finset.min'_mem _ ha) fun g hg => ?_]
  · exact hterm _ (Finset.min'_mem _ _)
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hg
  rw [hterm _ hg.1, hterm _ (Finset.min'_mem _ _),
    Real.toNNReal_lt_toNNReal_iff (Real.exp_pos _), Real.exp_lt_exp, neg_lt_neg_iff]
  exact Subtype.coe_lt_coe.2 (lt_of_le_of_ne (Finset.min'_le _ _ hg.1) (Ne.symm hg.2))

/-- The two images of `a ∈ F[Γ]`, in `L` and in `F((t^Γ))`, have the same value. -/
theorem valuation_ofSection_eq
    (hs : ∀ γ, (w (s γ : L) : ℝ) = Real.exp (-((Multiplicative.toAdd γ : valueGroup w) : ℝ)))
    (hF1 : ∀ c : F, c ≠ 0 → w (algebraMap F L c) = 1) (a : AddMonoidAlgebra F (valueGroup w)) :
    w (ofSection s a) = hahnVal _ F (toHahn _ F a) := by
  rcases a.coeff.support.eq_empty_or_nonempty with ha | ha
  · rw [Finsupp.support_eq_empty, AddMonoidAlgebra.coeff_eq_zero] at ha
    simp [ha]
  have hne : toHahn _ F a ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (by
    rw [coeff_toHahn]
    exact Finsupp.mem_support_iff.1 (Finset.min'_mem _ ha))
  rw [valuation_ofSection hs hF1 ha, hahnVal_of_ne_zero hne, order_toHahn ha]

/-- The map `t^γ ↦ s(γ)` from `F[Γ]` to `L` is injective. -/
theorem ofSection_injective
    (hs : ∀ γ, (w (s γ : L) : ℝ) = Real.exp (-((Multiplicative.toAdd γ : valueGroup w) : ℝ)))
    (hF1 : ∀ c : F, c ≠ 0 → w (algebraMap F L c) = 1) :
    Function.Injective (ofSection (F := F) s) := by
  refine (injective_iff_map_eq_zero (ofSection (F := F) s)).2 fun a ha => ?_
  have h := valuation_ofSection_eq hs hF1 a
  rw [ha, map_zero, eq_comm, Valuation.zero_iff] at h
  exact toHahn_injective (h.trans (map_zero _).symm)


/-- A polynomial `X^{p^n} + b_{n-1} X^{p^{n-1}} + ⋯ + b_0 X + c` over an algebraically closed field has a root, for `p ≥ 2`. -/
theorem exists_pow_add_sum_eq_zero {R : Type*} [Field R] [IsAlgClosed R] {p n : ℕ} (hp : 1 < p)
    (b : Fin n → R) (c : R) :
    ∃ x : R, x ^ p ^ n + ∑ i : Fin n, b i * x ^ p ^ (i : ℕ) + c = 0 := by
  set Q : R[X] := ∑ i : Fin n, C (b i) * X ^ p ^ (i : ℕ) + C c
  have hQ : Q.degree < ((X : R[X]) ^ p ^ n).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_)
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
        (by exact_mod_cast Nat.pow_lt_pow_right hp i.2)
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast pow_pos (by omega : 0 < p) n)
  have hdeg : ((X : R[X]) ^ p ^ n + Q).degree ≠ 0 := by
    rw [degree_add_eq_left_of_degree_lt hQ, degree_X_pow]
    exact_mod_cast (pow_ne_zero n (by omega : p ≠ 0))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨x, ?_⟩
  simpa [Q, eval_finsetSum, add_assoc] using hx

/-- **Theorem 5.2.5(a), Step 4**, the embedding into the Hahn field. Let `L` be an algebraically closed field of characteristic `p` with a real valuation `w`, and `F ⊆ L` an algebraically closed field of representatives: `w = 1` on `F^×`, and every `y` with `w(y) ≤ 1` has `c ∈ F` with `w(y - c) < 1`. Given Kaplansky's Theorem 5.2.4 and Krull's bound, the named inputs `KaplanskyUniqueness` and `KrullBound`, there is an embedding `φ : L → F((t^ℝ))` over `F` with `|φ(y)| = w(y)` for all `y`. -/
theorem exists_absVal_eq_of_representatives (hK : Monomialization.KaplanskyUniqueness.{u})
    (hKr : Monomialization.KrullBound.{u})
    (p : ℕ) [Fact p.Prime] [CharP F p] [IsAlgClosed L] [IsAlgClosed F]
    (hF1 : ∀ c : F, c ≠ 0 → w (algebraMap F L c) = 1)
    (hF2 : ∀ y, w y ≤ 1 → ∃ c : F, w (y - algebraMap F L c) < 1) :
    ∃ φ : L →ₐ[F] HahnSeries ℝ F, ∀ y, absVal (φ y) = w y := by
  set Γ := valueGroup w
  obtain ⟨s, hs⟩ := exists_valueSection w
  let A := AddMonoidAlgebra F Γ
  let E := FractionRing A
  let M := HahnSeries Γ F
  let α : E →+* L := IsFractionRing.lift (ofSection_injective hs hF1)
  let β : E →+* M := IsFractionRing.lift (toHahn_injective (Γ := Γ) (F := F))
  let : Algebra E L := α.toAlgebra
  let : Algebra E M := β.toAlgebra
  have hα : ∀ a, α (algebraMap A E a) = ofSection s a := fun a =>
    IsFractionRing.lift_algebraMap (ofSection_injective hs hF1) a
  have hβ : ∀ a, β (algebraMap A E a) = toHahn Γ F a := fun a =>
    IsFractionRing.lift_algebraMap (toHahn_injective (Γ := Γ) (F := F)) a
  have hαβ : ∀ e, w (α e) = hahnVal Γ F (β e) := fun e => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) e
    rw [map_div₀, map_div₀, map_div₀, map_div₀, hα, hα, hβ, hβ, valuation_ofSection_eq hs hF1,
      valuation_ofSection_eq hs hF1]
  have hFE : ∀ c : F, β (algebraMap F E c) = HahnSeries.C c := fun c => by
    rw [IsScalarTower.algebraMap_apply F A E, hβ, AlgHom.commutes, HahnSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  set v : Valuation E ℝ≥0 := (hahnVal Γ F).comap β
  set V := v.valuationSubring
  set W := w.valuationSubring
  set W' := (hahnVal Γ F).valuationSubring
  have hWlt : ∀ x y, W.valuation x < W.valuation y ↔ w x < w y := fun x y =>
    (w.isEquiv_valuation_valuationSubring.lt_iff_lt).symm
  have hW'lt : ∀ x y, W'.valuation x < W'.valuation y ↔ hahnVal Γ F x < hahnVal Γ F y :=
    fun x y => ((hahnVal Γ F).isEquiv_valuation_valuationSubring.lt_iff_lt).symm
  -- the monomial `c t^γ` of `E`
  have hmono : ∀ (g : Γ) (c : F), α (algebraMap A E (AddMonoidAlgebra.single g c)) =
      algebraMap F L c * (s (.ofAdd g) : L) := fun g c => by
    rw [hα, ofSection, AddMonoidAlgebra.lift_single, Algebra.smul_def]
    rfl
  have hext : Monomialization.IsExtension V W := by
    ext e
    change w (α e) ≤ 1 ↔ hahnVal Γ F (β e) ≤ 1
    rw [hαβ]
  have hext' : Monomialization.IsExtension V W' := by
    ext e
    exact Iff.rfl
  have himm : Monomialization.IsImmediate E W := by
    refine Monomialization.isImmediate_iff.2 fun y hy => ?_
    obtain ⟨γ, hγ, hyγ⟩ := exists_mem_valueGroup w hy
    set t : L := Units.val (s (.ofAdd ⟨γ, hγ⟩))
    have ht : w t = w y := NNReal.eq ((hs _).trans hyγ.symm)
    have ht0 : t ≠ 0 := Units.ne_zero _
    have hz : w (y / t) = 1 := by
      rw [map_div₀, ht, div_self (w.ne_zero_iff.2 hy)]
    obtain ⟨c, hc⟩ := hF2 (y / t) hz.le
    refine ⟨algebraMap A E (AddMonoidAlgebra.single ⟨γ, hγ⟩ c), ?_⟩
    rw [hWlt]
    change w (y - α _) < w y
    rw [hmono]
    have : y - algebraMap F L c * t = (y / t - algebraMap F L c) * t := by
      field_simp
    rw [this, map_mul, ht]
    exact mul_lt_of_lt_one_left ((w.pos_iff).2 hy) hc
  have himm' : Monomialization.IsImmediate E W' := by
    refine Monomialization.isImmediate_iff.2 fun f hf => ?_
    refine ⟨algebraMap A E (AddMonoidAlgebra.single f.order (f.coeff f.order)), ?_⟩
    rw [hW'lt]
    change hahnVal Γ F (f - β _) < hahnVal Γ F f
    rw [hβ, toHahn_single, hahnVal_lt_iff, ← HahnSeries.order_eq_orderTop_of_ne_zero hf]
    exact lt_orderTop_sub_single (HahnSeries.order_eq_orderTop_of_ne_zero hf).le
  have hmax : Monomialization.IsMaximallyComplete W' :=
    HahnField.isMaximallyComplete _ fun _ _ => hahnVal_le_iff
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hA : Monomialization.SatisfiesHypothesisA V p := by
    have : IsAlgClosed (IsLocalRing.ResidueField V) := by
      refine isAlgClosed_residueField_of_representatives v (algebraMap F E) (fun c => ?_)
        fun u hu => ?_
      · change hahnVal Γ F (β _) ≤ 1
        rw [hFE, ← map_one (hahnVal Γ F), hahnVal_le_iff, HahnSeries.orderTop_one]
        exact HahnSeries.orderTop_single_le
      · refine ⟨(β u).coeff 0, ?_⟩
        change hahnVal Γ F (β _) < 1
        change hahnVal Γ F (β u) ≤ 1 at hu
        rw [← map_one (hahnVal Γ F), hahnVal_le_iff, HahnSeries.orderTop_one] at hu
        rw [map_sub, hFE, ← map_one (hahnVal Γ F), hahnVal_lt_iff, HahnSeries.orderTop_one]
        exact lt_orderTop_sub_single hu
    refine ⟨fun δ => ?_, fun n _ b c => exists_pow_add_sum_eq_zero hp b c⟩
    obtain ⟨x, hx⟩ := V.valuation_surjective δ
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact δ.ne_zero hx.symm
    have hβx : β x ≠ 0 := (map_ne_zero_iff β β.injective).2 hx0
    set g : Γ := (β x).order
    have hg : ((g : ℝ) / p) ∈ Γ := div_mem_valueGroup w g.2 (by omega)
    set y := algebraMap A E (AddMonoidAlgebra.single ⟨(g : ℝ) / p, hg⟩ 1)
    have hy0 : y ≠ 0 := by
      rw [ne_eq, ← map_zero (algebraMap A E), (IsFractionRing.injective A E).eq_iff,
        AddMonoidAlgebra.single_eq_zero]
      exact one_ne_zero
    have hvy : v (y ^ p) = v x := by
      change hahnVal Γ F (β _) = hahnVal Γ F (β x)
      rw [map_pow, hβ, toHahn_single, HahnSeries.single_pow, one_pow]
      have hpg : p • (⟨(g : ℝ) / p, hg⟩ : Γ) = g := by
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        ext
        simp [nsmul_eq_mul, mul_div_cancel₀ _ hp0]
      rw [hpg]
      refine le_antisymm (hahnVal_le_iff.2 ?_) (hahnVal_le_iff.2 ?_) <;>
        rw [HahnSeries.orderTop_single one_ne_zero, ← HahnSeries.order_eq_orderTop_of_ne_zero hβx]
    refine ⟨Units.mk0 (V.valuation y) (V.valuation.ne_zero_iff.2 hy0), Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hx]
    exact (v.isEquiv_valuation_valuationSubring.eq_iff).1 hvy
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  obtain ⟨φ, hφ⟩ := hK.exists_algHom hKr hA hext himm ⟨hext', himm', hmax⟩
  have hφv : ∀ y, hahnVal Γ F (φ y) = w y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    obtain ⟨γ, hγ, hyγ⟩ := exists_mem_valueGroup w hy
    set e := algebraMap A E (AddMonoidAlgebra.single ⟨γ, hγ⟩ 1)
    have het : α e = (s (.ofAdd ⟨γ, hγ⟩) : Lˣ) := by
      rw [hmono, map_one, one_mul]
    set t : L := Units.val (s (.ofAdd ⟨γ, hγ⟩))
    have ht : w t = w y := NNReal.eq ((hs _).trans hyγ.symm)
    have ht0 : t ≠ 0 := Units.ne_zero _
    set z := y / t
    have hz : w z = 1 := by
      rw [map_div₀, ht, div_self (w.ne_zero_iff.2 hy)]
    have hmem : ∀ x, w x ≤ 1 → hahnVal Γ F (φ x) ≤ 1 := fun x hx => by
      have : x ∈ W := (Valuation.mem_valuationSubring_iff w x).2 hx
      rw [← hφ] at this
      exact this
    have h1 := hmem z hz.le
    have h2 := hmem z⁻¹ (by rw [map_inv₀, hz, inv_one])
    have hφz : hahnVal Γ F (φ z) = 1 := by
      refine le_antisymm h1 ?_
      calc (1 : ℝ≥0) = hahnVal Γ F (φ z) * hahnVal Γ F (φ z⁻¹) := by
            rw [← map_mul, ← map_mul, mul_inv_cancel₀ (div_ne_zero hy ht0), map_one, map_one]
        _ ≤ hahnVal Γ F (φ z) := mul_le_of_le_one_right zero_le h2
    have hyz : y = z * algebraMap E L e := by
      change y = y / t * α e
      rw [het, div_mul_cancel₀ _ ht0]
    rw [hyz, map_mul, AlgHom.commutes, map_mul, hφz, one_mul]
    change hahnVal Γ F (β e) = w (z * α e)
    rw [← hαβ, map_mul, hz, one_mul]
  have htF : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap F L c = α (algebraMap F E c)
    rw [IsScalarTower.algebraMap_apply F A E, hα, AlgHom.commutes]
  have htM : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap F M c = β (algebraMap F E c)
    rw [IsScalarTower.algebraMap_apply F A E, hβ, AlgHom.commutes]
  refine ⟨(HahnSeries.embDomainAlgHom Γ.subtype Subtype.val_injective fun _ _ => Iff.rfl).comp
    (φ.restrictScalars F), fun y => ?_⟩
  rw [← hφv y]
  rfl

end Embedding

end Charts

end Singularity
