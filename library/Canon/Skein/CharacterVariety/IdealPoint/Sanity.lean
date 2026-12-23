import Canon.Skein.CharacterVariety.IdealPoint
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.AdicValuation

noncomputable section

open scoped MatrixGroups Polynomial Classical Pointwise
open Skein

namespace IdealPointSanity

/-- `ℂ(X)` has transcendence degree one over `ℂ`. -/
theorem trdeg_ratFunc : Algebra.trdeg ℂ (RatFunc ℂ) = 1 := by
  have : FaithfulSMul ℂ[X] (RatFunc ℂ) :=
    (faithfulSMul_iff_algebraMap_injective ℂ[X] (RatFunc ℂ)).2
      (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
  have : Algebra.IsAlgebraic ℂ[X] (RatFunc ℂ) :=
    IsLocalization.isAlgebraic (RatFunc ℂ) (nonZeroDivisors ℂ[X])
  rw [← trdeg_add_eq ℂ ℂ[X] (A := RatFunc ℂ), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]

/-- A field all of whose elements are constants does not have transcendence degree one. -/
theorem trdeg_ne_one_of_top_eq_bot {F : Type*} [Field F] [Algebra ℂ F]
    (h : (⊤ : IntermediateField ℂ F) = ⊥) : Algebra.trdeg ℂ F ≠ 1 := by
  have : Algebra.IsAlgebraic ℂ F := ⟨fun x => by
    have hx : x ∈ (⊥ : IntermediateField ℂ F) := by rw [← h]; exact IntermediateField.mem_top
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact isAlgebraic_algebraMap c⟩
  rw [trdeg_eq_zero]; exact zero_ne_one

/-- An involution has only the powers `1` and itself. -/
theorem zpow_eq_one_or_self {G : Type*} [Group G] {a : G} (ha : a * a = 1) (k : ℤ) :
    a ^ k = 1 ∨ a ^ k = a := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · left; rw [zpow_mul, zpow_two, ha, one_zpow]
  · right; rw [zpow_add_one, zpow_mul, zpow_two, ha, one_zpow, one_mul]

/-- The classifying map of `SL₂(f) ∘ ρ` is `f` after the classifying map of `ρ`. -/
theorem lift_map_apply {π : Type*} [Group π] {S T : Type*} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (ρ : π →* SL(2, S)) (a : SLRepRing ℂ 2 π) :
    SLRepRing.lift (R := ℂ) ((Matrix.SpecialLinearGroup.map f.toRingHom).comp ρ) a =
      f (SLRepRing.lift (R := ℂ) ρ a) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change MvPolynomial.aeval (fun x : π × Fin 2 × Fin 2 =>
      f ((ρ x.1 : Matrix (Fin 2) (Fin 2) S) x.2.1 x.2.2)) p =
    f (MvPolynomial.aeval (fun x : π × Fin 2 × Fin 2 =>
      (ρ x.1 : Matrix (Fin 2) (Fin 2) S) x.2.1 x.2.2) p)
  rw [MvPolynomial.comp_aeval_apply]

/-- The classifying map sends `Tr j(g)` to `tr ρ(g)`. -/
theorem lift_characterTrace {π : Type*} {S : Type*} [Group π] [CommRing S] [Algebra ℂ S]
    (ρ : π →* SL(2, S)) (g : π) : SLRepRing.lift (R := ℂ) ρ (characterTrace ℂ 2 π g :
      SLRepRing ℂ 2 π) = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) S) := by
  have key (i j : Fin 2) : SLRepRing.lift (R := ℂ) ρ
      ((universalRep ℂ 2 π g : Matrix (Fin 2) (Fin 2) _) i j) =
        (ρ g : Matrix (Fin 2) (Fin 2) S) i j :=
    MvPolynomial.aeval_X (R := ℂ) (fun y : π × Fin 2 × Fin 2 =>
      (ρ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2) (g, i, j)
  change SLRepRing.lift (R := ℂ) ρ (Matrix.trace (universalRep ℂ 2 π g :
    Matrix (Fin 2) (Fin 2) _)) = _
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add, key, key]

/-- The valuation at infinity of `X` is `exp 1 > 1`. -/
theorem infty_X : ¬ RatFunc.inftyValuation ℂ RatFunc.X ≤ 1 := by
  rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

/-- The place `∞` of `ℂ(X)`: the valuation ring of `RatFunc.inftyValuation`. -/
def placeInfty : FunctionField.Place ℂ (RatFunc ℂ) :=
  ⟨(RatFunc.inftyValuation ℂ).valuationSubring, fun h => infty_X (by
      have : RatFunc.X ∈ (RatFunc.inftyValuation ℂ).valuationSubring := by
        rw [h]; exact ValuationSubring.mem_top _
      exact this),
    fun c => Valuation.IsTrivialOn.valuation_algebraMap_le_one (RatFunc.inftyValuation ℂ) c⟩

/-- The place `X = 0` of `ℂ(X)`: the valuation ring of the `X`-adic valuation. -/
def placeX : FunctionField.Place ℂ (RatFunc ℂ) :=
  ⟨((Polynomial.idealX ℂ).valuation (RatFunc ℂ)).valuationSubring, fun h => by
      have : RatFunc.X⁻¹ ∈ ((Polynomial.idealX ℂ).valuation (RatFunc ℂ)).valuationSubring := by
        rw [h]; exact ValuationSubring.mem_top _
      have h' : (Polynomial.idealX ℂ).valuation (RatFunc ℂ) RatFunc.X⁻¹ ≤ 1 := this
      rw [map_inv₀, Polynomial.valuation_X_eq_neg_one, ← WithZero.exp_neg, ← WithZero.exp_zero,
        WithZero.exp_le_exp] at h'
      omega,
    fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)]
      exact (Polynomial.idealX ℂ).valuation_le_one (K := RatFunc ℂ) _⟩

/-- `X ∉ O_∞`. -/
theorem X_not_mem_placeInfty : RatFunc.X ∉ placeInfty.1 := infty_X

/-- Polynomials lie in `O_{X=0}`. -/
theorem poly_mem_placeX (p : ℂ[X]) : algebraMap ℂ[X] (RatFunc ℂ) p ∈ placeX.1 :=
  (Polynomial.idealX ℂ).valuation_le_one (K := RatFunc ℂ) p

/-- `[[X, -1], [1, 0]] ∈ SL₂(ℂ[X])`. -/
def genMatrix : SL(2, ℂ[X]) :=
  ⟨!![Polynomial.X, -1; 1, 0], by
    simp only [Matrix.det_fin_two_of, mul_zero, mul_one, sub_neg_eq_add, zero_add]⟩

/-- The representation `ℤ → SL₂(ℂ[X])`, `1 ↦ [[X, -1], [1, 0]]`. -/
def polyRep : Multiplicative ℤ →* SL(2, ℂ[X]) := zpowersHom _ genMatrix

/-- The representation `ℤ → SL₂(ℂ(X))`, `1 ↦ [[X, -1], [1, 0]]`. -/
def ratRep : Multiplicative ℤ →* SL(2, RatFunc ℂ) :=
  (Matrix.SpecialLinearGroup.map (algebraMap ℂ[X] (RatFunc ℂ))).comp polyRep

/-- The point `ℂ[X(ℤ)] → ℂ(X)` classifying `ratRep`. -/
def ratChi : characterRing ℂ 2 (Multiplicative ℤ) →ₐ[ℂ] RatFunc ℂ :=
  (SLRepRing.lift (R := ℂ) ratRep).comp (characterRing ℂ 2 (Multiplicative ℤ)).val

/-- The specialisation of `polyRep` at `X = c`. -/
def evalRep (c : ℂ) : Multiplicative ℤ →* SL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.map (Polynomial.aeval c : ℂ[X] →ₐ[ℂ] ℂ).toRingHom).comp polyRep

theorem polyRep_one : polyRep (Multiplicative.ofAdd 1) = genMatrix := by
  simp only [polyRep, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one]

theorem ratRep_lift (a : SLRepRing ℂ 2 (Multiplicative ℤ)) :
    SLRepRing.lift (R := ℂ) ratRep a =
      algebraMap ℂ[X] (RatFunc ℂ) (SLRepRing.lift (R := ℂ) polyRep a) :=
  lift_map_apply (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)) polyRep a

theorem ratRep_one_00 :
    (ratRep (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 = RatFunc.X := by
  change algebraMap ℂ[X] (RatFunc ℂ)
    ((polyRep (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ[X]) 0 0) = _
  rw [polyRep_one]
  exact RatFunc.algebraMap_X

theorem trace_ratRep_one :
    Matrix.trace (ratRep (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      RatFunc.X := by
  rw [Matrix.trace_fin_two, ratRep_one_00]
  change _ + algebraMap ℂ[X] (RatFunc ℂ)
    ((polyRep (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ[X]) 1 1) = _
  rw [polyRep_one]
  exact (congrArg (RatFunc.X + ·) (map_zero (algebraMap ℂ[X] (RatFunc ℂ)))).trans (add_zero _)

/-- The representation `ℤ² → SL₂(ℂ(X))`, `a ↦ [[X, -1], [1, 0]]`, `b ↦ 1`. -/
def ratRep2 : Multiplicative ℤ × Multiplicative ℤ →* SL(2, RatFunc ℂ) :=
  ratRep.comp (MonoidHom.fst _ _)

/-- The point `ℂ[X(ℤ²)] → ℂ(X)` classifying `ratRep2`. -/
def ratChi2 : characterRing ℂ 2 (Multiplicative ℤ × Multiplicative ℤ) →ₐ[ℂ] RatFunc ℂ :=
  (SLRepRing.lift (R := ℂ) ratRep2).comp (characterRing ℂ 2 _).val

/-- The representation `ℤ² → SL₂(ℂ)`, `a ↦ 1`, `b ↦ -1`. -/
def negRep : Multiplicative ℤ × Multiplicative ℤ →* SL(2, ℂ) :=
  (zpowersHom _ (-1 : SL(2, ℂ))).comp (MonoidHom.snd _ _)

/-- `tr ratRep2(b) = 2`. -/
theorem trace_ratRep2_b :
    Matrix.trace (ratRep2 (1, Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      2 := by
  change Matrix.trace (ratRep 1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 2
  rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- `tr negRep(b) = -2`. -/
theorem trace_negRep_b :
    Matrix.trace (negRep (1, Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) = -2 := by
  change Matrix.trace (((-1 : SL(2, ℂ)) ^ (1 : ℤ) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = -2
  rw [zpow_one, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Evaluation at `ρ` sends `Tr j(g) - 2` to `tr ρ(g) - 2`. -/
theorem lift_val_characterTrace_sub_two {π : Type*} {S : Type*} [Group π] [CommRing S]
    [Algebra ℂ S] (ρ : π →* SL(2, S)) (g : π) :
    (SLRepRing.lift (R := ℂ) ρ).comp (characterRing ℂ 2 π).val (characterTrace ℂ 2 π g - 2) =
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) S) - 2 := by
  rw [map_sub, map_ofNat ((SLRepRing.lift (R := ℂ) ρ).comp (characterRing ℂ 2 π).val) 2]
  exact congrArg (· - 2) (lift_characterTrace ρ g)

/-- An abelian group is not the amalgam `A ∗_{A ∩ B} B` of two proper subgroups: the commutator
of `x ∈ A \ B` and `y ∈ B \ A` is a non-empty reduced word mapping to `1`. -/
theorem not_bijective_amalgam_of_comm {G : Type*} [Group G] (hG : ∀ a b : G, a * b = b * a)
    (A : Bool → Subgroup G) (hA : ∀ b, A b ≠ ⊤) :
    ¬ Function.Bijective (Monoid.PushoutI.lift (φ := fun b => Subgroup.inclusion
        (show A true ⊓ A false ≤ A b by cases b; exacts [inf_le_right, inf_le_left]))
      (fun b => (A b).subtype) (A true ⊓ A false).subtype
      (fun _ => MonoidHom.ext fun _ => rfl)) := by
  classical
  rintro ⟨hinj, hsurj⟩
  set f := Monoid.PushoutI.lift (φ := fun b => Subgroup.inclusion
        (show A true ⊓ A false ≤ A b by cases b; exacts [inf_le_right, inf_le_left]))
      (fun b => (A b).subtype) (A true ⊓ A false).subtype
      (fun _ => MonoidHom.ext fun _ => rfl) with hf
  have hnot (b : Bool) : ¬ A b ≤ A (!b) := fun hle => by
    refine hA (!b) ((Subgroup.eq_top_iff' _).2 fun g => ?_)
    obtain ⟨p, rfl⟩ := hsurj g
    induction p using Monoid.PushoutI.induction_on with
    | of c g =>
      rw [hf, Monoid.PushoutI.lift_of]
      cases b <;> cases c
      exacts [hle g.2, g.2, g.2, hle g.2]
    | base h =>
      rw [hf, Monoid.PushoutI.lift_base]
      cases b
      exacts [h.2.1, h.2.2]
    | mul p q hp hq => rw [map_mul]; exact mul_mem hp hq
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 (hnot true)
  obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 (hnot false)
  have hx1 : x ≠ 1 := fun h => hx' (h ▸ one_mem _)
  have hy1 : y ≠ 1 := fun h => hy' (h ▸ one_mem _)
  let l : List (Σ b, A b) := [⟨true, ⟨x, hx⟩⟩, ⟨false, ⟨y, hy⟩⟩, ⟨true, ⟨x⁻¹, inv_mem hx⟩⟩,
    ⟨false, ⟨y⁻¹, inv_mem hy⟩⟩]
  let w : Monoid.CoprodI.Word (fun b => A b) :=
    { toList := l
      ne_one := by
        simp only [l, List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl) <;> simp only [ne_eq, Subgroup.mk_eq_one, inv_eq_one]
        exacts [hx1, hy1, hx1, hy1]
      chain_ne := by
        simp only [ne_eq, List.isChain_cons_cons, Bool.true_eq_false, not_false_eq_true,
          Bool.false_eq_true, List.IsChain.singleton, and_self, l] }
  have hred : Monoid.PushoutI.Reduced (fun b => Subgroup.inclusion
      (show A true ⊓ A false ≤ A b by cases b; exacts [inf_le_right, inf_le_left])) w := by
    simp only [Monoid.PushoutI.Reduced, w, l, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) ⟨c, hc⟩ <;> have hc' := congrArg Subtype.val hc <;>
      simp only [Subgroup.coe_inclusion] at hc'
    · exact hx' (hc' ▸ c.2.2)
    · exact hy' (hc' ▸ c.2.1)
    · exact hx' (inv_mem_iff.1 (hc' ▸ c.2.2))
    · exact hy' (inv_mem_iff.1 (hc' ▸ c.2.1))
  have hprod : f (Monoid.PushoutI.ofCoprodI w.prod) = f 1 := by
    simp only [Monoid.CoprodI.Word.prod, w, l, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, Monoid.PushoutI.ofCoprodI_of, hf,
      Monoid.PushoutI.lift_of, Subgroup.subtype_apply, map_one]
    rw [hG x⁻¹, mul_inv_cancel_left, mul_inv_cancel]
  have hw := hred.eq_empty_of_mem_range (fun b => Subgroup.inclusion_injective _)
    ⟨1, (map_one _).trans (hinj hprod).symm⟩
  exact absurd (congrArg Monoid.CoprodI.Word.toList hw) (by
    simp only [Monoid.CoprodI.Word.empty_toList, reduceCtorEq, not_false_eq_true, l, w])

/-- The character curve `X(ℤ)`, with function field `ℂ(X)` and `t_1 = X`.
Witness: uncited. -/
def curveZ : CharacterCurve (Multiplicative ℤ) (RatFunc ℂ) where
  χ := ratChi
  trdeg := trdeg_ratFunc
  gen := eq_top_iff.2 <| RatFunc.adjoin_X.symm.le.trans <|
    IntermediateField.adjoin_simple_le_iff.2 <| IntermediateField.subset_adjoin (F := ℂ)
      (S := Set.range ratChi) ⟨characterTrace ℂ 2 _ (Multiplicative.ofAdd 1),
        (lift_characterTrace ratRep _).trans trace_ratRep_one⟩

/-- The character curve of `X(ℤ²)` through `ratRep2` (`t_a = X`, `t_b = 2`), with function field
`ℂ(X)`: a curve in a character variety of dimension two, so a proper subset of it.
Witness: uncited. -/
def curveZZ : CharacterCurve (Multiplicative ℤ × Multiplicative ℤ) (RatFunc ℂ) where
  χ := ratChi2
  trdeg := trdeg_ratFunc
  gen := eq_top_iff.2 <| RatFunc.adjoin_X.symm.le.trans <|
    IntermediateField.adjoin_simple_le_iff.2 <| IntermediateField.subset_adjoin (F := ℂ)
      (S := Set.range ratChi2) ⟨characterTrace ℂ 2 _ ((Multiplicative.ofAdd 1, 1) :
        Multiplicative ℤ × Multiplicative ℤ), (lift_characterTrace ratRep2 _).trans
          trace_ratRep_one⟩

theorem curveZ_traceFn_eq (γ : Multiplicative ℤ) :
    curveZ.traceFn γ = Matrix.trace (ratRep γ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :=
  lift_characterTrace ratRep γ

/-- On `X(ℤ)` through `ratRep`, `t_1 = X` (not `-X`, not `2`). -/
theorem curveZ_traceFn_gen : curveZ.traceFn (Multiplicative.ofAdd 1) = RatFunc.X :=
  (curveZ_traceFn_eq _).trans trace_ratRep_one

/-- Every specialisation `X = c` of `ratRep` is a closed point of the curve. -/
theorem curveZ_points_eval (c : ℂ) : sl2CharacterVariety.mk (evalRep c) ∈ curveZ.points := by
  intro a ha
  have h1 : algebraMap ℂ[X] (RatFunc ℂ)
      (SLRepRing.lift (R := ℂ) polyRep (a : SLRepRing ℂ 2 _)) = 0 :=
    (ratRep_lift _).symm.trans (RingHom.mem_ker.1 ha)
  have h2 : SLRepRing.lift (R := ℂ) polyRep (a : SLRepRing ℂ 2 _) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).1 h1
  change a ∈ RingHom.ker ((SLRepRing.lift (R := ℂ) (evalRep c)).comp
    (characterRing ℂ 2 (Multiplicative ℤ)).val)
  rw [RingHom.mem_ker]
  change SLRepRing.lift (R := ℂ) ((Matrix.SpecialLinearGroup.map
    (Polynomial.aeval c : ℂ[X] →ₐ[ℂ] ℂ).toRingHom).comp polyRep) (a : SLRepRing ℂ 2 _) = 0
  rw [lift_map_apply, h2, map_zero]

/-- Non-instance: the point `[ρ']` of `X(ℤ²)` with `ρ'(a) = 1`, `ρ'(b) = -1` is not on `curveZZ`:
`t_b - 2` lies in `ker χ` (`t_b = 2` on the curve) but takes the value `-4` at `[ρ']`. Kills M16
(`points := Set.univ`). -/
theorem curveZZ_not_mem_points_negRep : sl2CharacterVariety.mk negRep ∉ curveZZ.points := by
  intro h
  have hk : characterTrace ℂ 2 _ (1, Multiplicative.ofAdd 1) - 2 ∈ RingHom.ker curveZZ.χ :=
    (lift_val_characterTrace_sub_two ratRep2 _).trans (by rw [trace_ratRep2_b, sub_self])
  have hm : Matrix.trace (negRep (1, Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) - 2 =
      0 := (lift_val_characterTrace_sub_two negRep _).symm.trans (RingHom.mem_ker.1 (h hk))
  rw [trace_negRep_b] at hm
  norm_num at hm

/-- The place at `∞` is an ideal point of `X(ℤ)` (`t_1 = X` has a pole there). -/
theorem curveZ_isIdealPoint_infty : curveZ.IsIdealPoint placeInfty :=
  ⟨characterTrace ℂ 2 _ (Multiplicative.ofAdd 1), by
    have := X_not_mem_placeInfty
    rwa [← curveZ_traceFn_gen] at this⟩

/-- Non-instance: the place `X = 0` is not an ideal point (every regular function is a polynomial
in `X`). -/
theorem curveZ_not_isIdealPoint_X : ¬ curveZ.IsIdealPoint placeX := by
  rintro ⟨a, ha⟩
  apply ha
  change SLRepRing.lift (R := ℂ) ratRep (a : SLRepRing ℂ 2 _) ∈ placeX.1
  rw [ratRep_lift]
  exact poly_mem_placeX _

/-- `t_1 = X` is not regular at `∞`. -/
theorem curveZ_not_isRegularAt_infty :
    ¬ curveZ.IsRegularAt placeInfty (Multiplicative.ofAdd 1) := by
  rw [CharacterCurve.IsRegularAt, curveZ_traceFn_gen]
  exact X_not_mem_placeInfty

/-- `t_0 = 2` is regular at `∞`. -/
theorem curveZ_isRegularAt_infty_one : curveZ.IsRegularAt placeInfty 1 := by
  rw [CharacterCurve.IsRegularAt, curveZ_traceFn_eq, map_one,
    Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
  exact natCast_mem _ _

/-- `t_1 = X` is regular at `X = 0`. -/
theorem curveZ_isRegularAt_X : curveZ.IsRegularAt placeX (Multiplicative.ofAdd 1) := by
  rw [CharacterCurve.IsRegularAt, curveZ_traceFn_gen, ← RatFunc.algebraMap_X]
  exact poly_mem_placeX _

/-- Degenerate: the trivial group has no curve of characters (its character ring is `ℂ`). -/
theorem no_characterCurve_punit (F : Type) [Field F] [Algebra ℂ F] :
    IsEmpty (CharacterCurve PUnit.{1} F) := by
  refine ⟨fun C => trdeg_ne_one_of_top_eq_bot ?_ C.trdeg⟩
  have hbot : ∀ a : SLRepRing ℂ 2 PUnit.{1}, a ∈ (⊥ : Subalgebra ℂ (SLRepRing ℂ 2 PUnit.{1})) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c => exact Algebra.mem_bot.2 ⟨c, rfl⟩
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p x hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      obtain ⟨g, i, j⟩ := x
      change (universalRep ℂ 2 PUnit.{1} g :
        Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 PUnit.{1})) i j ∈ _
      rw [Subsingleton.elim g 1, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  have hrange : Set.range C.χ ⊆ ((⊥ : IntermediateField ℂ F) : Set F) := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hbot (a : SLRepRing ℂ 2 PUnit.{1}))
    have : a = algebraMap ℂ _ c := Subtype.ext hc.symm
    rw [this, AlgHom.commutes]
    exact IntermediateField.algebraMap_mem _ c
  rw [← C.gen]
  exact le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 hrange)

/-- An integral representation fixes the base vertex `KZ`. -/
theorem treeAct_fix_of_integral {π : Type*} [Group π] {F' : Type*} [Field F'] [Algebra ℂ F']
    (ρ : π →* SL(2, F')) (O : ValuationSubring F') (γ : π)
    (h : ∀ i j, (ρ γ : Matrix (Fin 2) (Fin 2) F') i j ∈ O) :
    RepresentationCurve.treeAct ρ O γ (BruhatTits.treeBase O F') = BruhatTits.treeBase O F' := by
  let M : Matrix (Fin 2) (Fin 2) O := Matrix.of fun i j => ⟨_, h i j⟩
  have hM : (algebraMap O F').mapMatrix M = (ρ γ : Matrix (Fin 2) (Fin 2) F') :=
    Matrix.ext fun _ _ => rfl
  have hdet : M.det = 1 := by
    apply IsFractionRing.injective O F'
    rw [RingHom.map_det, hM, Matrix.SpecialLinearGroup.det_coe, map_one]
  have hK : Matrix.SpecialLinearGroup.toGL (ρ γ) ∈ BruhatTits.integralGL2 O F' :=
    MonoidHom.mem_range.2 ⟨Matrix.SpecialLinearGroup.toGL ⟨M, hdet⟩, Units.ext hM⟩
  change (QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL (ρ γ) * 1) :
    BruhatTits.TreeVertex O F') = QuotientGroup.mk 1
  rw [QuotientGroup.eq]
  simp only [mul_one]
  exact inv_mem (Subgroup.mem_sup_left hK)

/-- A vertex fixed by `ρ(γ)` forces `tr ρ(γ) ∈ O` (`h⁻¹ρ(γ)h = k z` with `k ∈ GL₂(O)`, `z` scalar,
and `det` makes `z` integral). -/
theorem trace_mem_of_treeAct_eq {π : Type*} [Group π] {F' : Type*} [Field F'] [Algebra ℂ F']
    (ρ : π →* SL(2, F')) (O : ValuationSubring F') (γ : π) (v : BruhatTits.TreeVertex O F')
    (hv : RepresentationCurve.treeAct ρ O γ v = v) :
    Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) F') ∈ O := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective v
  set g := Matrix.SpecialLinearGroup.toGL (ρ γ) with hg
  have hv' : (QuotientGroup.mk (g * h) : BruhatTits.TreeVertex O F') = QuotientGroup.mk h := hv
  have h1 : (g * h)⁻¹ * h ∈ BruhatTits.treeVertexStabilizer O F' := QuotientGroup.eq.1 hv'
  have h2 : h⁻¹ * g * h ∈ BruhatTits.treeVertexStabilizer O F' := by
    have := inv_mem h1
    simp only [mul_inv_rev, inv_inv, mul_assoc] at this ⊢
    exact this
  have h3 : h⁻¹ * g * h ∈ ((BruhatTits.integralGL2 O F' : Set (GL (Fin 2) F')) *
      (Subgroup.center (GL (Fin 2) F') : Set (GL (Fin 2) F'))) := by
    rw [← Subgroup.mul_normal]; exact h2
  obtain ⟨k, hk, z, hz, hkz⟩ := Set.mem_mul.1 h3
  have hk' : k ∈ (Matrix.GeneralLinearGroup.map (algebraMap O F')).range := hk
  obtain ⟨k0, rfl⟩ := MonoidHom.mem_range.1 hk'
  obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  set K : GL (Fin 2) F' := Matrix.GeneralLinearGroup.map (algebraMap O F') k0 with hKdef
  have hK : ∀ i j, (K : Matrix (Fin 2) (Fin 2) F') i j ∈ O := fun i j => ((k0 : Matrix _ _ O) i j).2
  have hKinv : ∀ i j, ((K⁻¹ : GL (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') i j ∈ O :=
    fun i j => (((k0⁻¹ : GL (Fin 2) O) : Matrix _ _ O) i j).2
  have hmat : (K : Matrix (Fin 2) (Fin 2) F') * Matrix.scalar (Fin 2) c =
      ((h⁻¹ * g * h : GL (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') := by
    rw [hc, ← Units.val_mul, hkz]
  have hdet : Matrix.det (K : Matrix (Fin 2) (Fin 2) F') * (c * c) = 1 := by
    have e := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two] at e
    rw [e, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
    exact Matrix.SpecialLinearGroup.det_coe (ρ γ)
  have hcc : c * c ∈ O := by
    have e2 : Matrix.det ((K⁻¹ : GL (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') *
        Matrix.det (K : Matrix (Fin 2) (Fin 2) F') = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    have e3 : c * c = Matrix.det ((K⁻¹ : GL (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') := by
      calc c * c = (Matrix.det ((K⁻¹ : GL (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') *
            Matrix.det (K : Matrix (Fin 2) (Fin 2) F')) * (c * c) := by rw [e2, one_mul]
        _ = Matrix.det ((K⁻¹ : GL (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') := by
          rw [mul_assoc, hdet, mul_one]
    rw [e3, Matrix.det_fin_two]
    exact sub_mem (mul_mem (hKinv 0 0) (hKinv 1 1)) (mul_mem (hKinv 0 1) (hKinv 1 0))
  have hcO : c ∈ O := by
    rcases O.mem_or_inv_mem c with h' | h'
    · exact h'
    · by_cases hc0 : c = 0
      · rw [hc0]; exact zero_mem O
      · have := mul_mem hcc h'
        rwa [mul_assoc, mul_inv_cancel₀ hc0, mul_one] at this
  have htr : Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) F') =
      Matrix.trace ((h⁻¹ * g * h : GL (Fin 2) F') : Matrix (Fin 2) (Fin 2) F') := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul h, mul_inv_cancel,
      Units.val_one, one_mul]
    rfl
  rw [htr, ← hmat, Matrix.trace_fin_two, Matrix.scalar_apply, Matrix.mul_diagonal,
    Matrix.mul_diagonal]
  exact add_mem (mul_mem (hK 0 0) hcO) (mul_mem (hK 1 1) hcO)

/-- Agreement: `γ` acts on `KZ` through `toGL (ρ γ)`. -/
theorem treeAct_token_toGL (γ : Multiplicative ℤ) :
    RepresentationCurve.treeAct ratRep placeInfty.1 γ
        (BruhatTits.treeBase placeInfty.1 (RatFunc ℂ)) =
      QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL (ratRep γ)) := by
  change (QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL (ratRep γ) * 1) :
    BruhatTits.TreeVertex placeInfty.1 (RatFunc ℂ)) = _
  rw [mul_one]

/-- At `∞`, `ρ(1)` moves the base vertex. -/
theorem treeAct_infty_moves_base :
    RepresentationCurve.treeAct ratRep placeInfty.1 (Multiplicative.ofAdd 1)
      (BruhatTits.treeBase placeInfty.1 (RatFunc ℂ)) ≠
        BruhatTits.treeBase placeInfty.1 (RatFunc ℂ) := fun hv =>
  X_not_mem_placeInfty (by
    have := trace_mem_of_treeAct_eq ratRep placeInfty.1 _ _ hv
    rwa [trace_ratRep_one] at this)

/-- At the ideal point `∞` the action of `ℤ` on the tree is non-trivial. -/
theorem ratRep_isNontrivialTreeAction_infty :
    RepresentationCurve.IsNontrivialTreeAction ratRep placeInfty.1 := fun v =>
  ⟨Multiplicative.ofAdd 1, fun hv => X_not_mem_placeInfty (by
    have := trace_mem_of_treeAct_eq ratRep placeInfty.1 _ v hv
    rwa [trace_ratRep_one] at this)⟩

/-- Non-instance: at `X = 0` the representation is integral, so it fixes `KZ`. -/
theorem ratRep_not_isNontrivialTreeAction_X :
    ¬ RepresentationCurve.IsNontrivialTreeAction ratRep placeX.1 := fun hnt => by
  obtain ⟨γ, hγ⟩ := hnt (BruhatTits.treeBase placeX.1 (RatFunc ℂ))
  exact hγ (treeAct_fix_of_integral ratRep placeX.1 γ fun i j =>
    poly_mem_placeX ((polyRep γ : Matrix (Fin 2) (Fin 2) ℂ[X]) i j))

/-- `ℤ ≅ HNN(1, 1, 1, id)`. -/
def intHNN : Multiplicative ℤ ≃*
    HNNExtension PUnit.{1} ⊥ ⊥ (MulEquiv.refl (⊥ : Subgroup PUnit.{1})) :=
  MonoidHom.toMulEquiv (zpowersHom _ HNNExtension.t)
    (HNNExtension.lift 1 (Multiplicative.ofAdd 1) fun _ => by
      simp only [MonoidHom.one_apply, mul_one, MulEquiv.refl_apply, one_mul])
    (MonoidHom.ext_mint (by
      simp only [MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat,
        pow_one, HNNExtension.lift_t, MonoidHom.id_apply]))
    (HNNExtension.hom_ext
      (MonoidHom.ext fun x => by rw [Subsingleton.elim x 1]; simp only [map_one]) (by
        simp only [MonoidHom.coe_comp, Function.comp_apply, HNNExtension.lift_t, zpowersHom_apply,
          toAdd_ofAdd, zpow_ofNat, pow_one, MonoidHom.id_apply]))

/-- `ℤ` splits non-trivially (as an HNN extension of the trivial group). -/
theorem splits_int : Group.SplitsNontrivially (Multiplicative ℤ) :=
  Or.inr ⟨PUnit.{1}, inferInstance, ⊥, ⊥, MulEquiv.refl _, ⟨intHNN⟩⟩

/-- Degenerate: the trivial group does not split. -/
theorem not_splits_punit : ¬ Group.SplitsNontrivially PUnit.{1} := by
  have : Subsingleton (Subgroup PUnit.{1}) := Subgroup.subsingleton_iff.2 inferInstance
  rintro (⟨A, hA, -⟩ | ⟨H, _, A, B, φ, ⟨e⟩⟩)
  · exact hA true (Subsingleton.elim _ _)
  · let f : HNNExtension H A B φ →* Multiplicative ℤ :=
      HNNExtension.lift 1 (Multiplicative.ofAdd 1) fun _ => by
        simp only [MonoidHom.one_apply, mul_one, one_mul]
    have h1 : f HNNExtension.t = Multiplicative.ofAdd 1 := HNNExtension.lift_t _ _ _
    have h2 : f HNNExtension.t = 1 := by
      rw [← e.apply_symm_apply HNNExtension.t, Subsingleton.elim (e.symm HNNExtension.t) 1,
        map_one, map_one]
    exact absurd (h1.symm.trans h2) (by decide)

/-- Non-instance: the finite group `ℤ/6`, generated by its proper subgroups `⟨2⟩` and `⟨3⟩`, does
not split (an abelian group is no amalgam of proper subgroups, and a finite one maps onto no `ℤ`).
Kills M15: `ℤ/3 ∗ ℤ/2 → ℤ/6` is onto but not injective. -/
theorem not_splits_zmod6 : ¬ Group.SplitsNontrivially (Multiplicative (ZMod 6)) := by
  rintro (⟨A, hA, hbij⟩ | ⟨H, _, A, B, φ, ⟨e⟩⟩)
  · exact not_bijective_amalgam_of_comm mul_comm A hA hbij
  · let f : HNNExtension H A B φ →* Multiplicative ℤ :=
      HNNExtension.lift 1 (Multiplicative.ofAdd 1) fun _ => by
        simp only [MonoidHom.one_apply, mul_one, one_mul]
    have h6 : ∀ g : Multiplicative (ZMod 6), g ^ 6 = 1 := by decide
    have h1 : f HNNExtension.t ^ 6 = Multiplicative.ofAdd 6 := by
      rw [HNNExtension.lift_t]; rfl
    have h2 : f HNNExtension.t ^ 6 = 1 := by
      rw [← e.apply_symm_apply HNNExtension.t, ← map_pow, ← map_pow, h6, map_one, map_one]
    exact absurd (h1.symm.trans h2) (by decide)

/-- The generators `s`, `sr` of `D∞`. -/
def dinfGen : Bool → DihedralGroup 0
  | true => DihedralGroup.sr 0
  | false => DihedralGroup.sr 1

/-- The two order-two subgroups `⟨s⟩`, `⟨sr⟩` of `D∞`. -/
def dinfA (b : Bool) : Subgroup (DihedralGroup 0) := Subgroup.zpowers (dinfGen b)

/-- The amalgam `⟨s⟩ ∗_{⟨s⟩ ∩ ⟨sr⟩} ⟨sr⟩`. -/
abbrev DinfPushout : Type :=
  Monoid.PushoutI (φ := fun b => Subgroup.inclusion
    (show dinfA true ⊓ dinfA false ≤ dinfA b by cases b; exacts [inf_le_right, inf_le_left]))

/-- The map from the amalgam to `D∞`. -/
def dinfLift : DinfPushout →* DihedralGroup 0 :=
  Monoid.PushoutI.lift (fun b => (dinfA b).subtype) (dinfA true ⊓ dinfA false).subtype
    (fun _ => MonoidHom.ext fun _ => rfl)

/-- `s` in the amalgam. -/
def dinfX : DinfPushout :=
  Monoid.PushoutI.of true ⟨DihedralGroup.sr 0, Subgroup.mem_zpowers (dinfGen true)⟩

/-- `sr` in the amalgam. -/
def dinfY : DinfPushout :=
  Monoid.PushoutI.of false ⟨DihedralGroup.sr 1, Subgroup.mem_zpowers (dinfGen false)⟩

theorem dinfLift_X : dinfLift dinfX = DihedralGroup.sr 0 := Monoid.PushoutI.lift_of _ _ _ _

theorem dinfLift_Y : dinfLift dinfY = DihedralGroup.sr 1 := Monoid.PushoutI.lift_of _ _ _ _

theorem dinfX_mul_self : dinfX * dinfX = 1 := by
  have e : (⟨DihedralGroup.sr 0, Subgroup.mem_zpowers (dinfGen true)⟩ : dinfA true) *
      ⟨DihedralGroup.sr 0, Subgroup.mem_zpowers (dinfGen true)⟩ = 1 :=
    Subtype.ext (DihedralGroup.sr_mul_self 0)
  rw [dinfX, ← map_mul, e, map_one]

theorem dinfY_mul_self : dinfY * dinfY = 1 := by
  have e : (⟨DihedralGroup.sr 1, Subgroup.mem_zpowers (dinfGen false)⟩ : dinfA false) *
      ⟨DihedralGroup.sr 1, Subgroup.mem_zpowers (dinfGen false)⟩ = 1 :=
    Subtype.ext (DihedralGroup.sr_mul_self 1)
  rw [dinfY, ← map_mul, e, map_one]

theorem dinf_zpow_mul_X (i : ℤ) :
    (dinfX * dinfY) ^ i * dinfX = dinfX * (dinfX * dinfY) ^ (-i) := by
  have hx : dinfX⁻¹ = dinfX := inv_eq_of_mul_eq_one_right dinfX_mul_self
  have hy : dinfY⁻¹ = dinfY := inv_eq_of_mul_eq_one_right dinfY_mul_self
  have h1 : dinfX * (dinfX * dinfY) * dinfX⁻¹ = (dinfX * dinfY)⁻¹ := by
    rw [hx, mul_inv_rev, hx, hy, ← mul_assoc, dinfX_mul_self, one_mul]
  have h2 : (dinfX * (dinfX * dinfY) * dinfX⁻¹) ^ (-i) = ((dinfX * dinfY)⁻¹) ^ (-i) := by
    rw [h1]
  rw [conj_zpow, inv_zpow', neg_neg] at h2
  rw [← h2, inv_mul_cancel_right]

theorem dinf_normalForm_of (b : Bool) (g : dinfA b) : ∃ m : ℤ,
    (Monoid.PushoutI.of b g : DinfPushout) = (dinfX * dinfY) ^ m ∨
      (Monoid.PushoutI.of b g : DinfPushout) = dinfX * (dinfX * dinfY) ^ m := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have e : (⟨dinfGen b ^ k, hg⟩ : dinfA b) = ⟨dinfGen b, Subgroup.mem_zpowers _⟩ ^ k :=
    Subtype.ext (by simp only [SubgroupClass.coe_zpow])
  rw [e, map_zpow]
  cases b
  · change ∃ m : ℤ, dinfY ^ k = (dinfX * dinfY) ^ m ∨ dinfY ^ k = dinfX * (dinfX * dinfY) ^ m
    rcases zpow_eq_one_or_self dinfY_mul_self k with h | h
    · exact ⟨0, Or.inl (by rw [h, zpow_zero])⟩
    · exact ⟨1, Or.inr (by rw [h, zpow_one, ← mul_assoc, dinfX_mul_self, one_mul])⟩
  · change ∃ m : ℤ, dinfX ^ k = (dinfX * dinfY) ^ m ∨ dinfX ^ k = dinfX * (dinfX * dinfY) ^ m
    rcases zpow_eq_one_or_self dinfX_mul_self k with h | h
    · exact ⟨0, Or.inl (by rw [h, zpow_zero])⟩
    · exact ⟨0, Or.inr (by rw [h, zpow_zero, mul_one])⟩

theorem dinf_normalForm (p : DinfPushout) :
    ∃ m : ℤ, p = (dinfX * dinfY) ^ m ∨ p = dinfX * (dinfX * dinfY) ^ m := by
  induction p using Monoid.PushoutI.induction_on with
  | of b g => exact dinf_normalForm_of b g
  | base h =>
    rw [← Monoid.PushoutI.of_apply_eq_base _ true h]
    exact dinf_normalForm_of true _
  | mul p q hp hq =>
    obtain ⟨a, rfl | rfl⟩ := hp <;> obtain ⟨b, rfl | rfl⟩ := hq
    · exact ⟨a + b, Or.inl (zpow_add _ a b).symm⟩
    · exact ⟨-a + b, Or.inr (by rw [← mul_assoc, dinf_zpow_mul_X, mul_assoc, ← zpow_add])⟩
    · exact ⟨a + b, Or.inr (by rw [mul_assoc, ← zpow_add])⟩
    · exact ⟨-a + b, Or.inl (by
        rw [mul_assoc, ← mul_assoc ((dinfX * dinfY) ^ a), dinf_zpow_mul_X, ← mul_assoc,
          ← mul_assoc, dinfX_mul_self, one_mul, ← zpow_add])⟩

theorem dinfLift_w_zpow (m : ℤ) : dinfLift ((dinfX * dinfY) ^ m) = DihedralGroup.r 1 ^ m := by
  rw [map_zpow, map_mul, dinfLift_X, dinfLift_Y, DihedralGroup.sr_mul_sr, sub_zero]

/-- `D∞ = ℤ/2 ∗ ℤ/2` splits non-trivially, as an amalgam (the left clause). -/
theorem splits_dihedral : Group.SplitsNontrivially (DihedralGroup 0) := by
  refine Or.inl ⟨dinfA, fun b h => ?_, fun p q hpq => ?_, fun d => ?_⟩
  · have key : ∀ u v : DihedralGroup 0, u * v = v * u := by
      intro u v
      have hu : u ∈ dinfA b := by rw [h]; exact Subgroup.mem_top u
      have hv : v ∈ dinfA b := by rw [h]; exact Subgroup.mem_top v
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
      rw [← zpow_add, add_comm, zpow_add]
    have := key (DihedralGroup.r 1) (DihedralGroup.sr 0)
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at this
    have h2 := DihedralGroup.sr.inj this
    rw [zero_sub, zero_add] at h2
    exact absurd (h2 : (-1 : ℤ) = 1) (by decide)
  · change dinfLift p = dinfLift q at hpq
    obtain ⟨a, rfl | rfl⟩ := dinf_normalForm p <;> obtain ⟨b, rfl | rfl⟩ := dinf_normalForm q <;>
      simp only [map_mul, dinfLift_w_zpow, dinfLift_X, DihedralGroup.r_one_zpow,
        DihedralGroup.sr_mul_r, zero_add] at hpq
    · rw [Int.cast_inj.1 (DihedralGroup.r.inj hpq)]
    · cases hpq
    · cases hpq
    · rw [Int.cast_inj.1 (DihedralGroup.sr.inj hpq)]
  · rcases d with k | k <;> obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
    · exact ⟨(dinfX * dinfY) ^ m, (dinfLift_w_zpow m).trans (DihedralGroup.r_one_zpow m)⟩
    · refine ⟨dinfX * (dinfX * dinfY) ^ m, ?_⟩
      change dinfLift _ = _
      rw [map_mul, dinfLift_X, dinfLift_w_zpow, DihedralGroup.r_one_zpow, DihedralGroup.sr_mul_r,
        zero_add]

/-- Dictionary: `x` is not an ideal point iff the generic point `χ` factors through the valuation
ring `O_x`, i.e. the map from the smooth model to `C` is defined at `x`. -/
theorem not_isIdealPoint_iff_factors {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) :
    ¬ C.IsIdealPoint x ↔ ∃ φ : characterRing ℂ 2 π →+* x.1,
      x.1.subtype.comp φ = (C.χ : characterRing ℂ 2 π →+* F) := by
  constructor
  · intro h
    exact ⟨RingHom.codRestrict (C.χ : characterRing ℂ 2 π →+* F) x.1
      (fun a => not_not.1 fun ha => h ⟨a, ha⟩), RingHom.ext fun _ => rfl⟩
  · rintro ⟨φ, hφ⟩ ⟨a, ha⟩
    have h1 : x.1.subtype (φ a) ∈ x.1 := (φ a).2
    exact ha ((congrArg (· ∈ x.1) (RingHom.congr_fun hφ a)).mp h1)

/-- At the test curve: `∞` is ideal, so `χ` does not factor through `O_∞`. -/
theorem curveZ_not_factors_infty : ¬ ∃ φ : characterRing ℂ 2 (Multiplicative ℤ) →+* placeInfty.1,
    placeInfty.1.subtype.comp φ = (curveZ.χ : characterRing ℂ 2 _ →+* RatFunc ℂ) :=
  fun h => (not_isIdealPoint_iff_factors curveZ placeInfty).2 h curveZ_isIdealPoint_infty

/-- At the place `X = 0`, which is not ideal, the centre `χ⁻¹(m_x)` is a closed point of the curve,
`[evalRep 0]`: a regular function vanishes there iff its value on `C` has a zero at `X = 0`. -/
theorem curveZ_centre_placeX : ∃ p ∈ curveZ.points, ∀ a,
    a ∈ p.asIdeal ↔ (Polynomial.idealX ℂ).valuation (RatFunc ℂ) (curveZ.χ a) < 1 := by
  refine ⟨sl2CharacterVariety.mk (evalRep 0), curveZ_points_eval 0, fun a => ?_⟩
  have hχ : curveZ.χ a = algebraMap ℂ[X] (RatFunc ℂ)
      (SLRepRing.lift (R := ℂ) polyRep (a : SLRepRing ℂ 2 _)) := ratRep_lift _
  have hev : a ∈ (sl2CharacterVariety.mk (evalRep 0)).asIdeal ↔
      SLRepRing.lift (R := ℂ) (evalRep 0) (a : SLRepRing ℂ 2 _) = 0 := Iff.rfl
  rw [hχ, hev, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem, Polynomial.idealX_span,
    Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  change SLRepRing.lift (R := ℂ) ((Matrix.SpecialLinearGroup.map
    (Polynomial.aeval (0 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ).toRingHom).comp polyRep)
      (a : SLRepRing ℂ 2 _) = 0 ↔ _
  rw [lift_map_apply, Polynomial.coe_aeval_eq_eval]

/-- The prime of the curve: `ker χ` is a prime ideal of `ℂ[X(π)]`. -/
theorem characterCurve_ker_isPrime {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) : (RingHom.ker C.χ).IsPrime :=
  RingHom.ker_isPrime _

/-- The action on the tree is an action: `γδ` acts as `γ` after `δ`. -/
theorem treeAct_mul {π : Type*} [Group π] {F' : Type*} [Field F'] [Algebra ℂ F']
    (ρ : π →* SL(2, F')) (O : ValuationSubring F') (γ δ : π) (v : BruhatTits.TreeVertex O F') :
    RepresentationCurve.treeAct ρ O (γ * δ) v =
      RepresentationCurve.treeAct ρ O γ (RepresentationCurve.treeAct ρ O δ v) := by
  show Matrix.SpecialLinearGroup.toGL (ρ (γ * δ)) • v =
    Matrix.SpecialLinearGroup.toGL (ρ γ) • Matrix.SpecialLinearGroup.toGL (ρ δ) • v
  rw [map_mul, map_mul, mul_smul]

/-- The classifying map sends `Tr j(g)` to `tr ρ(g)`, in any degree. -/
theorem lift_characterTrace_sln {π : Type*} {S : Type*} [Group π] [CommRing S] [Algebra ℂ S]
    {n : ℕ} (ρ : π →* SL(n, S)) (g : π) : SLRepRing.lift (R := ℂ) ρ (characterTrace ℂ n π g :
      SLRepRing ℂ n π) = Matrix.trace (ρ g : Matrix (Fin n) (Fin n) S) := by
  change SLRepRing.lift (R := ℂ) ρ (Matrix.trace (universalRep ℂ n π g :
    Matrix (Fin n) (Fin n) _)) = _
  simp only [Matrix.trace, Matrix.diag, map_sum]
  exact Finset.sum_congr rfl fun i _ => MvPolynomial.aeval_X (R := ℂ)
    (fun y : π × Fin n × Fin n => (ρ y.1 : Matrix (Fin n) (Fin n) S) y.2.1 y.2.2) (g, i, i)

/-- The classifying map of `SL_n(f) ∘ ρ` is `f` after the classifying map of `ρ`. -/
theorem lift_map_apply_sln {π : Type*} [Group π] {S T : Type*} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] {n : ℕ} (f : S →ₐ[ℂ] T) (ρ : π →* SL(n, S))
    (a : SLRepRing ℂ n π) :
    SLRepRing.lift (R := ℂ) ((Matrix.SpecialLinearGroup.map f.toRingHom).comp ρ) a =
      f (SLRepRing.lift (R := ℂ) ρ a) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change MvPolynomial.aeval (fun x : π × Fin n × Fin n =>
      f ((ρ x.1 : Matrix (Fin n) (Fin n) S) x.2.1 x.2.2)) p =
    f (MvPolynomial.aeval (fun x : π × Fin n × Fin n =>
      (ρ x.1 : Matrix (Fin n) (Fin n) S) x.2.1 x.2.2) p)
  rw [MvPolynomial.comp_aeval_apply]

/-- `[[X, 0, 1], [1, 0, 0], [0, 1, 0]] ∈ SL₃(ℂ[X])`. -/
def genMatrix3 : SL(3, ℂ[X]) :=
  ⟨!![Polynomial.X, 0, 1; 1, 0, 0; 0, 1, 0], by
    simp only [Matrix.det_fin_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero,
      Matrix.cons_val, mul_one, sub_self, add_zero, zero_add, sub_zero]⟩

/-- The representation `ℤ → SL₃(ℂ[X])`, `1 ↦ genMatrix3`. -/
def polyRep3 : Multiplicative ℤ →* SL(3, ℂ[X]) := zpowersHom _ genMatrix3

/-- The representation `ℤ → SL₃(ℂ(X))`, `1 ↦ genMatrix3`. -/
def ratRep3 : Multiplicative ℤ →* SL(3, RatFunc ℂ) :=
  (Matrix.SpecialLinearGroup.map (algebraMap ℂ[X] (RatFunc ℂ))).comp polyRep3

/-- The point `ℂ[X_3(ℤ)] → ℂ(X)` classifying `ratRep3`. -/
def ratChi3 : characterRing ℂ 3 (Multiplicative ℤ) →ₐ[ℂ] RatFunc ℂ :=
  (SLRepRing.lift (R := ℂ) ratRep3).comp (characterRing ℂ 3 (Multiplicative ℤ)).val

theorem ratRep3_lift (a : SLRepRing ℂ 3 (Multiplicative ℤ)) :
    SLRepRing.lift (R := ℂ) ratRep3 a =
      algebraMap ℂ[X] (RatFunc ℂ) (SLRepRing.lift (R := ℂ) polyRep3 a) :=
  lift_map_apply_sln (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)) polyRep3 a

theorem polyRep3_one : polyRep3 (Multiplicative.ofAdd 1) = genMatrix3 := by
  simp only [polyRep3, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one]

theorem ratRep3_one_00 :
    (ratRep3 (Multiplicative.ofAdd 1) : Matrix (Fin 3) (Fin 3) (RatFunc ℂ)) 0 0 = RatFunc.X := by
  change algebraMap ℂ[X] (RatFunc ℂ)
    ((polyRep3 (Multiplicative.ofAdd 1) : Matrix (Fin 3) (Fin 3) ℂ[X]) 0 0) = _
  rw [polyRep3_one]
  exact RatFunc.algebraMap_X

theorem trace_ratRep3_one :
    Matrix.trace (ratRep3 (Multiplicative.ofAdd 1) : Matrix (Fin 3) (Fin 3) (RatFunc ℂ)) =
      RatFunc.X := by
  rw [Matrix.trace_fin_three]
  change algebraMap ℂ[X] (RatFunc ℂ)
      ((polyRep3 (Multiplicative.ofAdd 1) : Matrix (Fin 3) (Fin 3) ℂ[X]) 0 0) +
    algebraMap ℂ[X] (RatFunc ℂ)
      ((polyRep3 (Multiplicative.ofAdd 1) : Matrix (Fin 3) (Fin 3) ℂ[X]) 1 1) +
    algebraMap ℂ[X] (RatFunc ℂ)
      ((polyRep3 (Multiplicative.ofAdd 1) : Matrix (Fin 3) (Fin 3) ℂ[X]) 2 2) = _
  rw [polyRep3_one]
  simp only [genMatrix3, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, RatFunc.algebraMap_X, Matrix.cons_val_one, map_zero, add_zero,
    Matrix.cons_val]

/-- `ℂ(X)` is generated by the image of `ratChi3` (it holds `t_1 = X`). -/
theorem curve3_gen : IntermediateField.adjoin ℂ (Set.range ratChi3) = ⊤ :=
  eq_top_iff.2 <| RatFunc.adjoin_X.symm.le.trans <|
    IntermediateField.adjoin_simple_le_iff.2 <| IntermediateField.subset_adjoin (F := ℂ)
      (S := Set.range ratChi3) ⟨characterTrace ℂ 3 _ (Multiplicative.ofAdd 1),
        (lift_characterTrace_sln ratRep3 _).trans trace_ratRep3_one⟩

/-- The character curve of `X_3(ℤ)` through `ratRep3` (`t_1 = X`), with function field `ℂ(X)`.
Witness: uncited. -/
def curve3 : SLnCharacterCurve (Multiplicative ℤ) 3 (RatFunc ℂ) where
  χ := ratChi3
  trdeg := trdeg_ratFunc
  gen := curve3_gen

/-- A curve of degree two, read as one of `SLnCharacterCurve _ 2 _` (the same fields). -/
def characterCurveToSLn {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) : SLnCharacterCurve π 2 F :=
  ⟨C.χ, C.trdeg, C.gen⟩

/-- Test, off the case `n = 2`: there is a curve in `X_3(ℤ)` whose trace function is `3` at the
unit (the degree, not `2`) and `X` at the generator. -/
theorem sln_traceFn_one_three : ∃ C : SLnCharacterCurve (Multiplicative ℤ) 3 (RatFunc ℂ),
    C.slnTraceFn 1 = 3 ∧ C.slnTraceFn (Multiplicative.ofAdd 1) = RatFunc.X :=
  ⟨⟨ratChi3, trdeg_ratFunc, curve3_gen⟩, (lift_characterTrace_sln ratRep3 1).trans (by
    rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat]),
    (lift_characterTrace_sln ratRep3 _).trans trace_ratRep3_one⟩

/-- The place at `∞` is an ideal point of the degree-three curve (`t_1 = X`). -/
theorem curve3_isSLnIdealPoint_infty : curve3.IsSLnIdealPoint placeInfty :=
  ⟨characterTrace ℂ 3 _ (Multiplicative.ofAdd 1), by
    have := X_not_mem_placeInfty
    rwa [← trace_ratRep3_one, ← lift_characterTrace_sln] at this⟩

/-- Non-instance: the place `X = 0` is not an ideal point of the degree-three curve. -/
theorem curve3_not_isSLnIdealPoint_X : ¬ curve3.IsSLnIdealPoint placeX := by
  rintro ⟨a, ha⟩
  apply ha
  change SLRepRing.lift (R := ℂ) ratRep3 (a : SLRepRing ℂ 3 _) ∈ placeX.1
  rw [ratRep3_lift]
  exact poly_mem_placeX _

/-- Degenerate: no curve of characters of degree `0` (`ℂ[X_0(π)] = ℂ`). -/
theorem no_slnCharacterCurve_zero {π : Type} [Group π] (F : Type) [Field F] [Algebra ℂ F] :
    IsEmpty (SLnCharacterCurve π 0 F) := by
  refine ⟨fun C => trdeg_ne_one_of_top_eq_bot ?_ C.trdeg⟩
  have hbot : ∀ a : SLRepRing ℂ 0 π, a ∈ (⊥ : Subalgebra ℂ (SLRepRing ℂ 0 π)) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c => exact Algebra.mem_bot.2 ⟨c, rfl⟩
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p x _ => exact x.2.1.elim0
  have hrange : Set.range C.χ ⊆ ((⊥ : IntermediateField ℂ F) : Set F) := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hbot (a : SLRepRing ℂ 0 π))
    have : a = algebraMap ℂ _ c := Subtype.ext hc.symm
    rw [this, AlgHom.commutes]
    exact IntermediateField.algebraMap_mem _ c
  rw [← C.gen]
  exact le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 hrange)

/-- Agreement at `n = 2`: the trace functions of a curve and of its degree-two reading agree. -/
theorem characterCurveToSLn_slnTraceFn {π : Type*} [Group π] {F : Type*} [Field F]
    [Algebra ℂ F] (C : CharacterCurve π F) (γ : π) :
    (characterCurveToSLn C).slnTraceFn γ = C.traceFn γ := rfl

/-- Agreement at `n = 2`: the closed points agree. -/
theorem characterCurveToSLn_slnPoints {π : Type*} [Group π] {F : Type*} [Field F]
    [Algebra ℂ F] (C : CharacterCurve π F) :
    (characterCurveToSLn C).slnPoints = C.points := rfl

/-- Agreement at `n = 2`: the ideal points agree. -/
theorem characterCurveToSLn_isSLnIdealPoint {π : Type*} [Group π] {F : Type*} [Field F]
    [Algebra ℂ F] (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) :
    (characterCurveToSLn C).IsSLnIdealPoint x ↔ C.IsIdealPoint x := Iff.rfl

/-- Non-instance at `n = 2`: the point `[ρ']` of `X(ℤ²)` is not on the degree-two reading of
`curveZZ`. -/
theorem curveZZ_sln_not_mem_slnPoints :
    sl2CharacterVariety.mk negRep ∉ (characterCurveToSLn curveZZ).slnPoints :=
  curveZZ_not_mem_points_negRep

/-- Non-trivial actions on trees are the non-trivial vertex actions of `π` through `ρ`. -/
theorem isNontrivialTreeAction_iff_vertexAction {π : Type*} [Group π] {F' : Type*} [Field F']
    [Algebra ℂ F'] (ρ : π →* SL(2, F')) (O : ValuationSubring F') :
    RepresentationCurve.IsNontrivialTreeAction ρ O ↔
      @IsNontrivialVertexAction π (BruhatTits.TreeVertex O F') _
        (MulAction.compHom _ (Matrix.SpecialLinearGroup.toGL.comp ρ)) := by
  let := MulAction.compHom (BruhatTits.TreeVertex O F') (Matrix.SpecialLinearGroup.toGL.comp ρ)
  refine forall_congr' fun v => ?_
  rw [Ne, Subgroup.eq_top_iff', not_forall]
  exact exists_congr fun γ => Iff.rfl

/-- At `∞` the action of `ℤ` on the tree through `ratRep` is a non-trivial vertex
action. -/
theorem ratRep_isNontrivialVertexAction_infty :
    @IsNontrivialVertexAction (Multiplicative ℤ) (BruhatTits.TreeVertex placeInfty.1 (RatFunc ℂ)) _
      (MulAction.compHom _ (Matrix.SpecialLinearGroup.toGL.comp ratRep)) :=
  (isNontrivialTreeAction_iff_vertexAction ratRep placeInfty.1).1
    ratRep_isNontrivialTreeAction_infty

/-- `ℤ` acting on itself by translation is a non-trivial vertex action. -/
theorem vertexAction_mul_self : IsNontrivialVertexAction (Multiplicative ℤ) (Multiplicative ℤ) :=
  fun v h => by
    have h1 : Multiplicative.ofAdd (1 : ℤ) • v = v :=
      MulAction.mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top _)
    rw [smul_eq_mul, mul_eq_right] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- Non-instance: `ℤ` acting on its subsets by translation fixes the vertex `∅` (though it moves
`{1}`), so the action is not non-trivial. -/
theorem not_vertexAction_set :
    ¬ IsNontrivialVertexAction (Multiplicative ℤ) (Set (Multiplicative ℤ)) := fun h =>
  h ∅ ((Subgroup.eq_top_iff' _).2 fun _ => MulAction.mem_stabilizer_iff.2 (Set.smul_set_empty))

/-- The generic point of `C`, with values in the valuation ring of a place `x` that is not
ideal. -/
def chiInPlace {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) (h : ¬ C.IsIdealPoint x) :
    characterRing ℂ 2 π →+* x.1 :=
  RingHom.codRestrict (C.χ : characterRing ℂ 2 π →+* F) x.1
    (fun a => not_not.1 fun ha => h ⟨a, ha⟩)

/-- The centre `χ⁻¹(m_x)` of a place `x` that is not ideal: the ideal of `ℂ[X(π)]` of the regular
functions of `C` that vanish at `x`. -/
def centre {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) (h : ¬ C.IsIdealPoint x) :
    Ideal (characterRing ℂ 2 π) :=
  (IsLocalRing.maximalIdeal x.1).comap (chiInPlace C x h)

/-- Membership in the centre: `a` vanishes at `x` iff `χ a = 0` or `(χ a)⁻¹` is not integral
at `x`. -/
theorem mem_centre_iff {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) (h : ¬ C.IsIdealPoint x)
    (a : characterRing ℂ 2 π) :
    a ∈ centre C x h ↔ C.χ a = 0 ∨ (C.χ a)⁻¹ ∉ x.1 := by
  rw [centre, Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or]
  rfl

/-- `X⁻¹` is not integral at the place `X = 0`. -/
theorem inv_X_not_mem_placeX : RatFunc.X⁻¹ ∉ placeX.1 := fun hX => by
  have h' : (Polynomial.idealX ℂ).valuation (RatFunc ℂ) RatFunc.X⁻¹ ≤ 1 := hX
  rw [map_inv₀, Polynomial.valuation_X_eq_neg_one, ← WithZero.exp_neg, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at h'
  omega

/-- A ring map from a field into a field generated over `ℂ` by a set in its range, whose range
holds the constants, is onto. -/
theorem surjective_of_adjoin_eq_top {K F : Type*} [Field K] [Field F] [Algebra ℂ F]
    (φ : K →+* F) {S : Set F} (hS : IntermediateField.adjoin ℂ S = ⊤)
    (hsub : S ⊆ Set.range φ) (halg : ∀ c : ℂ, algebraMap ℂ F c ∈ Set.range φ) :
    Function.Surjective φ := by
  let T : IntermediateField ℂ F :=
    φ.fieldRange.toIntermediateField fun c => RingHom.mem_fieldRange.2 (halg c)
  have hle : IntermediateField.adjoin ℂ S ≤ T :=
    IntermediateField.adjoin_le_iff.2 fun _ hs => RingHom.mem_fieldRange.2 (hsub hs)
  intro y
  have hy : y ∈ IntermediateField.adjoin ℂ S := hS ▸ IntermediateField.mem_top
  exact RingHom.mem_fieldRange.1 (hle hy)

/-- Two `ℂ`-algebra maps from one ring into fields that they generate, with the same kernel, differ
by a `ℂ`-isomorphism of the fields: both fields are the fraction field of the quotient by the
kernel. -/
theorem exists_algEquiv_of_ker_eq {R : Type*} [CommRing R] [Algebra ℂ R] {F₁ F₂ : Type*}
    [Field F₁] [Algebra ℂ F₁] [Field F₂] [Algebra ℂ F₂] (χ₁ : R →ₐ[ℂ] F₁) (χ₂ : R →ₐ[ℂ] F₂)
    (g₁ : IntermediateField.adjoin ℂ (Set.range χ₁) = ⊤)
    (g₂ : IntermediateField.adjoin ℂ (Set.range χ₂) = ⊤)
    (hk : RingHom.ker χ₁ = RingHom.ker χ₂) :
    ∃ e : F₁ ≃ₐ[ℂ] F₂, ∀ a, e (χ₁ a) = χ₂ a := by
  have : (RingHom.ker χ₁).IsPrime := RingHom.ker_isPrime _
  let f₁ : R ⧸ RingHom.ker χ₁ →+* F₁ :=
    Ideal.Quotient.lift _ (χ₁ : R →+* F₁) fun a ha => RingHom.mem_ker.1 ha
  let f₂ : R ⧸ RingHom.ker χ₁ →+* F₂ :=
    Ideal.Quotient.lift _ (χ₂ : R →+* F₂) fun a ha => RingHom.mem_ker.1 (hk ▸ ha)
  have hf₁ : Function.Injective f₁ := by
    refine (injective_iff_map_eq_zero f₁).2 fun d hd => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hd)
  have hf₂ : Function.Injective f₂ := by
    refine (injective_iff_map_eq_zero f₂).2 fun d hd => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hk ▸ RingHom.mem_ker.2 hd)
  let φ₁ : FractionRing (R ⧸ RingHom.ker χ₁) →+* F₁ := IsFractionRing.lift hf₁
  let φ₂ : FractionRing (R ⧸ RingHom.ker χ₁) →+* F₂ := IsFractionRing.lift hf₂
  have hφ₁ (a : R) : φ₁ (algebraMap _ _ (Ideal.Quotient.mk _ a)) = χ₁ a :=
    IsFractionRing.lift_algebraMap hf₁ _
  have hφ₂ (a : R) : φ₂ (algebraMap _ _ (Ideal.Quotient.mk _ a)) = χ₂ a :=
    IsFractionRing.lift_algebraMap hf₂ _
  have s₁ : Function.Surjective φ₁ :=
    surjective_of_adjoin_eq_top φ₁ g₁ (fun _ ⟨a, ha⟩ => ⟨_, (hφ₁ a).trans ha⟩)
      fun c => ⟨_, (hφ₁ (algebraMap ℂ R c)).trans (χ₁.commutes c)⟩
  have s₂ : Function.Surjective φ₂ :=
    surjective_of_adjoin_eq_top φ₂ g₂ (fun _ ⟨a, ha⟩ => ⟨_, (hφ₂ a).trans ha⟩)
      fun c => ⟨_, (hφ₂ (algebraMap ℂ R c)).trans (χ₂.commutes c)⟩
  let e₁ := RingEquiv.ofBijective φ₁ ⟨φ₁.injective, s₁⟩
  let e₂ := RingEquiv.ofBijective φ₂ ⟨φ₂.injective, s₂⟩
  let e : F₁ ≃+* F₂ := e₁.symm.trans e₂
  have key (a : R) : e (χ₁ a) = χ₂ a := by
    have h1 : e₁.symm (χ₁ a) = algebraMap _ _ (Ideal.Quotient.mk _ a) :=
      e₁.symm_apply_eq.2 (hφ₁ a).symm
    change φ₂ (e₁.symm (χ₁ a)) = _
    rw [h1, hφ₂]
  refine ⟨AlgEquiv.ofRingEquiv (f := e) fun c => ?_, key⟩
  rw [← χ₁.commutes c, key, χ₂.commutes]

/-- A `ℂ`-algebra map from a ring onto a generating subset of a field `F₁` and one into a field
`F₂`, with the same kernel: the second factors through the first by an embedding `F₁ → F₂`. -/
theorem exists_algHom_of_ker_eq {R : Type*} [CommRing R] [Algebra ℂ R] {F₁ F₂ : Type*}
    [Field F₁] [Algebra ℂ F₁] [Field F₂] [Algebra ℂ F₂] (χ₁ : R →ₐ[ℂ] F₁) (χ₂ : R →ₐ[ℂ] F₂)
    (g₁ : IntermediateField.adjoin ℂ (Set.range χ₁) = ⊤)
    (hk : RingHom.ker χ₁ = RingHom.ker χ₂) :
    ∃ ι : F₁ →ₐ[ℂ] F₂, ∀ a, ι (χ₁ a) = χ₂ a := by
  have : (RingHom.ker χ₁).IsPrime := RingHom.ker_isPrime _
  let f₁ : R ⧸ RingHom.ker χ₁ →+* F₁ :=
    Ideal.Quotient.lift _ (χ₁ : R →+* F₁) fun a ha => RingHom.mem_ker.1 ha
  let f₂ : R ⧸ RingHom.ker χ₁ →+* F₂ :=
    Ideal.Quotient.lift _ (χ₂ : R →+* F₂) fun a ha => RingHom.mem_ker.1 (hk ▸ ha)
  have hf₁ : Function.Injective f₁ := by
    refine (injective_iff_map_eq_zero f₁).2 fun d hd => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hd)
  have hf₂ : Function.Injective f₂ := by
    refine (injective_iff_map_eq_zero f₂).2 fun d hd => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hk ▸ RingHom.mem_ker.2 hd)
  let φ₁ : FractionRing (R ⧸ RingHom.ker χ₁) →+* F₁ := IsFractionRing.lift hf₁
  let φ₂ : FractionRing (R ⧸ RingHom.ker χ₁) →+* F₂ := IsFractionRing.lift hf₂
  have hφ₁ (a : R) : φ₁ (algebraMap _ _ (Ideal.Quotient.mk _ a)) = χ₁ a :=
    IsFractionRing.lift_algebraMap hf₁ _
  have hφ₂ (a : R) : φ₂ (algebraMap _ _ (Ideal.Quotient.mk _ a)) = χ₂ a :=
    IsFractionRing.lift_algebraMap hf₂ _
  have s₁ : Function.Surjective φ₁ :=
    surjective_of_adjoin_eq_top φ₁ g₁ (fun _ ⟨a, ha⟩ => ⟨_, (hφ₁ a).trans ha⟩)
      fun c => ⟨_, (hφ₁ (algebraMap ℂ R c)).trans (χ₁.commutes c)⟩
  let e₁ := RingEquiv.ofBijective φ₁ ⟨φ₁.injective, s₁⟩
  let ι : F₁ →+* F₂ := φ₂.comp e₁.symm.toRingHom
  have key (a : R) : ι (χ₁ a) = χ₂ a := by
    have h1 : e₁.symm (χ₁ a) = algebraMap _ _ (Ideal.Quotient.mk _ a) :=
      e₁.symm_apply_eq.2 (hφ₁ a).symm
    change φ₂ (e₁.symm (χ₁ a)) = _
    rw [h1, hφ₂]
  refine ⟨{ ι with commutes' := fun c => ?_ }, key⟩
  change ι (algebraMap ℂ F₁ c) = _
  rw [← χ₁.commutes c, key, χ₂.commutes]

theorem not_isIdealPoint_iff_range_subset {π : Type*} [Group π] {F : Type*} [Field F]
    [Algebra ℂ F] (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) :
    ¬ C.IsIdealPoint x ↔ Set.range C.χ ⊆ x.1 := by
  constructor
  · rintro h _ ⟨a, rfl⟩
    exact not_not.1 fun ha => h ⟨a, ha⟩
  · rintro h ⟨a, ha⟩
    exact ha (h ⟨a, rfl⟩)

/-- Dictionary, in any degree: `x` is not an ideal point of a curve of `X_n(π)` iff the range of
its generic point lies in the valuation ring of `x`. -/
theorem not_isSLnIdealPoint_iff_range_subset {π : Type*} [Group π] {n : ℕ} {F : Type*} [Field F]
    [Algebra ℂ F] (C : SLnCharacterCurve π n F) (x : FunctionField.Place ℂ F) :
    ¬ C.IsSLnIdealPoint x ↔ Set.range C.χ ⊆ x.1 := by
  constructor
  · rintro h _ ⟨a, rfl⟩
    exact not_not.1 fun ha => h ⟨a, ha⟩
  · rintro h ⟨a, ha⟩
    exact ha (h ⟨a, rfl⟩)

theorem curveZ_range_sub_X : Set.range curveZ.χ ⊆ placeX.1 :=
  (not_isIdealPoint_iff_range_subset curveZ placeX).1 curveZ_not_isIdealPoint_X

/-- Edge: at the ideal point `∞` the range of `χ` is not in the valuation ring (`t_1 = X` is
not integral there). -/
theorem curveZ_not_range_sub_infty : ¬ Set.range curveZ.χ ⊆ placeInfty.1 :=
  fun h => (not_isIdealPoint_iff_range_subset curveZ placeInfty).2 h curveZ_isIdealPoint_infty

/-- The prime of the curve of degree `n`: `ker χ` is a prime ideal of `ℂ[X_n(π)]`. -/
theorem slnCharacterCurve_ker_isPrime {π : Type*} [Group π] {n : ℕ} {F : Type*} [Field F]
    [Algebra ℂ F] (C : SLnCharacterCurve π n F) : (RingHom.ker C.χ).IsPrime :=
  RingHom.ker_isPrime _

/-- The centre of a place that is not ideal is a prime ideal of `ℂ[X(π)]`. -/
theorem centre_isPrime {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) (h : ¬ C.IsIdealPoint x) :
    (centre C x h).IsPrime :=
  Ideal.comap_isPrime _ _

/-- The centre of a place that is not ideal contains the prime `ker χ` of the curve. -/
theorem ker_le_centre {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) (h : ¬ C.IsIdealPoint x) :
    RingHom.ker C.χ ≤ centre C x h := fun a ha =>
  (mem_centre_iff C x h a).2 (Or.inl (RingHom.mem_ker.1 ha))

/-- The centre of a place that is not ideal, once maximal, is a closed point of `C`. -/
theorem centre_mem_points {π : Type*} [Group π] {F : Type*} [Field F] [Algebra ℂ F]
    (C : CharacterCurve π F) (x : FunctionField.Place ℂ F) (h : ¬ C.IsIdealPoint x)
    (hm : (centre C x h).IsMaximal) :
    (⟨centre C x h, hm⟩ : sl2CharacterVariety π) ∈ C.points :=
  ker_le_centre C x h

/-- At the place `X = 0` of the test curve, `t_1 = X` lies in the centre (it vanishes
there). -/
theorem curveZ_trace_mem_centre_X :
    characterTrace ℂ 2 _ (Multiplicative.ofAdd 1) ∈
      centre curveZ placeX curveZ_not_isIdealPoint_X := by
  rw [mem_centre_iff]
  right
  have e : curveZ.χ (characterTrace ℂ 2 _ (Multiplicative.ofAdd 1)) = RatFunc.X :=
    curveZ_traceFn_gen
  rw [e]
  exact inv_X_not_mem_placeX

/-- Non-instance: the constant `t_0 = 2` does not lie in the centre at `X = 0` (the centre is a
proper ideal). -/
theorem curveZ_trace_one_not_mem_centre_X :
    characterTrace ℂ 2 _ 1 ∉ centre curveZ placeX curveZ_not_isIdealPoint_X := by
  rw [mem_centre_iff]
  have e : curveZ.χ (characterTrace ℂ 2 (Multiplicative ℤ) 1) = algebraMap ℂ (RatFunc ℂ) 2 := by
    change curveZ.traceFn 1 = _
    rw [curveZ_traceFn_eq, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
      Fintype.card_fin, map_ofNat]
    rfl
  rw [e, ← map_inv₀]
  rintro (h2 | h2)
  · exact two_ne_zero ((map_eq_zero_iff _ (algebraMap ℂ (RatFunc ℂ)).injective).1 h2)
  · exact h2 (placeX.2.2 _)

/-- A curve of characters is determined by its prime up to isomorphism: two curves of `X(π)` with
the same prime `ker χ` have `ℂ`-isomorphic function fields, by an isomorphism carrying one generic
point to the other. -/
theorem characterCurve_unique_of_ker_eq {π : Type*} [Group π] {F₁ F₂ : Type*} [Field F₁]
    [Algebra ℂ F₁] [Field F₂] [Algebra ℂ F₂] (C₁ : CharacterCurve π F₁)
    (C₂ : CharacterCurve π F₂) (hk : RingHom.ker C₁.χ = RingHom.ker C₂.χ) :
    ∃ e : F₁ ≃ₐ[ℂ] F₂, ∀ a, e (C₁.χ a) = C₂.χ a :=
  exists_algEquiv_of_ker_eq C₁.χ C₂.χ C₁.gen C₂.gen hk

end IdealPointSanity
