/-
The unified invariant of homology balls is multiplicative.
-/
import Canon.Aarhus.Proofs.LMOComparison
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Functor
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedSeries
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor
import Canon.Lemmas.FurtherTheory.CylinderValues.Laws
import Canon.Lemmas.LieSuper.SlTwoMultiplicative
import Canon.Lemmas.StatementNotions.RelativeCobordism.HalfTurn
import Canon.Lemmas.WRT.OhtsukiCongruence.Monomial
import Canon.WRT.OhtsukiSeries.Proofs.SourceForm
import Canon.WRT.PerturbativeInvariant.Proofs.SlTwoWeight
import Canon.WRT.Unified.LMO.Proofs

/-!
# The unified invariant of homology balls

A Lagrangian cobordism between discs is a homology ball: capped with a ball it is an integral
homology sphere, which has a unified invariant in the Habiro ring.  This invariant depends only on
the class of the cobordism, and it carries stacks of homology balls, and sums along the side, to
products.

The expansion of the unified invariant at `q = exp ħ` is the weight of `sl_2` of the Århus integral,
which is a value of the LMO functor, and the functor respects composition.

## Main results

* `ComplementaryLemmas.exists_ballInvariant`: the invariant as a function of the class.
* `ComplementaryLemmas.isUnifiedSurgeryValue_eq_mul`: it carries stacks to products.
-/

open CategoryTheory FiniteTypeFoundations Jacobi
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

/-- The expansion of an element of the Habiro ring at `q = exp ħ`. -/
def hbarExpansion : HabiroRingB →+* PowerSeries ℂ :=
  (PowerSeries.map (algebraMap ℚ ℂ)).comp (OhtsukiLaplace.toHbar.comp
    ((PowerSeries.map (Int.castRingHom ℚ)).comp (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one)))

/-- The expansion at `q = exp ħ` determines an element of the Habiro ring. -/
theorem hbarExpansion_injective : Function.Injective hbarExpansion :=
  (PowerSeries.map_injective _ (algebraMap ℚ ℂ).injective).comp
    (OhtsukiLaplace.toHbar_injective.comp
      ((PowerSeries.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))).comp
        (HabiroRingB.taylor_injective IsOfFinOrder.one)))

/-- The unified invariant at `q = exp ħ` is the weight of `sl_2` of the Århus integral. -/
theorem hbarExpansion_eq {X : BordismB.ClosedOrientedManifold 3} {J : HabiroRingB}
    (hJ : WRT.IsUnifiedSurgeryValue X.carrier X.orientation J) {z : Space.Completed ℂ}
    (hz : Aarhus.IsValue X z) : hbarExpansion J = slWeightSeries ℂ 2 z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJ.1
  have hX : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier :=
    ⟨h1, h2, h3, h4, h5, inferInstance⟩
  have hord : Manifold3.firstHomologyOrder X.carrier = 1 := Nat.card_unique
  obtain ⟨-, ⟨w, hw⟩, hzw⟩ := Aarhus.integral_eq_lmo_proved X hX
  have hn : LMO.IsNormalizedValue X z := ⟨hX, w, hw, fun d => by
    have := hzw z w hz hw d
    rw [hord, Nat.cast_one, inv_one, one_pow, one_smul, GradedCompletion.component_apply,
      GradedCompletion.component_apply] at this
    rw [hord, Nat.cast_one, one_pow, one_smul, this]⟩
  have hx := ((ComparisonTheorems.OhtsukiSeries.isRationalOhtsukiSeries_iff_exists X hJ.1 _).2
    ⟨_, hJ.isOhtsukiSeries_taylor, rfl⟩).isPerturbativePSUSeries
  have h := (WRT.slWeightSeries_two_eq_perturbativeSeries_proved X hX).2.2 _ z hx hn
  rwa [hord, Nat.cast_one, inv_one, one_smul, ← OhtsukiLaplace.toHbar_apply] at h

/-- Without colours, series of trivalent graphs are composed by multiplication. -/
theorem comp_val_of_ofClosed {x z : TsA ℚ 0 0} {a b : Space.Completed ℚ}
    (hx : x.1 = JacobiSeries.ofClosed _ a) (hz : z.1 = JacobiSeries.ofClosed _ b) :
    (TsA.comp x z).1 = JacobiSeries.ofClosed _ (a * b) := by
  have hl : TsA.tensor x (TsA.id ℚ 0) = x := Subtype.ext <| by
    simp only [TsA.tensor, TsA.id_zero_val, map_one, mul_one, hx, recolour_ofClosed]
  have hr : TsA.tensor (TsA.id ℚ 0) z = z := Subtype.ext <| by
    simp only [TsA.tensor, TsA.id_zero_val, map_one, one_mul, hz, recolour_ofClosed]
  have h := TsA.tensor_comp x (TsA.id ℚ 0) (TsA.id ℚ 0) z
  rw [TsA.comp_id, TsA.id_comp, hl, hr] at h
  rw [h]
  simp only [TsA.tensor, hx, hz, recolour_ofClosed]
  simp only [← ofClosedHom_apply, map_mul]

/-- The Århus integral of homology balls is a function of the class, and it carries stacks to
products. -/
theorem exists_ballIntegral :
    ∃ v : LagrangianClass 0 0 → Space.Completed ℚ,
      (∀ (M : Cobordism 0 0) (hM : M.IsLagrangian), (∃ X, M.IsCappedBy X) ∧
        ∀ X : BordismB.ClosedOrientedManifold 3, M.IsCappedBy X →
          Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier ∧
          Aarhus.IsValue X
            (Space.Completed.baseChange (algebraMap ℚ ℂ) (v (LagrangianClass.mk M hM)))) ∧
      v (LagrangianClass.mk (Cobordism.identity 0) (Cobordism.isLagrangian_identity 0)) = 1 ∧
      ∀ a b, v (LagrangianClass.comp a b) = v a * v b := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_lmoFunctor_proved.1
  obtain ⟨F, hF, -, hval, -, hclosed⟩ := exists_lmoFunctor_proved.2 Φ hΦ hΦ'
  have key : ∀ c : LagrangianClass 0 0, ∃ (y : Space.Completed ℚ) (z : TsA ℚ 0 0),
      IsLMOValue Φ 1 1 c.1 z ∧ z.1 = JacobiSeries.ofClosed _ y := fun c => by
    obtain ⟨M, hM, -⟩ := c.2
    obtain ⟨⟨X, hX⟩, h⟩ := hclosed c M hM
    obtain ⟨-, z, y, hz, hy, -⟩ := h X hX
    exact ⟨y, z, hz, hy⟩
  choose v z hz hv using key
  have hinj : ∀ (c : LagrangianClass 0 0) (y : Space.Completed ℚ) (x : TsA ℚ 0 0),
      IsLMOValue Φ 1 1 c.1 x → x.1 = JacobiSeries.ofClosed _ y → v c = y := fun c y x hx hy =>
    ofClosed_injective (Fin 0 ⊕ Fin 0) (by
      rw [← hv, ← hy, (FurtherTheory.CylinderValues.existsUnique_of_functor F hF hval
        (w := 1) (v := 1) rfl rfl c).unique (hz c) hx])
  refine ⟨v, fun M hM => ?_, ?_, fun a b => ?_⟩
  · obtain ⟨h, h'⟩ := hclosed (LagrangianClass.mk M hM) M rfl
    refine ⟨h, fun X hX => ⟨(h' X hX).1, ?_⟩⟩
    obtain ⟨-, x, y, hx, hy, hxy⟩ := h' X hX
    exact (hxy _).2 (congrArg _ (hinj _ y x hx hy))
  · refine hinj _ 1 (TsA.id ℚ 0) (FurtherTheory.CylinderValues.isLMOValue_identity_of_functor
      F hF hval (w := 1) rfl) ?_
    rw [TsA.id_zero_val, ← ofClosedHom_apply, map_one]
  · rw [mul_comm]
    exact hinj _ _ _ (FurtherTheory.CylinderValues.isLMOValue_comp_of_functor F hF hval
      (w := 1) (x := 1) (v := 1) rfl rfl rfl (hz a) (hz b)) (comp_val_of_ofClosed (hv b) (hv a))

/-- Between discs the sum along the side is the stack. -/
theorem tensor_eq_comp (a b : CobordismClass 0 0) :
    CobordismClass.tensor a b = CobordismClass.comp a b := by
  have h := CobordismClass.comp_tensor a (CobordismClass.mk (Cobordism.identity 0))
    (CobordismClass.mk (Cobordism.identity 0)) b
  rw [CobordismClass.comp_identity, CobordismClass.identity_comp] at h
  exact h.symm.trans (congrArg₂ CobordismClass.comp
    (StatementNotions.RelativeCobordism.tensor_identity_zero a)
    (StatementNotions.RelativeCobordism.identity_zero_tensor b))

/-- **The unified invariant of homology balls.**  The unified invariant of the homology sphere got
by capping a homology ball depends only on the class of the ball.  It is `1` for the product over
the disc, and it carries stacks and sums along the side to products. -/
theorem exists_ballInvariant :
    ∃ J : LagrangianClass 0 0 → HabiroRingB,
      (∀ (M : Cobordism 0 0) (hM : M.IsLagrangian) (X : BordismB.ClosedOrientedManifold 3),
        M.IsCappedBy X → ∀ K : HabiroRingB,
          WRT.IsUnifiedSurgeryValue X.carrier X.orientation K ↔ K = J (LagrangianClass.mk M hM)) ∧
      J (LagrangianClass.mk (Cobordism.identity 0) (Cobordism.isLagrangian_identity 0)) = 1 ∧
      (∀ a b, J (LagrangianClass.comp a b) = J a * J b) ∧
      ∀ a b, J (LagrangianClass.tensor a b) = J a * J b := by
  obtain ⟨v, hv, h1, hmul⟩ := exists_ballIntegral
  have key : ∀ c : LagrangianClass 0 0, ∃ J : HabiroRingB, hbarExpansion J =
      slWeightSeries ℂ 2 (Space.Completed.baseChange (algebraMap ℚ ℂ) (v c)) := by
    rintro ⟨_, M, rfl, hM⟩
    obtain ⟨⟨X, hX⟩, h⟩ := hv M hM
    obtain ⟨K, hK⟩ := WRT.exists_isUnifiedSurgeryValue X.carrier X.orientation (h X hX).1
    exact ⟨K, hbarExpansion_eq hK (h X hX).2⟩
  choose J hJ using key
  have hcomp : ∀ a b, J (LagrangianClass.comp a b) = J a * J b := fun a b =>
    hbarExpansion_injective (by
      rw [map_mul, hJ, hJ, hJ, hmul, map_mul, slWeightSeries_two_mul])
  refine ⟨J, fun M hM X hX K => ?_, hbarExpansion_injective ?_, hcomp, fun a b => ?_⟩
  · have h := (hv M hM).2 X hX
    have key : ∀ K, WRT.IsUnifiedSurgeryValue X.carrier X.orientation K →
        K = J (LagrangianClass.mk M hM) := fun K hK =>
      hbarExpansion_injective ((hbarExpansion_eq hK h.2).trans (hJ _).symm)
    refine ⟨key K, fun e => ?_⟩
    obtain ⟨K', hK'⟩ := WRT.exists_isUnifiedSurgeryValue X.carrier X.orientation h.1
    rwa [e, ← key K' hK']
  · rw [hJ, h1, map_one, slWeightSeries_two_one, map_one]
  · exact (congrArg J (Subtype.ext (tensor_eq_comp a.1 b.1))).trans (hcomp a b)

/-- **The unified invariant carries stacks of homology balls to products.** -/
theorem isUnifiedSurgeryValue_eq_mul {M N P : Cobordism 0 0} (hP : Cobordism.IsComposite M N P)
    (hM : M.IsLagrangian) (hN : N.IsLagrangian) {X Y Z : BordismB.ClosedOrientedManifold 3}
    (hX : M.IsCappedBy X) (hY : N.IsCappedBy Y) (hZ : P.IsCappedBy Z) {J K L : HabiroRingB}
    (hJ : WRT.IsUnifiedSurgeryValue X.carrier X.orientation J)
    (hK : WRT.IsUnifiedSurgeryValue Y.carrier Y.orientation K)
    (hL : WRT.IsUnifiedSurgeryValue Z.carrier Z.orientation L) : L = J * K := by
  obtain ⟨I, hI, -, hmul, -⟩ := exists_ballInvariant
  rw [(hI M hM X hX J).1 hJ, (hI N hN Y hY K).1 hK,
    (hI P (hM.of_isComposite hP hN) Z hZ L).1 hL, ← hmul]
  exact congrArg I (Subtype.ext (CobordismClass.comp_mk hP).symm)

end ComplementaryLemmas
