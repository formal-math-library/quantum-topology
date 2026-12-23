import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionNonzero
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Signature
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.WordColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# The formula of Reshetikhin and Turaev on the chain mail

The chain mail labelled by the edges and the triangles has as weighted sum a multiple of the sum
over labellings of the simplicial invariants, and its signature is zero. So the formula gives it a
power of the square root of the dimension times the state sum.

## Main results

* `Canon.ChainMail.colouringSum_word`
* `Canon.ChainMail.reshetikhinTuraevFormula_word`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ChainMail

open SlicedTangle StateSum

universe v u z t

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)]
  {V : Type t} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  {m : ℕ} (ec : T.Simplex 1 → Fin m) (dc : T.Simplex 2 → Fin m)

open Classical in
/-- The weighted sum of the chain mail labelled by edges and triangles is the dimension to the
number of triangles times the weighted sum over labellings of the simplicial invariants. -/
theorem colouringSum_word (hb : Function.Bijective (Sum.elim ec dc))
    (hd : (word T ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).IsComponentLabelled) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    colouringSum k C (word T ec dc) hd =
      sphericalDim k C ^ Fintype.card (T.Simplex 2) *
        ∑ j : T.Simplex 1 → SimpleClass C,
          simplicialInvariant k T (fun e => (j e).rep) * ∏ e, qdim k (j e).rep := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  let E := Equiv.ofBijective _ hb
  let Φ : ((T.Simplex 1 → SimpleClass C) × (T.Simplex 2 → SimpleClass C)) ≃
      (Fin m → SimpleClass C) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (E.arrowCongr (Equiv.refl _))
  have hΦ₁ : ∀ j g e, Φ (j, g) (ec e) = j e := fun j g e => by
    have : E.symm (ec e) = Sum.inl e := E.symm_apply_eq.2 rfl
    simp [Φ, Equiv.sumArrowEquivProdArrow, this]
  have hΦ₂ : ∀ j g s, Φ (j, g) (dc s) = g s := fun j g s => by
    have : E.symm (dc s) = Sum.inr s := E.symm_apply_eq.2 rfl
    simp [Φ, Equiv.sumArrowEquivProdArrow, this]
  have key : ∀ j g, (∏ i, qdim k (Φ (j, g) i).rep) *
      endScalar k (X := 𝟙_ C) ((word T ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
        (fun i => (Φ (j, g) i).rep) (noCouponMap fun i => (Φ (j, g) i).rep)) =
      (∏ e, qdim k (j e).rep) * ((∏ s, qdim k (g s).rep) *
        endScalar k (X := 𝟙_ C) ((word T (fun e => (j e).rep) (fun s => (g s).rep) :
          SlicedTangle C (NoCoupon C) [] []).eval (fun X => X) (noCouponMap fun X => X))) := by
    intro j g
    rw [← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg (endScalar k (X := 𝟙_ C)) ?_)
    · rw [← Fintype.prod_equiv E (fun x => qdim k (Φ (j, g) (E x)).rep) _ fun x => rfl,
        Fintype.prod_sum_type]
      simp [E, hΦ₁, hΦ₂]
    · refine (eval_colourStrands (fun i => (Φ (j, g) i).rep) (fun X => X) _).symm.trans ?_
      rw [colourStrands_word]
      simp only [Function.comp_def, hΦ₁, hΦ₂]
  rw [colouringSum]
  refine (Finset.sum_congr (s₂ := (Finset.univ : Finset (Fin m → SimpleClass C))) (by ext; simp)
    fun _ _ => rfl).trans ((Equiv.sum_comp Φ fun f => (∏ i, qdim k (f i).rep) *
      endScalar k (X := 𝟙_ C) ((word T ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
        (fun i => (f i).rep) (noCouponMap fun i => (f i).rep))).symm.trans ?_)
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [key, ← Finset.mul_sum]
  rw [sum_qdim_mul_eval_word]
  ring

open Classical in
/-- **The formula on the chain mail**: a power of the square root of the dimension times the
state sum. -/
theorem reshetikhinTuraevFormula_word {D : k} (hD : D ^ 2 = sphericalDim k C)
    (hb : Function.Bijective (Sum.elim ec dc))
    (hd : (word T ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).IsComponentLabelled)
    {L : SpatialFramedLink}
    (hL : (word T ec dc :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    reshetikhinTuraevFormula k C D L (word T ec dc) hd =
      D ^ ((2 * Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 2) : ℤ) -
          Fintype.card (T.Simplex 1) - 1) *
        stateSum k T (fun s : SimpleClass C => s.rep) (isCompleteSimpleFamily_rep k) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have hinj := hb.injective
  have hσ := sigmaPos_eq_sigmaNeg_word T ec dc (fun a b h => Sum.inr.inj (hinj h))
    (fun e s h => Sum.inr_ne_inl (hinj (a₁ := Sum.inr s) (a₂ := Sum.inl e) h)) hd hL
  have hS : sphericalDim k C ≠ 0 :=
    sphericalDim_ne_zero_of_isModularCategory
  have hD0 : D ≠ 0 := fun h => hS (by rw [← hD, h, zero_pow two_ne_zero])
  have hK : categoryDimension k (fun s : SimpleClass C => s.rep) (isCompleteSimpleFamily_rep k) =
      sphericalDim k C := by
    simp only [categoryDimension, familyDimension, sphericalDim]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hm : m = Fintype.card (T.Simplex 1) + Fintype.card (T.Simplex 2) := by
    simpa using (Fintype.card_of_bijective hb).symm
  rw [reshetikhinTuraevFormula, hσ, sub_self, zpow_zero, mul_one, colouringSum_word T ec dc hb hd,
    stateSum, hK, ← hD, hm]
  have hexp : D ^ ((2 * Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 2) : ℤ) -
      Fintype.card (T.Simplex 1) - 1) =
      (D ^ 2) ^ Fintype.card (T.Simplex 0) * (D ^ 2) ^ Fintype.card (T.Simplex 2) *
        (D ^ (Fintype.card (T.Simplex 1) + Fintype.card (T.Simplex 2) + 1))⁻¹ := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ hD0]
    congr 1
    push_cast
    ring
  rw [hexp, inv_pow]
  field_simp

end Canon.ChainMail
