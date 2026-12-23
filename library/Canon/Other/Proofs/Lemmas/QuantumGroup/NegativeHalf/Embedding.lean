import Canon.Other.Proofs.Lemmas.QuantumGroup.Triangular.Model
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Embedding

/-!
# The map of `f` to the quantum group is injective

The model of the triangular decomposition carries `f` as the quotient of the words in the `F_i`.
-/

noncomputable section

open Finsupp

namespace Canon.NegativeHalf

open RootDatum.TriangularModel (Carrier Pos opF opFWord serreSpan repr)

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)

/-- The augmentation of the coefficient algebra of the model. -/
def posAugmentation : Pos D qVar →ₐ[RatFunc ℚ] RatFunc ℚ :=
  RingQuot.liftAlgHom (RatFunc ℚ) ⟨FreeAlgebra.lift (RatFunc ℚ) 0, fun a b h => by
    obtain ⟨i, j, -, rfl, rfl⟩ := h
    rw [CartanDatum.map_quantumSerre]
    simp [CartanDatum.quantumSerre]⟩

/-- The model maps to `f`: a word in the `F_i` goes to the same word in the `θ_i`. -/
def ofCarrier : Carrier R qVar →ₗ[RatFunc ℚ] NegativeHalf D :=
  lsum (RatFunc ℚ) fun t =>
    (posAugmentation (D := D)).toLinearMap.smulRight ((t.1.map theta).prod)

lemma ofCarrier_single (w : List I) (γ : X) (y : Pos D qVar) :
    ofCarrier R (single (w, γ) y) = posAugmentation y • (w.map (theta (D := D))).prod := by
  simp [ofCarrier]

lemma ofCarrier_opF (i : I) (z : Carrier R qVar) :
    ofCarrier R (opF R qVar i z) = theta i * ofCarrier R z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  | single t y =>
    obtain ⟨w, γ⟩ := t
    rw [RootDatum.TriangularModel.opF_single, ofCarrier_single, ofCarrier_single]
    simp

lemma ofCarrier_serre {i j : I} (h : i ≠ j) (z : Carrier R qVar) :
    ofCarrier R (D.quantumSerre qVar (opF R qVar) i j z) = 0 := by
  have hpow : ∀ (l : I) (m : ℕ) (y : Carrier R qVar),
      ofCarrier R ((opF R qVar l ^ m) y) = theta l ^ m * ofCarrier R y := by
    intro l m y
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ofCarrier_opF, ih, pow_succ', mul_assoc]
  have e : ofCarrier R (D.quantumSerre qVar (opF R qVar) i j z) =
      D.quantumSerre qVar (theta (D := D)) i j * ofCarrier R z := by
    simp only [CartanDatum.quantumSerre, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
      map_smul, Module.End.mul_apply, hpow, ofCarrier_opF, Finset.sum_mul, smul_mul_assoc,
      mul_assoc]
  rw [e, quantumSerre_theta h, zero_mul]

lemma serreSpan_le_ker : serreSpan R qVar ≤ LinearMap.ker (ofCarrier R) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, i, j, z, hij, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  induction w with
  | nil => exact ofCarrier_serre R hij z
  | cons l w ih => rw [RootDatum.TriangularModel.opFWord_cons, ofCarrier_opF, ih, mul_zero]

/-- The map from the quotient of the model. -/
def ofQuotient : Carrier R qVar ⧸ serreSpan R qVar →ₗ[RatFunc ℚ] NegativeHalf D :=
  (serreSpan R qVar).liftQ (ofCarrier R) (serreSpan_le_ker R)

lemma ofQuotient_repr (x : NegativeHalf D) (z : Carrier R qVar ⧸ serreSpan R qVar) :
    ofQuotient R (repr R qVar (toQuantumGroup R x) z) = x * ofQuotient R z := by
  induction x using induction generalizing z with
  | algebraMap r => simp [Module.algebraMap_end_apply, ← Algebra.smul_def]
  | theta i =>
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      rw [toQuantumGroup_theta, RootDatum.TriangularModel.repr_F_mk]
      exact ofCarrier_opF R i z
  | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, add_mul]

lemma toQuantumGroup_injective : Function.Injective (toQuantumGroup R) := by
  intro x y h
  have e : ∀ u : NegativeHalf D, u = ofQuotient R (repr R qVar (toQuantumGroup R u)
      (Submodule.Quotient.mk (single ([], 0) 1))) := fun u => by
    rw [ofQuotient_repr]
    simp [ofQuotient, ofCarrier_single]
  rw [e x, e y, h]

end Canon.NegativeHalf

end
