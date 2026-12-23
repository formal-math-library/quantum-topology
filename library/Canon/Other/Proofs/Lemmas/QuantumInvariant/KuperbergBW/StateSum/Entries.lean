import Canon.Other.Proofs.Lemmas.HopfAlgebra.RegularCharacter
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The tetrahedra and triangles of a state sum of modules, in bases

For the modules over an involutory Hopf algebra the functional of a tetrahedron is a sum, over
indices at its six edges, of products of the entries of the states of its faces, and the copairing
of the states of a triangle with their duals is the average over the integral: a trace in the dual
algebra of three basis functionals times the matrices of the three corresponding elements, one on
each side, with the antipode on the middle side.
-/

open CategoryTheory MonoidalCategory Module Coalgebra
open scoped TensorProduct

namespace Canon.InvolutoryHopf

noncomputable section

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A]

/-- Six nested sums in another order. -/
theorem sum_six_comm {M X₁ X₂ X₃ X₄ X₅ X₆ : Type*} [AddCommMonoid M] [Fintype X₁] [Fintype X₂]
    [Fintype X₃] [Fintype X₄] [Fintype X₅] [Fintype X₆] (F : X₁ → X₂ → X₃ → X₄ → X₅ → X₆ → M) :
    ∑ j, ∑ d, ∑ b, ∑ c, ∑ a, ∑ e, F j d b c a e = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ j, F j d b c a e := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.2.1, x.2.2.1, x.2.2.2.1, x.2.1, x.2.2.2.2.2, x.1)
      invFun := fun y => (y.2.2.2.2.2, y.2.2.2.1, y.2.1, y.2.2.1, y.1, y.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Six nested sums in a third order. -/
theorem sum_six_comm' {M X₁ X₂ X₃ X₄ X₅ X₆ : Type*} [AddCommMonoid M] [Fintype X₁] [Fintype X₂]
    [Fintype X₃] [Fintype X₄] [Fintype X₅] [Fintype X₆] (F : X₁ → X₂ → X₃ → X₄ → X₅ → X₆ → M) :
    ∑ j, ∑ e, ∑ a, ∑ d, ∑ c, ∑ b, F j e a d c b = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ j, F j e a d c b := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.1, x.2.2.2.2.2, x.2.2.2.2.1, x.2.2.2.1, x.2.1, x.1)
      invFun := fun y => (y.2.2.2.2.2, y.2.2.2.2.1, y.1, y.2.2.2.1, y.2.2.1, y.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

section Entries

variable {a b c : FinDimModule k A} {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  (Ba : Basis α k a) (Bb : Basis β k b) (Bc : Basis γ k c)

/-- The linear map of a morphism into a tensor product. -/
def stateLinearMap (x : b ⟶ a ⊗ c) : b →ₗ[k] a ⊗[k] c := x.hom.hom.hom

/-- The linear map of a morphism out of a tensor product. -/
def dualLinearMap (y : a ⊗ c ⟶ b) : a ⊗[k] c →ₗ[k] b := y.hom.hom.hom

/-- The entry of a state of a triangle at indices on the sides opposite the vertices `0`, `1`,
`2`. -/
def stateEntry (p : α) (r : β) (q : γ) : (b ⟶ a ⊗ c) →ₗ[k] k where
  toFun x := (Ba.tensorProduct Bc).repr (stateLinearMap x (Bb r)) (p, q)
  map_add' x y := (congrFun (congrArg DFunLike.coe
    (map_add (Ba.tensorProduct Bc).repr (stateLinearMap x (Bb r))
      (stateLinearMap y (Bb r)))) (p, q)).trans rfl
  map_smul' t x := (congrFun (congrArg DFunLike.coe
    (map_smul (Ba.tensorProduct Bc).repr t (stateLinearMap x (Bb r)))) (p, q)).trans rfl

/-- The entry of a dual state of a triangle at indices on the sides opposite the vertices `0`,
`1`, `2`. -/
def dualEntry (p : α) (r : β) (q : γ) (y : a ⊗ c ⟶ b) : k :=
  Bb.repr (dualLinearMap y (Ba p ⊗ₜ Bc q)) r

omit [Fintype β] in
theorem stateLinearMap_apply_basis (x : b ⟶ a ⊗ c) (r : β) :
    stateLinearMap x (Bb r) = ∑ p, ∑ q, stateEntry Ba Bb Bc p r q x • (Ba p ⊗ₜ[k] Bc q) := by
  conv_lhs => rw [← (Ba.tensorProduct Bc).sum_repr (stateLinearMap x (Bb r))]
  rw [Fintype.sum_prod_type]
  simp only [Basis.tensorProduct_apply]
  rfl

omit [Fintype α] [Fintype γ] in
theorem dualLinearMap_tmul_basis (y : a ⊗ c ⟶ b) (p : α) (q : γ) :
    dualLinearMap y (Ba p ⊗ₜ Bc q) = ∑ r, dualEntry Ba Bb Bc p r q y • Bb r :=
  (Bb.sum_repr _).symm

end Entries

variable [IsInvolutoryHopf k A] [FiniteDimensional k A] [NeZero (Module.finrank k A : k)]
  (hEnd : ∀ X : FinDimModule k A, Simple X → HasScalarEnd_o k X)

section Tetrahedron

variable {a b c d e f : FinDimModule k A} {ια ιb ιc ιd ιe ιf : Type*}
  [Fintype ια] [Fintype ιb] [Fintype ιc] [Fintype ιd] [Fintype ιe] [Fintype ιf]
  (Ba : Basis ια k a) (Bb : Basis ιb k b) (Bc : Basis ιc k c) (Bd : Basis ιd k d)
  (Be : Basis ιe k e) (Bf : Basis ιf k f)

include hEnd

/-- The functional of the positive tetrahedron as a sum over indices at its edges. -/
theorem tetrahedronPos_eq_sum (β : StateSum.triangleSpace d f b)
    (δ : StateSum.triangleSpace c b a) (α : StateSum.dualTriangleSpace d e c)
    (γ : StateSum.dualTriangleSpace e f a) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    StateSum.tetrahedronPos k β δ α γ = ∑ ia, ∑ ib, ∑ ic, ∑ id, ∑ ie, ∑ if',
      stateEntry Bd Bf Bb id if' ib β * stateEntry Bc Bb Ba ic ib ia δ *
        dualEntry Bd Be Bc id ie ic α * dualEntry Be Bf Ba ie if' ia γ := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  classical
  refine Eq.trans (traceScalar_eq_trace hEnd f _) ?_
  show LinearMap.trace k f (dualLinearMap γ ∘ₗ (dualLinearMap α).rTensor a ∘ₗ
    (TensorProduct.assoc k d c a).symm.toLinearMap ∘ₗ (stateLinearMap δ).lTensor d ∘ₗ
      stateLinearMap β) = _
  set G := dualLinearMap γ ∘ₗ (dualLinearMap α).rTensor a ∘ₗ
    (TensorProduct.assoc k d c a).symm.toLinearMap ∘ₗ (stateLinearMap δ).lTensor d
  have hG : ∀ (id : ιd) (ib : ιb) (j : ιf), Bf.repr (G (Bd id ⊗ₜ[k] Bb ib)) j =
      ∑ ic, ∑ ia, stateEntry Bc Bb Ba ic ib ia δ *
        ∑ ie, dualEntry Bd Be Bc id ie ic α * dualEntry Be Bf Ba ie j ia γ := by
    intro id ib j
    show Bf.repr (dualLinearMap γ ((dualLinearMap α).rTensor a
      ((TensorProduct.assoc k d c a).symm ((stateLinearMap δ).lTensor d
          (Bd id ⊗ₜ[k] Bb ib))))) j = _
    rw [LinearMap.lTensor_tmul, stateLinearMap_apply_basis Bc Bb Ba, TensorProduct.tmul_sum]
    simp only [map_sum, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_smul,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, dualLinearMap_tmul_basis Bd Be Bc,
      TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [LinearMap.trace_eq_matrix_trace k Bf, Matrix.trace]
  calc ∑ j, (LinearMap.toMatrix Bf Bf (G ∘ₗ stateLinearMap β)).diag j
      = ∑ j, ∑ id, ∑ ib, stateEntry Bd Bf Bb id j ib β * Bf.repr (G (Bd id ⊗ₜ[k] Bb ib)) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
          stateLinearMap_apply_basis Bd Bf Bb]
        simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul]
    _ = ∑ j, ∑ id, ∑ ib, ∑ ic, ∑ ia, ∑ ie,
          stateEntry Bd Bf Bb id j ib β * stateEntry Bc Bb Ba ic ib ia δ *
            dualEntry Bd Be Bc id ie ic α * dualEntry Be Bf Ba ie j ia γ := by
        simp only [hG, Finset.mul_sum, mul_assoc]
    _ = _ := by
        exact sum_six_comm fun j id ib ic ia ie =>
          stateEntry Bd Bf Bb id j ib β * stateEntry Bc Bb Ba ic ib ia δ *
            dualEntry Bd Be Bc id ie ic α * dualEntry Be Bf Ba ie j ia γ

/-- The functional of the negative tetrahedron as a sum over indices at its edges. -/
theorem tetrahedronNeg_eq_sum (α : StateSum.triangleSpace d e c)
    (γ : StateSum.triangleSpace e f a) (β : StateSum.dualTriangleSpace d f b)
    (δ : StateSum.dualTriangleSpace c b a) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    StateSum.tetrahedronNeg k α γ β δ = ∑ ia, ∑ ib, ∑ ic, ∑ id, ∑ ie, ∑ if',
      stateEntry Bd Be Bc id ie ic α * stateEntry Be Bf Ba ie if' ia γ *
        dualEntry Bd Bf Bb id if' ib β * dualEntry Bc Bb Ba ic ib ia δ := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  classical
  refine Eq.trans (traceScalar_eq_trace hEnd f _) ?_
  show LinearMap.trace k f (dualLinearMap β ∘ₗ (dualLinearMap δ).lTensor d ∘ₗ
    (TensorProduct.assoc k d c a).toLinearMap ∘ₗ (stateLinearMap α).rTensor a ∘ₗ
      stateLinearMap γ) = _
  set G := dualLinearMap β ∘ₗ (dualLinearMap δ).lTensor d ∘ₗ
    (TensorProduct.assoc k d c a).toLinearMap ∘ₗ (stateLinearMap α).rTensor a
  have hG : ∀ (ie : ιe) (ia : ια) (j : ιf), Bf.repr (G (Be ie ⊗ₜ[k] Ba ia)) j =
      ∑ id, ∑ ic, stateEntry Bd Be Bc id ie ic α *
        ∑ ib, dualEntry Bc Bb Ba ic ib ia δ * dualEntry Bd Bf Bb id j ib β := by
    intro ie ia j
    show Bf.repr (dualLinearMap β ((dualLinearMap δ).lTensor d ((TensorProduct.assoc k d c a)
      ((stateLinearMap α).rTensor a (Be ie ⊗ₜ[k] Ba ia))))) j = _
    rw [LinearMap.rTensor_tmul, stateLinearMap_apply_basis Bd Be Bc, TensorProduct.sum_tmul]
    simp only [map_sum, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_smul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, dualLinearMap_tmul_basis Bc Bb Ba,
      TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [LinearMap.trace_eq_matrix_trace k Bf, Matrix.trace]
  calc ∑ j, (LinearMap.toMatrix Bf Bf (G ∘ₗ stateLinearMap γ)).diag j
      = ∑ j, ∑ ie, ∑ ia, stateEntry Be Bf Ba ie j ia γ * Bf.repr (G (Be ie ⊗ₜ[k] Ba ia)) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
          stateLinearMap_apply_basis Be Bf Ba]
        simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul]
    _ = ∑ j, ∑ ie, ∑ ia, ∑ id, ∑ ic, ∑ ib,
          stateEntry Bd Be Bc id ie ic α * stateEntry Be Bf Ba ie j ia γ *
            dualEntry Bd Bf Bb id j ib β * dualEntry Bc Bb Ba ic ib ia δ := by
        simp only [hG, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ie _ =>
          Finset.sum_congr rfl fun ia _ => Finset.sum_congr rfl fun id _ =>
            Finset.sum_congr rfl fun ic _ => Finset.sum_congr rfl fun ib _ => by ring
    _ = _ := by
        exact sum_six_comm' fun j ie ia id ic ib =>
          stateEntry Bd Be Bc id ie ic α * stateEntry Be Bf Ba ie j ia γ *
            dualEntry Bd Bf Bb id j ib β * dualEntry Bc Bb Ba ic ib ia δ

end Tetrahedron

section Triangle

variable {a b c : FinDimModule k A} {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] {κ : Type*} [Fintype κ] (bA : Basis κ k A)
  (Ba : Basis α k a) (Bb : Basis β k b) (Bc : Basis γ k c)

omit [IsInvolutoryHopf k A] [FiniteDimensional k A] [NeZero (Module.finrank k A : k)] in
/-- An entry of a twisted matrix unit, expanded in a basis of the algebra. -/
theorem entry_twist_tmul (P p : α) (R r : β) (Q q : γ) (u w : A) :
    (Ba.tensorProduct Bc).repr
        (average.twist b.action (FinDimModule.tensorAction a c)
          ((Bb.coord r).smulRight (Ba p ⊗ₜ[k] Bc q)) (u ⊗ₜ w) (Bb R)) (P, Q) =
      ∑ i₁, ∑ i₂, ∑ i₃, (∑ j ∈ (ℛ k u).index, bA.coord i₁ ((ℛ k u).left j) *
          bA.coord i₂ ((ℛ k u).right j) * bA.coord i₃ w) *
        (LinearMap.toMatrix Ba Ba (a.action (bA i₁)) P p *
          LinearMap.toMatrix Bc Bc (c.action (bA i₂)) Q q *
          LinearMap.toMatrix Bb Bb (b.action (HopfAlgebra.antipode k (bA i₃))) r R) := by
  have hexp : ∀ {X : Type _} [AddCommGroup X] [Module k X] (Φ : A →ₗ[k] X) (x : A),
      Φ x = ∑ i, bA.coord i x • Φ (bA i) := fun Φ x => by
    conv_lhs => rw [← bA.sum_repr x, map_sum]
    simp only [map_smul, Basis.coord_apply]
  let fa : A →ₗ[k] k :=
    Finsupp.lapply P ∘ₗ Ba.repr.toLinearMap ∘ₗ (a.action.toLinearMap.flip (Ba p))
  let fc : A →ₗ[k] k :=
    Finsupp.lapply Q ∘ₗ Bc.repr.toLinearMap ∘ₗ (c.action.toLinearMap.flip (Bc q))
  let fb : A →ₗ[k] k :=
    Bb.coord r ∘ₗ (b.action.toLinearMap.flip (Bb R)) ∘ₗ HopfAlgebra.antipode k
  calc _ = fb w * ∑ j ∈ (ℛ k u).index, fa ((ℛ k u).left j) * fc ((ℛ k u).right j) := by
        rw [twist_tmul]
        show (Ba.tensorProduct Bc).repr (FinDimModule.tensorAction a c u
          (Bb.coord r (b.action (HopfAlgebra.antipode k w) (Bb R)) • (Ba p ⊗ₜ[k] Bc q))) (P, Q) = _
        rw [map_smul, map_smul, Finsupp.smul_apply, FinDimModule.tensorAction_tmul, map_sum,
          Finsupp.finsetSum_apply, smul_eq_mul]
        refine congrArg (fb w * ·) (Finset.sum_congr rfl fun j _ => ?_)
        rw [Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
        exact mul_comm _ _
    _ = ∑ j ∈ (ℛ k u).index, ∑ i₁, ∑ i₂, ∑ i₃,
          bA.coord i₁ ((ℛ k u).left j) * bA.coord i₂ ((ℛ k u).right j) * bA.coord i₃ w *
            (fa (bA i₁) * fc (bA i₂) * fb (bA i₃)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hexp fa, hexp fc, hexp fb]
        simp only [smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₃ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [fa, fb, fc, LinearMap.toMatrix_apply]
        rfl

include hEnd

/-- The copairing of the states of a triangle with their dual states, entry by entry. -/
theorem sum_stateEntry_mul_dualEntry (P p : α) (R r : β) (Q q : γ) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    ∑ j, stateEntry Ba Bb Bc P R Q (Module.finBasis k (b ⟶ a ⊗ c) j) *
        dualEntry Ba Bb Bc p r q (StateSum.traceDual (Module.finBasis k (b ⟶ a ⊗ c)) j) =
      (Module.finrank k A : k)⁻¹ * ∑ i₁, ∑ i₂, ∑ i₃,
        regularTrace k (DualHopf k A) (DualHopf.toDual.symm (bA.coord i₁) *
          DualHopf.toDual.symm (bA.coord i₂) * DualHopf.toDual.symm (bA.coord i₃)) *
        (LinearMap.toMatrix Ba Ba (a.action (bA i₁)) P p *
          LinearMap.toMatrix Bc Bc (c.action (bA i₂)) Q q *
          LinearMap.toMatrix Bb Bb (b.action (HopfAlgebra.antipode k (bA i₃))) r R) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  let E : b →ₗ[k] a ⊗[k] c := (Bb.coord r).smulRight (Ba p ⊗ₜ[k] Bc q)
  let h : b ⟶ a ⊗ c := ⟨FGModuleCat.ofHom (average b.action (FinDimModule.tensorAction a c) E),
    fun x => (average_comm b.action (FinDimModule.tensorAction a c) E x).symm⟩
  have hdual : ∀ y : a ⊗ c ⟶ b, dualEntry Ba Bb Bc p r q y =
      StateSum.traceScalar k b (h ≫ y) := fun y => by
    rw [traceScalar_eq_trace hEnd]
    refine Eq.trans ?_ (trace_comp_average b.action (FinDimModule.tensorAction a c)
      (dualLinearMap y) (fun x => y.comm x) E).symm
    rw [show dualLinearMap y ∘ₗ E = (Bb.coord r).smulRight (dualLinearMap y (Ba p ⊗ₜ[k] Bc q)) from
      LinearMap.ext fun v => by simp [E], LinearMap.trace_smulRight]
    rfl
  simp only [hdual]
  rw [StateSum.sum_apply_mul_traceScalar]
  show (Ba.tensorProduct Bc).repr (average b.action (FinDimModule.tensorAction a c) E (Bb R))
    (P, Q) = _
  rw [average, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    ← (ℛ k (characterIntegral k A)).eq, map_sum, LinearMap.sum_apply, map_sum,
    Finsupp.finsetSum_apply]
  refine congrArg ((Module.finrank k A : k)⁻¹ * ·) ?_
  simp only [E, entry_twist_tmul bA Ba Bb Bc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₃ _ => ?_
  rw [← Finset.sum_mul]
  refine congrArg (· * _) ?_
  rw [regularTrace_dualHopf, DualHopf.toDual_mul _ _ (ℛ k (characterIntegral k A)).eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [DualHopf.toDual_mul _ _ (ℛ k ((ℛ k (characterIntegral k A)).left s)).eq, Finset.sum_mul]
  simp

end Triangle

end

end Canon.InvolutoryHopf
