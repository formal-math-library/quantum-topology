import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.LineBraiding
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon

/-!
# Weight modules that differ by a shift of the weights

Multiplying by the one-dimensional module of weight `k r` shifts the weights by `k r`, keeps the
action of `F` and multiplies that of `E` by `q ^ (k r)`. Such shifts pass to duals and to tensor
products, a diagonal operator on the right factor taking care of the signs, and are compatible with
the associators and the unitors.

## Main definitions

* `Canon.UnrolledWeightModule.WeightShift`
* `Canon.UnrolledWeightModule.WeightShift.tensor`, `Canon.UnrolledWeightModule.WeightShift.dual`
* `Canon.UnrolledWeightModule.WeightShift.Intertwines`,
  `Canon.UnrolledWeightModule.WeightShift.toIso`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- An identification of the spaces of two weight modules that shifts the weights by `k r`,
commutes with `F` and commutes with `E` up to `q ^ (k r)`. -/
structure WeightShift (X X' : UnrolledWeightModule r) (k : ℤ) where
  /-- The identification of the spaces. -/
  toEquiv : X.obj ≃ₗ[ℂ] X'.obj
  map_weight : ∀ μ : ℂ, ∀ x ∈ weightSpace X.obj μ, toEquiv x ∈ weightSpace X'.obj (μ + k * r)
  map_E : ∀ x, X'.obj.action E (toEquiv x) = qPow r ((k : ℂ) * r) • toEquiv (X.obj.action E x)
  map_F : ∀ x, X'.obj.action F (toEquiv x) = toEquiv (X.obj.action F x)

omit [r.AtLeastTwo] in
lemma qPow_smul_qPow {M : Type*} [AddCommMonoid M] [Module ℂ M] {a b c : ℂ} (x : M)
    (h : a + b = c) : qPow r a • qPow r b • x = qPow r c • x := by
  rw [smul_smul, ← qPow_add, h]

lemma qPow_intCast_mul_self (k : ℤ) : qPow r ((k : ℂ) * r) = (-1) ^ k := by
  rw [qPow_int_mul, qPow_self]

lemma qPow_intCast_mul_self_neg (k : ℤ) : qPow r (-((k : ℂ) * r)) = qPow r ((k : ℂ) * r) := by
  rw [qPow_neg, qPow_intCast_mul_self, ← inv_zpow, inv_neg_one]

variable {X X' Y Y' Z Z' : UnrolledWeightModule r} {j k l : ℤ}

/-- The action of `E` on a product of two vectors. -/
lemma action_E_tmul (x : X.obj) (y : Y.obj) :
    (X ⊗ Y).obj.action E (x ⊗ₜ[ℂ] y) =
      x ⊗ₜ[ℂ] Y.obj.action E y + X.obj.action E x ⊗ₜ[ℂ] Y.obj.action K y := by
  show FinDimModule.tensorAction X.obj Y.obj E (x ⊗ₜ[ℂ] y) = _
  rw [FinDimModule.tensorAction_eq_pairAction, comul_E, map_add, LinearMap.add_apply,
    FinDimModule.pairAction_tmul, FinDimModule.pairAction_tmul, map_one, Module.End.one_apply]

/-- The action of `F` on a product of two vectors. -/
lemma action_F_tmul (x : X.obj) (y : Y.obj) :
    (X ⊗ Y).obj.action F (x ⊗ₜ[ℂ] y) =
      X.obj.action Kinv x ⊗ₜ[ℂ] Y.obj.action F y + X.obj.action F x ⊗ₜ[ℂ] y := by
  show FinDimModule.tensorAction X.obj Y.obj F (x ⊗ₜ[ℂ] y) = _
  rw [FinDimModule.tensorAction_eq_pairAction, comul_F, map_add, LinearMap.add_apply,
    FinDimModule.pairAction_tmul, FinDimModule.pairAction_tmul, map_one, Module.End.one_apply]

/-- The sign operators commute with `E` up to a power of `q`. -/
lemma action_E_lineSign (k : ℤ) (x : X.obj) :
    X.obj.action E (lineSign X k 0 x) =
      qPow r ((k : ℂ) * r) • lineSign X k 0 (X.obj.action E x) := by
  refine LinearMap.congr_fun (f := X.obj.action E ∘ₗ lineSign X k 0)
    (g := qPow r ((k : ℂ) * r) • (lineSign X k 0 ∘ₗ X.obj.action E))
    (linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, lineSign_apply k 0 hx, map_smul,
    lineSign_apply k 0 (E_mem_weightSpace hx), smul_smul]
  rw [← qPow_intCast_mul_self_neg k, ← qPow_add]
  congr 2; ring

/-- The sign operators commute with `F` up to a power of `q`. -/
lemma action_F_lineSign (k : ℤ) (x : X.obj) :
    X.obj.action F (lineSign X k 0 x) =
      qPow r ((k : ℂ) * r) • lineSign X k 0 (X.obj.action F x) := by
  refine LinearMap.congr_fun (f := X.obj.action F ∘ₗ lineSign X k 0)
    (g := qPow r ((k : ℂ) * r) • (lineSign X k 0 ∘ₗ X.obj.action F))
    (linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, lineSign_apply k 0 hx, map_smul,
    lineSign_apply k 0 (F_mem_weightSpace hx), smul_smul, ← qPow_add]
  congr 2; ring

lemma lineSign_mem_weightSpace {μ : ℂ} {x : X.obj} (hx : x ∈ weightSpace X.obj μ) (k : ℤ) :
    lineSign X k 0 x ∈ weightSpace X.obj μ :=
  lineSign_apply (X := X) k 0 hx ▸ Submodule.smul_mem _ _ hx

/-- The sign operators as automorphisms of the space. -/
def lineSignEquiv (X : UnrolledWeightModule r) (k : ℤ) : X.obj ≃ₗ[ℂ] X.obj :=
  have h : ∀ (m : ℤ), lineSign X m 0 ∘ₗ lineSign X (-m) 0 = LinearMap.id := fun m =>
    linearMap_ext_of_iSup X.property.1 fun μ x hx => by
      rw [LinearMap.comp_apply, lineSign_apply (-m) 0 hx, map_smul, lineSign_apply m 0 hx,
        qPow_smul_qPow x (c := 0) (by push_cast; ring), qPow_zero, one_smul, LinearMap.id_apply]
  LinearEquiv.ofLinearMap (lineSign X k 0) (lineSign X (-k) 0) (h k)
    (by simpa only [neg_neg] using h (-k))

@[simp] lemma lineSignEquiv_apply (k : ℤ) (x : X.obj) :
    lineSignEquiv X k x = lineSign X k 0 x := rfl

namespace WeightShift

/-- No shift. -/
protected def refl (X : UnrolledWeightModule r) : WeightShift X X 0 where
  toEquiv := LinearEquiv.refl ℂ _
  map_weight μ x hx := by simpa using hx
  map_E x := by simp
  map_F x := rfl

/-- The unit and a one-dimensional module. -/
def line (k : ℤ) : WeightShift (𝟙_ (UnrolledWeightModule r)) (lineModule r k) k where
  toEquiv := LinearEquiv.refl ℂ ℂ
  map_weight μ x hx := by
    rcases eq_or_ne (show ℂ from x) 0 with h | h
    · exact (show (LinearEquiv.refl ℂ ℂ) x = 0 from h) ▸ zero_mem _
    have h0 : μ * (show ℂ from x) = 0 := by
      have e := mem_weightSpace.1 hx
      change algebraMap ℂ (Module.End ℂ ℂ)
        (Coalgebra.counit (R := ℂ) (H : UnrolledQuantumGroup.Carrier r)) x = μ • x at e
      rw [counit_H, map_zero, LinearMap.zero_apply] at e
      exact e.symm
    rw [(mul_eq_zero.1 h0).resolve_right h, zero_add]
    exact mem_weightSpace_lineModule k _
  map_E x := by
    refine (lineModule_action_E k x).trans ?_
    show (0 : ℂ) = qPow r ((k : ℂ) * r) • algebraMap ℂ (Module.End ℂ ℂ)
      (Coalgebra.counit (R := ℂ) (E : UnrolledQuantumGroup.Carrier r)) x
    rw [counit_E, map_zero, LinearMap.zero_apply, smul_zero]
  map_F x := by
    refine (lineModule_action_F k x).trans ?_
    show (0 : ℂ) = algebraMap ℂ (Module.End ℂ ℂ)
      (Coalgebra.counit (R := ℂ) (F : UnrolledQuantumGroup.Carrier r)) x
    rw [counit_F, map_zero, LinearMap.zero_apply]

/-- The product with a one-dimensional module. -/
def tensorLine (X : UnrolledWeightModule r) (k : ℤ) :
    WeightShift X (X ⊗ lineModule r k) k where
  toEquiv := (TensorProduct.rid ℂ X.obj).symm
  map_weight μ x hx := tmul_mem_weightSpace hx (mem_weightSpace_lineModule k _)
  map_E x := by
    refine (action_E_tmul x (show (lineModule r k).obj from (1 : ℂ))).trans ?_
    rw [lineModule_action_E, (lineModule r k).property.2 _ _ (mem_weightSpace_lineModule k _)]
    exact (congrArg₂ (· + ·) (TensorProduct.tmul_zero _ _) (TensorProduct.tmul_smul _ _ _)).trans
      (zero_add _)
  map_F x := by
    refine (action_F_tmul x (show (lineModule r k).obj from (1 : ℂ))).trans ?_
    rw [lineModule_action_F]
    exact (congrArg (· + _) (TensorProduct.tmul_zero _ _)).trans (zero_add _)

/-- A shift of the tensor product: on the right factor the sign operator of the shift of the left
one comes first. -/
def tensor (S : WeightShift X X' j) (T : WeightShift Y Y' k) :
    WeightShift (X ⊗ Y) (X' ⊗ Y') (j + k) where
  toEquiv := TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv)
  map_weight μ t ht := by
    suffices h : ((X' ⊗ Y').obj.action H) ∘ₗ
        (TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv)).toLinearMap =
        (TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv)).toLinearMap ∘ₗ
          ((X ⊗ Y).obj.action H + (((j + k : ℤ) : ℂ) * r) • LinearMap.id) by
      rw [mem_weightSpace]
      refine (LinearMap.congr_fun h t).trans ?_
      rw [LinearMap.comp_apply, LinearMap.add_apply, mem_weightSpace.1 ht, LinearMap.smul_apply,
        LinearMap.id_apply, ← add_smul, map_smul]
      rfl
    refine tensor_ext_weight X.property Y.property fun μ ν x hx y hy => ?_
    have h₁ := tmul_mem_weightSpace (S.map_weight μ x hx)
      (T.map_weight ν _ (lineSign_mem_weightSpace hy (-j)))
    refine (mem_weightSpace.1 h₁).trans ?_
    have h₂ := mem_weightSpace.1 (tmul_mem_weightSpace hx hy)
    show _ = TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv)
      ((X ⊗ Y).obj.action H (x ⊗ₜ[ℂ] y) + (((j + k : ℤ) : ℂ) * r) • (x ⊗ₜ[ℂ] y))
    refine Eq.trans ?_ (congrArg _ ((add_smul (μ + ν) (((j + k : ℤ) : ℂ) * r) (x ⊗ₜ[ℂ] y)).trans
      (congrArg (· + _) h₂.symm)))
    rw [map_smul, TensorProduct.congr_tmul]
    exact congrArg (· • _) (by push_cast; ring)
  map_E t := by
    refine LinearMap.congr_fun (f := (X' ⊗ Y').obj.action E ∘ₗ
        (TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv)).toLinearMap)
      (g := qPow r (((j + k : ℤ) : ℂ) * r) •
        ((TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv)).toLinearMap ∘ₗ
          (X ⊗ Y).obj.action E))
      (tensor_ext_weight X.property Y.property fun μ ν x hx y hy => ?_) t
    refine (action_E_tmul (S.toEquiv x) (T.toEquiv (lineSign Y (-j) 0 y))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => qPow r (((j + k : ℤ) : ℂ) * r) •
      TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv) z)
      (action_E_tmul x y)).symm
    rw [T.map_E, action_E_lineSign, S.map_E,
      Y'.property.2 _ _ (T.map_weight ν _ (lineSign_mem_weightSpace hy (-j))),
      Y.property.2 _ _ hy, map_add, TensorProduct.congr_tmul, TensorProduct.congr_tmul]
    simp only [LinearEquiv.trans_apply, lineSignEquiv_apply, map_smul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_smul, smul_add, ← qPow_add]
    congr 2
    · rw [Int.cast_neg, show (k : ℂ) * r + -(j : ℂ) * r = k * r + -((j : ℂ) * r) by ring, qPow_add,
        qPow_intCast_mul_self_neg, ← qPow_add]
      congr 1; push_cast; ring
    · congr 1; push_cast; ring
  map_F t := by
    refine LinearMap.congr_fun (f := (X' ⊗ Y').obj.action F ∘ₗ
        (TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv)).toLinearMap)
      (g := (TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv)).toLinearMap ∘ₗ
          (X ⊗ Y).obj.action F)
      (tensor_ext_weight X.property Y.property fun μ ν x hx y hy => ?_) t
    refine (action_F_tmul (S.toEquiv x) (T.toEquiv (lineSign Y (-j) 0 y))).trans ?_
    refine Eq.trans ?_ (congrArg
      (TensorProduct.congr S.toEquiv ((lineSignEquiv Y (-j)).trans T.toEquiv))
      (action_F_tmul x y)).symm
    rw [T.map_F, action_F_lineSign, Int.cast_neg, neg_mul, qPow_intCast_mul_self_neg, S.map_F,
      X'.property.action_Kinv (S.map_weight μ x hx), X.property.action_Kinv hx, map_add,
      TensorProduct.congr_tmul, TensorProduct.congr_tmul]
    simp only [LinearEquiv.trans_apply, lineSignEquiv_apply, map_smul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_smul, ← qPow_add]
    congr 3
    ring

/-- Linear forms on the shifted module that agree on the images of the weight vectors are
equal. -/
lemma dual_ext (S : WeightShift X X' k) {f g : Module.Dual ℂ X'.obj}
    (h : ∀ μ : ℂ, ∀ x ∈ weightSpace X.obj μ, f (S.toEquiv x) = g (S.toEquiv x)) : f = g :=
  LinearMap.ext fun y => by
    have e := LinearMap.congr_fun (linearMap_ext_of_iSup (f := f ∘ₗ S.toEquiv.toLinearMap)
      (g := g ∘ₗ S.toEquiv.toLinearMap) X.property.1 h) (S.toEquiv.symm y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at e
    exact e

/-- A shift of the dual: the transpose of the inverse, after a sign operator. -/
def dual (S : WeightShift X X' k) : WeightShift (Xᘁ) (X'ᘁ) (-k) where
  toEquiv := (S.toEquiv.symm.trans (lineSignEquiv X (-k))).dualMap
  map_weight μ φ hφ := by
    rw [mem_weightSpace]
    refine dual_ext S fun ν x hx => ?_
    have e := LinearMap.congr_fun (mem_weightSpace.1 hφ) x
    change (show Module.Dual ℂ X.obj from φ) (X.obj.action (HopfAlgebra.antipode ℂ H) x) =
      μ * (show Module.Dual ℂ X.obj from φ) x at e
    rw [antipode_H, map_neg, LinearMap.neg_apply, mem_weightSpace.1 hx, map_neg, map_smul,
      smul_eq_mul] at e
    show (show Module.Dual ℂ X.obj from φ) (lineSign X (-k) 0 (S.toEquiv.symm
        (X'.obj.action (HopfAlgebra.antipode ℂ H) (S.toEquiv x)))) =
      (μ + ((-k : ℤ) : ℂ) * r) *
        (show Module.Dual ℂ X.obj from φ) (lineSign X (-k) 0 (S.toEquiv.symm (S.toEquiv x)))
    rw [antipode_H, map_neg, LinearMap.neg_apply, mem_weightSpace.1 (S.map_weight ν x hx), map_neg,
      map_smul, LinearEquiv.symm_apply_apply, map_neg, map_smul, lineSign_apply (-k) 0 hx, map_neg,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination (qPow r ((ν - 0) * (-(k : ℂ) * r) / 2)) * e
  map_E φ := by
    refine dual_ext S fun ν x hx => ?_
    obtain ⟨f, rfl⟩ : ∃ f : Module.Dual ℂ X.obj, f = φ := ⟨φ, rfl⟩
    show f (lineSign X (-k) 0 (S.toEquiv.symm
        (X'.obj.action (HopfAlgebra.antipode ℂ E) (S.toEquiv x)))) =
      qPow r (((-k : ℤ) : ℂ) * r) • f (X.obj.action (HopfAlgebra.antipode ℂ E)
          (lineSign X (-k) 0 (S.toEquiv.symm (S.toEquiv x))))
    rw [← map_smul f]
    refine congrArg f ?_
    simp only [antipode_E, map_neg, map_mul, map_smul, smul_neg, LinearMap.neg_apply,
      Module.End.mul_apply, X'.property.action_Kinv (S.map_weight ν x hx), S.map_E,
      LinearEquiv.symm_apply_apply, lineSign_apply (-k) 0 hx, X.property.action_Kinv hx,
      lineSign_apply (-k) 0 (E_mem_weightSpace hx), smul_smul, ← qPow_add]
    congr 2
    push_cast
    ring_nf
  map_F φ := by
    refine dual_ext S fun ν x hx => ?_
    obtain ⟨f, rfl⟩ : ∃ f : Module.Dual ℂ X.obj, f = φ := ⟨φ, rfl⟩
    show f (lineSign X (-k) 0 (S.toEquiv.symm
        (X'.obj.action (HopfAlgebra.antipode ℂ F) (S.toEquiv x)))) =
      f (X.obj.action (HopfAlgebra.antipode ℂ F)
          (lineSign X (-k) 0 (S.toEquiv.symm (S.toEquiv x))))
    refine congrArg f ?_
    simp only [antipode_F, map_neg, map_mul, map_smul, smul_neg, LinearMap.neg_apply,
      Module.End.mul_apply, S.map_F, X'.property.2 _ _ (S.map_weight _ _ (F_mem_weightSpace hx)),
      LinearEquiv.symm_apply_apply, lineSign_apply (-k) 0 hx,
      X.property.2 _ _ (F_mem_weightSpace hx), lineSign_apply (-k) 0 (F_mem_weightSpace hx),
      smul_smul, ← qPow_add]
    congr 2
    rw [← qPow_add_two_mul (r := r) _ (-k)]
    push_cast
    ring_nf

variable {c d : ℂ}

/-- The two morphisms agree under the shifts up to the factor `c`. -/
def Intertwines (S : WeightShift X X' j) (T : WeightShift Y Y' k) (c : ℂ) (f : X ⟶ Y)
    (f' : X' ⟶ Y') : Prop :=
  ∀ x, linearMap f' (S.toEquiv x) = c • T.toEquiv (linearMap f x)

variable {S : WeightShift X X' j} {T : WeightShift Y Y' k} {U : WeightShift Z Z' l}
  {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}

lemma intertwines_id (S : WeightShift X X' j) : Intertwines S S 1 (𝟙 X) (𝟙 X') := fun _ =>
  (one_smul ℂ _).symm

lemma Intertwines.comp (h : Intertwines S T c f f') (h' : Intertwines T U d g g') :
    Intertwines S U (c * d) (f ≫ g) (f' ≫ g') := fun x => by
  show linearMap g' (linearMap f' (S.toEquiv x)) = _
  rw [h x, map_smul, h' _, smul_smul]
  rfl

lemma Intertwines.inv {e : X ≅ Y} {e' : X' ≅ Y'} (h : Intertwines S T c e.hom e'.hom)
    (hc : c ≠ 0) : Intertwines T S c⁻¹ e.inv e'.inv := fun y => by
  obtain ⟨x, rfl⟩ : ∃ x, linearMap e.hom x = y :=
    ⟨linearMap e.inv y, congrArg (fun m => linearMap m y) e.inv_hom_id⟩
  rw [show linearMap e.inv (linearMap e.hom x) = x from
      congrArg (fun m => linearMap m x) e.hom_inv_id]
  have h' := congrArg (linearMap e'.inv) (h x)
  rw [map_smul, show linearMap e'.inv (linearMap e'.hom (S.toEquiv x)) = S.toEquiv x from
      congrArg (fun m => linearMap m (S.toEquiv x)) e'.hom_inv_id] at h'
  rw [eq_inv_smul_iff₀ hc]
  exact h'.symm

lemma tensor_toEquiv_tmul (S : WeightShift X X' j) (T : WeightShift Y Y' k) (x : X.obj)
    (y : Y.obj) :
    (tensor S T).toEquiv (x ⊗ₜ[ℂ] y) = S.toEquiv x ⊗ₜ[ℂ] T.toEquiv (lineSign Y (-j) 0 y) := rfl

lemma Intertwines.whiskerLeft (A : WeightShift X X' j) {T : WeightShift Y Y' k}
    {U : WeightShift Z Z' l} (h : Intertwines T U c g g') :
    Intertwines (tensor A T) (tensor A U) c (X ◁ g) (X' ◁ g') := fun t => by
  refine TensorProduct.induction_on
    (motive := fun t => linearMap (X' ◁ g') ((tensor A T).toEquiv t) =
      c • (tensor A U).toEquiv (linearMap (X ◁ g) t)) t (by simp) (fun x y => ?_)
    (fun a b ha hb => by simp only [map_add, ha, hb, smul_add])
  show A.toEquiv x ⊗ₜ[ℂ] linearMap g' (T.toEquiv (lineSign Y (-j) 0 y)) =
    c • (A.toEquiv x ⊗ₜ[ℂ] U.toEquiv (lineSign Z (-j) 0 (linearMap g y)))
  rw [h, lineSign_natural (-j) 0 g y]
  exact TensorProduct.tmul_smul _ _ _

lemma Intertwines.whiskerRight (B : WeightShift Z Z' l) (hjk : j = k)
    (h : Intertwines S T c f f') :
    Intertwines (tensor S B) (tensor T B) c (f ▷ Z) (f' ▷ Z') := fun t => by
  refine TensorProduct.induction_on
    (motive := fun t => linearMap (f' ▷ Z') ((tensor S B).toEquiv t) =
      c • (tensor T B).toEquiv (linearMap (f ▷ Z) t)) t (by simp) (fun x z => ?_)
    (fun a b ha hb => by simp only [map_add, ha, hb, smul_add])
  subst hjk
  show linearMap f' (S.toEquiv x) ⊗ₜ[ℂ] B.toEquiv (lineSign Z (-j) 0 z) =
    c • (T.toEquiv (linearMap f x) ⊗ₜ[ℂ] B.toEquiv (lineSign Z (-j) 0 z))
  rw [h]
  exact (TensorProduct.smul_tmul' _ _ _).symm

lemma intertwines_associator (A : WeightShift X X' j) (B : WeightShift Y Y' k)
    (D : WeightShift Z Z' l) :
    Intertwines (tensor (tensor A B) D) (tensor A (tensor B D)) 1 (α_ X Y Z).hom
      (α_ X' Y' Z').hom := fun t => by
  rw [one_smul]
  refine LinearMap.congr_fun (f := linearMap (α_ X' Y' Z').hom ∘ₗ
      (tensor (tensor A B) D).toEquiv.toLinearMap)
    (g := (tensor A (tensor B D)).toEquiv.toLinearMap ∘ₗ linearMap (α_ X Y Z).hom)
    (tensor_ext_weight (X ⊗ Y).property Z.property fun μ ν t ht z hz => ?_) t
  refine TensorProduct.induction_on
    (motive := fun t => linearMap (α_ X' Y' Z').hom ((tensor (tensor A B) D).toEquiv (t ⊗ₜ z)) =
      (tensor A (tensor B D)).toEquiv (linearMap (α_ X Y Z).hom (t ⊗ₜ z))) t
    (by simp) (fun x y => ?_) (fun a b ha hb => by
      simp only [TensorProduct.add_tmul, map_add, ha, hb])
  show A.toEquiv x ⊗ₜ[ℂ] (B.toEquiv (lineSign Y (-j) 0 y) ⊗ₜ[ℂ]
      D.toEquiv (lineSign Z (-(j + k)) 0 z)) =
    A.toEquiv x ⊗ₜ[ℂ] (tensor B D).toEquiv (lineSign (Y ⊗ Z) (-j) 0 (y ⊗ₜ[ℂ] z))
  refine congrArg (A.toEquiv x ⊗ₜ[ℂ] ·) ?_
  have e : lineSign (Y ⊗ Z) (-j) 0 (y ⊗ₜ[ℂ] z) = lineSign Y (-j) 0 y ⊗ₜ[ℂ] lineSign Z (-j) 0 z := by
    have := LinearMap.congr_fun (map_lineSign (X := Y) (Y := Z) (-j) 0 0) (y ⊗ₜ[ℂ] z)
    rw [add_zero] at this
    exact this.symm
  refine Eq.trans ?_ (congrArg (tensor B D).toEquiv e).symm
  refine congrArg (B.toEquiv (lineSign Y (-j) 0 y) ⊗ₜ[ℂ] D.toEquiv ·) ?_
  rw [lineSign_apply (-(j + k)) 0 hz, lineSign_apply (-j) 0 hz, map_smul,
    LinearEquiv.coe_coe, lineSignEquiv_apply, lineSign_apply (-k) 0 hz, smul_smul, ← qPow_add]
  congr 2
  push_cast
  ring

lemma mem_weightSpace_unit (x : (𝟙_ (UnrolledWeightModule r)).obj) :
    x ∈ weightSpace (𝟙_ (UnrolledWeightModule r)).obj 0 := by
  rw [mem_weightSpace, zero_smul]
  show algebraMap ℂ (Module.End ℂ ℂ)
    (Coalgebra.counit (R := ℂ) (H : UnrolledQuantumGroup.Carrier r)) x = 0
  rw [counit_H, map_zero, LinearMap.zero_apply]

lemma intertwines_leftUnitor (B : WeightShift Y Y' k) :
    Intertwines (tensor (WeightShift.refl (𝟙_ (UnrolledWeightModule r))) B) B 1 (λ_ Y).hom
      (λ_ Y').hom := fun t => by
  rw [one_smul]
  refine LinearMap.congr_fun (f := linearMap (λ_ Y').hom ∘ₗ
      (tensor (WeightShift.refl _) B).toEquiv.toLinearMap)
    (g := B.toEquiv.toLinearMap ∘ₗ linearMap (λ_ Y).hom)
    (tensor_ext_weight (𝟙_ (UnrolledWeightModule r)).property Y.property
      fun μ ν a ha y hy => ?_) t
  show (show ℂ from a) • B.toEquiv (lineSign Y (-0) 0 y) = B.toEquiv ((show ℂ from a) • y)
  rw [map_smul, lineSign_apply (-0) 0 hy]
  simp

lemma intertwines_rightUnitor (A : WeightShift X X' j) :
    Intertwines (tensor A (WeightShift.refl (𝟙_ (UnrolledWeightModule r)))) A 1 (ρ_ X).hom
      (ρ_ X').hom := fun t => by
  rw [one_smul]
  refine LinearMap.congr_fun (f := linearMap (ρ_ X').hom ∘ₗ
      (tensor A (WeightShift.refl _)).toEquiv.toLinearMap)
    (g := A.toEquiv.toLinearMap ∘ₗ linearMap (ρ_ X).hom)
    (tensor_ext_weight X.property (𝟙_ (UnrolledWeightModule r)).property
      fun μ ν x hx a ha => ?_) t
  show (show ℂ from lineSign (𝟙_ (UnrolledWeightModule r)) (-j) 0 a) • A.toEquiv x =
    A.toEquiv ((show ℂ from a) • x)
  rw [map_smul, lineSign_apply (-j) 0 (mem_weightSpace_unit a)]
  simp only [sub_zero, zero_mul, zero_div, qPow_zero, one_smul]

lemma map_K (S : WeightShift X X' j) {μ : ℂ} {x : X.obj} (hx : x ∈ weightSpace X.obj μ) :
    X'.obj.action K (S.toEquiv x) = qPow r ((j : ℂ) * r) • S.toEquiv (X.obj.action K x) := by
  rw [X'.property.2 _ _ (S.map_weight μ x hx), X.property.2 _ _ hx, map_smul, smul_smul,
    ← qPow_add, add_comm]

/-- A shift by nothing is an isomorphism of modules. -/
def toIso (S : WeightShift X X' 0) : X ≅ X' :=
  ObjectProperty.isoMk _ <| FinDimModule.isoMk S.toEquiv.toFGModuleCatIso fun u => by
    suffices h : (S.toEquiv.conjAlgEquiv ℂ).toAlgHom.comp X.obj.action = X'.obj.action by
      rw [← h]
      refine LinearMap.ext fun x => ?_
      show S.toEquiv (X.obj.action u x) =
        S.toEquiv (X.obj.action u (S.toEquiv.symm (S.toEquiv x)))
      rw [LinearEquiv.symm_apply_apply]
    have hgen : ∀ v, (∀ x, X'.obj.action v (S.toEquiv x) = S.toEquiv (X.obj.action v x)) →
        S.toEquiv.conjAlgEquiv ℂ (X.obj.action v) = X'.obj.action v := fun v hv =>
      LinearMap.ext fun y => by
        obtain ⟨x, rfl⟩ := S.toEquiv.surjective y
        simp [hv]
    have hw : ∀ v, (∀ μ, ∀ x ∈ weightSpace X.obj μ,
        X'.obj.action v (S.toEquiv x) = S.toEquiv (X.obj.action v x)) →
        ∀ x, X'.obj.action v (S.toEquiv x) = S.toEquiv (X.obj.action v x) := fun v hv =>
      LinearMap.congr_fun (linearMap_ext_of_iSup (f := X'.obj.action v ∘ₗ S.toEquiv.toLinearMap)
        (g := S.toEquiv.toLinearMap ∘ₗ X.obj.action v) X.property.1 hv)
    refine algHom_ext (hgen _ fun x => ?_) (hgen _ S.map_F) (hgen _ (hw _ fun μ x hx => ?_))
      (hgen _ (hw _ fun μ x hx => ?_)) (hgen _ (hw _ fun μ x hx => ?_))
    · simpa using S.map_E x
    · rw [mem_weightSpace.1 (S.map_weight μ x hx), mem_weightSpace.1 hx, map_smul]
      simp
    · simpa using S.map_K hx
    · rw [X'.property.action_Kinv (S.map_weight μ x hx), X.property.action_Kinv hx, map_smul]
      simp

end WeightShift

end Canon.UnrolledWeightModule
