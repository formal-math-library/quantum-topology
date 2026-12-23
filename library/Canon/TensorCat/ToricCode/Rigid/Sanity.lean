import Canon.Lemmas.FurtherTheory.ToricCode.Transpose
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.DualCoend
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.TensorCat.ToricCode.Rigid

/-!
# Tests for the duals in the toric code

On either side the dual of a graded vector space has the same basis with inverse degrees; as
every degree has order at most two, every object is its own dual, the lines `1`, `e`, `m`, `ε`
among them, and no duality pairs `e` with `m`. For every object the coevaluations are sums of
the pairs of dual basis vectors, the evaluations pair dual basis vectors to `1`, the 3-cocycle
being trivial, and the dual of a morphism on either side has the transposed matrix.

The coevaluation and the evaluation of a line are isomorphisms. The two circles, made of the
coevaluation of one side and the evaluation of the other, have as value the number of basis
vectors, so each of the four lines has dimension `1`, the fermion `ε` included; a circle with a
crossing gives the twists `1, 1, 1, -1` instead.
-/

namespace TensorCat.ToricCodeRigidSanity

open CategoryTheory MonoidalCategory

/-- The line of degree `s`. -/
abbrev line (s : ZMod 2 × ZMod 2) : ToricCode.1 :=
  VecG.single ℂ _ (Multiplicative.ofAdd s)

/-- The duals are those of the graded vector spaces with a 3-cocycle, here trivial. -/
theorem instRigidCategory_eq :
    (FurtherTheory.ToricCode.instRigidCategory : RigidCategory ToricCode.1) =
      (VecG.instRigidCategory :
        RigidCategory (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle ToricCode.cocycle))) :=
  rfl

/-- Each degree is its own inverse. -/
theorem deg_inv_eq (X : ToricCode.1) (i : X.ι) : (X.deg i)⁻¹ = X.deg i :=
  congrArg Multiplicative.ofAdd
    ((by decide : ∀ s : ZMod 2 × ZMod 2, -s = s) (Multiplicative.toAdd (X.deg i)))

/-- Every object is its own dual, the group of degrees having exponent two. -/
theorem rightDual_eq_self (X : ToricCode.1) : Xᘁ = X := by
  change VecG.Obj.of ℂ _ X.ι (fun i => (X.deg i)⁻¹) = X
  rw [funext (deg_inv_eq X)]
  rfl

/-- Every object is its own dual on the other side too. -/
theorem leftDual_eq_self (X : ToricCode.1) : (ᘁX : ToricCode.1) = X :=
  rightDual_eq_self X

/-- The dual of the dual is the object, on either side. -/
theorem dual_dual (X : ToricCode.1) :
    ((Xᘁ : ToricCode.1)ᘁ : ToricCode.1) = X ∧ (ᘁ(ᘁX : ToricCode.1) : ToricCode.1) = X :=
  ⟨(rightDual_eq_self _).trans (rightDual_eq_self X),
    (leftDual_eq_self _).trans (leftDual_eq_self X)⟩

/-- A line is its own dual. -/
theorem rightDual_line (s : ZMod 2 × ZMod 2) : (line s)ᘁ = line s :=
  rightDual_eq_self _

/-- The dual of `e` is not `m`. -/
theorem isEmpty_rightDual_e_iso_m : IsEmpty ((line (0, 1))ᘁ ≅ line (1, 0)) := by
  rw [rightDual_line]
  exact ⟨fun e => absurd (VecG.single_iso_iff.1 ⟨e⟩) (by decide)⟩

/-- A line is its own dual on the other side too. -/
theorem leftDual_line (s : ZMod 2 × ZMod 2) : (ᘁ(line s) : ToricCode.1) = line s :=
  leftDual_eq_self _

/-- The other dual of `e` is not `m` either. -/
theorem isEmpty_leftDual_e_iso_m : IsEmpty ((ᘁ(line (0, 1)) : ToricCode.1) ≅ line (1, 0)) := by
  rw [leftDual_line]
  exact ⟨fun e => absurd (VecG.single_iso_iff.1 ⟨e⟩) (by decide)⟩

/-- No coevaluation and evaluation make `m` a dual of `e`. -/
theorem isEmpty_exactPairing_e_m : IsEmpty (ExactPairing (line (0, 1)) (line (1, 0))) :=
  ⟨fun p => isEmpty_rightDual_e_iso_m.false (rightDualIso inferInstance p)⟩

/-- The coevaluation of a line has entry `1`. -/
theorem coevaluation_line (s : ZMod 2 × ZMod 2) (u p) :
    VecG.mat (η_ (line s) ((line s)ᘁ : ToricCode.1)) u p = 1 := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  change (if (PUnit.unit : PUnit.{1}) = PUnit.unit then (1 : ℂ) else 0) = 1
  exact if_pos rfl

/-- The evaluation of a line has entry `1`, the 3-cocycle being trivial. -/
theorem evaluation_line (s : ZMod 2 × ZMod 2) (p u) :
    VecG.mat (ε_ (line s) ((line s)ᘁ : ToricCode.1)) p u = 1 := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  change (if (PUnit.unit : PUnit.{1}) = PUnit.unit then ((VecG.evScalar _ _ : ℂˣ) : ℂ) else 0) = 1
  refine (if_pos rfl).trans ?_
  change (((1 : ℂˣ))⁻¹ * ((1 : ℂˣ)⁻¹ * (1 : ℂˣ)⁻¹) : ℂˣ).val = 1
  simp

/-- For every object the coevaluation is the sum of the pairs of dual basis vectors. -/
theorem coevaluation_apply (X : ToricCode.1) (u : PUnit) (i j : X.ι) :
    VecG.mat (η_ X (Xᘁ : ToricCode.1)) u (i, j) = if i = j then 1 else 0 :=
  rfl

/-- For every object the evaluation pairs dual basis vectors to `1`. -/
theorem evaluation_apply (X : ToricCode.1) (i j : X.ι) (u : PUnit) :
    VecG.mat (ε_ X (Xᘁ : ToricCode.1)) (i, j) u = if i = j then 1 else 0 := by
  change (if i = j then ((VecG.evScalar _ (X.deg i) : ℂˣ) : ℂ) else 0) = _
  congr 1
  change (((1 : ℂˣ))⁻¹ * ((1 : ℂˣ)⁻¹ * (1 : ℂˣ)⁻¹) : ℂˣ).val = 1
  simp

/-- For every object the coevaluation of the other duality is the sum of the pairs too. -/
theorem leftCoevaluation_apply (X : ToricCode.1) (u : PUnit) (i j : X.ι) :
    VecG.mat (η_ (ᘁX : ToricCode.1) X) u (i, j) = if i = j then 1 else 0 :=
  rfl

/-- For every object the evaluation of the other duality pairs dual basis vectors to `1`. -/
theorem leftEvaluation_apply (X : ToricCode.1) (i j : X.ι) (u : PUnit) :
    VecG.mat (ε_ (ᘁX : ToricCode.1) X) (i, j) u = if i = j then 1 else 0 := by
  change (if i = j then ((VecG.evLScalar _ (X.deg i) : ℂˣ) : ℂ) else 0) = _
  congr 1
  change (((1 : ℂˣ))⁻¹ * ((1 : ℂˣ)⁻¹ * (1 : ℂˣ)⁻¹) : ℂˣ).val = 1
  simp

/-- The scalar of the evaluation is `1` in every degree. -/
theorem evScalar_eq_one (g : Multiplicative (ZMod 2 × ZMod 2)) :
    VecG.evScalar (groupCohomology.mulAbelianCocycles₃.toCocycle ToricCode.cocycle) g = 1 := by
  change ((1 : ℂˣ))⁻¹ * ((1 : ℂˣ)⁻¹ * (1 : ℂˣ)⁻¹) = 1
  simp

/-- The dual of a morphism has the transposed matrix. -/
theorem mat_rightAdjointMate {X Y : ToricCode.1} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) :
    VecG.mat (fᘁ : (Yᘁ : ToricCode.1) ⟶ Xᘁ) b a = VecG.mat f a b :=
  FurtherTheory.mat_rightAdjointMate f b a

/-- The dual of a morphism on the other side has the transposed matrix too. -/
theorem mat_leftAdjointMate {X Y : ToricCode.1} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) :
    VecG.mat (ᘁf : (ᘁY : ToricCode.1) ⟶ (ᘁX : ToricCode.1)) b a = VecG.mat f a b :=
  VecG.mat_leftAdjointMate f b a

/-- The circle of an object, the coevaluation followed by the evaluation of the other side, is
the number of basis vectors. -/
theorem mat_circle (X : ToricCode.1) (u v : PUnit) :
    VecG.mat (η_ X (Xᘁ : ToricCode.1) ≫ ε_ (ᘁX : ToricCode.1) X) u v = Fintype.card X.ι := by
  refine (VecG.mat_comp_apply _ _ _ _).trans ?_
  change ∑ p : X.ι × X.ι, _ = _
  rw [Fintype.sum_prod_type]
  have h : ∀ i j : X.ι, VecG.mat (η_ X (Xᘁ : ToricCode.1)) u (i, j) *
      VecG.mat (ε_ (ᘁX : ToricCode.1) X) (i, j) v = if i = j then 1 else 0 := fun i j => by
    rw [coevaluation_apply, leftEvaluation_apply]
    split <;> simp
  exact (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ => h i j).trans
    (Finset.sum_ite_eq _ _ _)).trans (by simp)

/-- The circle in the other orientation has the same value. -/
theorem mat_circle_reverse (X : ToricCode.1) (u v : PUnit) :
    VecG.mat (η_ (ᘁX : ToricCode.1) X ≫ ε_ X (Xᘁ : ToricCode.1)) u v = Fintype.card X.ι := by
  refine (VecG.mat_comp_apply _ _ _ _).trans ?_
  change ∑ p : X.ι × X.ι, _ = _
  rw [Fintype.sum_prod_type]
  have h : ∀ i j : X.ι, VecG.mat (η_ (ᘁX : ToricCode.1) X) u (i, j) *
      VecG.mat (ε_ X (Xᘁ : ToricCode.1)) (i, j) v = if i = j then 1 else 0 := fun i j => by
    rw [leftCoevaluation_apply, evaluation_apply]
    split <;> simp
  exact (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ => h i j).trans
    (Finset.sum_ite_eq _ _ _)).trans (by simp)

/-- Each of `1`, `e`, `m`, `ε` has dimension `1`: both its circles are the identity. -/
theorem circle_line (s : ZMod 2 × ZMod 2) :
    η_ (line s) ((line s)ᘁ : ToricCode.1) ≫ ε_ (ᘁ(line s) : ToricCode.1) (line s) = 𝟙 _ ∧
      η_ (ᘁ(line s) : ToricCode.1) (line s) ≫ ε_ (line s) ((line s)ᘁ : ToricCode.1) = 𝟙 _ := by
  constructor
  · apply VecG.hom_ext
    intro u v
    exact (mat_circle (line s) u v).trans (by simp : ((Fintype.card PUnit.{1} : ℕ) : ℂ) = 1)
  · apply VecG.hom_ext
    intro u v
    exact (mat_circle_reverse (line s) u v).trans (by simp : ((Fintype.card PUnit.{1} : ℕ) : ℂ) = 1)

/-- The lines are invertible: the coevaluation of a line is an isomorphism, and so is its
evaluation. -/
theorem isIso_line (s : ZMod 2 × ZMod 2) :
    IsIso (η_ (line s) ((line s)ᘁ : ToricCode.1)) ∧
      IsIso (ε_ (line s) ((line s)ᘁ : ToricCode.1)) := by
  refine ⟨⟨⟨ε_ (ᘁ(line s) : ToricCode.1) (line s), (circle_line s).1, ?_⟩⟩,
    ⟨⟨η_ (ᘁ(line s) : ToricCode.1) (line s), ?_, (circle_line s).2⟩⟩⟩
  · apply VecG.hom_ext
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    refine (VecG.mat_comp_apply _ _ _ _).trans ?_
    change ∑ u : PUnit.{1}, _ = (1 : ℂ)
    refine (Fintype.sum_unique _).trans ?_
    exact (congr_arg₂ (· * ·) ((leftEvaluation_apply _ _ _ _).trans (if_pos rfl))
      (coevaluation_line s _ _)).trans (one_mul _)
  · apply VecG.hom_ext
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    refine (VecG.mat_comp_apply _ _ _ _).trans ?_
    change ∑ u : PUnit.{1}, _ = (1 : ℂ)
    refine (Fintype.sum_unique _).trans ?_
    exact (congr_arg₂ (· * ·) (evaluation_line s _ _)
      ((leftCoevaluation_apply _ _ _ _).trans (if_pos rfl))).trans (one_mul _)

/-- The circle with one crossing, made from the duality of one side, is the twist: `-1` for the
fermion `ε` and `1` for the other lines. -/
theorem mat_curl_line (s : ZMod 2 × ZMod 2) (u v : PUnit) :
    VecG.mat (η_ (line s) ((line s)ᘁ : ToricCode.1) ≫
        (β_ (line s) ((line s)ᘁ : ToricCode.1)).hom ≫ ε_ (line s) ((line s)ᘁ : ToricCode.1)) u v =
      if s = (1, 1) then -1 else 1 := by
  refine (VecG.mat_comp_apply _ _ _ _).trans ?_
  change ∑ p : PUnit.{1} × PUnit.{1}, _ = _
  refine (Fintype.sum_prod_type _).trans ?_
  refine ((Fintype.sum_unique _).trans (Fintype.sum_unique _)).trans ?_
  refine (congr_arg₂ (· * ·) (coevaluation_line s _ _)
    (VecG.mat_braiding_comp_ev ToricCode.cocycle (line s) _ v)).trans ?_
  rw [one_mul]
  refine (if_pos rfl).trans ?_
  rw [evScalar_eq_one]
  have h : (ToricCode.sign s (-s) : ℤˣ) = if s = (1, 1) then -1 else 1 :=
    (by decide : ∀ s, ToricCode.sign s (-s) = if s = (1, 1) then -1 else 1) s
  change (((ToricCode.sign s (-s) : ℤˣ) : ℤ) : ℂ) * 1 = _
  rw [h]
  split <;> simp

end TensorCat.ToricCodeRigidSanity
