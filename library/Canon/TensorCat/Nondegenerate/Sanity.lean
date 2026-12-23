import Canon.TensorCat.Nondegenerate
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Modular
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.AbelianCocycle.PairingMatrix
import Canon.Lemmas.Pivotal.NormalizedLoop
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Fusion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Tests for the matrix `S̃` and for non-degenerate braided fusion categories

Throughout, `k` is an algebraically closed field and the categories are braided fusion
categories over `k`, the setting of the sources.

* The number `s̃_{X,Y}` is the quotient `m / d` of the scalar `m` by which a loop coloured `Y`
  acts on `X` and the right dimension `d` of `Y`, for any two-sided dual of any object
  isomorphic to `Y`; hence the entries of `S̃` do not depend on the isomorphisms `ψ` with the
  double duals, on the representatives of the classes, nor on the choice of the duals, and no
  entry is the default value.
* Entries at centralizing pairs are `1`; the row and the column of the unit object are `1`;
  in a symmetric category all entries are `1`.
* A non-degenerate braided fusion category has trivial Müger centre.
* In a pre-modular category `S̃` is the normalised S-matrix, `s_{X,Y} = s̃_{X,Y} d(X) d(Y)`,
  and the category is modular exactly when it is non-degenerate.
* Finite-dimensional vector spaces are non-degenerate.
* Graded vector spaces of a finite abelian group `G` with the braiding of an abelian 3-cocycle
  `(ω, c)`: `s̃_{g,h} = c(g,h) c(h,g)`, and the category is non-degenerate exactly when this
  pairing has trivial radical; for a cyclic group and the cocycle of `ξ` the matrix is
  `((ξ ^ 2) ^ (a b))`; the semion category is non-degenerate, and the same group with the
  braiding scalar `-1` (super vector spaces), or any non-trivial group with the trivial
  cocycle, is degenerate.
-/

namespace TensorCat

namespace NondegenerateSanity

open CategoryTheory MonoidalCategory Module

universe w v u

section Loops

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The number `s̃_{X,Y}` is a quotient of traces for the two-sided duals `Xᘁ`, `Yᘁ` that the
isomorphisms `ψ_X`, `ψ_Y` define: the left trace over `X` of the loop coloured `Y`, divided by
the left dimension of `X` and the right dimension of `Y`. -/
theorem sTildeOf_eq_trace_loop_div [RightRigidCategory C] {X Y : C}
    (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C)) :
    sTildeOf k ψX ψY =
      endScalar k (@Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψX)
        (@Pivotal.encircle C _ _ _ Y (Yᘁ : C) _ (exactPairingCongrRight ψY) X)) /
      (endScalar k (@Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψX) (𝟙 X)) *
        endScalar k
          (@Pivotal.rightTrace C _ _ Y (Yᘁ : C) _ (exactPairingCongrRight ψY) (𝟙 Y))) := by
  rw [Pivotal.leftTrace_exactPairingCongrRight, Pivotal.leftTrace_exactPairingCongrRight,
    Pivotal.rightTrace_exactPairingCongrRight, Category.comp_id, Category.id_comp]
  unfold Pivotal.encircle Pivotal.monodromy
  rw [Pivotal.rightPartialTrace_exactPairingCongrRight]
  rfl

/-- The value of `s̃_{X,Y}` on simple objects of a braided semisimple tensor category whose
simple objects have scalar endomorphisms: if `Y₂'` is ANY two-sided dual of ANY object `Y₂`
isomorphic to `Y`, the loop coloured `Y₂` acts on `X` by the scalar `m`, and the right
dimension of `Y₂` is `d`, then `s̃_{X,Y} = m / d`. The isomorphisms `ψ` do not enter. -/
theorem sTildeOf_eq_loop_div_dim [RightRigidCategory C] [IsTensor k C] [IsSemisimple C]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {X Y : C} [Simple X]
    [Simple Y] (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C)) {Y₂ Y₂' : C}
    [ExactPairing Y₂ Y₂'] [ExactPairing Y₂' Y₂] (e : Y ≅ Y₂) {m d : k}
    (hm : Pivotal.encircle Y₂ Y₂' X = m • 𝟙 X)
    (hd : Pivotal.rightTrace Y₂ Y₂' (𝟙 Y₂) = d • 𝟙 (𝟙_ C)) :
    sTildeOf k ψX ψY = m / d := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit := IsTensor.unit_end (k := k) (C := C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap hunit
  have : Simple Y₂ := Simple.of_iso e.symm
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact rightTrace_id_ne_zero_of_simple k hsplit Y₂ Y₂' hd
  let _ : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψX
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight ψY
  obtain ⟨c, t, hc, ht, hnum, hden⟩ := Pivotal.exists_leftTrace_encircle_eq (k := k) X (Xᘁ : C)
    Y (Yᘁ : C) Y₂ Y₂' h1 (exists_eq_smul_id_of_surjective_algebraMap hunit.2)
    (hsplit Y inferInstance) e hm hd hd0
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact leftTrace_id_ne_zero_of_simple k hsplit X (Xᘁ : C) ht
  rw [sTildeOf_eq_trace_loop_div, hnum, ht, hden, endScalar_smul_id k h1,
    endScalar_smul_id k h1, endScalar_smul_id k h1]
  field_simp

end Loops

section Independence

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

omit [BraidedCategory C] in
/-- Schur's lemma: over an algebraically closed field every endomorphism of a simple object
of a fusion category is a scalar. -/
theorem exists_eq_smul_id_of_isAlgClosed (X : C) (hX : Simple X) (f : X ⟶ X) :
    ∃ c : k, f = c • 𝟙 X := by
  let := IsLocallyFinite.toAbelian k C
  have := IsLocallyFinite.finite_hom (k := k) X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, hc.symm⟩

/-- The entries of `S̃` are the quotients `m / d` of the loop scalar by the right dimension,
for any two-sided dual of any object isomorphic to the representative of the column class; in
particular no entry is the default value `0` of the definition. -/
theorem sTildeMatrix_apply_eq_loop_div_dim [RightRigidCategory C] (a b : SimpleClass C)
    {Y₂ Y₂' : C} [ExactPairing Y₂ Y₂'] [ExactPairing Y₂' Y₂] (e : b.out ≅ Y₂) {m d : k}
    (hm : Pivotal.encircle Y₂ Y₂' a.out = m • 𝟙 a.out)
    (hd : Pivotal.rightTrace Y₂ Y₂' (𝟙 Y₂) = d • 𝟙 (𝟙_ C)) :
    sTildeMatrix k C a b = m / d := by
  have h : Nonempty (a.out ≅ ((a.outᘁ : C)ᘁ : C)) ∧ Nonempty (b.out ≅ ((b.outᘁ : C)ᘁ : C)) :=
    ⟨⟨asIso (drinfeldMorphism a.out)⟩, ⟨asIso (drinfeldMorphism b.out)⟩⟩
  unfold sTildeMatrix
  rw [dif_pos h]
  exact sTildeOf_eq_loop_div_dim k (exists_eq_smul_id_of_isAlgClosed k) _ _ e hm hd

/-- **No entry of `S̃` is the default value**: every object of a braided category with duals
is isomorphic to its double dual, by the Drinfeld morphism, and the entry of `S̃` at two
classes is the number `s̃` of their representatives formed with these isomorphisms. -/
theorem sTildeMatrix_apply_eq_sTildeOf_drinfeldMorphism [RightRigidCategory C]
    (a b : SimpleClass C) :
    sTildeMatrix k C a b =
      sTildeOf k (asIso (drinfeldMorphism a.out)) (asIso (drinfeldMorphism b.out)) := by
  have hsplit := exists_eq_smul_id_of_isAlgClosed k (C := C)
  let _ : ExactPairing (b.outᘁ : C) b.out :=
    exactPairingCongrRight (asIso (drinfeldMorphism b.out))
  obtain ⟨m, hm⟩ := hsplit a.out inferInstance (Pivotal.encircle b.out (b.outᘁ : C) a.out)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace b.out (b.outᘁ : C) (𝟙 b.out))
  rw [sTildeMatrix_apply_eq_loop_div_dim k a b (Iso.refl _) hm hd,
    sTildeOf_eq_loop_div_dim k hsplit _ _ (Iso.refl _) hm hd]

/-- **The entries of `S̃` do not depend on the choices** (the remark after EGNO Definition
8.19.1 and DGNO Definition 2.27): the entry of `S̃` at the classes of simple objects `X` and
`Y` is the number `s̃_{X,Y}` formed with these objects, whichever representatives the classes
have, and with ANY isomorphisms `ψ_X`, `ψ_Y` with the double duals. -/
theorem sTildeMatrix_mk_eq_sTildeOf [RightRigidCategory C] {X Y : C} [Simple X] [Simple Y]
    (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C)) :
    sTildeMatrix k C (SimpleClass.mk X) (SimpleClass.mk Y) = sTildeOf k ψX ψY := by
  have hsplit := exists_eq_smul_id_of_isAlgClosed k (C := C)
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight ψY
  obtain ⟨m, hm⟩ := hsplit X inferInstance (Pivotal.encircle Y (Yᘁ : C) X)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace Y (Yᘁ : C) (𝟙 Y))
  obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨eY⟩ := SimpleClass.nonempty_out_mk_iso Y
  rw [sTildeOf_eq_loop_div_dim k hsplit ψX ψY (Iso.refl Y) hm hd,
    sTildeMatrix_apply_eq_loop_div_dim k _ _ eY
      (Pivotal.encircle_eq_smul_of_iso Y (Yᘁ : C) eX.symm hm) hd]

/-- **None of the three default values enters `S̃`**: for any isomorphisms `ψ_X`, `ψ_Y` of the
representatives of two classes with their double duals, the entry of `S̃` is the number `s̃`
formed with them; every endomorphism of the unit object, in particular each of the three
traces, is the multiple of the identity by its scalar; and neither dimension in the denominator
is zero. -/
theorem sTildeMatrix_apply_eq_and_ne_zero [RightRigidCategory C] (a b : SimpleClass C)
    (ψX : a.out ≅ ((a.outᘁ : C)ᘁ : C)) (ψY : b.out ≅ ((b.outᘁ : C)ᘁ : C)) :
    sTildeMatrix k C a b = sTildeOf k ψX ψY ∧
      (∀ f : End (𝟙_ C), endScalar k f • 𝟙 (𝟙_ C) = f) ∧
      endScalar k (rightQuantumTrace ψX.inv) ≠ 0 ∧ endScalar k (quantumTraceB ψY.hom) ≠ 0 := by
  refine ⟨?_, fun f => endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) f, ?_, ?_⟩
  · have h := sTildeMatrix_mk_eq_sTildeOf k ψX ψY
    rwa [SimpleClass.mk_out, SimpleClass.mk_out] at h
  · have h := right_ne_zero_of_mul (endScalar_quantumTrace_mul_ne_zero k ψX)
    have h1 : quantumTraceB (ψX.invᘁ) = rightQuantumTrace ψX.inv := by
      unfold quantumTraceB rightQuantumTrace
      rw [rightAdjointMate_comp_evaluation]
    rwa [h1] at h
  · exact left_ne_zero_of_mul (endScalar_quantumTrace_mul_ne_zero k ψY)

/-- The matrix `S̃` formed with the duals of the right rigid structure `r`. -/
noncomputable def sTildeWith (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [IsFusion k C] (r : RightRigidCategory C) : Matrix (SimpleClass C) (SimpleClass C) k :=
  @sTildeMatrix k _ _ C _ _ _ _ _ r _

/-- **The matrix `S̃` does not depend on the choice of the duals**: any two right rigid
structures give the same matrix. -/
theorem sTildeMatrix_eq_of_rigid (r₁ r₂ : RightRigidCategory C) :
    sTildeWith k C r₁ = sTildeWith k C r₂ := by
  have hsplit := exists_eq_smul_id_of_isAlgClosed k (C := C)
  ext a b
  let p : ExactPairing (@HasRightDual.rightDual C _ _ b.out (r₁.rightDual b.out)) b.out :=
    @exactPairingCongrRight C _ _ _ _ _ (r₁.rightDual _).exact
      (@asIso _ _ _ _ (@drinfeldMorphism C _ _ _ r₁ b.out) (@isIso_drinfeldMorphism C _ _ _ r₁ _))
  obtain ⟨m, hm⟩ := hsplit a.out inferInstance
    (@Pivotal.encircle C _ _ _ b.out _ (r₁.rightDual b.out).exact p a.out)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2
    (@Pivotal.rightTrace C _ _ b.out _ (r₁.rightDual b.out).exact p (𝟙 b.out))
  unfold sTildeWith
  rw [@sTildeMatrix_apply_eq_loop_div_dim k _ _ C _ _ _ _ _ _ r₁ a b b.out _
      (r₁.rightDual b.out).exact p (Iso.refl _) m d hm hd,
    @sTildeMatrix_apply_eq_loop_div_dim k _ _ C _ _ _ _ _ _ r₂ a b b.out _
      (r₁.rightDual b.out).exact p (Iso.refl _) m d hm hd]

/-- **The choice of duals inside the definition is harmless**: a braided fusion category is
non-degenerate if and only if its matrix `S̃`, formed with the duals of ANY right rigid
structure `r`, is non-degenerate. -/
theorem isNondegenerate_iff_nondegenerate_sTildeWith [Finite (SimpleClass C)]
    (r : RightRigidCategory C) : IsNondegenerate k C ↔ (sTildeWith k C r).Nondegenerate := by
  constructor
  · rintro ⟨_, r', _, h⟩
    rw [sTildeMatrix_eq_of_rigid k r r']
    exact h
  · exact fun h => ⟨inferInstance, r, inferInstance, h⟩

end Independence

section Values

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- The entry of `S̃` at two classes whose representatives centralize each other is `1`: the
loop is unlinked from the strand, and the numerator of `s̃` equals its denominator. -/
theorem sTildeMatrix_apply_eq_one_of_centralize [RightRigidCategory C] [IsFusion k C]
    (a b : SimpleClass C) (h : Centralize a.out b.out) : sTildeMatrix k C a b = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let Y : C := b.out
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight (asIso (drinfeldMorphism Y))
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace Y (Yᘁ : C) (𝟙 Y))
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact rightTrace_id_ne_zero_of_simple k (exists_eq_smul_id_of_isAlgClosed k) Y (Yᘁ : C) hd
  rw [sTildeMatrix_apply_eq_loop_div_dim k a b (Iso.refl _)
    (Pivotal.encircle_eq_smul_of_monodromy_eq_id_of_rightTrace Y (Yᘁ : C) h hd) hd, div_self hd0]

/-- Normalisation of `S̃`: the column of the class of the unit object consists of ones. -/
theorem sTildeMatrix_apply_unit_right [RightRigidCategory C] [IsFusion k C]
    (a b : SimpleClass C) (e : b.out ≅ 𝟙_ C) : sTildeMatrix k C a b = 1 :=
  sTildeMatrix_apply_eq_one_of_centralize k a b
    ((centralize_unit_right a.out).of_iso_right e.symm)

/-- Normalisation of `S̃`: the row of the class of the unit object consists of ones. -/
theorem sTildeMatrix_apply_unit_left [RightRigidCategory C] [IsFusion k C]
    (a b : SimpleClass C) (e : a.out ≅ 𝟙_ C) : sTildeMatrix k C a b = 1 :=
  sTildeMatrix_apply_eq_one_of_centralize k a b
    ((centralize_unit_left b.out).of_iso_left e.symm)

/-- In a symmetric fusion category all entries of `S̃` are `1`. -/
theorem sTildeMatrix_apply_of_symmetric (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [SymmetricCategory C]
    [RightRigidCategory C] [IsFusion k C] (a b : SimpleClass C) : sTildeMatrix k C a b = 1 :=
  sTildeMatrix_apply_eq_one_of_centralize k a b (SymmetricCategory.symmetry a.out b.out)

/-- **A non-degenerate braided fusion category has trivial Müger centre** (the easy half of
EGNO Theorem 8.20.7 and of DGNO Proposition 3.7): a simple object that centralizes every
object is isomorphic to the unit object. Otherwise its row of `S̃` would be the row of the
unit object. -/
theorem nonempty_iso_unit_of_isNondegenerate (h : IsNondegenerate k C) (X : C) [Simple X]
    (hX : ∀ Y : C, Centralize X Y) : Nonempty (X ≅ 𝟙_ C) := by
  classical
  obtain ⟨hF, r, hfin, hnd⟩ := h
  have := Fintype.ofFinite (SimpleClass C)
  have hunit : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  by_contra hne
  have hau : SimpleClass.mk X ≠ SimpleClass.mk (𝟙_ C) := fun h' =>
    hne ((SimpleClass.mk_eq_mk_iff X (𝟙_ C)).mp h')
  have hv : Matrix.vecMul ((Pi.single (SimpleClass.mk X) 1 : SimpleClass C → k) -
      Pi.single (SimpleClass.mk (𝟙_ C)) 1) (sTildeMatrix k C) = 0 := by
    funext b
    have ha := sTildeMatrix_apply_eq_one_of_centralize k _ b ((hX b.out).of_iso_left eX.symm)
    have hu := sTildeMatrix_apply_unit_left k _ b e1
    simp [Matrix.sub_vecMul, Matrix.single_vecMul, Matrix.row, ha, hu]
  have h0 := congrFun (hnd.separatingLeft.eq_zero_of_vecMul_eq_zero hv) (SimpleClass.mk X)
  simp [hau] at h0

end Values

section Premodular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [R : RightRigidCategory C]

/-- **`S̃` is the normalised S-matrix** (DGNO, after (17)): in a pre-modular category, a
braided fusion category with a ribbon structure `θ`, `s_{X,Y} = d(X) s̃_{X,Y} d(Y)`, and the
dimensions of the simple objects are not zero. -/
theorem sMatrix_eq_sTildeMatrix_mul [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsRibbon θ)
    (a b : SimpleClass C) :
    sMatrix k θ a b =
        ribbonScalarDim k θ a.out * sTildeMatrix k C a b * ribbonScalarDim k θ b.out ∧
      ribbonScalarDim k θ a.out ≠ 0 := by
  have hsplit := exists_eq_smul_id_of_isAlgClosed k (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  let _ : ∀ X : C, ExactPairing (Xᘁ : C) X := fun X => twistedPairing θ X
  have hdim : ∀ X : C, Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) =
      ribbonScalarDim k θ X • 𝟙 (𝟙_ C) := fun X =>
    (ribbonTrace_eq_rightTrace θ (𝟙 X)).symm.trans (endScalar_smul_id_eq hunit _).symm
  have hne : ∀ c : SimpleClass C, ribbonScalarDim k θ c.out ≠ 0 := by
    intro c h0
    have h := hdim c.out
    rw [h0, zero_smul] at h
    exact rightTrace_id_ne_zero_of_simple k hsplit c.out (c.outᘁ : C) h
  obtain ⟨m, hm⟩ := hsplit a.out inferInstance (Pivotal.encircle b.out (b.outᘁ : C) a.out)
  have hS : sTildeMatrix k C a b = m / ribbonScalarDim k θ b.out :=
    sTildeMatrix_apply_eq_loop_div_dim k a b (Iso.refl _) hm (hdim b.out)
  have hs : sMatrix k θ a b = m * ribbonScalarDim k θ a.out := by
    change endScalar k (ribbonTrace θ ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom)) = _
    rw [ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1]
    change endScalar k (ribbonTrace θ (Pivotal.encircle b.out (b.outᘁ : C) a.out)) = _
    rw [hm, ribbonTrace_smul, endScalar_smul hunit]
    rfl
  refine ⟨?_, hne a⟩
  have hb := hne b
  rw [hs, hS]
  field_simp

/-- **A pre-modular category is modular exactly when it is non-degenerate**: the S-matrix
and the matrix `S̃` differ by invertible diagonal factors, so they have the same rank (DGNO,
after (17)). -/
theorem isModular_iff_isNondegenerate (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ) :
    IsModular k θ ↔ IsNondegenerate k C := by
  classical
  have hF : IsFusion k C := hC.1
  have key : ∀ [Fintype (SimpleClass C)], (sMatrix k θ).det ≠ 0 ↔ (sTildeMatrix k C).det ≠ 0 := by
    intro _
    have hM : sMatrix k θ = Matrix.diagonal (fun a : SimpleClass C => ribbonScalarDim k θ a.out) *
        sTildeMatrix k C * Matrix.diagonal (fun a : SimpleClass C => ribbonScalarDim k θ a.out) := by
      ext a b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact (sMatrix_eq_sTildeMatrix_mul k θ hC.2 a b).1
    have hD : (Matrix.diagonal (fun a : SimpleClass C => ribbonScalarDim k θ a.out)).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => (sMatrix_eq_sTildeMatrix_mul k θ hC.2 a a).2
    rw [hM, Matrix.det_mul, Matrix.det_mul]
    constructor
    · intro h h0
      exact h (by rw [h0, mul_zero, zero_mul])
    · intro h
      exact mul_ne_zero (mul_ne_zero hD h) hD
  constructor
  · rintro ⟨-, hfin, hnd⟩
    have := Fintype.ofFinite (SimpleClass C)
    refine ⟨hF, inferInstance, hfin, ?_⟩
    rw [Matrix.nondegenerate_iff_det_ne_zero] at hnd ⊢
    exact key.mp hnd
  · intro h
    have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    have := Fintype.ofFinite (SimpleClass C)
    have hnd : (sTildeMatrix k C).Nondegenerate :=
      (isNondegenerate_iff_nondegenerate_sTildeWith k R).mp h
    refine ⟨hC, hfin, ?_⟩
    rw [Matrix.nondegenerate_iff_det_ne_zero] at hnd ⊢
    exact key.mpr hnd

end Premodular

section Examples

/-- **Example**: the category of finite-dimensional vector spaces over an algebraically closed
field, with its symmetric braiding, is a non-degenerate braided fusion category: it has one
class of simple objects and `S̃ = (1)`. -/
theorem isNondegenerate_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k] :
    IsNondegenerate k (FGModuleCat.{u} k) := by
  classical
  have hF : IsFusion k (FGModuleCat.{u} k) := fgModuleCat_isFusion
  have hsub : Subsingleton (SimpleClass (FGModuleCat.{u} k)) := by
    refine ⟨fun a b => SimpleClass.eq_of_nonempty_out_iso ?_⟩
    obtain ⟨e⟩ := fgModuleCat_simple_iso a.out
    obtain ⟨e'⟩ := fgModuleCat_simple_iso b.out
    exact ⟨e ≪≫ e'.symm⟩
  have := fgModuleCat_simple_field (k := k)
  let _ : Unique (SimpleClass (FGModuleCat.{u} k)) :=
    Unique.mk' _ (h₁ := ⟨SimpleClass.mk (FGModuleCat.of k k)⟩)
  refine ⟨hF, inferInstance, inferInstance, ?_⟩
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_unique, sTildeMatrix_apply_of_symmetric k]
  exact one_ne_zero

end Examples

section GradedVectorSpaces

open groupCohomology VecG

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The double braiding of the one-dimensional objects of degrees `g` and `h` is the scalar
`c(g,h) c(h,g)`. -/
theorem vecG_monodromy_single (g h : G) :
    Pivotal.monodromy (single k (mulAbelianCocycles₃.toCocycle ζ) g)
        (single k (mulAbelianCocycles₃.toCocycle ζ) h) =
      ((ζ.1.2 g h : k) * (ζ.1.2 h g : k)) •
        𝟙 (single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗
          single k (mulAbelianCocycles₃.toCocycle ζ) h) := by
  unfold Pivotal.monodromy
  rw [double_braiding_eq]
  apply hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_mono_apply, mat_smul_apply, mat_id_apply, if_pos rfl, mul_one, ← Units.val_mul]
  exact if_pos rfl

variable [IsAlgClosed k] [Finite G]

/-- The matrix `S̃` of graded vector spaces with the braiding of an abelian 3-cocycle
`(ω, c)`: the entry at the classes of the one-dimensional objects of degrees `g` and `h` is
the double braiding scalar `c(g,h) c(h,g)`. -/
theorem sTildeMatrix_vecG (g h : G) :
    sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) g))
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) h)) =
      (ζ.1.2 g h : k) * (ζ.1.2 h g : k) := by
  obtain ⟨eg⟩ := SimpleClass.nonempty_out_mk_iso (single k (mulAbelianCocycles₃.toCocycle ζ) g)
  obtain ⟨eh⟩ := SimpleClass.nonempty_out_mk_iso (single k (mulAbelianCocycles₃.toCocycle ζ) h)
  let Y : VecG k (mulAbelianCocycles₃.toCocycle ζ) := single k (mulAbelianCocycles₃.toCocycle ζ) h
  let _ : ExactPairing (Yᘁ) Y := inferInstanceAs (ExactPairing (ᘁY) Y)
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (unit_end (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)).2 (Pivotal.rightTrace Y (Yᘁ) (𝟙 Y))
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact rightTrace_id_ne_zero_of_simple k (exists_eq_smul_id_of_isAlgClosed k) Y (Yᘁ) hd
  have hm := Pivotal.encircle_eq_smul_of_iso Y (Yᘁ) eg.symm
    (Pivotal.encircle_eq_smul_of_monodromy_eq_smul Y (Yᘁ) (vecG_monodromy_single ζ g h) hd)
  rw [sTildeMatrix_apply_eq_loop_div_dim k _ _ eh hm hd, mul_div_cancel_right₀ _ hd0]

/-- **Pointed non-degenerate braided fusion categories**: graded vector spaces of a finite
abelian group with the braiding of an abelian 3-cocycle `(ω, c)` are non-degenerate exactly
when no element other than the identity has trivial double braiding scalar `c(g,h) c(h,g)`
with every element `h`. -/
theorem isNondegenerate_vecG_iff :
    IsNondegenerate k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  classical
  have := Fintype.ofFinite G
  let e : G ≃ SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
    Equiv.ofBijective (fun g => SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) g)) (by
      constructor
      · intro g h hgh
        exact single_iso_iff.mp ((SimpleClass.mk_eq_mk_iff _ _).mp hgh)
      · intro a
        obtain ⟨i, hi⟩ := exists_iso_single_of_simple a.out
        exact ⟨a.out.deg i, ((SimpleClass.mk_eq_mk_iff _ _).mpr ⟨asIso (incl a.out i)⟩).trans
          (SimpleClass.mk_out a)⟩)
  have hfin : Finite (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ))) :=
    Finite.of_equiv G e
  have hS : sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) =
      (PairingMatrix.matrix (k := k) fun g h : G => ζ.1.2 g h * ζ.1.2 h g).submatrix
        e.symm e.symm := by
    ext a b
    obtain ⟨g, rfl⟩ := e.surjective a
    obtain ⟨h, rfl⟩ := e.surjective b
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      PairingMatrix.matrix_apply, Units.val_mul]
    exact sTildeMatrix_vecG ζ g h
  have key : (sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle ζ))).Nondegenerate ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
    have : Fintype (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ))) :=
      Fintype.ofEquiv G e
    rw [Matrix.nondegenerate_iff_det_ne_zero, hS, Matrix.det_submatrix_equiv_self]
    exact PairingMatrix.det_matrix_ne_zero_iff _ ζ.2.pairing_mul_left ζ.2.pairing_mul_right
  constructor
  · intro h
    exact key.mp ((isNondegenerate_iff_nondegenerate_sTildeWith k instRightRigidCategory).mp h)
  · intro h
    exact ⟨inferInstance, inferInstance, hfin, key.mpr h⟩

/-- With the trivial abelian 3-cocycle, graded vector spaces of a non-trivial finite abelian
group are a symmetric fusion category, which is degenerate. -/
theorem not_isNondegenerate_vecG_one [Nontrivial G] :
    ¬ IsNondegenerate k
      (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) := by
  rw [isNondegenerate_vecG_iff]
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h g fun _ => mul_one _)

end GradedVectorSpaces

section Cyclic

open groupCohomology VecG

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] (ξ : kˣ)
  (h₁ : ξ ^ (2 * n) = 1) (h₂ : ξ ^ (n * n) = 1)

/-- Graded vector spaces of the cyclic group of order `n` with the cyclic abelian 3-cocycle
of `ξ`, whose braiding scalars are `ξ ^ (a b)`, are non-degenerate exactly when `ξ ^ 2` has
order `n`. -/
theorem isNondegenerate_vecG_cyclic_iff :
    IsNondegenerate k
        (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.cyclic ξ h₁ h₂))) ↔
      orderOf (ξ ^ 2) = n :=
  (isNondegenerate_vecG_iff _).trans (cyclicBraid_radical_trivial_iff ξ h₁)

/-- The matrix `S̃` for the cyclic abelian 3-cocycle of `ξ` is `((ξ ^ 2) ^ (a b))`. -/
theorem sTildeMatrix_vecG_cyclic (a b : Multiplicative (ZMod n)) :
    sTildeMatrix k (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.cyclic ξ h₁ h₂)))
        (SimpleClass.mk (single k _ a)) (SimpleClass.mk (single k _ b)) =
      (((ξ ^ 2) ^ (a.toAdd.val * b.toAdd.val) : kˣ) : k) := by
  rw [sTildeMatrix_vecG, ← Units.val_mul]
  exact congrArg Units.val (cyclicBraid_mul_cyclicBraid ξ a b)

end Cyclic

section Semion

open groupCohomology VecG

/-- **Example**: the semion category, graded vector spaces of the group of order two with
the cyclic abelian 3-cocycle of the fourth root of unity `i` (non-trivial associator, braiding
scalar `i` of the non-trivial object with itself), is a non-degenerate braided fusion
category. -/
theorem isNondegenerate_semion :
    ∃ h : (Units.mk0 Complex.I Complex.I_ne_zero) ^ (2 * 2) = 1,
      IsNondegenerate ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (mulAbelianCocycles₃.cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h h))) := by
  have h : (Units.mk0 Complex.I Complex.I_ne_zero) ^ (2 * 2) = 1 := by
    apply Units.ext
    simp
  refine ⟨h, ?_⟩
  rw [isNondegenerate_vecG_cyclic_iff]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [← pow_mul]
    exact h
  · intro h'
    have h2 := congrArg Units.val h'
    simp at h2
    norm_num [Complex.ext_iff] at h2

/-- **Non-example**: with the square root of unity `-1` in place of `i` (trivial associator,
braiding scalar `-1` of the non-trivial object with itself: super vector spaces as graded
vector spaces) the category is degenerate. -/
theorem not_isNondegenerate_fermion :
    ∃ h : (-1 : ℂˣ) ^ (2 * 2) = 1,
      ¬ IsNondegenerate ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (mulAbelianCocycles₃.cyclic (n := 2) (-1 : ℂˣ) h h))) := by
  have h : (-1 : ℂˣ) ^ (2 * 2) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  refine ⟨h, ?_⟩
  rw [isNondegenerate_vecG_cyclic_iff]
  simp

end Semion

end NondegenerateSanity

end TensorCat
