/-
Tests for the decomposition of the nets on the annulus.
-/
import Canon.CategoryTheory.Monoidal.Fusion.TubeAlgebra.Sanity
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Published2.TubeSimples
import Canon.TensorCat.SplittingFamily.Sanity

/-!
# Tests for the decomposition of the nets on the annulus

* `equiv_lof`: a morphism in the summand of `j` goes to its net.
* `finrank_hom`, `finrank_hom_of_isFusion`: the dimension of the space of nets; for a fusion
  category the sum runs over the isomorphism classes of simple objects.
* `finrank_tubeAlgebra`: the dimension of the tube algebra.
* Values: for vector spaces `finrank_hom_vec`, for the pointed category of a finite group
  `finrank_hom_pointed`.
-/

namespace Published2.TubeSimplesSanity

open CategoryTheory MonoidalCategory DirectSum TensorCat TubeSimples

universe w v u

attribute [local instance] Linear.opLinear BoxOp.monoidalPreadditive_op BoxOp.monoidalLinear_op
  Mat_.instMonoidalCategoryStruct_canon Mat_.instMonoidalCategory_canon matCompletionLinear
  Mat_.monoidalLinear_envelope

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

open scoped Classical in
/-- A morphism `f` in the summand of `j` goes to the net with `S j` across the radius and `f` in the
rectangle. -/
theorem equiv_lof {J : Type*} {S : J → C} (h : IsSimpleSplittingFamily k S) (V W : C) (j : J)
    (f : S j ⊗ V ⟶ W ⊗ S j) :
    equiv h V W (lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) j f) = Tube.mk k (S j) f := by
  rw [equiv, LinearEquiv.ofBijective_apply, toModule_lof]

/-- The dimension of the space of nets, for a finite family. -/
theorem finrank_hom (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {J : Type*} [Fintype J] {S : J → C}
    (h : IsSimpleSplittingFamily k S) (V W : C) :
    Module.finrank k (Tube.Hom k V W) = ∑ j, Module.finrank k (S j ⊗ V ⟶ W ⊗ S j) :=
  (equiv h V W).finrank_eq.symm.trans (Module.finrank_directSum k _)

/-- For a fusion category over an algebraically closed field the dimension of the space of nets from
`V` to `W` is the sum over the isomorphism classes of simple objects `X` of the dimensions of the
spaces of morphisms from `X ⊗ V` to `W ⊗ X`. -/
theorem finrank_hom_of_isFusion [IsAlgClosed k] [IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
    (V W : C) :
    Module.finrank k (Tube.Hom k V W) =
      ∑ a : TensorCat.SimpleClass C, Module.finrank k (a.out ⊗ V ⟶ W ⊗ a.out) :=
  have h := isSplittingFamily_out k (C := C)
  finrank_hom (fun X Y => IsLocallyFinite.finite_hom X Y) ⟨h.isSimpleObject, h⟩ V W

/-- The strand `X` across the radius may be moved to the other side of the boundary values if it is
replaced by its dual. -/
theorem finrank_hom_swap (V W X X' : C) [ExactPairing X X'] :
    Module.finrank k (V ⊗ X ⟶ X ⊗ W) = Module.finrank k (X' ⊗ V ⟶ W ⊗ X') :=
  (Semisimple.tensorRightHomLinearEquiv V X X' (X ⊗ W) ≪≫ₗ
    Linear.homCongr k (Iso.refl V) (α_ X W X') ≪≫ₗ
      (Semisimple.tensorLeftHomLinearEquiv V X X' (W ⊗ X')).symm).finrank_eq

/-- The tube algebra of a spherical fusion category has the dimension of the space of the nets on
the annulus whose boundary values are chosen simple objects. -/
theorem finrank_tubeAlgebra [RightRigidCategory C] [PivotalCategoryB C] {Γ : Type} [Fintype Γ]
    (T : TubeSetting k C Γ) :
    Module.finrank k T.TubeAlgebra =
      ∑ i, ∑ l, Module.finrank k (Tube.Hom k (T.X i) (T.X l)) := by
  have hfin := T.isSemisimpleSpherical.1.finite_hom
  obtain ⟨e, he⟩ := T.exists_dual_index
  simp_rw [T.finrank_tubeAlgebra, finrank_hom hfin ⟨T.isSimpleObject, T.isSplittingFamily⟩]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (e.sum_comp _)
  obtain ⟨u⟩ := he j
  rw [finrank_hom_swap (T.X i) (T.X l) (T.X j) (T.X j)ᘁ]
  exact (Linear.homCongr k (whiskerRightIso u.symm _) (whiskerLeftIso _ u.symm)).finrank_eq

end General

section Values

/-- Value.  The nets on the annulus with colours in the vector spaces are the linear maps: their
dimension is the product of the dimensions of `V` and `W`. -/
theorem finrank_hom_vec (k : Type u) [Field k] (V W : FGModuleCat k) :
    Module.finrank k (Tube.Hom k V W) = Module.finrank k V * Module.finrank k W := by
  rw [finrank_hom (fun X Y => inferInstance)
    (SplittingFamilySanity.isSimpleSplittingFamily_fgModuleCat k), Fintype.sum_unique]
  rw [fgModuleCat_finrank_hom]
  congr 1
  · exact Module.finrank_tensorProduct.trans (by simp)
  · exact Module.finrank_tensorProduct.trans (by simp)

/-- Value.  In the pointed category of a finite commutative group `G` the nets between two simple
objects form a space of dimension `|G|` if the objects have the same degree, and zero if not. -/
theorem finrank_hom_pointed {G : Type u} {k : Type v} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Field k] (c : Bicharacter G k) (x y : Pointed c) :
    Module.finrank k (Tube.Hom k x y) = if x.deg = y.deg then Fintype.card G else 0 := by
  rw [finrank_hom (Pointed.finite_hom) (SplittingFamilySanity.isSimpleSplittingFamily_pointed c)]
  have h (g : G) : Module.finrank k ((⟨g⟩ : Pointed c) ⊗ x ⟶ y ⊗ ⟨g⟩) =
      if x.deg = y.deg then 1 else 0 := by
    rw [Pointed.finrank_hom]
    refine if_congr ?_ rfl rfl
    change g + x.deg = y.deg + g ↔ _
    rw [add_comm, add_left_inj]
  rw [Finset.sum_congr rfl fun g _ => h g]
  split_ifs <;> simp

end Values

end Published2.TubeSimplesSanity
