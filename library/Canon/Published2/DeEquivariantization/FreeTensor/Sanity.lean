import Canon.Published2.DeEquivariantization.FreeTensor
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RepExample
import Canon.Lemmas.CategoryTheory.DeEquivariantization.Reverse

/-!
# Tests of the free module functor of a de-equivariantization
-/

namespace Published2.FreeTensorSanity

universe v₁ u₁ u

open CategoryTheory MonoidalCategory MonObj TensorProduct
open FreeModule DeEquivariantization

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The projection `M ⊗ N ⟶ M ⊗_A N`. -/
noncomputable abbrev proj (M N : Mod D T.regularAlgebra.X) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X) M N

/-- The class of `m ⊗ (a ⊗ y)` corresponds to `m a ⊗ y`. -/
theorem proj_tensorFree_inv (M : Mod D T.regularAlgebra.X) (Y : D) :
    proj T M ((freeLeft T.regularAlgebra.X).obj Y) ≫ (tensorFree T M Y).inv =
      (α_ M.X T.regularAlgebra.X Y).inv ≫ T.regularRightAction M ▷ Y :=
  (Iso.comp_inv_eq (tensorFree T M Y)).2
    (coefficient_projection T.tensorCategory_spec.1 M Y).symm

/-- The isomorphism is natural in the module and in the object. -/
theorem tensorFree_naturality {M N : Mod D T.regularAlgebra.X} {Y Z : D} (f : M ⟶ N) (g : Y ⟶ Z) :
    (f.hom ⊗ₘ g) ≫ (tensorFree T N Z).hom =
      (tensorFree T M Y).hom ≫ (f ⊗ₘ (freeLeft T.regularAlgebra.X).map g).hom := by
  have h : (f.hom ⊗ₘ T.regularAlgebra.X ◁ g) ≫ projection N Z =
      projection M Y ≫ (f ⊗ₘ (freeLeft T.regularAlgebra.X).map g).hom :=
    Functor.LaxMonoidal.μ_natural (Mod.forget (D := D) T.regularAlgebra.X) f
      ((freeLeft T.regularAlgebra.X).map g)
  have h' : g ≫ freeUnit T.regularAlgebra.X Z =
      freeUnit T.regularAlgebra.X Y ≫ T.regularAlgebra.X ◁ g :=
    (adjunction T.regularAlgebra.X).unit.naturality g
  change (f.hom ⊗ₘ g) ≫ N.X ◁ freeUnit T.regularAlgebra.X Z ≫ projection N Z =
    (M.X ◁ freeUnit T.regularAlgebra.X Y ≫ projection M Y) ≫ _
  rw [Category.assoc, ← h, ← id_tensorHom, ← id_tensorHom, ← Category.assoc, ← Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h', Category.comp_id, Category.id_comp]

/-- The algebra acts on the tensor product with a free module through the first factor. -/
theorem smul_tensorFree (M : Mod D T.regularAlgebra.X) (Y : D) :
    T.regularAlgebra.X ◁ (tensorFree T M Y).hom ≫
        ModObj.smul (M := T.regularAlgebra.X) (X := (M ⊗ (freeLeft T.regularAlgebra.X).obj Y).X) =
      (α_ T.regularAlgebra.X M.X Y).inv ≫
        ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ▷ Y ≫ (tensorFree T M Y).hom := by
  have h : T.regularAlgebra.X ◁ projection M Y ≫
        ModObj.smul (M := T.regularAlgebra.X) (X := (M ⊗ (freeLeft T.regularAlgebra.X).obj Y).X) =
      (α_ T.regularAlgebra.X M.X (T.regularAlgebra.X ⊗ Y)).inv ≫
        ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ▷ (T.regularAlgebra.X ⊗ Y) ≫
          projection M Y :=
    T.tensorCategory_spec.1.2.1 M ((freeLeft T.regularAlgebra.X).obj Y)
  change T.regularAlgebra.X ◁ (M.X ◁ freeUnit T.regularAlgebra.X Y ≫ projection M Y) ≫ _ =
    _ ≫ _ ≫ M.X ◁ freeUnit T.regularAlgebra.X Y ≫ projection M Y
  rw [MonoidalCategory.whiskerLeft_comp_assoc, h, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]

omit [MonoidalCategory D] [IsIdempotentComplete D] in
/-- A one-sided inverse of a composite of isomorphisms. -/
theorem eq_inv_comp_hom {P Q R : D} (m : P ⟶ Q) (a : R ≅ Q) (t : R ≅ P)
    (h : m ≫ a.inv ≫ t.hom = 𝟙 P) : m = t.inv ≫ a.hom := by
  rw [← Category.assoc, ← Iso.eq_comp_inv, Category.id_comp, Iso.comp_inv_eq] at h
  exact h

/-- The product of the free modules on `X` and `Y` is the free module on `X ⊗ Y`: the class of
`(a ⊗ x) ⊗ (b ⊗ y)` is moved to `(a ⊗ x) b ⊗ y`. -/
theorem freeMonoidal_μ (X Y : D) :
    letI := freeMonoidal T
    (Functor.LaxMonoidal.μ (freeLeft T.regularAlgebra.X) X Y).hom =
      (tensorFree T ((freeLeft T.regularAlgebra.X).obj X) Y).inv ≫
        (α_ T.regularAlgebra.X X Y).hom := by
  let _ := freeMonoidal T
  have h : (Functor.OplaxMonoidal.δ (freeLeft T.regularAlgebra.X) X Y).hom =
      (α_ T.regularAlgebra.X X Y).inv ≫
        (tensorFree T ((freeLeft T.regularAlgebra.X).obj X) Y).hom :=
    delta_hom T.tensorCategory_spec.1 X Y
  exact eq_inv_comp_hom _ (α_ T.regularAlgebra.X X Y) _ ((congrArg (_ ≫ ·) h).symm.trans
    (congrArg Mod.Hom.hom (Functor.Monoidal.μ_δ (freeLeft T.regularAlgebra.X) X Y)))

/-- The product of the generators of two free modules is the generator. -/
theorem freeUnit_freeMonoidal_μ (X Y : D) :
    letI := freeMonoidal T
    (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
        proj T ((freeLeft T.regularAlgebra.X).obj X) ((freeLeft T.regularAlgebra.X).obj Y) ≫
          (Functor.LaxMonoidal.μ (freeLeft T.regularAlgebra.X) X Y).hom =
      freeUnit T.regularAlgebra.X (X ⊗ Y) := by
  let _ := freeMonoidal T
  have h : freeUnit T.regularAlgebra.X (X ⊗ Y) ≫
      (Functor.OplaxMonoidal.δ (freeLeft T.regularAlgebra.X) X Y).hom =
        (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
          proj T ((freeLeft T.regularAlgebra.X).obj X) ((freeLeft T.regularAlgebra.X).obj Y) :=
    ((adjunction T.regularAlgebra.X).homEquiv (X ⊗ Y) _).apply_symm_apply _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Mod.Hom.hom
      (Functor.Monoidal.δ_μ (freeLeft T.regularAlgebra.X) X Y))).trans (Category.comp_id _))))

/-- The unit of the tensor product is the free module on the unit object. -/
theorem freeMonoidal_ε :
    letI := freeMonoidal T
    Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
        (Functor.LaxMonoidal.ε (freeLeft T.regularAlgebra.X)).hom =
      freeUnit T.regularAlgebra.X (𝟙_ D) := by
  let _ := freeMonoidal T
  have h : freeUnit T.regularAlgebra.X (𝟙_ D) ≫
      (Functor.OplaxMonoidal.η (freeLeft T.regularAlgebra.X)).hom =
        Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) :=
    ((adjunction T.regularAlgebra.X).homEquiv (𝟙_ D) _).apply_symm_apply _
  exact (congrArg (· ≫ _) h).symm.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (congrArg Mod.Hom.hom (Functor.Monoidal.η_ε (freeLeft T.regularAlgebra.X)))).trans
      (Category.comp_id _)))

/-! ### The representations of a finite group over themselves -/

variable (k G)

/-- The category of representations of `G` as a tensor category over itself. -/
noncomputable abbrev self : CentralFunctor (Rep.FinDim k G) (Rep.FinDim k G) :=
  (Rep.FinDim.selfCentral k G).reverse

/-- Over the functions on `G` the tensor product of the free modules on `V` and `W` has dimension
`|G| * dim V * dim W`; in the category of representations it has dimension
`|G| ^ 2 * dim V * dim W`. -/
theorem finrank_tensor_free (V W : Rep.FinDim k G) :
    Module.finrank k ((freeLeft (self k G).regularAlgebra.X).obj V ⊗
        (freeLeft (self k G).regularAlgebra.X).obj W).X.obj.V =
      Nat.card G * Module.finrank k V.obj.V * Module.finrank k W.obj.V := by
  have := Fintype.ofFinite G
  rw [← Rep.FinDim.finrank_eq_of_iso
    (tensorFree (self k G) ((freeLeft (self k G).regularAlgebra.X).obj V) W),
    Rep.FinDim.finrank_tensorObj, Nat.card_eq_fintype_card, ← Rep.FinDim.finrank_regularAlgebra k G]
  exact congrArg (· * _) (Rep.FinDim.finrank_tensorObj (self k G).regularAlgebra.X V)

/-- In the representations of the group of order two, the class of `m ⊗ (f ⊗ y)` in the tensor
product of the regular module with the free module on `Y` corresponds to `m f ⊗ y`. -/
theorem tensorFree_inv_apply (Y : Rep.FinDim ℚ (Multiplicative (ZMod 2)))
    (m f : Multiplicative (ZMod 2) → ℚ) (y : Y.obj.V) :
    (tensorFree (Rep.FinDim.selfCentral ℚ (Multiplicative (ZMod 2))).reverse
      (Mod.regular _) Y).inv.hom.hom
        ((projection (Mod.regular _) Y).hom.hom (m ⊗ₜ[ℚ] (f ⊗ₜ[ℚ] y))) = (m * f) ⊗ₜ[ℚ] y := by
  have h := congrArg (fun φ => φ.hom.hom (m ⊗ₜ[ℚ] (f ⊗ₜ[ℚ] y)))
    (proj_tensorFree_inv (self ℚ (Multiplicative (ZMod 2))) (Mod.regular _) Y)
  rw [mul_comm m f]
  exact h

/-- In the representations of the group of order two, the product of the free modules on `X` and `Y`
sends the class of `(f ⊗ x) ⊗ (g ⊗ y)` to `f g ⊗ (x ⊗ y)`. -/
theorem freeMonoidal_μ_apply (X Y : Rep.FinDim ℚ (Multiplicative (ZMod 2)))
    (f g : Multiplicative (ZMod 2) → ℚ) (x : X.obj.V) (y : Y.obj.V) :
    letI := freeMonoidal (Rep.FinDim.selfCentral ℚ (Multiplicative (ZMod 2))).reverse
    (Functor.LaxMonoidal.μ (freeLeft (Rep.FinDim.selfCentral ℚ
      (Multiplicative (ZMod 2))).reverse.regularAlgebra.X) X Y).hom.hom.hom
        ((projection ((freeLeft _).obj X) Y).hom.hom ((f ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] (g ⊗ₜ[ℚ] y))) =
      (f * g) ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y) := by
  let _ := freeMonoidal (self ℚ (Multiplicative (ZMod 2)))
  have h := congrArg (fun φ => φ.hom.hom ((f ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] (g ⊗ₜ[ℚ] y)))
    ((congrArg (proj (self ℚ _) ((freeLeft _).obj X) ((freeLeft _).obj Y) ≫ ·)
      (freeMonoidal_μ (self ℚ (Multiplicative (ZMod 2))) X Y)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (proj_tensorFree_inv (self ℚ (Multiplicative (ZMod 2))) ((freeLeft _).obj X) Y))))
  rw [mul_comm f g]
  exact h

/-- In the representations of the group of order two, the unit of the tensor product corresponds to
`1 ⊗ 1` in the free module on the unit object. -/
theorem freeMonoidal_ε_apply (c : ℚ) :
    letI := freeMonoidal (Rep.FinDim.selfCentral ℚ (Multiplicative (ZMod 2))).reverse
    (Functor.LaxMonoidal.ε (freeLeft
      (Rep.FinDim.selfCentral ℚ (Multiplicative (ZMod 2))).reverse.regularAlgebra.X)).hom.hom.hom
        ((Functor.LaxMonoidal.ε
          (Mod.forget (D := Rep.FinDim ℚ (Multiplicative (ZMod 2))) _)).hom.hom c) =
      (1 : Multiplicative (ZMod 2) → ℚ) ⊗ₜ[ℚ] c :=
  congrArg (fun φ => φ.hom.hom c) (freeMonoidal_ε (self ℚ (Multiplicative (ZMod 2))))

end Published2.FreeTensorSanity
