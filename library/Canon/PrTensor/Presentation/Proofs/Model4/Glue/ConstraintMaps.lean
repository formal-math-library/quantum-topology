import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ConstraintCells

/-!
# Nested products and unit multiplications as multimorphisms

Two ways of nesting products of collages give multimorphisms out of triples of cells, and
multiplication by a family of distinguished cells gives a multimorphism out of single cells, as
does the identity. Comparisons between them are the associators and unitors along the second
direction of a plane.

## Main definitions

* `BraidedDualizability.BrTensModel.Multimorphism.nestLeft`,
  `BraidedDualizability.BrTensModel.Multimorphism.nestRight`.
* `BraidedDualizability.BrTensModel.Multimorphism.idMap`,
  `BraidedDualizability.BrTensModel.Multimorphism.leftMul`,
  `BraidedDualizability.BrTensModel.Multimorphism.rightMul`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Multimorphism

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C D E A' : Collage k P}

/-- The identity, as a multimorphism out of single cells. -/
@[reducible]
def idMap (A : Collage k P) : Multimorphism (SourceCells.single A) A where
  app _ _ _ := 𝟭 _
  good _ _ _ := ⟨inferInstance, inferInstance, inferInstance⟩
  μ _ _ _ _ := Iso.refl _
  μ_naturality _ _ _ _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μ_assoc h h' h'' x y z := by
    simp [Collage.mulRight, Collage.mulLeft]

/-- Multiplication by distinguished cells on the left. -/
@[reducible]
def leftMul (Φ : CollageProduct E A A') (e : CollagePoint E) :
    Multimorphism (SourceCells.single A) A' where
  app i j h := (Φ.functor i j h).obj (e.cell i j h)
  good i j h := Φ.cocontinuous_left i j h _
  μ h h' x y := Φ.interchange h h' _ x _ y ≪≫ Φ.mapIso _ (e.compIso h h') (Iso.refl _)
  μ_naturality {i j l} h h' {x x'} f {y y'} g := by
    have n := Φ.interchange_naturality h h' (𝟙 (e.cell i j h)) f (𝟙 (e.cell j l h')) g
    simp only [Collage.mulHom_id, bimap, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at n
    simp only [Iso.trans_hom, CollageProduct.mapIso_hom, Iso.refl_hom, Category.assoc]
    rw [reassoc_of% n]
    refine congrArg (_ ≫ ·) ?_
    simp [CollageProduct.map, bimap, Collage.mulHom]
  μ_assoc {i j l p} h h' h'' x y z := by
    simp only [Iso.trans_hom, CollageProduct.mapIso_hom, Iso.refl_hom,
      Collage.mulRight_comp_assoc, Collage.mulLeft_comp_assoc, Category.assoc]
    have nr := Φ.interchange_naturality (h.trans h') h'' (e.compIso h h').hom
      (𝟙 (A.mul h h' x y)) (𝟙 (e.cell l p h'')) (𝟙 z)
    have nl := Φ.interchange_naturality h (h'.trans h'') (𝟙 (e.cell i j h)) (𝟙 x)
      (e.compIso h' h'').hom (𝟙 (A.mul h' h'' y z))
    simp only [bimap_id, Collage.mulHom_id_right, Collage.mulHom_id_left] at nr nl
    erw [reassoc_of% nr, reassoc_of% nl]
    have ea := Φ.interchange_assoc h h' h'' (e.cell i j h) x (e.cell j l h') y (e.cell l p h'') z
    erw [← reassoc_of% ea]
    have er : ∀ {a a' : A.Cell i p ((h.trans h').trans h'')} (q : a ⟶ a'),
        ((Φ.functor i p _).obj (e.cell i p ((h.trans h').trans h''))).map q =
          Φ.map _ (𝟙 _) q := fun q ↦ by simp [bimap]
    erw [er]
    change _ ≫ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ =
      _ ≫ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _
    simp only [CollageProduct.map_comp]
    refine congrArg₂ (fun a b ↦ _ ≫ _ ≫ Φ.map _ a b) ?_ ?_
    · rw [Category.comp_id]
      exact e.compIso_assoc h h' h''
    · simp [Collage.mulRight]

/-- Multiplication by distinguished cells on the right. -/
@[reducible]
def rightMul (Φ : CollageProduct A E A') (e : CollagePoint E) :
    Multimorphism (SourceCells.single A) A' where
  app i j h := (Φ.functor i j h).flip.obj (e.cell i j h)
  good i j h := Φ.cocontinuous_right i j h _
  μ h h' x y := Φ.interchange h h' x _ y _ ≪≫ Φ.mapIso _ (Iso.refl _) (e.compIso h h')
  μ_naturality {i j l} h h' {x x'} f {y y'} g := by
    have n := Φ.interchange_naturality h h' f (𝟙 (e.cell i j h)) g (𝟙 (e.cell j l h'))
    simp only [Collage.mulHom_id, bimap, CategoryTheory.Functor.map_id, Category.comp_id] at n
    simp only [Iso.trans_hom, CollageProduct.mapIso_hom, Iso.refl_hom, Category.assoc]
    erw [reassoc_of% n]
    refine congrArg (_ ≫ ·) ?_
    simp [CollageProduct.map, bimap, Collage.mulHom]
  μ_assoc {i j l p} h h' h'' x y z := by
    simp only [Iso.trans_hom, CollageProduct.mapIso_hom, Iso.refl_hom,
      Collage.mulRight_comp_assoc, Collage.mulLeft_comp_assoc, Category.assoc]
    have nr := Φ.interchange_naturality (h.trans h') h'' (𝟙 (A.mul h h' x y))
      (e.compIso h h').hom (𝟙 z) (𝟙 (e.cell l p h''))
    have nl := Φ.interchange_naturality h (h'.trans h'') (𝟙 x) (𝟙 (e.cell i j h))
      (𝟙 (A.mul h' h'' y z)) (e.compIso h' h'').hom
    simp only [bimap_id, Collage.mulHom_id_right, Collage.mulHom_id_left] at nr nl
    erw [reassoc_of% nr, reassoc_of% nl]
    have ea := Φ.interchange_assoc h h' h'' x (e.cell i j h) y (e.cell j l h') z (e.cell l p h'')
    erw [← reassoc_of% ea]
    have er : ∀ {a a' : A.Cell i p ((h.trans h').trans h'')} (q : a ⟶ a'),
        ((Φ.functor i p _).flip.obj (e.cell i p ((h.trans h').trans h''))).map q =
          Φ.map _ q (𝟙 _) := fun q ↦ by simp [bimap]
    erw [er]
    change _ ≫ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ =
      _ ≫ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _
    simp only [CollageProduct.map_comp]
    refine congrArg₂ (fun a b ↦ _ ≫ _ ≫ Φ.map _ a b) ?_ ?_
    · simp [Collage.mulRight]
    · rw [Category.comp_id]
      exact e.compIso_assoc h h' h''

/-- A product nested in the first argument of another, on a box. -/
@[simps]
def nestLeftApp (Φ : CollageProduct A B E) (Ψ : CollageProduct E C D) (i j : P) (h : i ≤ j) :
    SourceCells.Triple A B C i j h ⥤ D.Cell i j h where
  obj x := Ψ.obj h (Φ.obj h x.1 x.2.1) x.2.2
  map f := Ψ.map h (Φ.map h f.1 f.2.1) f.2.2
  map_id x := by
    change Ψ.map h (Φ.map h (𝟙 _) (𝟙 _)) (𝟙 _) = 𝟙 _
    rw [Φ.map_id, Ψ.map_id]
  map_comp f g := by
    change Ψ.map h (Φ.map h (_ ≫ _) (_ ≫ _)) (_ ≫ _) = _
    rw [← Φ.map_comp, ← Ψ.map_comp]

/-- A product nested in the second argument of another, on a box. -/
@[simps]
def nestRightApp (Φ : CollageProduct B C E) (Ψ : CollageProduct A E D) (i j : P) (h : i ≤ j) :
    SourceCells.Triple A B C i j h ⥤ D.Cell i j h where
  obj x := Ψ.obj h x.1 (Φ.obj h x.2.1 x.2.2)
  map f := Ψ.map h f.1 (Φ.map h f.2.1 f.2.2)
  map_id x := by
    change Ψ.map h (𝟙 _) (Φ.map h (𝟙 _) (𝟙 _)) = 𝟙 _
    rw [Φ.map_id, Ψ.map_id]
  map_comp f g := by
    change Ψ.map h (_ ≫ _) (Φ.map h (_ ≫ _) (_ ≫ _)) = _
    rw [← Φ.map_comp, ← Ψ.map_comp]

/-- A product nested in the first argument of another. -/
@[reducible]
def nestLeft (Φ : CollageProduct A B E) (Ψ : CollageProduct E C D) :
    Multimorphism (SourceCells.triple A B C) D where
  app := nestLeftApp Φ Ψ
  good i j h :=
    ⟨fun b c ↦ ((Φ.cocontinuous_right i j h b).comp (Ψ.cocontinuous_right i j h c)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [SourceCells.curryTriple, CollageProduct.map, bimap]
        exact (Category.comp_id _).trans (Category.id_comp _).symm),
    fun a c ↦ ((Φ.cocontinuous_left i j h a).comp (Ψ.cocontinuous_right i j h c)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [SourceCells.curryTriple, CollageProduct.map, bimap]
        exact (Category.comp_id _).trans (Category.id_comp _).symm),
    fun a b ↦ (Ψ.cocontinuous_left i j h (Φ.obj h a b)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [SourceCells.curryTriple, CollageProduct.map, bimap]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)⟩
  μ h h' x y := Ψ.interchange h h' _ _ _ _ ≪≫
    Ψ.mapIso _ (Φ.interchange h h' x.1 x.2.1 y.1 y.2.1) (Iso.refl _)
  μ_naturality {i j l} h h' {x x'} f {y y'} g := by
    have nΨ := Ψ.interchange_naturality h h' (Φ.map h f.1 f.2.1) f.2.2 (Φ.map h' g.1 g.2.1) g.2.2
    have nΦ := Φ.interchange_naturality h h' f.1 f.2.1 g.1 g.2.1
    change D.mulHom h h' (Ψ.map h _ _) (Ψ.map h' _ _) ≫
        (Ψ.interchange h h' _ _ _ _).hom ≫ Ψ.map _ _ _ =
      ((Ψ.interchange h h' _ _ _ _).hom ≫ Ψ.map _ _ _) ≫ Ψ.map _ (Φ.map _ _ _) _
    refine ((reassoc_of% nΨ) _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    refine (Ψ.map_comp _ _ _ _ _).trans (Eq.trans ?_ (Ψ.map_comp _ _ _ _ _).symm)
    congr 1
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  μ_assoc {i j l p} h h' h'' x y z := by
    change D.mulRight (h.trans h') h'' ((Ψ.interchange h h' _ _ _ _).hom ≫ Ψ.map _ _ _)
          (Ψ.obj h'' (Φ.obj h'' z.1 z.2.1) z.2.2) ≫
        ((Ψ.interchange (h.trans h') h'' _ _ _ _).hom ≫ Ψ.map _ _ _) ≫ Ψ.map _ (Φ.map _ _ _) _ =
      (D.assoc h h' h'' _ _ _).hom ≫
        D.mulLeft h (h'.trans h'') (Ψ.obj h (Φ.obj h x.1 x.2.1) x.2.2)
            ((Ψ.interchange h' h'' _ _ _ _).hom ≫ Ψ.map _ _ _) ≫
          (Ψ.interchange h (h'.trans h'') _ _ _ _).hom ≫ Ψ.map _ _ _
    simp only [Collage.mulRight_comp_assoc, Collage.mulLeft_comp_assoc, Category.assoc]
    have nr := Ψ.interchange_naturality (h.trans h') h''
      (Φ.interchange h h' x.1 x.2.1 y.1 y.2.1).hom (𝟙 (C.mul h h' x.2.2 y.2.2))
      (𝟙 (Φ.obj h'' z.1 z.2.1)) (𝟙 z.2.2)
    have nl := Ψ.interchange_naturality h (h'.trans h'') (𝟙 (Φ.obj h x.1 x.2.1)) (𝟙 x.2.2)
      (Φ.interchange h' h'' y.1 y.2.1 z.1 z.2.1).hom (𝟙 (C.mul h' h'' y.2.2 z.2.2))
    simp only [bimap_id, Collage.mulHom_id_right, Collage.mulHom_id_left] at nr nl
    erw [reassoc_of% nr, reassoc_of% nl]
    have ea := Ψ.interchange_assoc h h' h'' (Φ.obj h x.1 x.2.1) x.2.2 (Φ.obj h' y.1 y.2.1) y.2.2
      (Φ.obj h'' z.1 z.2.1) z.2.2
    erw [← reassoc_of% ea]
    refine congrArg (fun q ↦ _ ≫ _ ≫ q) ?_
    have eb := Φ.interchange_assoc h h' h'' x.1 x.2.1 y.1 y.2.1 z.1 z.2.1
    change Ψ.map _ _ _ ≫ Ψ.map _ _ _ ≫ Ψ.map _ (Φ.map _ _ _) _ =
      Ψ.map _ _ _ ≫ Ψ.map _ _ _ ≫ Ψ.map _ _ _
    refine ((congrArg (_ ≫ ·) (Ψ.map_comp _ _ _ _ _)).trans (Ψ.map_comp _ _ _ _ _)).trans
      (Eq.trans ?_
        ((congrArg (_ ≫ ·) (Ψ.map_comp _ _ _ _ _)).trans (Ψ.map_comp _ _ _ _ _)).symm)
    congr 1
    change C.mulRight _ _ (𝟙 _) _ ≫ 𝟙 _ ≫ (C.assoc _ _ _ _ _ _).hom =
      (C.assoc _ _ _ _ _ _).hom ≫ C.mulRight _ _ (𝟙 _) _ ≫ 𝟙 _
    simp [Collage.mulRight]

/-- A product nested in the second argument of another. -/
@[reducible]
def nestRight (Φ : CollageProduct B C E) (Ψ : CollageProduct A E D) :
    Multimorphism (SourceCells.triple A B C) D where
  app := nestRightApp Φ Ψ
  good i j h :=
    ⟨fun b c ↦ (Ψ.cocontinuous_right i j h (Φ.obj h b c)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [SourceCells.curryTriple, CollageProduct.map, bimap]
        exact (Category.comp_id _).trans (Category.id_comp _).symm),
    fun a c ↦ ((Φ.cocontinuous_right i j h c).comp (Ψ.cocontinuous_left i j h a)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [SourceCells.curryTriple, CollageProduct.map, bimap]
        exact (Category.comp_id _).trans (Category.id_comp _).symm),
    fun a b ↦ ((Φ.cocontinuous_left i j h b).comp (Ψ.cocontinuous_left i j h a)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [SourceCells.curryTriple, CollageProduct.map, bimap]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)⟩
  μ h h' x y := Ψ.interchange h h' _ _ _ _ ≪≫
    Ψ.mapIso _ (Iso.refl _) (Φ.interchange h h' x.2.1 x.2.2 y.2.1 y.2.2)
  μ_naturality {i j l} h h' {x x'} f {y y'} g := by
    have nΨ := Ψ.interchange_naturality h h' f.1 (Φ.map h f.2.1 f.2.2) g.1 (Φ.map h' g.2.1 g.2.2)
    have nΦ := Φ.interchange_naturality h h' f.2.1 f.2.2 g.2.1 g.2.2
    change D.mulHom h h' (Ψ.map h _ _) (Ψ.map h' _ _) ≫
        (Ψ.interchange h h' _ _ _ _).hom ≫ Ψ.map _ _ _ =
      ((Ψ.interchange h h' _ _ _ _).hom ≫ Ψ.map _ _ _) ≫ Ψ.map _ _ (Φ.map _ _ _)
    refine ((reassoc_of% nΨ) _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    refine (Ψ.map_comp _ _ _ _ _).trans (Eq.trans ?_ (Ψ.map_comp _ _ _ _ _).symm)
    congr 1
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  μ_assoc {i j l p} h h' h'' x y z := by
    change D.mulRight (h.trans h') h'' ((Ψ.interchange h h' _ _ _ _).hom ≫ Ψ.map _ _ _)
          (Ψ.obj h'' z.1 (Φ.obj h'' z.2.1 z.2.2)) ≫
        ((Ψ.interchange (h.trans h') h'' _ _ _ _).hom ≫ Ψ.map _ _ _) ≫ Ψ.map _ _ (Φ.map _ _ _) =
      (D.assoc h h' h'' _ _ _).hom ≫
        D.mulLeft h (h'.trans h'') (Ψ.obj h x.1 (Φ.obj h x.2.1 x.2.2))
            ((Ψ.interchange h' h'' _ _ _ _).hom ≫ Ψ.map _ _ _) ≫
          (Ψ.interchange h (h'.trans h'') _ _ _ _).hom ≫ Ψ.map _ _ _
    simp only [Collage.mulRight_comp_assoc, Collage.mulLeft_comp_assoc, Category.assoc]
    have nr := Ψ.interchange_naturality (h.trans h') h'' (𝟙 (A.mul h h' x.1 y.1))
      (Φ.interchange h h' x.2.1 x.2.2 y.2.1 y.2.2).hom (𝟙 z.1) (𝟙 (Φ.obj h'' z.2.1 z.2.2))
    have nl := Ψ.interchange_naturality h (h'.trans h'') (𝟙 x.1) (𝟙 (Φ.obj h x.2.1 x.2.2))
      (𝟙 (A.mul h' h'' y.1 z.1)) (Φ.interchange h' h'' y.2.1 y.2.2 z.2.1 z.2.2).hom
    simp only [bimap_id, Collage.mulHom_id_right, Collage.mulHom_id_left] at nr nl
    erw [reassoc_of% nr, reassoc_of% nl]
    have ea := Ψ.interchange_assoc h h' h'' x.1 (Φ.obj h x.2.1 x.2.2) y.1 (Φ.obj h' y.2.1 y.2.2)
      z.1 (Φ.obj h'' z.2.1 z.2.2)
    erw [← reassoc_of% ea]
    refine congrArg (fun q ↦ _ ≫ _ ≫ q) ?_
    have eb := Φ.interchange_assoc h h' h'' x.2.1 x.2.2 y.2.1 y.2.2 z.2.1 z.2.2
    change Ψ.map _ _ _ ≫ Ψ.map _ _ _ ≫ Ψ.map _ _ (Φ.map _ _ _) =
      Ψ.map _ _ _ ≫ Ψ.map _ _ _ ≫ Ψ.map _ _ _
    refine ((congrArg (_ ≫ ·) (Ψ.map_comp _ _ _ _ _)).trans (Ψ.map_comp _ _ _ _ _)).trans
      (Eq.trans ?_
        ((congrArg (_ ≫ ·) (Ψ.map_comp _ _ _ _ _)).trans (Ψ.map_comp _ _ _ _ _)).symm)
    congr 1
    change A.mulRight _ _ (𝟙 _) _ ≫ 𝟙 _ ≫ (A.assoc _ _ _ _ _ _).hom =
      (A.assoc _ _ _ _ _ _).hom ≫ A.mulRight _ _ (𝟙 _) _ ≫ 𝟙 _
    simp [Collage.mulRight]

end Multimorphism

end BraidedDualizability.BrTensModel

end
