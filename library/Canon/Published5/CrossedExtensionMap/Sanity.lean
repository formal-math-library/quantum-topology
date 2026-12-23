/-
Tests for the maps of classifying spaces that classify a braided crossed extension.
-/
import Canon.Lemmas.Published5.CrossedExtensionMap
import Canon.Lemmas.Published5.SuperPicard
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Reindex
import Canon.Published5.CrossedExtensionMap
import Canon.TensorCat.Picard.ModuleCat.Sanity

/-!
# Tests for the classifying maps of a braided crossed extension

Let `X` be a braided `G`-crossed extension of a braided fusion category `C`.

* The loop `g` of the nerve of `G` goes to the component of degree `g`, the trivial loop to `C`. A
  triangle goes to the tensor product of two components, where the objects of `C` pass by the
  crossed braiding, and a tetrahedron to the inverse associator.
* For finite `G` exactly one class of maps classifies `X`, each class classifies some extension, and
  it classifies just those that are equivalent to this one.
* If the class of a based map of nerves classifies `X`, this map sends the loop `g` to the component
  of degree `g`, up to equivalence.
* The Ising category is an extension of the super vector spaces with a component other than `C`. The
  class of the constant map does not classify it.
-/

noncomputable section

namespace Published5.CrossedExtensionMapSanity

open AlgebraicTopology CategoryTheory MonoidalCategory Opposite Simplicial TensorCat

open SemisimpleModuleCat SuperPicard

universe w

section Values

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (w + 2)} [Group G]
  (X : BraidedGCrossedExtension k G C.carrier)

/-- The simplex of the nerve of the Picard 2-group to which a simplex of the nerve of `G` goes. -/
abbrev image {n : ℕ} (σ : ComposableArrows (SingleObj G) n) :
    (picardTwoGroup k C).Simplex (Fin (n + 1)) :=
  (crossedExtensionMap X).app (op ⦋n⦌) σ

/-- The module category to which the loop `g` goes. -/
abbrev loopCategory (g : G) : SemisimpleModuleCat k C :=
  ((image X (.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)).edge 0 1 (by decide)).1

/-- Its objects are the homogeneous objects of degree `g`. -/
theorem exists_loopCategory_iff (g : G) (x : X.total.carrier) :
    (∃ y : (loopCategory X g).carrier, (show (crossedComponent X g).carrier from y).obj = x) ↔
      X.total.crossed.grading.component g x :=
  ⟨fun ⟨y, hy⟩ => hy ▸ (show (crossedComponent X g).carrier from y).property,
    fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- The trivial loop goes to `C`. -/
theorem loopCategory_one : (loopCategory X 1).IsEquivalent (self C) := by
  obtain ⟨hadd, hlin, -, -, hcol⟩ := X.gradedExtension.ι_isTensorFunctor
  let F : (self C).carrier ⥤ (crossedComponent X 1).carrier := X.gradedExtension.ι
  let : F.LeftLinear C.carrier := X.gradedExtension.ιLeftLinear
  have h : (self C).IsEquivalent (crossedComponent X 1) := ⟨moduleFunctor F ⟨hadd, hlin, hcol⟩,
    isModuleFunctor_moduleFunctor F _, X.gradedExtension.ι_isEquivalence⟩
  exact SemisimpleModuleCatSanity.isEquivalent_symm h

/-- The image of the triangle of the nerve with the loop `g` followed by the loop `h`: a product of
the components of degrees `g` and `h`. -/
abbrev triangleImage (g h : G) :
    FinBimodCat.Composite (crossedComponent X g).toBimod (crossedComponent X h).toBimod
      (crossedComponent X (h * g)).toBimod :=
  (image X (.mk₂ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (X₂ := SingleObj.star G)
    g h)).triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide)

/-- It is the tensor product of the extension, with the second factor on the left. -/
theorem triangleImage_obj (g h : G) (x : (crossedComponent X g).carrier)
    (y : (crossedComponent X h).carrier) :
    (show (crossedComponent X (h * g)).carrier from
      ((triangleImage X g h).functor.functor.obj x).obj y).obj = y.obj ⊗ x.obj :=
  rfl

/-- An object `c` of `C` passes from the first factor to the second by the crossed braiding
`c ⊗ y ≅ y ⊗ c`. -/
theorem triangleImage_balancing (g h : G) (x : (crossedComponent X g).carrier) (c : C.carrier)
    (y : (crossedComponent X h).carrier) :
    (show _ ⟶ (_ : (crossedComponent X (h * g)).carrier) from
      ((triangleImage X g h).functor.balancing x c y).hom).hom =
        (α_ y.obj (X.emb.obj c).obj x.obj).inv ≫
          (X.total.crossed.trivialBraiding _ (X.emb.obj c).property y.obj).inv ▷ x.obj :=
  rfl

/-- An object `c` of `C` acts on the product through the first factor: it passes the second one by
the crossed braiding `c ⊗ y ≅ y ⊗ c`. -/
theorem triangleImage_leftLinear (g h : G) (x : (crossedComponent X g).carrier) (c : C.carrier)
    (y : (crossedComponent X h).carrier) :
    (show _ ⟶ (_ : (crossedComponent X (h * g)).carrier) from
      ((triangleImage X g h).leftLinear y).μₗ c x).hom =
        (α_ (X.emb.obj c).obj y.obj x.obj).inv ≫
          (X.total.crossed.trivialBraiding _ (X.emb.obj c).property y.obj).hom ▷ x.obj ≫
            (α_ y.obj (X.emb.obj c).obj x.obj).hom :=
  rfl

/-- A tetrahedron goes to the inverse associator of the extension. -/
theorem image_tetrahedron (g h l : G) (x : (crossedComponent X g).carrier)
    (y : (crossedComponent X h).carrier) (z : (crossedComponent X l).carrier) :
    (show _ ⟶ (_ : (crossedComponent X (l * h * g)).carrier) from
      (((image X (.mk₃ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (X₂ := SingleObj.star G)
        (X₃ := SingleObj.star G) g h l)).tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
          (by decide) (by decide)).iso x y z).hom).hom = (α_ z.obj y.obj x.obj).inv :=
  rfl

end Values

section Classification

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (w + 2)} [Group G] [Finite G]

/-- Exactly one class of maps classifies an extension. -/
theorem existsUnique_isCrossedClassifyingClass (X : BraidedGCrossedExtension k G C.carrier) :
    ∃! c, IsCrossedClassifyingClass X c := by
  obtain ⟨e, he⟩ := exists_equiv_isCrossedClassifyingClass (C := C) (G := G)
  exact ⟨e (Quot.mk _ X), (he X _).1 rfl, fun c hc => ((he X c).2 hc).symm⟩

/-- Every class classifies some extension. -/
theorem exists_extension (c : PointedHomotopyClasses (nerveClassifyingSpace G)
      (SSet.pointedRealization (picardPoint C))) :
    ∃ X : BraidedGCrossedExtension k G C.carrier, IsCrossedClassifyingClass X c := by
  obtain ⟨e, he⟩ := exists_equiv_isCrossedClassifyingClass (C := C) (G := G)
  obtain ⟨X, hX⟩ := Quot.exists_rep (e.symm c)
  exact ⟨X, (he X c).1 ((congrArg e hX).trans (e.apply_symm_apply c))⟩

/-- The class of an extension classifies the equivalent extensions and no others. -/
theorem isCrossedClassifyingClass_iff {X : BraidedGCrossedExtension k G C.carrier}
    {c : PointedHomotopyClasses (nerveClassifyingSpace G)
      (SSet.pointedRealization (picardPoint C))} (hX : IsCrossedClassifyingClass X c)
    (Y : BraidedGCrossedExtension k G C.carrier) :
    IsCrossedClassifyingClass Y c ↔ X.IsEquivalent Y := by
  obtain ⟨e, he⟩ := exists_equiv_isCrossedClassifyingClass (C := C) (G := G)
  have hr : Equivalence
      (BraidedGCrossedExtension.IsEquivalent (k := k) (G := G) (C := C.carrier)) :=
    ⟨fun Z => ⟨BraidedGCrossed.Hom.id _, inferInstanceAs (𝟭 _).IsEquivalence,
      Functor.rightUnitor _, inferInstanceAs (NatTrans.IsMonoidal (Functor.rightUnitor _).hom)⟩,
      fun h => h.symm, fun h h' => h.trans h'⟩
  rw [← he, ← (he X c).2 hX, e.apply_eq_iff_eq, eq_comm]
  exact ⟨fun h => hr.eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- If the class of a based map of nerves classifies an extension, the map sends the loop `g` to the
component of degree `g`. -/
theorem isEquivalent_loopCategory {X : BraidedGCrossedExtension k G C.carrier}
    {ψ : nerve (SingleObj G) ⟶ picardNerve C}
    (hψ : ψ.app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star G)) = picardPoint C)
    {f : nerveClassifyingSpace G ⟶ SSet.pointedRealization (picardPoint C)}
    (hf : f.right = SSet.toTop.map ψ)
    (h : IsCrossedClassifyingClass X ((Quotient.functor PointedTopCat.homotopic).map f)) (g : G) :
    ((show (picardTwoGroup k C).Simplex (Fin 2) from ψ.app (op ⦋1⦌) (ComposableArrows.mk₁
      (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)).edge 0 1 (by decide)).1.IsEquivalent
        (loopCategory X g) :=
  isEquivalent_crossedComponent_of_isModelled
    ((isCrossedClassifyingClass_iff_isModelled X hψ f hf).1 h) g

end Classification

section Super

/-- **Real example.** The Ising category is an extension of the super vector spaces by the group
with two elements, and the other loop goes to a module category that is not `C`. -/
theorem exists_not_isEquivalent_loopCategory :
    ∃ X : BraidedGCrossedExtension ℂ (ULift.{2} (Multiplicative (ZMod 2))) superSpaces.carrier,
      ¬ (loopCategory X (.up (.ofAdd 1))).IsEquivalent (self superSpaces) := by
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 8) (by norm_num)
  exact ⟨(isingExtension hξ).reindex MulEquiv.ulift.symm, not_isEquivalent_oddModule_self hξ⟩

/-- The class of the constant map does not classify every extension. -/
theorem exists_not_isCrossedClassifyingClass :
    ∃ X : BraidedGCrossedExtension ℂ (ULift.{2} (Multiplicative (ZMod 2))) superSpaces.carrier,
      ∀ f : nerveClassifyingSpace (ULift.{2} (Multiplicative (ZMod 2))) ⟶
          SSet.pointedRealization (picardPoint superSpaces),
        f.right = SSet.toTop.map (SSet.const (picardPoint superSpaces)) →
          ¬ IsCrossedClassifyingClass X ((Quotient.functor PointedTopCat.homotopic).map f) := by
  obtain ⟨X, hX⟩ := exists_not_isEquivalent_loopCategory
  refine ⟨X, fun f hf h => hX (SemisimpleModuleCatSanity.isEquivalent_symm
    (isEquivalent_loopCategory ?_ hf h _))⟩
  simp [SimplexCategory.const_eq_id]

end Super

end Published5.CrossedExtensionMapSanity

end
