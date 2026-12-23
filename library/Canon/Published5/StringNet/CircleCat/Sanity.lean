import Canon.Lemmas.Published5.StringNet.CircleTube
import Canon.Lemmas.TensorCat.TubeNetIso
import Canon.Lemmas.TensorCat.TubeVecG
import Canon.Published5.StringNet.CircleCat

/-!
# Tests for the category of boundary values on the circle

* The composite of the classes of two graphs is the class of their stack (`mk_comp_mk`).
* The category is the tube category: cutting the annulus along a radius is an equivalence, which
  carries a boundary value to the list of its colours (`exists_equivalence_tubeCat`).
* Two neighbouring points are isomorphic to one point with the product of their colours, wherever
  they are on the circle (`nonempty_iso_merge`), and points may be moved around the circle
  (`nonempty_iso_rotate`).
* For colours in the vector spaces graded by a finite group, the morphisms have one basis vector for
  every strand around the annulus that the colours allow (`finrank_hom_vecG`).
-/

namespace Published5.StringNet.CircleCatSanity

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The composite of the classes of two graphs is the class of their stack. -/
theorem mk_comp_mk [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C]
    {V W X : CircleValue C} (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X) :
    CircleCat.homMk k G₁ ≫ CircleCat.homMk k G₂ = CircleCat.homMk k (stackGraph G₁ G₂) :=
  stackSpace_mk k G₁ G₂

variable [IsAlgClosed k] [CharZero k] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsFusion k C]

variable (C) in
/-- The category is equivalent to the tube category, in which a boundary value is the list of its
colours. -/
theorem exists_equivalence_tubeCat : ∃ e : CircleCat k C ≌ TubeCat k C,
    e.functor.Additive ∧ e.functor.Linear k ∧
      ∀ V : CircleValue C,
        e.functor.obj (CircleCat.obj k V) = TubeCat.obj k (V.points.map Prod.snd) :=
  ⟨(cutCircle k C).asEquivalence, inferInstanceAs (cutCircle k C).Additive,
    inferInstanceAs ((cutCircle k C).Linear k), fun _ => rfl⟩

/-- Boundary values with isomorphic families of colours are isomorphic. -/
theorem nonempty_iso_of_tubeCat {V W : CircleValue C}
    (h : Nonempty (TubeCat.obj k (V.points.map Prod.snd) ≅ TubeCat.obj k (W.points.map Prod.snd))) :
    Nonempty (CircleCat.obj k V ≅ CircleCat.obj k W) :=
  h.map (cutCircle k C).preimageIso

/-- Two neighbouring points are isomorphic to one point with the product of their colours. -/
theorem nonempty_iso_merge {V W : CircleValue C} {X Y : C} {L M : List C}
    (hV : V.points.map Prod.snd = L ++ X :: Y :: M)
    (hW : W.points.map Prod.snd = L ++ (X ⊗ Y) :: M) :
    Nonempty (CircleCat.obj k V ≅ CircleCat.obj k W) := by
  refine nonempty_iso_of_tubeCat k ?_
  rw [hV, hW]
  exact ⟨CutNetCat.isoOfIso (appIso (fun X : C => X) L (X :: Y :: M) ≪≫
    whiskerLeftIso _ (α_ X Y _).symm ≪≫ (appIso (fun X : C => X) L ((X ⊗ Y) :: M)).symm)⟩

/-- Points may be moved around the circle, from the end of the list to its start. -/
theorem nonempty_iso_rotate {V W : CircleValue C} {L M : List C}
    (hV : V.points.map Prod.snd = L ++ M) (hW : W.points.map Prod.snd = M ++ L) :
    Nonempty (CircleCat.obj k V ≅ CircleCat.obj k W) := by
  refine nonempty_iso_of_tubeCat k ?_
  rw [hV, hW]
  exact ⟨CutNetCat.isoOfIso (L' := [listObj (fun X : C => X) L, listObj (fun X : C => X) M])
      (appIso (fun X : C => X) L M ≪≫ whiskerLeftIso _ (ρ_ _).symm) ≪≫
    CutNetCat.rotateIso _ _ ((listObj (fun X : C => X) M)ᘁ) ≪≫
    CutNetCat.isoOfIso (L := [listObj (fun X : C => X) M, listObj (fun X : C => X) L])
      (whiskerLeftIso _ (ρ_ _) ≪≫ (appIso (fun X : C => X) M L).symm)⟩

/-- For colours that are lines of degrees in a finite group the dimension of the space of morphisms
is the number of elements that conjugate the products of the degrees. -/
theorem finrank_hom_vecG {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {V W : CircleValue (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))} {L M : List G}
    (hV : V.points.map Prod.snd = L.map (VecG.single k 1))
    (hW : W.points.map Prod.snd = M.map (VecG.single k 1)) :
    Module.finrank k (CircleCat.obj k V ⟶ CircleCat.obj k W) =
      Fintype.card {x : G // x * L.prod = M.prod * x} := by
  rw [← TubeCat.finrank_hom_vecG (k := k), ← hV, ← hW]
  exact (cutAnnulus k (isUnitCentral_of_isFusion k _) V W).finrank_eq

end Published5.StringNet.CircleCatSanity
