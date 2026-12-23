import Canon.HigherCat.HomSpace
import Canon.TensorCat.TC.Presentation
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.UHom

/-!
# Maps of n-uple simplicial spaces of different universes

A natural family of maps of simplicial sets of two universes between two diagrams acts on the
spaces of arrows and of composition witnesses and commutes with the maps that relate them. The
end points of the target are given up to a propositional equality, so that families can be
applied to nested spaces of arrows.

## Main definitions

* `BraidedDualizability.BrTensModel.Small.UTrans`
* `BraidedDualizability.BrTensModel.Small.UTrans.homSpace`,
  `BraidedDualizability.BrTensModel.Small.UTrans.compSpace`: the induced families.
-/

universe a b v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.BrTensModel.Small

/-- A natural family of maps between two diagrams of simplicial sets of possibly different
universes. -/
structure UTrans {J : Type u} [Category.{v} J] (F : J ⥤ SSet.{a}) (G : J ⥤ SSet.{b}) where
  /-- The map at one index. -/
  app (j : J) : UHom (F.obj j) (G.obj j)
  /-- The maps commute with the maps of the diagrams. -/
  natural {j j' : J} (φ : j ⟶ j') : (app j).Commutes (app j') (F.map φ) (G.map φ)

namespace UTrans

section Diagram

variable {J : Type u} [Category.{v} J] {F F' H P P' K : J ⥤ SSet.{a}}
  {G G' L Q Q' M : J ⥤ SSet.{b}}

/-- A square of two families and a natural transformation on either side commutes. -/
def Commutes (S : UTrans F G) (T : UTrans F' G') (α : F ⟶ F') (β : G ⟶ G') : Prop :=
  ∀ j, (S.app j).Commutes (T.app j) (α.app j) (β.app j)

/-- Commuting squares compose. -/
theorem Commutes.comp {S : UTrans F G} {T : UTrans F' G'} {U : UTrans H L} {α : F ⟶ F'}
    {β : G ⟶ G'} {α' : F' ⟶ H} {β' : G' ⟶ L} (h : S.Commutes T α β)
    (h' : T.Commutes U α' β') : S.Commutes U (α ≫ α') (β ≫ β') :=
  fun j => (h j).comp (h' j)

/-- The square of two identities commutes. -/
theorem Commutes.id (S : UTrans F G) : S.Commutes S (𝟙 F) (𝟙 G) :=
  fun _ _ _ => rfl

/-- A family is bijective when all its functions are. -/
def IsBijective (S : UTrans F G) : Prop :=
  ∀ j m, Function.Bijective ((S.app j).app m)

/-- The inverse of a bijective family. -/
noncomputable def inv (S : UTrans F G) (h : S.IsBijective) : UTrans G F where
  app j := (S.app j).inv (h j)
  natural φ := (S.natural φ).inv _ _

/-- The family on a product of diagrams. -/
def tensor (S : UTrans F G) (T : UTrans F' G') : UTrans (F ⊗ F') (G ⊗ G') where
  app j := (S.app j).tensor (T.app j)
  natural φ := fun m p => Prod.ext (S.natural φ m p.1) (T.natural φ m p.2)

/-- The family on a product commutes with the first projection. -/
theorem commutes_fst (S : UTrans F G) (T : UTrans F' G') :
    (S.tensor T).Commutes S (fst F F') (fst G G') :=
  fun _ _ _ => rfl

/-- The family on a product commutes with the second projection. -/
theorem commutes_snd (S : UTrans F G) (T : UTrans F' G') :
    (S.tensor T).Commutes T (snd F F') (snd G G') :=
  fun _ _ _ => rfl

/-- A square of maps into products commutes when it does on both factors. -/
theorem Commutes.lift {S : UTrans F G} {T : UTrans F' G'} {U : UTrans H L} {α : H ⟶ F}
    {β : L ⟶ G} {α' : H ⟶ F'} {β' : L ⟶ G'} (h : U.Commutes S α β) (h' : U.Commutes T α' β') :
    U.Commutes (S.tensor T) (lift α α') (lift β β') :=
  fun j m x => Prod.ext (h j m x) (h' j m x)

/-- A product of bijective families is bijective. -/
theorem isBijective_tensor {S : UTrans F G} {T : UTrans F' G'} (hS : S.IsBijective)
    (hT : T.IsBijective) : (S.tensor T).IsBijective :=
  fun j => UHom.bijective_tensor _ _ (hS j) (hT j)

/-- The constant diagrams on a point. -/
def point : UTrans ((Functor.const J).obj (Δ[0] : SSet.{a}))
    ((Functor.const J).obj (Δ[0] : SSet.{b})) where
  app _ := UHom.simplex _
  natural _ := UHom.Commutes.id _

/-- The comparison of points is bijective. -/
theorem isBijective_point : (point (J := J)).IsBijective.{a, b} :=
  fun _ => UHom.bijective_simplex _

variable {f : F ⟶ H} {g : F' ⟶ H} {f' : G ⟶ L} {g' : G' ⟶ L}
  {S : UTrans F G} {S' : UTrans F' G'} {U : UTrans H L}

/-- The family on levelwise homotopy fibre products. -/
noncomputable def fibreProduct (hf : S.Commutes U f f') (hg : S'.Commutes U g g') :
    UTrans (hoPullbackFunctor f g) (hoPullbackFunctor f' g') where
  app j := UHom.fibreProduct (hf j) (hg j)
  natural {j j'} φ := UHom.commutes_map (f.naturality φ).symm (g.naturality φ).symm
    (f'.naturality φ).symm (g'.naturality φ).symm (hf j) (hg j) (hf j') (hg j') (S.natural φ)
    (S'.natural φ) (U.natural φ)

/-- The family on levelwise homotopy fibre products of bijective families is bijective. -/
theorem isBijective_fibreProduct (hf : S.Commutes U f f') (hg : S'.Commutes U g g')
    (h : S.IsBijective) (h' : S'.IsBijective) (hU : U.IsBijective) :
    (fibreProduct hf hg).IsBijective :=
  fun j => UHom.bijective_fibreProduct (hf j) (hg j) (h j) (h' j) (hU j)

/-- The families on levelwise homotopy fibre products commute with the induced maps. -/
theorem commutes_hoPullbackFunctor_map {f₁ : P ⟶ K} {g₁ : P' ⟶ K} {f₁' : Q ⟶ M} {g₁' : Q' ⟶ M}
    {R : UTrans P Q} {R' : UTrans P' Q'} {V : UTrans K M} {α : F ⟶ P} {β : F' ⟶ P'} {γ : H ⟶ K}
    {α' : G ⟶ Q} {β' : G' ⟶ Q'} {γ' : L ⟶ M} (e : f ≫ γ = α ≫ f₁) (d : g ≫ γ = β ≫ g₁)
    (e' : f' ≫ γ' = α' ≫ f₁') (d' : g' ≫ γ' = β' ≫ g₁') (hf : S.Commutes U f f')
    (hg : S'.Commutes U g g') (hf₁ : R.Commutes V f₁ f₁') (hg₁ : R'.Commutes V g₁ g₁')
    (hα : S.Commutes R α α') (hβ : S'.Commutes R' β β') (hγ : U.Commutes V γ γ') :
    (fibreProduct hf hg).Commutes (fibreProduct hf₁ hg₁) (hoPullbackFunctor.map α β γ e d)
      (hoPullbackFunctor.map α' β' γ' e' d') :=
  fun j => UHom.commutes_map (congr_app e j) (congr_app d j) (congr_app e' j) (congr_app d' j)
    (hf j) (hg j) (hf₁ j) (hg₁ j) (hα j) (hβ j) (hγ j)

end Diagram

section NUple

variable {n : ℕ}

/-- The image of an object. -/
def obj {X : NUpleSimplicialSpace.{a} n} {Y : NUpleSimplicialSpace.{b} n} (T : UTrans X Y)
    (x : X.Obj) : Y.Obj :=
  (T.app (op (zeroIndex n))).app (op ⦋0⦌) x

/-- The inverse of a bijective family undoes it on objects. -/
theorem inv_obj {X : NUpleSimplicialSpace.{a} n} {Y : NUpleSimplicialSpace.{b} n}
    (T : UTrans X Y) (h : T.IsBijective) (x : X.Obj) : (T.inv h).obj (T.obj x) = x :=
  (h _ _).1 ((T.app _).app_inv (h _) _ _)

/-- Every object is the image of one under a bijective family. -/
theorem obj_surjective {X : NUpleSimplicialSpace.{a} n} {Y : NUpleSimplicialSpace.{b} n}
    (T : UTrans X Y) (h : T.IsBijective) : Function.Surjective T.obj :=
  (h _ _).2

/-- Families that commute with two maps carry the image of an object to the image. -/
theorem obj_objMap {X X' : NUpleSimplicialSpace.{a} n} {Y Y' : NUpleSimplicialSpace.{b} n}
    {S : UTrans X Y} {T : UTrans X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} (h : S.Commutes T f g)
    (x : X.Obj) : T.obj (objMap f x) = objMap g (S.obj x) :=
  h _ _ x

variable {X X' : NUpleSimplicialSpace.{a} (n + 1)} {Y Y' : NUpleSimplicialSpace.{b} (n + 1)}

/-- The family at one value of the first index. -/
def curry (T : UTrans X Y) (i : SimplexCategoryᵒᵖ) : UTrans (X.curry.obj i) (Y.curry.obj i) where
  app _ := T.app _
  natural _ := T.natural _

/-- The families at the values of the first index commute with the simplicial maps. -/
theorem commutes_curry_map (T : UTrans X Y) {i i' : SimplexCategoryᵒᵖ} (φ : i ⟶ i') :
    (T.curry i).Commutes (T.curry i') (X.curry.map φ) (Y.curry.map φ) :=
  fun _ => T.natural _

/-- Commuting squares give commuting squares at every value of the first index. -/
theorem Commutes.curryMap {S : UTrans X Y} {T : UTrans X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.Commutes T f g) (i : SimplexCategoryᵒᵖ) :
    (S.curry i).Commutes (T.curry i) ((curryMap f).app i) ((curryMap g).app i) :=
  fun _ => h _

/-- The values of a bijective family at the first index are bijective. -/
theorem isBijective_curry {T : UTrans X Y} (h : T.IsBijective) (i : SimplexCategoryᵒᵖ) :
    (T.curry i).IsBijective :=
  fun _ => h _

/-- The families commute with the degenerate images of an object. -/
theorem commutes_objPoint (T : UTrans X Y) {x : X.Obj} {x₁ : Y.Obj} (hx : T.obj x = x₁) :
    point.Commutes (T.curry (op ⦋0⦌)) (X.objPoint x) (Y.objPoint x₁) := by
  subst hx
  intro k m p
  exact ((T.app _).naturality _ _).trans (congrArg _ (T.natural _ _ x))

/-- The family on a space of arrows. -/
noncomputable def homSpace (T : UTrans X Y) {x y : X.Obj} {x₁ y₁ : Y.Obj} (hx : T.obj x = x₁)
    (hy : T.obj y = y₁) : UTrans (X.homSpace x y) (Y.homSpace x₁ y₁) :=
  fibreProduct ((T.commutes_curry_map _).lift (T.commutes_curry_map _))
    ((T.commutes_objPoint hx).lift (T.commutes_objPoint hy))

/-- The family on a space of composition witnesses. -/
noncomputable def compSpace (T : UTrans X Y) {x y z : X.Obj} {x₁ y₁ z₁ : Y.Obj}
    (hx : T.obj x = x₁) (hy : T.obj y = y₁) (hz : T.obj z = z₁) :
    UTrans (X.compSpace x y z) (Y.compSpace x₁ y₁ z₁) :=
  fibreProduct ((T.commutes_curry_map _).lift
      ((T.commutes_curry_map _).lift (T.commutes_curry_map _)))
    ((T.commutes_objPoint hx).lift ((T.commutes_objPoint hy).lift (T.commutes_objPoint hz)))

variable (T : UTrans X Y) {x y z : X.Obj} {x₁ y₁ z₁ : Y.Obj}

/-- The family on a space of arrows of a bijective family is bijective. -/
theorem isBijective_homSpace (h : T.IsBijective) (hx : T.obj x = x₁) (hy : T.obj y = y₁) :
    (T.homSpace hx hy).IsBijective :=
  isBijective_fibreProduct _ _ (isBijective_curry h _) isBijective_point
    (isBijective_tensor (isBijective_curry h _) (isBijective_curry h _))

/-- The families commute with the projection to all arrows. -/
theorem commutes_homSpaceArrow (hx : T.obj x = x₁) (hy : T.obj y = y₁) :
    (T.homSpace hx hy).Commutes (T.curry (op ⦋1⦌)) (homSpaceArrow X x y)
      (homSpaceArrow Y x₁ y₁) :=
  fun K => UHom.commutes_fst
    (((T.commutes_curry_map _).lift (T.commutes_curry_map _)) K)
    (((T.commutes_objPoint hx).lift (T.commutes_objPoint hy)) K)

/-- The families commute with the maps induced on spaces of arrows. -/
theorem Commutes.homSpaceMap {T : UTrans X Y} {T' : UTrans X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : T.Commutes T' f g) (hx : T.obj x = x₁) (hy : T.obj y = y₁)
    (hx' : T'.obj (objMap f x) = objMap g x₁) (hy' : T'.obj (objMap f y) = objMap g y₁) :
    (T.homSpace hx hy).Commutes (T'.homSpace hx' hy') (homSpaceMap f x y)
      (homSpaceMap g x₁ y₁) := by
  unfold UTrans.homSpace HigherCat.NUpleSimplicialSpace.homSpaceMap
    HigherCat.NUpleSimplicialSpace.homSpace
  refine commutes_hoPullbackFunctor_map _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact h.curryMap _
  · exact Commutes.id _
  · exact fun K m p => Prod.ext (h.curryMap _ K m p.1) (h.curryMap _ K m p.2)

/-- The families commute with the first arrow of composition witnesses. -/
theorem commutes_compFirst (hx : T.obj x = x₁) (hy : T.obj y = y₁) (hz : T.obj z = z₁) :
    (T.compSpace hx hy hz).Commutes (T.homSpace hx hy) (X.compFirst x y z)
      (Y.compFirst x₁ y₁ z₁) :=
  commutes_hoPullbackFunctor_map _ _ _ _ _ _ _ _ (T.commutes_curry_map _) (Commutes.id _)
    ((commutes_fst _ _).lift ((commutes_snd _ _).comp (commutes_fst _ _)))

/-- The families commute with the second arrow of composition witnesses. -/
theorem commutes_compSecond (hx : T.obj x = x₁) (hy : T.obj y = y₁) (hz : T.obj z = z₁) :
    (T.compSpace hx hy hz).Commutes (T.homSpace hy hz) (X.compSecond x y z)
      (Y.compSecond x₁ y₁ z₁) :=
  commutes_hoPullbackFunctor_map _ _ _ _ _ _ _ _ (T.commutes_curry_map _) (Commutes.id _)
    (commutes_snd _ _)

/-- The families commute with the composite arrow of composition witnesses. -/
theorem commutes_compComposite (hx : T.obj x = x₁) (hy : T.obj y = y₁) (hz : T.obj z = z₁) :
    (T.compSpace hx hy hz).Commutes (T.homSpace hx hz) (X.compComposite x y z)
      (Y.compComposite x₁ y₁ z₁) :=
  commutes_hoPullbackFunctor_map _ _ _ _ _ _ _ _ (T.commutes_curry_map _) (Commutes.id _)
    ((commutes_fst _ _).lift ((commutes_snd _ _).comp (commutes_snd _ _)))

/-- The family sends identity arrows to identity arrows. -/
theorem obj_idHom (hx : T.obj x = x₁) : (T.homSpace hx hx).obj (X.idHom x) = Y.idHom x₁ := by
  refine UHom.app_yonedaEquiv (UHom.commutes_lift _ _
    (((T.commutes_curry_map _).lift (T.commutes_curry_map _)) _)
    (((T.commutes_objPoint hx).lift (T.commutes_objPoint hx)) _) ?_ ?_)
  · exact UHom.Commutes.comp ((T.commutes_objPoint hx) _) ((T.commutes_curry_map _) _)
  · exact UHom.Commutes.id _

end NUple

end UTrans

end BraidedDualizability.BrTensModel.Small
