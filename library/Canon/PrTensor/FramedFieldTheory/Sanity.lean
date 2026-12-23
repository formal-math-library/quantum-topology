/-
Tests for framed field theories with values in the Morita theories: strictness at the unit,
values in a sub-category, and categorified theories.
-/
import Canon.Lemmas.HigherCat.BarInitGamma
import Canon.Lemmas.HigherCat.ClosedCellsConst
import Canon.Lemmas.PrTensor.FramedBordismLoop
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.Lemmas.PrTensor.UnitValue
import Canon.PrTensor.FramedFieldTheory
import Canon.PrTensor.FramedFieldTheory.Witnesses.BarExtensionLoop
import Canon.PrTensor.FramedFieldTheory.Witnesses.DiscreteValues
import Canon.PrTensor.FramedFieldTheory.Witnesses.LoopValueComplete
import Canon.PrTensor.Presentation.Sanity
import Canon.PrTensor.RigidBrTens
import Canon.PrTensor.Scalar.Sanity

/-!
# Tests for framed field theories with values in the Morita theories

No presentation of `Tens` or `BrTens` is constructed: that they exist is a theorem of Brochier,
Jordan and Snyder. Tests that need one take it as a hypothesis; the others are about the cells
and labels that a presentation supplies, with concrete `Γ`-objects.

* Strictness: the iterated identities of a unit are unit cells; each clause fails in an example;
  for a strict presentation the endofunctors of vector spaces are the loops at the unit.
* Values in a sub-category: the theory constant at the unit has rigid values and values in every
  sub-4-category; each clause fails in an example; the identity theory reflects equivalence. The
  cells that rigid values may be are closed under products and composition.
* Categorified theories: the theory constant at the unit gives every closed framed manifold the
  one-dimensional space with the trivial action, and nothing else; the vector space of a theory
  exists and is unique up to isomorphism; a wrong space and a wrong action fail.
-/

namespace PrTensor.FramedFieldTheorySanity

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat HigherBord

open scoped Manifold ContDiff

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

open PrTensor.BrTensPresentation (arrowsOver)

open PrTensor.BrTensPresentation.IsScalarValue (EndOne EndTwo unitObj unitOne unitTwo unitThree)

variable {k : Type u} [Field k]

/-! ### Strictness at the unit -/

section Strict

/-- The image of an object of the unit part and its identity arrow are the unit cells at it. -/
theorem isUnitCellsAt_idHom (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3)
    (e : (A.obj (0 : ℕ)).Obj) :
    TensPresentation.IsStrictAtUnit.IsUnitCellsAt A e (gammaBase A e (1 : ℕ))
      ((A.obj (1 : ℕ)).idHom _) :=
  ⟨rfl, rfl⟩

/-- An object that is not the unit, with its identity arrow or any other arrow, gives unit cells
at no object: the object `1` of the natural numbers. -/
theorem not_isUnitCellsAt_gammaConst_one
    (e : (((gammaConst 3).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj)
    (f : ((((gammaConst 3).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).homSpace
      (gammaConst.ofElement 3 _ (1 : ℕ)) (gammaConst.ofElement 3 _ (1 : ℕ))).Obj) :
    ¬ TensPresentation.IsStrictAtUnit.IsUnitCellsAt ((gammaConst 3).obj (AddCommMonCat.of ℕ)) e
      (gammaConst.ofElement 3 _ (1 : ℕ)) f := fun hp =>
  one_ne_zero (congrFun (hp.1.trans
    (gammaConst.map_app_app_eq_zero (M := ℕ) (SegalGamma.unitHom (1 : ℕ)) _ e)) 0)

/-- An arrow of the unit that is not its identity gives unit cells at no object: in the bar
construction of the natural numbers along the first index. -/
theorem exists_not_isUnitCellsAt_barInitGamma
    (x : (((barInitGamma 1 3 (by decide)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).Obj) :
    ∃ f, ∀ e, ¬ TensPresentation.IsStrictAtUnit.IsUnitCellsAt
      ((barInitGamma 1 3 (by decide)).obj (AddCommMonCat.of ℕ)) e x f := by
  obtain ⟨f, hf⟩ := exists_hom_ne_idHom_of_subsingleton (n := 2)
    (barInitGamma.subsingleton_obj_obj ℕ (by decide)
      (K := (consFunctor 2).obj (⦋0⦌, zeroIndex 2)) 0 rfl)
    (barInitGamma.exists_vertex_ne (by decide) (K := (consFunctor 2).obj (⦋1⦌, zeroIndex 2))
      fun i => by
        fin_cases i
        rfl) x
  exact ⟨f, fun e hp => hf hp.2⟩

/-- The image of an object of the unit part, its identity arrow and the identity arrow of that
are the unit cells at it. -/
theorem isUnitCellsAtTwo_idHom (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4)
    (e : (A.obj (0 : ℕ)).Obj) :
    BrTensPresentation.IsStrictAtUnitTwo.IsUnitCellsAt A e (gammaBase A e (1 : ℕ))
      ((A.obj (1 : ℕ)).idHom _) (((A.obj (1 : ℕ)).homSpace _ _).idHom _) :=
  ⟨rfl, rfl, rfl⟩

/-- In dimension four the object `1` of the natural numbers, with any arrows, gives unit cells
at no object. -/
theorem not_isUnitCellsAtTwo_gammaConst_one
    (e : (((gammaConst 4).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj)
    (f : EndOne ((gammaConst 4).obj (AddCommMonCat.of ℕ)) (gammaConst.ofElement 4 _ (1 : ℕ)))
    (g : EndTwo _ f) :
    ¬ BrTensPresentation.IsStrictAtUnitTwo.IsUnitCellsAt
      ((gammaConst 4).obj (AddCommMonCat.of ℕ)) e (gammaConst.ofElement 4 _ (1 : ℕ)) f g :=
  fun hp => one_ne_zero (congrFun (hp.1.trans
    (gammaConst.map_app_app_eq_zero (M := ℕ) (SegalGamma.unitHom (1 : ℕ)) _ e)) 0)

/-- An arrow of the unit that is not its identity, with any arrow of it, gives unit cells at no
object. -/
theorem exists_not_isUnitCellsAtTwo_barInitGamma_one
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : B = (barInitGamma 1 4 (by decide)).obj (AddCommMonCat.of ℕ)) (x : (B.obj (1 : ℕ)).Obj) :
    ∃ f : EndOne B x, ∀ (e : (B.obj (0 : ℕ)).Obj) (g : EndTwo B f),
      ¬ BrTensPresentation.IsStrictAtUnitTwo.IsUnitCellsAt B e x f g := by
  obtain ⟨f, hf⟩ := barInitGamma.exists_hom_ne_idHom (by decide) hB x
  exact ⟨f, fun e g hp => hf hp.2.1⟩

/-- An arrow of the identity arrow of the unit that is not its identity gives unit cells at no
object. -/
theorem exists_not_isUnitCellsAtTwo_barInitGamma_two
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : B = (barInitGamma 2 4 (by decide)).obj (AddCommMonCat.of ℕ)) (x : (B.obj (1 : ℕ)).Obj) :
    ∃ g : EndTwo B ((B.obj (1 : ℕ)).idHom x), ∀ e : (B.obj (0 : ℕ)).Obj,
      ¬ BrTensPresentation.IsStrictAtUnitTwo.IsUnitCellsAt B e x _ g := by
  obtain ⟨g, hg⟩ := barInitGamma.exists_hom_idHom_ne_idHom (by decide) hB x
  exact ⟨g, fun e hp => hg hp.2.2⟩

/-- A presentation strict at the unit in all four cells, the sense used for scalars of
4-manifolds, is strict up to dimension 2 at some object. -/
theorem exists_isStrictAtUnitTwo {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} {P : BrTensPresentation S A}
    (hP : BrTensPresentation.IsStrictAtUnit P) : ∃ e, BrTensPresentation.IsStrictAtUnitTwo P e :=
  hP.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- Reading objects along an equality of spaces is a bijection. -/
theorem bijective_objCast {n : ℕ} {X Y : NUpleSimplicialSpace.{v} n} (H : X = Y) :
    Function.Bijective (objCast H) := by
  subst H
  exact Function.bijective_id

/-- Reading objects along an equality of spaces does not change equivalence. -/
theorem isEquivalentObj_objCast_iff {n : ℕ} {X Y : NUpleSimplicialSpace.{v} n} (H : X = Y)
    (a b : X.Obj) : IsEquivalentObj Y (objCast H a) (objCast H b) ↔ IsEquivalentObj X a b := by
  subst H
  exact Iff.rfl

/-- An arrow read along an equality of spaces has the class of the identity when it is
equivalent to the identity arrow. -/
theorem homMk_homCast_eq_id {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)} (H : X = Y)
    {y : X.Obj} {w : (X.homSpace y y).Obj} (h : IsEquivalentObj (X.homSpace y y) w (X.idHom y)) :
    hoCat.homMk (homCast H w) = 𝟙 (hoCat.mk (objCast H y)) := by
  subst H
  exact (hoCat.homMk_eq_of_isEquivalentObj h).trans (hoCat.homMk_idHom y)

/-- A 2-morphism equivalent to the identity of the unit 1-morphism is, as a loop, equivalent to
the iterated identity of the unit. -/
theorem isEquivalentObj_base_objCast {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {e : (A.obj (0 : ℕ)).Obj} {x : (A.obj (1 : ℕ)).Obj}
    {f : ((A.obj (1 : ℕ)).homSpace x x).Obj}
    (hp : TensPresentation.IsStrictAtUnit.IsUnitCellsAt A e x f)
    {w : (((A.obj (1 : ℕ)).homSpace x x).homSpace f f).Obj}
    (h : IsEquivalentObj _ (((A.obj (1 : ℕ)).homSpace x x).idHom f) w) :
    IsEquivalentObj _ (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hp) w) := by
  obtain ⟨hx, hf⟩ := hp
  subst hx hf
  exact h

/-- A 3-morphism equivalent to the identity of the unit 2-morphism is, as a loop, equivalent to
the iterated identity of the unit. -/
theorem isEquivalentObj_base_objCast_three {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {e : (A.obj (0 : ℕ)).Obj} {x : (A.obj (1 : ℕ)).Obj}
    {f : ((A.obj (1 : ℕ)).homSpace x x).Obj}
    {g : (((A.obj (1 : ℕ)).homSpace x x).homSpace f f).Obj}
    (hp : BrTensPresentation.IsStrictAtUnitTwo.IsUnitCellsAt A e x f g)
    {w : ((((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace g g).Obj}
    (h : IsEquivalentObj _ ((((A.obj (1 : ℕ)).homSpace x x).homSpace f f).idHom g) w) :
    IsEquivalentObj _ (iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hp) w) := by
  obtain ⟨hx, hf, hg⟩ := hp
  subst hx hf hg
  exact h

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {e : (A.obj (0 : ℕ)).Obj}
  {P : TensPresentation k A} (hP : P.IsStrictAtUnit e)

include hP in
/-- For a strict presentation every 2-fold loop at the unit is the 2-morphism of an endofunctor
of vector spaces, up to equivalence. -/
theorem exists_isEquivalentObj_loop
    (ℓ : (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    ∃ g, IsEquivalentObj _
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g)) ℓ := by
  obtain ⟨w, rfl⟩ :=
    (bijective_objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP)).2 ℓ
  obtain ⟨g, hg⟩ := P.two_essSurj w
  exact ⟨g, (isEquivalentObj_objCast_iff _ _ _).2 hg⟩

/-- For a strict presentation the identity endofunctor is the iterated identity of the unit. -/
theorem isEquivalentObj_base_two_id :
    IsEquivalentObj _ (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP)
        (P.two (𝟙 (TensPresentation.unitBimod k)))) :=
  isEquivalentObj_base_objCast hP (isEquivalentObj_symm (P.two_id _))

include hP in
/-- For a strict presentation two endofunctors of vector spaces give equivalent loops exactly
when they are isomorphic. -/
theorem isEquivalentObj_loop_iff (g g' : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) :
    IsEquivalentObj _
        (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g))
        (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g')) ↔
      Nonempty (g ≅ g') :=
  (isEquivalentObj_objCast_iff _ _ _).trans
    (TensCellsSanity.isEquivalentObj_two_iff P g g')

end Strict

section StrictTwo

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {e : (A.obj (0 : ℕ)).Obj} {P : BrTensPresentation S A}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e)

include hP in
/-- For a presentation strict up to dimension 2 every 3-fold loop at the unit is the 3-morphism
of an endofunctor of vector spaces in the sub-4-category, up to equivalence. -/
theorem exists_isEquivalentObj_loop_three
    (ℓ : (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    ∃ g, IsEquivalentObj _
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP) (P.three g))
      ℓ := by
  obtain ⟨w, rfl⟩ :=
    (bijective_objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)).2 ℓ
  obtain ⟨g, hg⟩ := P.three_essSurj w
  exact ⟨g, (isEquivalentObj_objCast_iff _ _ _).2 hg⟩

/-- For a presentation strict up to dimension 2 the identity endofunctor is the iterated
identity of the unit. -/
theorem isEquivalentObj_base_three_id :
    IsEquivalentObj _ (iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
        (P.three (unitThree S))) :=
  isEquivalentObj_base_objCast_three hP (isEquivalentObj_symm (P.three_id _))

include hP in
/-- For a presentation strict up to dimension 2 two endofunctors of vector spaces give
equivalent loops exactly when they are isomorphic. -/
theorem isEquivalentObj_loop_three_iff (g g' : S.Three (unitTwo S) (unitTwo S)) :
    IsEquivalentObj _
        (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP) (P.three g))
        (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
          (P.three g')) ↔
      Nonempty (g.1 ≅ g'.1) :=
  (isEquivalentObj_objCast_iff _ _ _).trans
    (BrTensPresentation.isEquivalentObj_three_iff P g g')

end StrictTwo

/-! ### Values in a sub-category -/

section Values

/-- The object of the value of the point at `⟨1⟩`. -/
noncomputable def point (n : ℕ) : ((pointGamma.{v} n).obj (1 : ℕ)).Obj :=
  SSet.yonedaEquiv (𝟙 Δ[0])

/-- The theory constant at the unit sends every object to the unit. -/
theorem sendsTo_unitObj_obj {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    {e : (A.obj (0 : ℕ)).Obj} {a : (A.obj (1 : ℕ)).Obj}
    (ha : IsEquivalentObj _ (gammaBase A e (1 : ℕ)) a) (c : (F.obj (1 : ℕ)).Obj) :
    symmMonoidalFun.SendsTo (𝟭 _) (symmMonoidalFun.unitObj F A e) c a := by
  rw [← symmMonoidalFun.objMap_unitTransFrom_app A e (point n)] at ha
  exact symmMonoidalFun.isEquivalentObj_objMap_strictify_unitObj (𝟭 _) (symmMonoidalFun.subsingleton_pointGamma_obj _) e c
    _ ha

/-- The theory constant at the unit sends every 1-morphism to the identity of the unit. -/
theorem sendsTo_unitObj_one {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)}
    {e : (A.obj (0 : ℕ)).Obj} {a : ((arrowsFunctor n).obj (A.obj (1 : ℕ))).Obj}
    (ha : IsEquivalentObj _ ((A.obj (1 : ℕ)).idArrow (gammaBase A e (1 : ℕ))) a)
    (c : ((arrowsFunctor n).obj (F.obj (1 : ℕ))).Obj) :
    symmMonoidalFun.SendsTo (arrowsFunctor n) (symmMonoidalFun.unitObj F A e) c a := by
  rw [← symmMonoidalFun.objMap_unitTransFrom_app A e (point (n + 1)), ← objMap_idArrow] at ha
  exact symmMonoidalFun.isEquivalentObj_objMap_strictify_unitObj _ (symmMonoidalFun.subsingleton_pointGamma_obj _) e c _ ha

/-- The theory constant at the unit sends every 2-morphism to the second identity of the
unit. -/
theorem sendsTo_unitObj_two {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 2)}
    {e : (A.obj (0 : ℕ)).Obj}
    {a : ((arrowsFunctor (n + 1) ⋙ arrowsFunctor n).obj (A.obj (1 : ℕ))).Obj}
    (ha : IsEquivalentObj _ (((A.obj (1 : ℕ)).curry _⦋1⦌).idArrow
      ((A.obj (1 : ℕ)).idArrow (gammaBase A e (1 : ℕ)))) a)
    (c : ((arrowsFunctor (n + 1) ⋙ arrowsFunctor n).obj (F.obj (1 : ℕ))).Obj) :
    symmMonoidalFun.SendsTo (arrowsFunctor (n + 1) ⋙ arrowsFunctor n)
      (symmMonoidalFun.unitObj F A e) c a := by
  rw [← symmMonoidalFun.objMap_unitTransFrom_app A e (point (n + 2)), ← objMap_idArrow,
    ← objMap_idArrow] at ha
  exact symmMonoidalFun.isEquivalentObj_objMap_strictify_unitObj _ (symmMonoidalFun.subsingleton_pointGamma_obj _) e c _ ha

/-- The theory constant at the unit sends every 3-morphism to the third identity of the
unit. -/
theorem sendsTo_unitObj_three {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 3)}
    {e : (A.obj (0 : ℕ)).Obj}
    {a : ((arrowsFunctor (n + 2) ⋙ arrowsFunctor (n + 1) ⋙ arrowsFunctor n).obj
      (A.obj (1 : ℕ))).Obj}
    (ha : IsEquivalentObj _ ((((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).idArrow
      (((A.obj (1 : ℕ)).curry _⦋1⦌).idArrow ((A.obj (1 : ℕ)).idArrow
        (gammaBase A e (1 : ℕ))))) a)
    (c : ((arrowsFunctor (n + 2) ⋙ arrowsFunctor (n + 1) ⋙ arrowsFunctor n).obj
      (F.obj (1 : ℕ))).Obj) :
    symmMonoidalFun.SendsTo (arrowsFunctor (n + 2) ⋙ arrowsFunctor (n + 1) ⋙ arrowsFunctor n)
      (symmMonoidalFun.unitObj F A e) c a := by
  rw [← symmMonoidalFun.objMap_unitTransFrom_app A e (point (n + 3)), ← objMap_idArrow,
    ← objMap_idArrow, ← objMap_idArrow] at ha
  exact symmMonoidalFun.isEquivalentObj_objMap_strictify_unitObj _ (symmMonoidalFun.subsingleton_pointGamma_obj _) e c _ ha

/-- Equal objects are equivalent. -/
theorem isEquivalentObj_of_eq {n : ℕ} {X : NUpleSimplicialSpace.{v} n} {a b : X.Obj}
    (h : a = b) : IsEquivalentObj X a b :=
  h ▸ isEquivalentObj_self X a

/-- The theory constant at the unit takes rigid values for any labels that give the category of
vector spaces the unit and its identity bimodule category the identity of the unit. -/
theorem areValuesRigid_unitObj {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {e : (A.obj (0 : ℕ)).Obj} {obj : TensCat k → (A.obj (1 : ℕ)).Obj}
    {one : ∀ {C D : TensCat k}, BimodCatB C D → ((arrowsFunctor 2).obj (A.obj (1 : ℕ))).Obj}
    (h₀ : IsEquivalentObj _ (gammaBase A e (1 : ℕ)) (obj (BrTensCat.vect k).toTensCat))
    (h₁ : IsEquivalentObj _ ((A.obj (1 : ℕ)).idArrow (gammaBase A e (1 : ℕ)))
      (one (TensPresentation.unitBimod k))) :
    TensPresentation.HasRigidValues.AreValuesRigid (symmMonoidalFun.unitObj F A e) obj one :=
  ⟨fun c => ⟨_, PrTensorLemmas.isCpRigid_moduleCat k, sendsTo_unitObj_obj h₀ c⟩,
    fun c => ⟨_, _, TensPresentation.unitBimod k, PrTensorLemmas.isCpRigid_moduleCat k,
      PrTensorLemmas.isCpRigid_moduleCat k, (PrTensorLemmas.isCpRigid_moduleCat k).hasEnoughCompactProjectives,
      sendsTo_unitObj_one (n := 2) h₁ c⟩⟩

/-- For a strict presentation the theory constant at the unit takes its values in
`RigidTens`. -/
theorem hasRigidValues_unitObj {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {e : (A.obj (0 : ℕ)).Obj} {P : TensPresentation k A} (hP : P.IsStrictAtUnit e) :
    P.HasRigidValues (symmMonoidalFun.unitObj F A e) := by
  refine areValuesRigid_unitObj ?_ ?_
  · rw [← hP.1]
    exact isEquivalentObj_self _ _
  · have h₁ : objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (TensPresentation.unitBimod k)) =
        (A.obj (1 : ℕ)).idArrow (gammaBase A e (1 : ℕ)) := by
      rw [hP.2, objMap_homSpaceArrow_idHom, hP.1]
    exact isEquivalentObj_of_eq h₁.symm

/-- The theory constant at the unit takes its values in every sub-4-category, for any labels
that give the unit object and its identities the identities of the unit. -/
theorem areValuesIn_unitObj {S₀ : SubBrTens k} (S : SubBrTens k)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {e : (A.obj (0 : ℕ)).Obj}
    {obj : S₀.Obj → (A.obj (1 : ℕ)).Obj}
    {one : ∀ {X Y : S₀.Obj}, S₀.One X Y → ((arrowsFunctor 3).obj (A.obj (1 : ℕ))).Obj}
    {two : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y}, S₀.Two C D →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj (A.obj (1 : ℕ))).Obj}
    {three : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y} {M N : S₀.Two C D}, S₀.Three M N →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (A.obj (1 : ℕ))).Obj}
    (h₀ : IsEquivalentObj _ (gammaBase A e (1 : ℕ)) (obj (unitObj S₀)))
    (h₁ : IsEquivalentObj _ ((A.obj (1 : ℕ)).idArrow (gammaBase A e (1 : ℕ))) (one (unitOne S₀)))
    (h₂ : IsEquivalentObj _ (((A.obj (1 : ℕ)).curry _⦋1⦌).idArrow
      ((A.obj (1 : ℕ)).idArrow (gammaBase A e (1 : ℕ)))) (two (unitTwo S₀)))
    (h₃ : IsEquivalentObj _ ((((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).idArrow
      (((A.obj (1 : ℕ)).curry _⦋1⦌).idArrow ((A.obj (1 : ℕ)).idArrow
        (gammaBase A e (1 : ℕ))))) (three (unitThree S₀))) :
    BrTensPresentation.HasValuesIn.AreValuesIn (symmMonoidalFun.unitObj F A e) S obj one two
      three :=
  ⟨fun c => ⟨unitObj S₀, S.obj_vect, sendsTo_unitObj_obj h₀ c⟩,
    fun c => ⟨_, _, unitOne S₀, S.one_regular S.obj_vect, sendsTo_unitObj_one (n := 3) h₁ c⟩,
    fun c => ⟨_, _, _, _, unitTwo S₀, S.two_regular (S.one_regular S.obj_vect),
      sendsTo_unitObj_two (n := 2) h₂ c⟩,
    fun c => ⟨_, _, _, _, _, _, unitThree S₀,
      S.three_id (S.two_regular (S.one_regular S.obj_vect)),
      sendsTo_unitObj_three (n := 1) h₃ c⟩⟩

/-- For a strict presentation the theory constant at the unit takes its values in every
sub-4-category, so in `RigidBrTens` and in `BrFus`. -/
theorem hasValuesIn_unitObj {S₀ : SubBrTens k} (S : SubBrTens k)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {e : (A.obj (0 : ℕ)).Obj}
    {P : BrTensPresentation S₀ A} (hP : BrTensPresentation.IsStrictAtUnitTwo P e) :
    BrTensPresentation.HasValuesIn P S (symmMonoidalFun.unitObj F A e) := by
  have h₂ : objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two (unitTwo S₀)) =
      ((A.obj (1 : ℕ)).curry _⦋1⦌).idArrow
        ((A.obj (1 : ℕ)).idArrow (gammaBase A e (1 : ℕ))) := by
    rw [hP.2.2, objMap_arrowsOver_idHom, hP.2.1, objMap_homSpaceArrow_idHom, hP.1]
  refine areValuesIn_unitObj S ?_ ?_ ?_ ?_
  · rw [← hP.1]
    exact isEquivalentObj_self _ _
  · have h₁ : objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one (unitOne S₀)) =
        (A.obj (1 : ℕ)).idArrow (gammaBase A e (1 : ℕ)) := by
      rw [hP.2.1, objMap_homSpaceArrow_idHom, hP.1]
    exact isEquivalentObj_of_eq h₁.symm
  · exact isEquivalentObj_of_eq h₂.symm
  · have h := isEquivalentObj_objMap
      (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
      (isEquivalentObj_symm (P.three_id (unitTwo S₀)))
    rw [objMap_arrowsOver_idHom, h₂] at h
    exact h

/-- Values in a sub-4-category are values in every larger one. -/
theorem hasValuesIn_mono {S₀ S S' : SubBrTens k} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {P : BrTensPresentation S₀ A} {Z : (symmMonoidalFun F A).Obj}
    (ho : ∀ {X}, S.obj X → S'.obj X) (h1 : ∀ {X Y} {C : CentralAlg X Y}, S.one C → S'.one C)
    (h2 : ∀ {X Y} {C D : CentralAlg X Y} {M : CenteredBimod C D}, S.two M → S'.two M)
    (h3 : ∀ {X Y} {C D : CentralAlg X Y} {M N : CenteredBimod C D} {f : M ⟶ N},
      S.three f → S'.three f)
    (h : BrTensPresentation.HasValuesIn P S Z) : BrTensPresentation.HasValuesIn P S' Z :=
  ⟨fun c => (h.1 c).imp fun _ hX => ⟨ho hX.1, hX.2⟩,
    fun c => by
      obtain ⟨X, Y, C, hC, hs⟩ := h.2.1 c
      exact ⟨X, Y, C, h1 hC, hs⟩,
    fun c => by
      obtain ⟨X, Y, C, D, M, hM, hs⟩ := h.2.2.1 c
      exact ⟨X, Y, C, D, M, h2 hM, hs⟩,
    fun c => by
      obtain ⟨X, Y, C, D, M, N, f, hf, hs⟩ := h.2.2.2 c
      exact ⟨X, Y, C, D, M, N, f, h3 hf, hs⟩⟩

/-- A theory with values in `RigidBrTens` sends every object to the object of a cp-rigid braided
tensor category, and for the identity theory this makes every object one of these. -/
theorem exists_isCpRigid_of_hasValuesIn_id {S₀ S : SubBrTens k} (hS : S.IsRigidBrTens)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S₀ A}
    (h : BrTensPresentation.HasValuesIn P S (symmMonoidalFun.ofNatTrans (𝟙 A)))
    (x : (A.obj (1 : ℕ)).Obj) :
    ∃ X : S₀.Obj, IsCpRigid k X.1.carrier ∧ IsEquivalentObj (A.obj (1 : ℕ)) x (P.obj X) := by
  obtain ⟨X, hX, hs⟩ := h.1 x
  refine ⟨X, (hS.1 X.1).1 hX, ?_⟩
  unfold symmMonoidalFun.SendsTo at hs
  rw [symmMonoidalFun.strictify_ofNatTrans, Category.id_comp] at hs
  have kA : ∀ M, SSet.KanComplex ((A.obj (1 : ℕ)).obj M) :=
    fun M => (P.complete_values _).2.1 M.unop
  let η := (symmMonoidalFun.resolutionUnit A).app (1 : ℕ)
  have hη : ∀ M, IsWeakEquivalence (η.app M) := fun M =>
    symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A (1 : ℕ) M
  have hR := (isCompleteNFoldSegal_iff_of_levelwise η kA
    (fun M => symmMonoidalFun.kanComplex_resolution_obj_obj A (1 : ℕ) M) hη).1
      (P.complete_values _)
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (P.complete_values _) _ _).2
    ((hη (op (zeroIndex 4))).bijective_mapπ₀.1 ?_)
  exact (SSet.mapπ₀_mk (η.app (op (zeroIndex 4))) x).trans
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hR _ _).1 hs).trans
      (SSet.mapπ₀_mk (η.app (op (zeroIndex 4))) (P.obj X)).symm)

/-- A theory with values in `RigidBrTens` sends every 1-morphism to that of a central algebra
with cp-rigid tensor category between two cp-rigid braided tensor categories. -/
theorem exists_isCpRigid_one_of_hasValuesIn {S₀ S : SubBrTens k} (hS : S.IsRigidBrTens)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S₀ A}
    {Z : (symmMonoidalFun F A).Obj} (h : BrTensPresentation.HasValuesIn P S Z)
    (c : ((arrowsFunctor 3).obj (F.obj (1 : ℕ))).Obj) :
    ∃ (X Y : S₀.Obj) (C : S₀.One X Y), IsCpRigid k X.1.carrier ∧ IsCpRigid k Y.1.carrier ∧
      IsCpRigid k C.1.carrier ∧ symmMonoidalFun.SendsTo (arrowsFunctor 3) Z c
        (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one C)) := by
  obtain ⟨X, Y, C, hC, hs⟩ := h.2.1 c
  exact ⟨X, Y, C, (hS.1 X.1).1 (S.obj_source hC), (hS.1 Y.1).1 (S.obj_target hC),
    (hS.2.1 (X := ⟨X.1, S.obj_source hC⟩) (Y := ⟨Y.1, S.obj_target hC⟩) C.1).1 hC, hs⟩

/-- A theory with values in `RigidBrTens` sends every 2-morphism to that of a centered bimodule
category with enough compact projectives between central algebras with cp-rigid tensor
categories. -/
theorem exists_hasEnoughCompactProjectives_two_of_hasValuesIn {S₀ S : SubBrTens k}
    (hS : S.IsRigidBrTens) {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {P : BrTensPresentation S₀ A} {Z : (symmMonoidalFun F A).Obj}
    (h : BrTensPresentation.HasValuesIn P S Z)
    (c : ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj (F.obj (1 : ℕ))).Obj) :
    ∃ (X Y : S₀.Obj) (C D : S₀.One X Y) (M : S₀.Two C D), IsCpRigid k C.1.carrier ∧
      IsCpRigid k D.1.carrier ∧ HasEnoughCompactProjectives k M.1.carrier ∧
        symmMonoidalFun.SendsTo (arrowsFunctor 3 ⋙ arrowsFunctor 2) Z c
          (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two M)) := by
  obtain ⟨X, Y, C, D, M, hM, hs⟩ := h.2.2.1 c
  have hC := S.one_source hM
  have hD := S.one_target hM
  let X' : S.Obj := ⟨X.1, S.obj_source hC⟩
  let Y' : S.Obj := ⟨Y.1, S.obj_target hC⟩
  exact ⟨X, Y, C, D, M, (hS.2.1 (X := X') (Y := Y') C.1).1 hC,
    (hS.2.1 (X := X') (Y := Y') D.1).1 hD,
    (hS.2.2.1 (X := X') (Y := Y') (C := ⟨C.1, hC⟩) (D := ⟨D.1, hD⟩) M.1).1 hM, hs⟩

/-- A theory with values in `RigidBrTens` sends every 3-morphism to that of a centered bimodule
functor between two centered bimodule categories with enough compact projectives. -/
theorem exists_hasEnoughCompactProjectives_three_of_hasValuesIn {S₀ S : SubBrTens k}
    (hS : S.IsRigidBrTens) {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {P : BrTensPresentation S₀ A} {Z : (symmMonoidalFun F A).Obj}
    (h : BrTensPresentation.HasValuesIn P S Z)
    (c : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (F.obj (1 : ℕ))).Obj) :
    ∃ (X Y : S₀.Obj) (C D : S₀.One X Y) (M N : S₀.Two C D) (f : S₀.Three M N),
      HasEnoughCompactProjectives k M.1.carrier ∧ HasEnoughCompactProjectives k N.1.carrier ∧
        symmMonoidalFun.SendsTo (arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1) Z c
          (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (P.three f)) := by
  obtain ⟨X, Y, C, D, M, N, f, hf, hs⟩ := h.2.2.2 c
  have hM := S.two_source hf
  have hN := S.two_target hf
  let X' : S.Obj := ⟨X.1, S.obj_source (S.one_source hM)⟩
  let Y' : S.Obj := ⟨Y.1, S.obj_target (S.one_source hM)⟩
  let C' : S.One X' Y' := ⟨C.1, S.one_source hM⟩
  let D' : S.One X' Y' := ⟨D.1, S.one_target hM⟩
  exact ⟨X, Y, C, D, M, N, f, (hS.2.2.1 (C := C') (D := D') M.1).1 hM,
    (hS.2.2.1 (C := C') (D := D') N.1).1 hN, hs⟩

/-- A theory with rigid values sends every object to the object of a cp-rigid tensor category,
and for the identity theory this makes every object one of these, up to equivalence. -/
theorem exists_isCpRigid_of_hasRigidValues_id {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {P : TensPresentation k A} (h : P.HasRigidValues (symmMonoidalFun.ofNatTrans (𝟙 A)))
    (x : (A.obj (1 : ℕ)).Obj) :
    ∃ C : TensCat k, IsCpRigid k C.carrier ∧ IsEquivalentObj (A.obj (1 : ℕ)) x (P.obj C) := by
  obtain ⟨C, hC, hs⟩ := h.1 x
  refine ⟨C, hC, ?_⟩
  unfold symmMonoidalFun.SendsTo at hs
  rw [symmMonoidalFun.strictify_ofNatTrans, Category.id_comp] at hs
  have kA : ∀ M, SSet.KanComplex ((A.obj (1 : ℕ)).obj M) :=
    fun M => (P.complete_values _).2.1 M.unop
  let η := (symmMonoidalFun.resolutionUnit A).app (1 : ℕ)
  have hη : ∀ M, IsWeakEquivalence (η.app M) := fun M =>
    symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A (1 : ℕ) M
  have hR := (isCompleteNFoldSegal_iff_of_levelwise η kA
    (fun M => symmMonoidalFun.kanComplex_resolution_obj_obj A (1 : ℕ) M) hη).1
      (P.complete_values _)
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (P.complete_values _) _ _).2
    ((hη (op (zeroIndex 3))).bijective_mapπ₀.1 ?_)
  exact (SSet.mapπ₀_mk (η.app (op (zeroIndex 3))) x).trans
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hR _ _).1 hs).trans
      (SSet.mapπ₀_mk (η.app (op (zeroIndex 3))) (P.obj C)).symm)

/-- The objects of `RigidTens` are closed under the monoidal product of `Tens`: a Deligne–Kelly
product of two cp-rigid tensor categories, with monoidal universal functor, is cp-rigid. -/
theorem isCpRigid_of_isDeligneKellyProduct {C D E : TensCat k} (F : C.carrier × D.carrier ⥤ E.carrier)
    [F.Monoidal] (hF : IsDeligneKellyProduct k (Functor.curry.obj F)) (hC : IsCpRigid k C.carrier)
    (hD : IsCpRigid k D.carrier) : IsCpRigid k E.carrier :=
  PrTensorLemmas.isCpRigid_of_deligneKelly F hF hC hD

/-- The 1-morphisms of `RigidTens` are closed under composition: over a cp-rigid tensor category
the relative product of two bimodule categories with enough compact projectives has enough of
them. -/
theorem hasEnoughCompactProjectives_of_composite {C D E : TensCat k} {M : BimodCatB C D}
    {N : BimodCatB D E} {Q : BimodCatB C E} (c : BimodCatB.Composite M N Q)
    (hD : IsCpRigid k D.carrier) (hM : HasEnoughCompactProjectives k M.carrier)
    (hN : HasEnoughCompactProjectives k N.carrier) : HasEnoughCompactProjectives k Q.carrier :=
  PrTensorLemmas.hasEnoughCompactProjectives_balanced k N.isLocallyPresentable
    N.leftAction_bilinear M.rightAction_bilinear c.isRelativeDeligneKellyProduct hM hN

/-- The inclusion of `RigidTens`: any natural transformation with cells of cp-rigid tensor
categories and of compactly projectively generated bimodule categories as values, on objects
and 1-morphisms up to equivalence, has rigid values. -/
theorem hasRigidValues_ofNatTrans {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (P : TensPresentation k A) (φ : F ⟶ A)
    (h₀ : ∀ c : (F.obj (1 : ℕ)).Obj, ∃ C : TensCat k, IsCpRigid k C.carrier ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap (φ.app (1 : ℕ)) c) (P.obj C))
    (h₁ : ∀ c : ((arrowsFunctor 2).obj (F.obj (1 : ℕ))).Obj,
      ∃ (C D : TensCat k) (M : BimodCatB C D),
        IsCpRigid k C.carrier ∧ IsCpRigid k D.carrier ∧ HasEnoughCompactProjectives k M.carrier ∧
          IsEquivalentObj ((arrowsFunctor 2).obj (A.obj (1 : ℕ)))
            (objMap ((arrowsFunctor 2).map (φ.app (1 : ℕ))) c)
            (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one M))) :
    P.HasRigidValues (symmMonoidalFun.ofNatTrans φ) := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨C, hC, h⟩ := h₀ c
    refine ⟨C, hC, ?_⟩
    unfold symmMonoidalFun.SendsTo
    rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app]
    exact h.map ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))
  · obtain ⟨C, D, M, hC, hD, hM, h⟩ := h₁ c
    refine ⟨C, D, M, hC, hD, hM, ?_⟩
    unfold symmMonoidalFun.SendsTo
    rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app, Functor.map_comp]
    exact h.map ((arrowsFunctor 2).map ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)))

/-- The inclusion of a sub-4-category: a natural transformation whose values in every dimension
are, up to equivalence, cells of `S` has its values in `S`. -/
theorem hasValuesIn_ofNatTrans {S₀ : SubBrTens k} (S : SubBrTens k)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S₀ A) (φ : F ⟶ A)
    (h₀ : ∀ c : (F.obj (1 : ℕ)).Obj, ∃ X : S₀.Obj, S.obj X.1 ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap (φ.app (1 : ℕ)) c) (P.obj X))
    (h₁ : ∀ c, ∃ (X Y : S₀.Obj) (C : S₀.One X Y), S.one C.1 ∧
      IsEquivalentObj ((arrowsFunctor 3).obj (A.obj (1 : ℕ)))
        (objMap ((arrowsFunctor 3).map (φ.app (1 : ℕ))) c)
        (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one C)))
    (h₂ : ∀ c, ∃ (X Y : S₀.Obj) (C D : S₀.One X Y) (M : S₀.Two C D), S.two M.1 ∧
      IsEquivalentObj ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj (A.obj (1 : ℕ)))
        (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2).map (φ.app (1 : ℕ))) c)
        (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two M)))
    (h₃ : ∀ c, ∃ (X Y : S₀.Obj) (C D : S₀.One X Y) (M N : S₀.Two C D) (f : S₀.Three M N),
      S.three f.1 ∧
        IsEquivalentObj
          ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (A.obj (1 : ℕ)))
          (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map (φ.app (1 : ℕ))) c)
          (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (P.three f))) :
    BrTensPresentation.HasValuesIn P S (symmMonoidalFun.ofNatTrans φ) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · obtain ⟨X, hX, h⟩ := h₀ c
    refine ⟨X, hX, ?_⟩
    unfold symmMonoidalFun.SendsTo
    rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app]
    exact h.map ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))
  · obtain ⟨X, Y, C, hC, h⟩ := h₁ c
    refine ⟨X, Y, C, hC, ?_⟩
    unfold symmMonoidalFun.SendsTo
    rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app, Functor.map_comp]
    exact h.map ((arrowsFunctor 3).map ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)))
  · obtain ⟨X, Y, C, D, M, hM, h⟩ := h₂ c
    refine ⟨X, Y, C, D, M, hM, ?_⟩
    unfold symmMonoidalFun.SendsTo
    rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app, Functor.map_comp]
    exact h.map ((arrowsFunctor 3 ⋙ arrowsFunctor 2).map
      ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)))
  · obtain ⟨X, Y, C, D, M, N, f, hf, h⟩ := h₃ c
    refine ⟨X, Y, C, D, M, N, f, hf, ?_⟩
    unfold symmMonoidalFun.SendsTo
    rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app, Functor.map_comp]
    exact h.map ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
      ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)))

/-- Objects of a space equal to one with constant discrete levels that have equivalent images
under a levelwise weak homotopy equivalence to a space with Kan levels are equal. -/
theorem eq_of_isEquivalentObj_of_eq_const {n : ℕ} {S : Type v} {X Y : NUpleSimplicialSpace.{v} n}
    (H : X = NUpleSimplicialSpace.const n (discrete.obj S)) (f : X ⟶ Y)
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) {a b : X.Obj}
    (h : IsEquivalentObj Y (objMap f a) (objMap f b)) : a = b := by
  subst H
  exact eq_of_isEquivalentObj_of_levelwise f kY hf h

/-- In a target with discrete levels the theory constant at the unit sends a cell to the image
of the unit and to no other cell. -/
theorem eq_of_sendsTo_unitObj {n m : ℕ}
    (Φ : NUpleSimplicialSpace.{v} n ⥤ NUpleSimplicialSpace.{v} m)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} {S : Type v}
    (H : Φ.obj (A.obj (1 : ℕ)) = NUpleSimplicialSpace.const m (discrete.obj S))
    (kR : ∀ K, SSet.KanComplex ((Φ.obj ((symmMonoidalFun.resolution A).obj (1 : ℕ))).obj K))
    (hη : ∀ K, IsWeakEquivalence
      ((Φ.map ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))).app K))
    {e : (A.obj (0 : ℕ)).Obj} {c : (Φ.obj (F.obj (1 : ℕ))).Obj} {a : (Φ.obj (A.obj (1 : ℕ))).Obj}
    (h : symmMonoidalFun.SendsTo Φ (symmMonoidalFun.unitObj F A e) c a) :
    objMap (Φ.map ((unitTransFrom F A e).app (1 : ℕ))) c = a := by
  unfold symmMonoidalFun.SendsTo symmMonoidalFun.unitObj at h
  rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app, Φ.map_comp] at h
  exact eq_of_isEquivalentObj_of_eq_const H _ kR hη h

/-- The natural numbers as a `Γ`-object of `n`-uple simplicial spaces with only identity
morphisms. -/
noncomputable abbrev natGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  (gammaConst n).obj (AddCommMonCat.of ℕ)

/-- An object of the natural numbers to which the theory constant at the unit sends an object is
zero. -/
theorem eq_zero_of_sendsTo_natGamma {n : ℕ} {e : ((natGamma n).obj (0 : ℕ)).Obj}
    {c : ((natGamma n).obj (1 : ℕ)).Obj} {a : ℕ}
    (h : symmMonoidalFun.SendsTo (𝟭 _) (symmMonoidalFun.unitObj (natGamma n) (natGamma n) e) c
      (gammaConst.ofElement n _ a)) : a = 0 :=
  congrFun ((eq_of_sendsTo_unitObj (S := Fin 1 → ℕ) (𝟭 _) rfl
    (fun K => symmMonoidalFun.kanComplex_resolution_obj_obj _ (1 : ℕ) K)
    (fun K => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ) K) h).symm.trans
      ((unitTransFrom_app_app (natGamma _) _ e (1 : ℕ) _ c).trans
        (gammaConst.map_app_app_eq_zero _ _ _))) 0

/-- An arrow of the natural numbers to which the theory constant at the unit sends an arrow is
zero. -/
theorem eq_zero_of_sendsTo_natGamma_one {n : ℕ} {e : ((natGamma (n + 1)).obj (0 : ℕ)).Obj}
    {c : ((arrowsFunctor n).obj ((natGamma (n + 1)).obj (1 : ℕ))).Obj} {a : ℕ}
    (h : symmMonoidalFun.SendsTo (arrowsFunctor n)
      (symmMonoidalFun.unitObj (natGamma (n + 1)) (natGamma (n + 1)) e) c
      (gammaConst.ofElement (n + 1) _ a)) : a = 0 :=
  congrFun ((eq_of_sendsTo_unitObj (S := Fin 1 → ℕ) (arrowsFunctor n) rfl
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj _ (1 : ℕ) _)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ) _) h).symm.trans
      ((unitTransFrom_app_app (natGamma _) _ e (1 : ℕ) _ c).trans
        (gammaConst.map_app_app_eq_zero _ _ _))) 0

/-- A 2-morphism of the natural numbers to which the theory constant at the unit sends a
2-morphism is zero. -/
theorem eq_zero_of_sendsTo_natGamma_two {e : ((natGamma 4).obj (0 : ℕ)).Obj}
    {c : ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj ((natGamma 4).obj (1 : ℕ))).Obj} {a : ℕ}
    (h : symmMonoidalFun.SendsTo (arrowsFunctor 3 ⋙ arrowsFunctor 2)
      (symmMonoidalFun.unitObj (natGamma 4) (natGamma 4) e) c
      (gammaConst.ofElement 4 _ a)) : a = 0 :=
  congrFun ((eq_of_sendsTo_unitObj (S := Fin 1 → ℕ) (arrowsFunctor 3 ⋙ arrowsFunctor 2) rfl
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj _ (1 : ℕ) _)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ) _) h).symm.trans
      ((unitTransFrom_app_app (natGamma _) _ e (1 : ℕ) _ c).trans
        (gammaConst.map_app_app_eq_zero _ _ _))) 0

/-- A 3-morphism of the natural numbers to which the theory constant at the unit sends a
3-morphism is zero. -/
theorem eq_zero_of_sendsTo_natGamma_three {e : ((natGamma 4).obj (0 : ℕ)).Obj}
    {c : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
      ((natGamma 4).obj (1 : ℕ))).Obj} {a : ℕ}
    (h : symmMonoidalFun.SendsTo (arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (symmMonoidalFun.unitObj (natGamma 4) (natGamma 4) e) c
      (gammaConst.ofElement 4 _ a)) : a = 0 :=
  congrFun ((eq_of_sendsTo_unitObj (S := Fin 1 → ℕ)
    (arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1) rfl
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj _ (1 : ℕ) _)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ (1 : ℕ) _) h).symm.trans
      ((unitTransFrom_app_app (natGamma _) _ e (1 : ℕ) _ c).trans
        (gammaConst.map_app_app_eq_zero _ _ _))) 0

open Classical in
/-- When only the cp-rigid tensor categories avoid the zero object, the values are not rigid. -/
theorem not_areValuesRigid_obj (e : ((natGamma 3).obj (0 : ℕ)).Obj)
    (one : ∀ {C D : TensCat k}, BimodCatB C D →
      ((arrowsFunctor 2).obj ((natGamma 3).obj (1 : ℕ))).Obj) :
    ¬ TensPresentation.HasRigidValues.AreValuesRigid
      (symmMonoidalFun.unitObj (natGamma 3) (natGamma 3) e)
      (fun C : TensCat k => gammaConst.ofElement 3 _ (if IsCpRigid k C.carrier then (1 : ℕ) else 0))
      one := by
  rintro ⟨h, -⟩
  obtain ⟨C, hC, hs⟩ := h (gammaConst.ofElement 3 _ (0 : ℕ))
  exact one_ne_zero ((if_pos hC).symm.trans (eq_zero_of_sendsTo_natGamma hs))

open Classical in
/-- When only the bimodule categories between cp-rigid tensor categories avoid the zero arrow,
the values are not rigid. -/
theorem not_areValuesRigid_one_ends (e : ((natGamma 3).obj (0 : ℕ)).Obj)
    (obj : TensCat k → ((natGamma 3).obj (1 : ℕ)).Obj) :
    ¬ TensPresentation.HasRigidValues.AreValuesRigid
      (symmMonoidalFun.unitObj (natGamma 3) (natGamma 3) e) obj
      (fun {C D} (_ : BimodCatB C D) => gammaConst.ofElement 3 _
        (if IsCpRigid k C.carrier ∧ IsCpRigid k D.carrier then (1 : ℕ) else 0)) := by
  rintro ⟨-, h⟩
  obtain ⟨C, D, M, hC, hD, -, hs⟩ := h (gammaConst.ofElement 3 _ (0 : ℕ))
  exact one_ne_zero ((if_pos ⟨hC, hD⟩).symm.trans (eq_zero_of_sendsTo_natGamma_one (n := 2) hs))

open Classical in
/-- When only the bimodule categories with enough compact projectives avoid the zero arrow, the
values are not rigid. -/
theorem not_areValuesRigid_one_bimod (e : ((natGamma 3).obj (0 : ℕ)).Obj)
    (obj : TensCat k → ((natGamma 3).obj (1 : ℕ)).Obj) :
    ¬ TensPresentation.HasRigidValues.AreValuesRigid
      (symmMonoidalFun.unitObj (natGamma 3) (natGamma 3) e) obj
      (fun {C D} (M : BimodCatB C D) => gammaConst.ofElement 3 _
        (if HasEnoughCompactProjectives k M.carrier then (1 : ℕ) else 0)) := by
  rintro ⟨-, h⟩
  obtain ⟨C, D, M, -, -, hM, hs⟩ := h (gammaConst.ofElement 3 _ (0 : ℕ))
  exact one_ne_zero ((if_pos hM).symm.trans (eq_zero_of_sendsTo_natGamma_one (n := 2) hs))

open Classical in
/-- When only the objects of `S` avoid the zero object, the values do not lie in `S`. -/
theorem not_areValuesIn_obj {S₀ : SubBrTens k} (S : SubBrTens k)
    (e : ((natGamma 4).obj (0 : ℕ)).Obj)
    (one : ∀ {X Y : S₀.Obj}, S₀.One X Y →
      ((arrowsFunctor 3).obj ((natGamma 4).obj (1 : ℕ))).Obj)
    (two : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y}, S₀.Two C D →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj ((natGamma 4).obj (1 : ℕ))).Obj)
    (three : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y} {M N : S₀.Two C D}, S₀.Three M N →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
        ((natGamma 4).obj (1 : ℕ))).Obj) :
    ¬ BrTensPresentation.HasValuesIn.AreValuesIn
      (symmMonoidalFun.unitObj (natGamma 4) (natGamma 4) e) S
      (fun X : S₀.Obj => gammaConst.ofElement 4 _ (if S.obj X.1 then (1 : ℕ) else 0))
      one two three := by
  rintro ⟨h, -⟩
  obtain ⟨X, hX, hs⟩ := h (gammaConst.ofElement 4 _ (0 : ℕ))
  exact one_ne_zero ((if_pos hX).symm.trans (eq_zero_of_sendsTo_natGamma hs))

open Classical in
/-- When only the 1-morphisms of `S` avoid the zero arrow, the values do not lie in `S`. -/
theorem not_areValuesIn_one {S₀ : SubBrTens k} (S : SubBrTens k)
    (e : ((natGamma 4).obj (0 : ℕ)).Obj) (obj : S₀.Obj → ((natGamma 4).obj (1 : ℕ)).Obj)
    (two : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y}, S₀.Two C D →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj ((natGamma 4).obj (1 : ℕ))).Obj)
    (three : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y} {M N : S₀.Two C D}, S₀.Three M N →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
        ((natGamma 4).obj (1 : ℕ))).Obj) :
    ¬ BrTensPresentation.HasValuesIn.AreValuesIn
      (symmMonoidalFun.unitObj (natGamma 4) (natGamma 4) e) S obj
      (fun {_ _} (C : S₀.One _ _) => gammaConst.ofElement 4 _ (if S.one C.1 then (1 : ℕ) else 0))
      two three := by
  rintro ⟨-, h, -⟩
  obtain ⟨X, Y, C, hC, hs⟩ := h (gammaConst.ofElement 4 _ (0 : ℕ))
  exact one_ne_zero ((if_pos hC).symm.trans (eq_zero_of_sendsTo_natGamma_one (n := 3) hs))

open Classical in
/-- When only the 2-morphisms of `S` avoid the zero cell, the values do not lie in `S`. -/
theorem not_areValuesIn_two {S₀ : SubBrTens k} (S : SubBrTens k)
    (e : ((natGamma 4).obj (0 : ℕ)).Obj) (obj : S₀.Obj → ((natGamma 4).obj (1 : ℕ)).Obj)
    (one : ∀ {X Y : S₀.Obj}, S₀.One X Y →
      ((arrowsFunctor 3).obj ((natGamma 4).obj (1 : ℕ))).Obj)
    (three : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y} {M N : S₀.Two C D}, S₀.Three M N →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
        ((natGamma 4).obj (1 : ℕ))).Obj) :
    ¬ BrTensPresentation.HasValuesIn.AreValuesIn
      (symmMonoidalFun.unitObj (natGamma 4) (natGamma 4) e) S obj one
      (fun {_ _ _ _} (M : S₀.Two _ _) => gammaConst.ofElement 4 _
        (if S.two M.1 then (1 : ℕ) else 0))
      three := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨X, Y, C, D, M, hM, hs⟩ := h (gammaConst.ofElement 4 _ (0 : ℕ))
  exact one_ne_zero ((if_pos hM).symm.trans (eq_zero_of_sendsTo_natGamma_two hs))

open Classical in
/-- When only the 3-morphisms of `S` avoid the zero cell, the values do not lie in `S`. -/
theorem not_areValuesIn_three {S₀ : SubBrTens k} (S : SubBrTens k)
    (e : ((natGamma 4).obj (0 : ℕ)).Obj) (obj : S₀.Obj → ((natGamma 4).obj (1 : ℕ)).Obj)
    (one : ∀ {X Y : S₀.Obj}, S₀.One X Y →
      ((arrowsFunctor 3).obj ((natGamma 4).obj (1 : ℕ))).Obj)
    (two : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y}, S₀.Two C D →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj ((natGamma 4).obj (1 : ℕ))).Obj) :
    ¬ BrTensPresentation.HasValuesIn.AreValuesIn
      (symmMonoidalFun.unitObj (natGamma 4) (natGamma 4) e) S obj one two
      (fun {_ _ _ _ _ _} (f : S₀.Three _ _) => gammaConst.ofElement 4 _
        (if S.three f.1 then (1 : ℕ) else 0)) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨X, Y, C, D, M, N, f, hf, hs⟩ := h (gammaConst.ofElement 4 _ (0 : ℕ))
  exact one_ne_zero ((if_pos hf).symm.trans (eq_zero_of_sendsTo_natGamma_three hs))

end Values

/-! ### Markings of closed framed manifolds -/

section Marking

variable {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
  {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  {F F' : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}

/-- The framing of the bordism determines the framing that a marking carries to it. -/
theorem framing_eq_of_isMarking (h : PBordFrGamma.IsMarking p M F j)
    (h' : PBordFrGamma.IsMarking p M F' j) : F = F' :=
  funext fun x => LinearEquiv.ext fun v => h.2.2.1 x (extendZeroProd_injective r n
    (StableStrTuple.eq_of_mem_graph p 0 (x := Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0))
      (w := fun v => extendZeroProd r n
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F' x v)))
      (h'.2.2.2.2 x) (h.2.2.2.2 x v)))

/-- Every vertex that is a closed framed manifold has a marking by it. -/
theorem exists_isMarking [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ n) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
    (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    ∃ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin n → ℝ)), PBordFrGamma.IsMarking p M F j := by
  obtain ⟨-, -, r, j, h₁, h₂, h₃, h₄, -, h₅⟩ := h
  exact ⟨r, j, h₁, h₂, h₃, h₄, h₅⟩

end Marking

/-! ### Categorified theories -/

section Categorified

/-- Isomorphic endofunctors of the category of vector spaces have linearly equivalent spaces. -/
theorem nonempty_linearEquiv_unitValue
    {g g' : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k} (h : Nonempty (g ≅ g')) :
    Nonempty (TensPresentation.unitValue g ≃ₗ[k] TensPresentation.unitValue g') :=
  h.map fun e => Iso.toLinearEquiv
    { hom := e.hom.1.app (ModuleCat.of k k)
      inv := e.inv.1.app (ModuleCat.of k k)
      hom_inv_id := congrArg (fun t : g ⟶ g => t.1.app (ModuleCat.of k k)) e.hom_inv_id
      inv_hom_id := congrArg (fun t : g' ⟶ g' => t.1.app (ModuleCat.of k k)) e.inv_hom_id }

/-- An arrow read along an equality of spaces has the class of the identity only when it is
equivalent to the identity arrow. -/
theorem isEquivalentObj_of_homMk_homCast_eq_id {X Y : NUpleSimplicialSpace.{v} 1} (H : X = Y)
    (hY : IsCompleteNFoldSegal Y) {y : X.Obj} {w : (X.homSpace y y).Obj}
    (h : hoCat.homMk (homCast H w) = 𝟙 (hoCat.mk (objCast H y))) :
    IsEquivalentObj (X.homSpace y y) w (X.idHom y) := by
  subst H
  exact (HoCatSanity.hoCat.homMk_eq_iff_of_isSegalSpace _
    (IsNFoldSegal.isSegalSpace_zeroSlice hY.1) _ _).1 (h.trans (hoCat.homMk_idHom y).symm)

section Two

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 2) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3} {e : (A.obj (0 : ℕ)).Obj}
  {P : TensPresentation k A}
  {p : (((framedBord.{u} 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}

/-- The theory constant at the unit gives every closed framed surface the space of the identity
endofunctor with the trivial action, for any loops that give the identity endofunctor the
iterated identity and its identity transformation the identity class. -/
theorem assignsSpaces_unitObj_two
    {two : (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) →
      (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {three : ∀ {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}, (g ⟶ g) →
      ((iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (two g) (two g)).Obj}
    (h₂ : IsEquivalentObj _ (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ))
      (gammaBase A e (1 : ℕ))) (two (𝟙 _)))
    (h₃ : hoCat.homMk (three (𝟙 (𝟙 (TensPresentation.unitBimod k)))) = 𝟙 _) :
    TensPresentation.IsCategorified.AssignsSpaces (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) e
      two three := by
  intro M _ _ _ _ _ _ _ Fr _ p h
  exact ⟨𝟙 _, ⟨FramedBordism.hasUnitFaces_two h,
      symmMonoidalFun.isEquivalentObj_closedCellsMap_strictify_unitObj 2 e _ h₂⟩,
    fun r j hj => ⟨Representation.trivial k _ _, fun _ => 𝟙 _, fun _ => rfl,
      symmMonoidalFun.sendsLoopsTo_unitObj 2 e (FramedBordism.hasUnitFaces_two h) h₂
        fun _ => h₃⟩⟩

/-- For a strict presentation the theory constant at the unit is categorified. -/
theorem isCategorified_unitObj (hP : P.IsStrictAtUnit e) :
    TensPresentation.IsCategorified hP (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) :=
  assignsSpaces_unitObj_two (isEquivalentObj_base_two_id hP)
    (homMk_homCast_eq_id _ (P.three_id _))

/-- For a strict presentation every theory gives every closed framed surface a vector space. -/
theorem exists_isLoopValue_two (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj)
    (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) :
    ∃ g, symmMonoidalFun.IsLoopValue 2 (n := 1) Z p e
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g)) := by
  have kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L) :=
    fun m L => (P.complete_values m).2.1 L.unop
  have cA := P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero
  obtain ⟨ℓ, hp, hℓ⟩ := symmMonoidalFun.exists_loop_isLoopValue 2 kA cA (P.complete_values _) Z e
    (FramedBordism.hasUnitFaces_two h)
  obtain ⟨g, hg⟩ := exists_isEquivalentObj_loop hP ℓ
  exact ⟨g, hp, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (closedCells.isCompleteNFoldSegal_closedCells_resolution 2 A e kA cA (P.complete_values _)) hℓ
    ((closedCells.isEquivalentObj_iff_loopComparison 2 A e kA cA (P.complete_values _) _ _).1
      (isEquivalentObj_symm hg))⟩

/-- For a strict presentation the vector space of a closed framed surface is unique up to linear
equivalence. -/
theorem nonempty_linearEquiv_of_isLoopValue_two (hP : P.IsStrictAtUnit e)
    {Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj}
    {g g' : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}
    (hg : symmMonoidalFun.IsLoopValue 2 (n := 1) Z p e
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g)))
    (hg' : symmMonoidalFun.IsLoopValue 2 (n := 1) Z p e
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g'))) :
    Nonempty (TensPresentation.unitValue g ≃ₗ[k] TensPresentation.unitValue g') :=
  nonempty_linearEquiv_unitValue ((isEquivalentObj_loop_iff hP g g').1
    (symmMonoidalFun.isEquivalentObj_of_isLoopValue 2 (fun m L => (P.complete_values m).2.1 L.unop)
      P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero (P.complete_values _) hg hg'))

/-- For a strict presentation the theory constant at the unit gives every closed framed surface
the one-dimensional space. -/
theorem nonempty_linearEquiv_of_isLoopValue_unitObj_two (hP : P.IsStrictAtUnit e)
    {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}
    (hg : symmMonoidalFun.IsLoopValue 2 (n := 1) (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) p e
      (objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g))) :
    Nonempty (k ≃ₗ[k] TensPresentation.unitValue g) :=
  nonempty_linearEquiv_of_isLoopValue_two hP ⟨hg.1,
    symmMonoidalFun.isEquivalentObj_closedCellsMap_strictify_unitObj 2 e _
      (isEquivalentObj_base_two_id hP)⟩ hg

/-- For labels of transformations that give only the identity the class of the identity, every
action on a value of the theory constant at the unit is trivial. -/
theorem eq_id_of_isAction_unitObj {F : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {e : (A.obj (0 : ℕ)).Obj}
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {two : (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) →
      (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {three : ∀ {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}, (g ⟶ g) →
      ((iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (two g) (two g)).Obj}
    {q : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌} {G : Type*} [Monoid G]
    {loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop}
    {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}
    (hfaith : ∀ η : g ⟶ g, hoCat.homMk (three η) = 𝟙 _ → η = 𝟙 g)
    {ρ : Representation k G (TensPresentation.unitValue g)}
    (h : TensPresentation.IsCategorified.IsAction (symmMonoidalFun.unitObj F A e) e two three q
      loop g ρ) (hq : closedCells.HasUnitFaces 2 F (zeroIndex 1) q) (a : G)
    (hl : ∃ γ : Δ[1] ⟶ (closedCells 2 F).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ γ = SSet.const
        ((closedCells 2 F).objZero (closedCells.ofCell 2 F (zeroIndex 1) q hq)) ∧
      intervalVertex 1 ≫ γ = SSet.const
        ((closedCells 2 F).objZero (closedCells.ofCell 2 F (zeroIndex 1) q hq)) ∧
      loop a (γ ≫ closedCells.toCell 2 F _)) : ρ a = LinearMap.id := by
  obtain ⟨η, hη, hm⟩ := h
  rw [← hη a, hfaith _ (symmMonoidalFun.homMk_eq_id_of_sendsLoopsTo_unitObj 2 kA cA hA hq hm a
    hl)]
  rfl

/-- For mapping loops nothing need be assumed about their existence: every framed mapping class
has one, so on a value of the theory constant at the unit the framed mapping class group of a
closed framed surface can act only trivially. -/
theorem eq_id_of_isAction_mappingLoop_two {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    {e : (A.obj (0 : ℕ)).Obj}
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {two : (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) →
      (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {three : ∀ {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}, (g ⟶ g) →
      ((iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (two g) (two g)).Obj}
    {hFr : Manifold.IsTangentFraming Fr}
    (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin 2 → ℝ)} (hj : PBordFrGamma.IsMarking (ULift.down p) M Fr j)
    {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}
    (hfaith : ∀ η : g ⟶ g, hoCat.homMk (three η) = 𝟙 _ → η = 𝟙 g)
    {ρ : Representation k (Manifold.FramedMCG hFr) (TensPresentation.unitValue g)}
    (hρ : TensPresentation.IsCategorified.IsAction
      (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) e two three p
      (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) M hFr j a) g ρ)
    (a : Manifold.FramedMCG hFr) : ρ a = LinearMap.id :=
  eq_id_of_isAction_unitObj kA cA hA hfaith hρ (FramedBordism.hasUnitFaces_two h) a
    (FramedBordism.exists_loop_two h hj a)

/-- For a strict presentation only the identity transformation has the class of the identity. -/
theorem eq_id_of_homMk_three_eq_id (hP : P.IsStrictAtUnit e)
    {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k} (η : g ⟶ g)
    (h : hoCat.homMk (homCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP)
      (P.three η)) = 𝟙 _) : η = 𝟙 g :=
  P.three_injective η (𝟙 g) ((isEquivalentObj_of_homMk_homCast_eq_id _
    ((P.complete_values _).iteratedLooping 2 _) h).trans (Eq.symm (P.three_id g)))

/-- Every closed framed surface is a 2-morphism of the framed bordisms. -/
theorem exists_isClosedFramedManifold_two (hFr : Manifold.IsTangentFraming Fr) :
    ∃ q : (((framedBord.{u} 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌,
      PBordFrGamma.IsClosedFramedManifold (ULift.down q) M Fr := by
  obtain ⟨q, hq⟩ := PBordFrGamma.exists_isClosedFramedManifold
    (K := fun i : Fin 2 => loopIndex 2 (zeroIndex 1) i.castSucc) (F := Fr)
    (fun i => by fin_cases i <;> rfl) hFr.1
  exact ⟨ULift.up q, hq⟩

/-- When no endofunctor is labelled by the iterated identity, the theory constant at the unit
gives the empty surface no space. -/
theorem not_assignsSpaces_unitObj_two
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {two : (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) →
      (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {three : ∀ {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}, (g ⟶ g) →
      ((iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (two g) (two g)).Obj}
    (h₂ : ∀ g, ¬ IsEquivalentObj _ (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ))
      (gammaBase A e (1 : ℕ))) (two g)) :
    ¬ TensPresentation.IsCategorified.AssignsSpaces
      (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) e two three := by
  intro h
  let _ : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
  have : IsManifold (𝓡∂ 2) ∞ Empty := IsManifold.empty _
  have : BoundarylessManifold (𝓡∂ 2) Empty := ⟨fun x => x.elim⟩
  let Fr : (x : Empty) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x := fun x => x.elim
  have hFr : Manifold.IsTangentFraming Fr :=
    ⟨continuous_iff_continuousAt.2 fun q => q.1.elim,
      continuous_iff_continuousAt.2 fun q => q.proj.elim⟩
  obtain ⟨q, hq⟩ := exists_isClosedFramedManifold_two.{u} hFr
  obtain ⟨g, hg, -⟩ := h Empty Fr hFr q hq
  exact h₂ g (symmMonoidalFun.isEquivalentObj_base_of_isLoopValue_unitObj 2 kA cA hA hg)

/-- Such labels exist: a loop of the bar construction of the natural numbers that is not the
iterated identity is no space of the theory constant at the unit. -/
theorem exists_not_assignsSpaces_barExtension
    (e : ((barExtension.{u + 1} 2).obj (0 : ℕ)).Obj) :
    ∃ ℓ : (iteratedLooping 2 (n := 1) ((barExtension.{u + 1} 2).obj (1 : ℕ))
        (gammaBase (barExtension.{u + 1} 2) e (1 : ℕ))).Obj,
      ¬ IsEquivalentObj _ (iteratedLooping.base 2 (n := 1) ((barExtension.{u + 1} 2).obj (1 : ℕ))
          (gammaBase (barExtension.{u + 1} 2) e (1 : ℕ))) ℓ ∧
      ¬ TensPresentation.IsCategorified.AssignsSpaces (k := k)
        (symmMonoidalFun.unitObj (framedBord.{u} 2) (barExtension.{u + 1} 2) e) e
        (fun _ => ℓ) (fun _ => NUpleSimplicialSpace.idHom _ ℓ) :=
  (barExtension.exists_loop_two e).imp fun _ hℓ =>
    ⟨hℓ, not_assignsSpaces_unitObj_two (barExtension.kanComplex_obj_obj 2)
      (barExtension.isWeakEquivalence_toUnit_obj_zero 2)
      (barExtension.isCompleteNFoldSegal_obj_one 2) fun _ => hℓ⟩

/-- When no transformation is labelled by the class of the identity, the theory constant at the
unit gives the empty surface no action. -/
theorem not_assignsSpaces_unitObj_two_of_ne_id
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {two : (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) →
      (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {three : ∀ {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}, (g ⟶ g) →
      ((iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (two g) (two g)).Obj}
    (h₃ : ∀ {g} (η : g ⟶ g), hoCat.homMk (three η) ≠ 𝟙 _) :
    ¬ TensPresentation.IsCategorified.AssignsSpaces
      (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) e two three := by
  intro h
  let _ : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
  have : IsManifold (𝓡∂ 2) ∞ Empty := IsManifold.empty _
  have : BoundarylessManifold (𝓡∂ 2) Empty := ⟨fun x => x.elim⟩
  let Fr : (x : Empty) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x := fun x => x.elim
  have hFr : Manifold.IsTangentFraming Fr :=
    ⟨continuous_iff_continuousAt.2 fun q => q.1.elim,
      continuous_iff_continuousAt.2 fun q => q.proj.elim⟩
  obtain ⟨q, hq⟩ := exists_isClosedFramedManifold_two.{u} hFr
  obtain ⟨g, -, hρ⟩ := h Empty Fr hFr q hq
  obtain ⟨r, j, hj⟩ := exists_isMarking hq
  obtain ⟨ρ, η, -, hm⟩ := hρ r j hj
  exact h₃ (η 1) (symmMonoidalFun.homMk_eq_id_of_sendsLoopsTo_unitObj 2 kA cA hA
    (FramedBordism.hasUnitFaces_two hq) hm 1 (FramedBordism.exists_loop_two hq hj 1))

end Two

/-- In a complete Segal space with endomorphisms of `y` in two path components some endomorphism
of `y` is not the identity. -/
theorem exists_homMk_ne_id {Y : NUpleSimplicialSpace.{v} 1} {y : Y.Obj}
    (hY : IsCompleteNFoldSegal Y)
    (h : ∃ ℓ ℓ' : (Y.homSpace y y).Obj, SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ') :
    ∃ a : (Y.homSpace y y).Obj, hoCat.homMk a ≠ 𝟙 _ := by
  obtain ⟨ℓ, ℓ', h⟩ := h
  by_contra! hall
  exact h ((HoCatSanity.hoCat.homMk_eq_iff_of_isSegalSpace (X := Y)
    (IsNFoldSegal.isSegalSpace_zeroSlice hY.1) ℓ ℓ').1
      ((hall ℓ).trans (hall ℓ').symm))

/-- The 3-fold loops are the endomorphisms of the iterated identity of two dimensions. -/
theorem iteratedLooping_three_eq (X : NUpleSimplicialSpace.{v} 3) (x : X.Obj) :
    iteratedLooping 3 (n := 0) X x = (iteratedLooping 2 (n := 1) X x).homSpace
      (iteratedLooping.base 2 (n := 1) X x) (iteratedLooping.base 2 (n := 1) X x) := rfl

/-- The 3-fold bar construction of the natural numbers in the universe of the theories. -/
noncomputable abbrev barThree : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3 :=
  (barGamma (0 + 3)).obj (AddCommMonCat.of (ULift.{v} ℕ))

/-- The value at `⟨1⟩` of the 3-fold bar construction of the natural numbers is complete. -/
theorem isCompleteNFoldSegal_barThree : IsCompleteNFoldSegal (barThree.{v}.obj (1 : ℕ)) :=
  (bar_isCompleteNFoldSegal fun _ _ h => funext fun i =>
    ULift.ext _ _ (Nat.eq_zero_of_add_eq_zero_right (congrArg (fun c => (c i).down) h))).of_iso
      (barGammaObjIso (k := 0 + 3) (ULift.{v} ℕ) 1).symm

/-- In the 3-fold bar construction of the natural numbers two 3-fold loops at the unit lie in
different path components. -/
theorem exists_loop_ne_barThree (e : (barThree.{v}.obj (0 : ℕ)).Obj) :
    ∃ ℓ ℓ' : (iteratedLooping 3 (n := 0) (barThree.{v}.obj (1 : ℕ))
        (gammaBase barThree.{v} e (1 : ℕ))).Obj, SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ' := by
  obtain ⟨ℓ, hℓ⟩ := barGamma.exists_closedScalar_ofLoop_eq 3 (ULift.{v} ℕ) e 0
  obtain ⟨ℓ', hℓ'⟩ := barGamma.exists_closedScalar_ofLoop_eq 3 (ULift.{v} ℕ) e ⟨1⟩
  exact ⟨ℓ, ℓ', fun h => zero_ne_one (congrArg ULift.down
    (hℓ.symm.trans (((barGamma.π₀_mk_loop_eq_iff 3 _ e ℓ ℓ').1 h).trans hℓ')))⟩

/-- A second 3-fold loop gives labels of transformations for which the theory constant at the unit
has no action. -/
theorem exists_not_assignsSpaces_of_loops {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    {e : (A.obj (0 : ℕ)).Obj}
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    (h : ∃ ℓ ℓ' : (iteratedLooping 3 (n := 0) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ') :
    ∃ a, ¬ TensPresentation.IsCategorified.AssignsSpaces (k := k)
      (symmMonoidalFun.unitObj (framedBord.{u} 2) A e) e
      (fun _ => iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
      (fun _ => a) := by
  rw [iteratedLooping_three_eq] at h
  exact (exists_homMk_ne_id (hA.iteratedLooping 2 _) h).imp fun _ ha =>
    not_assignsSpaces_unitObj_two_of_ne_id kA cA hA fun _ => ha

/-- Labels of transformations by an arrow that is not the identity give the theory constant at
the unit no action: in the 3-fold bar construction of the natural numbers. -/
theorem exists_not_assignsSpaces_barThree (e : (barThree.{u + 1}.obj (0 : ℕ)).Obj) :
    ∃ a, ¬ TensPresentation.IsCategorified.AssignsSpaces (k := k)
      (symmMonoidalFun.unitObj (framedBord.{u} 2) barThree.{u + 1} e) e
      (fun _ => iteratedLooping.base 2 (n := 1) (barThree.{u + 1}.obj (1 : ℕ))
        (gammaBase barThree.{u + 1} e (1 : ℕ))) (fun _ => a) :=
  exists_not_assignsSpaces_of_loops (A := barThree.{u + 1}) (barGamma.kanComplex_obj_obj _ _)
    (isSymmetricMonoidal_barGamma (k := 0 + 3) (ULift.{u + 1} ℕ)).isWeakEquivalence_toUnit_obj_zero
    isCompleteNFoldSegal_barThree (exists_loop_ne_barThree e)

section Three

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x}
  {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {e : (A.obj (0 : ℕ)).Obj}
  {P : BrTensPresentation S A}
  {p : (((framedBord.{u} 3).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}

/-- Isomorphic endofunctors of the category of vector spaces in the braided setting have linearly
equivalent spaces. -/
theorem nonempty_linearEquiv_unitValue_three {g g' : S.Three (unitTwo S) (unitTwo S)}
    (h : Nonempty (g.1 ≅ g'.1)) :
    Nonempty (BrTensPresentation.unitValue g.1 ≃ₗ[k] BrTensPresentation.unitValue g'.1) :=
  h.map fun e => Iso.toLinearEquiv
    { hom := e.hom.1.app (ModuleCat.of k k)
      inv := e.inv.1.app (ModuleCat.of k k)
      hom_inv_id := congrArg (fun t : g.1 ⟶ g.1 => t.1.app (ModuleCat.of k k)) e.hom_inv_id
      inv_hom_id := congrArg (fun t : g'.1 ⟶ g'.1 => t.1.app (ModuleCat.of k k)) e.inv_hom_id }

/-- The theory constant at the unit gives every closed framed 3-manifold the space of the
identity endofunctor with the trivial action, for any loops that give the identity endofunctor
the iterated identity and its identity transformation the identity class. -/
theorem assignsSpaces_unitObj_three
    {three : S.Three (unitTwo S) (unitTwo S) →
      (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {four : ∀ {g : S.Three (unitTwo S) (unitTwo S)}, (g.1 ⟶ g.1) →
      ((iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (three g) (three g)).Obj}
    (h₃ : IsEquivalentObj _ (iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ))
      (gammaBase A e (1 : ℕ))) (three (unitThree S)))
    (h₄ : hoCat.homMk (four (g := unitThree S) (𝟙 (unitThree S).1)) = 𝟙 _) :
    BrTensPresentation.IsCategorified.AssignsSpaces
      (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) e three four := by
  intro M _ _ _ _ _ _ _ Fr _ p h
  exact ⟨unitThree S, ⟨FramedBordism.hasUnitFaces_three h,
      symmMonoidalFun.isEquivalentObj_closedCellsMap_strictify_unitObj 3 e _ h₃⟩,
    fun r j hj => ⟨Representation.trivial k _ _, fun _ => 𝟙 _, fun _ => rfl,
      symmMonoidalFun.sendsLoopsTo_unitObj 3 e (FramedBordism.hasUnitFaces_three h) h₃
        fun _ => h₄⟩⟩

/-- For a presentation strict up to dimension 2 the theory constant at the unit is
categorified. -/
theorem isCategorified_unitObj_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e) :
    BrTensPresentation.IsCategorified hP (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) :=
  assignsSpaces_unitObj_three (isEquivalentObj_base_three_id hP)
    (homMk_homCast_eq_id _ (P.four_id _))

/-- For a presentation strict up to dimension 2 every theory gives every closed framed
3-manifold a vector space. -/
theorem exists_isLoopValue_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) :
    ∃ g, symmMonoidalFun.IsLoopValue 3 (n := 1) Z p e
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
        (P.three g)) := by
  have kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L) :=
    fun m L => (P.complete_values m).2.1 L.unop
  have cA := P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero
  obtain ⟨ℓ, hp, hℓ⟩ := symmMonoidalFun.exists_loop_isLoopValue 3 kA cA (P.complete_values _) Z e
    (FramedBordism.hasUnitFaces_three h)
  obtain ⟨g, hg⟩ := exists_isEquivalentObj_loop_three hP ℓ
  exact ⟨g, hp, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (closedCells.isCompleteNFoldSegal_closedCells_resolution 3 A e kA cA (P.complete_values _)) hℓ
    ((closedCells.isEquivalentObj_iff_loopComparison 3 A e kA cA (P.complete_values _) _ _).1
      (isEquivalentObj_symm hg))⟩

/-- For a presentation strict up to dimension 2 the vector space of a closed framed 3-manifold
is unique up to linear equivalence. -/
theorem nonempty_linearEquiv_of_isLoopValue_three (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    {Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj} {g g' : S.Three (unitTwo S) (unitTwo S)}
    (hg : symmMonoidalFun.IsLoopValue 3 (n := 1) Z p e
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP) (P.three g)))
    (hg' : symmMonoidalFun.IsLoopValue 3 (n := 1) Z p e
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
        (P.three g'))) :
    Nonempty (BrTensPresentation.unitValue g.1 ≃ₗ[k] BrTensPresentation.unitValue g'.1) :=
  nonempty_linearEquiv_unitValue_three ((isEquivalentObj_loop_three_iff hP g g').1
    (symmMonoidalFun.isEquivalentObj_of_isLoopValue 3 (fun m L => (P.complete_values m).2.1 L.unop)
      P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero (P.complete_values _) hg hg'))

/-- For a presentation strict up to dimension 2 the theory constant at the unit gives every
closed framed 3-manifold the one-dimensional space. -/
theorem nonempty_linearEquiv_of_isLoopValue_unitObj_three
    (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    {g : S.Three (unitTwo S) (unitTwo S)}
    (hg : symmMonoidalFun.IsLoopValue 3 (n := 1) (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) p e
      (objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
        (P.three g))) :
    Nonempty (k ≃ₗ[k] BrTensPresentation.unitValue g.1) :=
  nonempty_linearEquiv_of_isLoopValue_three (g := unitThree S) hP ⟨hg.1,
    symmMonoidalFun.isEquivalentObj_closedCellsMap_strictify_unitObj 3 e _
      (isEquivalentObj_base_three_id hP)⟩ hg

/-- For labels of transformations that give only the identity the class of the identity, every
action on a value of the theory constant at the unit is trivial. -/
theorem eq_id_of_isAction_unitObj_three {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {e : (A.obj (0 : ℕ)).Obj}
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {three : S.Three (unitTwo S) (unitTwo S) →
      (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {four : ∀ {g : S.Three (unitTwo S) (unitTwo S)}, (g.1 ⟶ g.1) →
      ((iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (three g) (three g)).Obj}
    {q : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌} {G : Type*} [Monoid G]
    {loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex 3 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop}
    {g : S.Three (unitTwo S) (unitTwo S)}
    (hfaith : ∀ η : g.1 ⟶ g.1, hoCat.homMk (four η) = 𝟙 _ → η = 𝟙 g.1)
    {ρ : Representation k G (BrTensPresentation.unitValue g.1)}
    (h : BrTensPresentation.IsCategorified.IsAction (symmMonoidalFun.unitObj F A e) e three four q
      loop g ρ) (hq : closedCells.HasUnitFaces 3 F (zeroIndex 1) q) (a : G)
    (hl : ∃ γ : Δ[1] ⟶ (closedCells 3 F).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ γ = SSet.const
        ((closedCells 3 F).objZero (closedCells.ofCell 3 F (zeroIndex 1) q hq)) ∧
      intervalVertex 1 ≫ γ = SSet.const
        ((closedCells 3 F).objZero (closedCells.ofCell 3 F (zeroIndex 1) q hq)) ∧
      loop a (γ ≫ closedCells.toCell 3 F _)) : ρ a = LinearMap.id := by
  obtain ⟨η, hη, hm⟩ := h
  rw [← hη a, hfaith _ (symmMonoidalFun.homMk_eq_id_of_sendsLoopsTo_unitObj 3 kA cA hA hq hm a
    hl)]
  rfl

/-- For mapping loops nothing need be assumed about their existence: every framed mapping class
has one, so on a value of the theory constant at the unit the framed mapping class group of a
closed framed 3-manifold can act only trivially. -/
theorem eq_id_of_isAction_mappingLoop_three {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {e : (A.obj (0 : ℕ)).Obj}
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {three : S.Three (unitTwo S) (unitTwo S) →
      (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {four : ∀ {g : S.Three (unitTwo S) (unitTwo S)}, (g.1 ⟶ g.1) →
      ((iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (three g) (three g)).Obj}
    {hFr : Manifold.IsTangentFraming Fr}
    (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin 3 → ℝ)} (hj : PBordFrGamma.IsMarking (ULift.down p) M Fr j)
    {g : S.Three (unitTwo S) (unitTwo S)}
    (hfaith : ∀ η : g.1 ⟶ g.1, hoCat.homMk (four η) = 𝟙 _ → η = 𝟙 g.1)
    {ρ : Representation k (Manifold.FramedMCG hFr) (BrTensPresentation.unitValue g.1)}
    (hρ : BrTensPresentation.IsCategorified.IsAction
      (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) e three four p
      (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) M hFr j a) g ρ)
    (a : Manifold.FramedMCG hFr) : ρ a = LinearMap.id :=
  eq_id_of_isAction_unitObj_three kA cA hA hfaith hρ (FramedBordism.hasUnitFaces_three h) a
    (FramedBordism.exists_loop_three h hj a)

/-- For a presentation strict up to dimension 2 only the identity transformation has the class
of the identity. -/
theorem eq_id_of_homMk_four_eq_id (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    {g : S.Three (unitTwo S) (unitTwo S)} (η : g.1 ⟶ g.1)
    (h : hoCat.homMk (homCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
      (P.four (f := g) (g := g) η)) = 𝟙 _) : η = 𝟙 g.1 :=
  P.four_injective η (𝟙 g.1) ((isEquivalentObj_of_homMk_homCast_eq_id _
    ((P.complete_values _).iteratedLooping 3 _) h).trans (Eq.symm (P.four_id g)))

/-- Every closed framed 3-manifold is a 3-morphism of the framed bordisms. -/
theorem exists_isClosedFramedManifold_three (hFr : Manifold.IsTangentFraming Fr) :
    ∃ q : (((framedBord.{u} 3).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌,
      PBordFrGamma.IsClosedFramedManifold (ULift.down q) M Fr := by
  obtain ⟨q, hq⟩ := PBordFrGamma.exists_isClosedFramedManifold
    (K := fun i : Fin 3 => loopIndex 3 (zeroIndex 1) i.castSucc) (F := Fr)
    (fun i => by fin_cases i <;> rfl) hFr.1
  exact ⟨ULift.up q, hq⟩

/-- When no endofunctor is labelled by the iterated identity, the theory constant at the unit
gives the empty 3-manifold no space; when no transformation is labelled by the class of the
identity, no action. -/
theorem not_assignsSpaces_unitObj_three
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {three : S.Three (unitTwo S) (unitTwo S) →
      (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {four : ∀ {g : S.Three (unitTwo S) (unitTwo S)}, (g.1 ⟶ g.1) →
      ((iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (three g) (three g)).Obj}
    (hne : (∀ g, ¬ IsEquivalentObj _ (iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ))
      (gammaBase A e (1 : ℕ))) (three g)) ∨
      ∀ {g} (η : g.1 ⟶ g.1), hoCat.homMk (four (g := g) η) ≠ 𝟙 _) :
    ¬ BrTensPresentation.IsCategorified.AssignsSpaces
      (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) e three four := by
  intro h
  let _ : ChartedSpace (EuclideanHalfSpace 3) Empty := ChartedSpace.empty _ _
  have : IsManifold (𝓡∂ 3) ∞ Empty := IsManifold.empty _
  have : BoundarylessManifold (𝓡∂ 3) Empty := ⟨fun x => x.elim⟩
  let Fr : (x : Empty) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x := fun x => x.elim
  have hFr : Manifold.IsTangentFraming Fr :=
    ⟨continuous_iff_continuousAt.2 fun q => q.1.elim,
      continuous_iff_continuousAt.2 fun q => q.proj.elim⟩
  obtain ⟨q, hq⟩ := exists_isClosedFramedManifold_three.{u} hFr
  obtain ⟨g, hg, hρ⟩ := h Empty Fr hFr q hq
  rcases hne with h₃ | h₄
  · exact h₃ g (symmMonoidalFun.isEquivalentObj_base_of_isLoopValue_unitObj 3 kA cA hA hg)
  · obtain ⟨r, j, hj⟩ := exists_isMarking hq
    obtain ⟨ρ, η, -, hm⟩ := hρ r j hj
    exact h₄ (η 1) (symmMonoidalFun.homMk_eq_id_of_sendsLoopsTo_unitObj 3 kA cA hA
      (FramedBordism.hasUnitFaces_three hq) hm 1 (FramedBordism.exists_loop_three hq hj 1))

/-- The 4-fold loops are the endomorphisms of the iterated identity of three dimensions. -/
theorem iteratedLooping_four_eq (X : NUpleSimplicialSpace.{v} 4) (x : X.Obj) :
    iteratedLooping 4 (n := 0) X x = (iteratedLooping 3 (n := 1) X x).homSpace
      (iteratedLooping.base 3 (n := 1) X x) (iteratedLooping.base 3 (n := 1) X x) := rfl

/-- A second 4-fold loop gives labels of transformations for which the theory constant at the
unit has no action. -/
theorem exists_not_assignsSpaces_of_loops_three
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    (h : ∃ ℓ ℓ' : (iteratedLooping 4 (n := 0) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ') :
    ∃ a, ¬ BrTensPresentation.IsCategorified.AssignsSpaces (S := S)
      (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) e
      (fun _ => iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
      (fun _ => a) := by
  rw [iteratedLooping_four_eq] at h
  exact (exists_homMk_ne_id (hA.iteratedLooping 3 _) h).imp fun _ ha =>
    not_assignsSpaces_unitObj_three kA cA hA (Or.inr fun _ => ha)

/-- A loop that is not the iterated identity gives labels of endofunctors for which the theory
constant at the unit has no space. -/
theorem exists_not_assignsSpaces_of_loop_three
    (kA : ∀ (m : SegalGamma) L, SSet.KanComplex ((A.obj m).obj L))
    (cA : ∀ L, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj L)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    (h : ∃ ℓ, ¬ IsEquivalentObj _
      (iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ) :
    ∃ (ℓ : (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
      (a : ((iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj),
      ¬ IsEquivalentObj _
          (iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ ∧
      ¬ BrTensPresentation.IsCategorified.AssignsSpaces (S := S)
        (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) e (fun _ => ℓ) (fun _ => a) :=
  h.imp fun _ hℓ => ⟨NUpleSimplicialSpace.idHom _ _, hℓ,
    not_assignsSpaces_unitObj_three kA cA hA (Or.inl fun _ => hℓ)⟩

end Three

/-- The 4-fold bar construction of the natural numbers in the universe of the theories. -/
noncomputable abbrev barFour : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4 :=
  (barGamma (0 + 4)).obj (AddCommMonCat.of (ULift.{v} ℕ))

/-- The value at `⟨1⟩` of the 4-fold bar construction of the natural numbers is complete. -/
theorem isCompleteNFoldSegal_barFour : IsCompleteNFoldSegal (barFour.{v}.obj (1 : ℕ)) :=
  (bar_isCompleteNFoldSegal fun _ _ h => funext fun i =>
    ULift.ext _ _ (Nat.eq_zero_of_add_eq_zero_right (congrArg (fun c => (c i).down) h))).of_iso
      (barGammaObjIso (k := 0 + 4) (ULift.{v} ℕ) 1).symm

/-- In the 4-fold bar construction of the natural numbers two 4-fold loops at the unit lie in
different path components. -/
theorem exists_loop_ne_barFour (e : (barFour.{v}.obj (0 : ℕ)).Obj) :
    ∃ ℓ ℓ' : (iteratedLooping 4 (n := 0) (barFour.{v}.obj (1 : ℕ))
        (gammaBase barFour.{v} e (1 : ℕ))).Obj, SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ' := by
  obtain ⟨ℓ, hℓ⟩ := barGamma.exists_closedScalar_ofLoop_eq 4 (ULift.{v} ℕ) e 0
  obtain ⟨ℓ', hℓ'⟩ := barGamma.exists_closedScalar_ofLoop_eq 4 (ULift.{v} ℕ) e ⟨1⟩
  exact ⟨ℓ, ℓ', fun h => zero_ne_one (congrArg ULift.down
    (hℓ.symm.trans (((barGamma.π₀_mk_loop_eq_iff 4 _ e ℓ ℓ').1 h).trans hℓ')))⟩

/-- In dimension three labels of endofunctors by a loop that is not the iterated identity give
the theory constant at the unit no space: in a bar construction of the natural numbers. -/
theorem exists_not_assignsSpaces_barExtension_three {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hA : A = barExtension.{u + 1} 3)
    (e : (A.obj (0 : ℕ)).Obj) :
    ∃ (ℓ : (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
      (a : ((iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj),
      ¬ IsEquivalentObj _
          (iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ ∧
      ¬ BrTensPresentation.IsCategorified.AssignsSpaces (S := S)
        (symmMonoidalFun.unitObj (framedBord.{u} 3) A e) e (fun _ => ℓ) (fun _ => a) := by
  refine exists_not_assignsSpaces_of_loop_three ?_ ?_ ?_ ?_
  · exact fun m M => hA ▸ barExtension.kanComplex_obj_obj 3 m M
  · subst hA
    exact barExtension.isWeakEquivalence_toUnit_obj_zero 3
  · subst hA
    exact barExtension.isCompleteNFoldSegal_obj_one 3
  · subst hA
    exact barExtension.exists_loop_three e

/-- In dimension three labels of transformations by an arrow that is not the identity give the
theory constant at the unit no action: in the 4-fold bar construction of the natural numbers. -/
theorem exists_not_assignsSpaces_barFour {S : SubBrTens k}
    (e : (barFour.{u + 1}.obj (0 : ℕ)).Obj) :
    ∃ a, ¬ BrTensPresentation.IsCategorified.AssignsSpaces (S := S)
      (symmMonoidalFun.unitObj (framedBord.{u} 3) barFour.{u + 1} e) e
      (fun _ => iteratedLooping.base 3 (n := 1) (barFour.{u + 1}.obj (1 : ℕ))
        (gammaBase barFour.{u + 1} e (1 : ℕ))) (fun _ => a) :=
  exists_not_assignsSpaces_of_loops_three (A := barFour.{u + 1})
    (barGamma.kanComplex_obj_obj _ _)
    (isSymmetricMonoidal_barGamma (k := 0 + 4) (ULift.{u + 1} ℕ)).isWeakEquivalence_toUnit_obj_zero
    isCompleteNFoldSegal_barFour (exists_loop_ne_barFour e)

end Categorified

end PrTensor.FramedFieldTheorySanity
