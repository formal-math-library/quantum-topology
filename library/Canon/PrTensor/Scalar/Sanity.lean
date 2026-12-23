import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.HigherCat.BarInitGamma
import Canon.Lemmas.HigherCat.ClosedScalarFold
import Canon.Lemmas.HigherCat.ClosedValueBar
import Canon.Lemmas.HigherCat.ClosedValueFold
import Canon.Lemmas.HigherCat.ClosedValueUnit
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.FourLoopFold
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.PrTensor.CenteredScalar
import Canon.PrTensor.Scalar
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Tests for the scalar that a field theory assigns to a closed 4-manifold

No presentation is constructed here: that the Morita 4-category of braided fusion categories exists
is a theorem of Brochier, Jordan and Snyder. The tests are consequences of the definitions: the
scalars are the 4-endomorphisms of the identities of the unit and multiply as these compose, a
presentation that is strict at the unit is so at one object only and turns them into the 4-fold
loops at the unit and into the closed cells of dimension 4, bijectively on path components and
compatibly with identities, and the scalar value of a field theory at a 4-morphism is unique, and
exists at a closed 4-morphism. At the 4-morphisms that come from the unit part of the source it is
`1`, and at the monoidal product of two closed 4-morphisms it is the product of the two values, for
every field theory and every presentation, by the argument of Eckmann and Hilton. The values read
through two presentations differ by one isomorphism of multiplicative monoids, the same for all
field theories and 4-morphisms; so the values `0` and `1` do not depend on the presentation, and
neither does any value between presentations with the same closed cells of scalars. A closed
oriented 4-manifold is a closed 4-morphism of the bordism category. For the relation between a
4-morphism and an arrow between identity cells that underlies the scalar value, the 4-fold bar
construction of the natural numbers with the map induced by their doubling is an example: an arrow
is the value at a 4-morphism exactly when its scalar is twice the scalar of the 4-morphism, so
every 4-morphism has a value, and some arrow is not its value; and the value at the product of two
4-morphisms has the sum of the scalars of their values, the scalars being natural numbers under
addition there. Each clause of the condition that a presentation be strict at the unit fails in an
example: the object `1` of the constant `Γ`-object of the natural numbers is not the image of an
object of the unit part, and in their bar constructions along the first one, two and three indices
the unit, its identity arrow and the identity arrow of that have an arrow to themselves other than
the identity arrow. Between cells that are not unit cells the relation carries no information,
every arrow being a value there: the scalar value is stated for presentations that are strict at
the unit only.
-/

namespace PrTensor

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

open MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k]

namespace BrTensPresentation.IsScalarValue

section Vect

/-- The identity 2-morphism of the identity 1-morphism of the unit object has the category
of vector spaces as its underlying category. -/
theorem unitBimod_carrier : (unitBimod k).carrier = ModuleCat.{u} k :=
  rfl

/-- The scalar `z` is multiplication by `z` on every vector space: its component at `V` is
`z` times the identity of `V`. -/
theorem unitFour_val_app (z : k) (V : ModuleCat.{u} k) : (unitFour k z).1.app V = z • 𝟙 V :=
  rfl

/-- The scalar `1` is the identity 4-morphism. -/
theorem unitFour_one : unitFour k 1 = 𝟙 (𝟙 (unitBimod k)) :=
  CenteredBimod.scalar_one (unitBimod k)

/-- Scalars compose as they multiply. -/
theorem unitFour_mul (z z' : k) : unitFour k (z * z') = unitFour k z ≫ unitFour k z' :=
  CenteredBimod.scalar_mul (unitBimod k) z z'

/-- Distinct scalars are distinct 4-morphisms: they differ at the one-dimensional space
`k`. -/
theorem unitFour_injective : Function.Injective (unitFour k) := by
  intro z z' h
  have h1 : z • 𝟙 (𝟙_ (ModuleCat.{u} k)) = z' • 𝟙 (𝟙_ (ModuleCat.{u} k)) :=
    congrArg (fun η => η.1.app (𝟙_ (ModuleCat.{u} k))) h
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) h1
  simpa using h2

/-- Every natural transformation from the identity functor of the category of vector spaces
to itself is multiplication by a scalar: its component at the one-dimensional space `k` is
multiplication by some `z`, and naturality along the maps `k → V`, `1 ↦ v`, carries this to
every space `V`. -/
theorem exists_smul_eq_of_natTrans_id (η : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k)) :
    ∃ z : k, ∀ V : ModuleCat.{u} k, η.app V = z • 𝟙 V := by
  refine ⟨(ModuleCat.Hom.hom (η.app (ModuleCat.of k k)) : k →ₗ[k] k) (1 : k), fun V => ?_⟩
  ext v
  have h := η.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))
  have h' := congrArg (fun f => (ModuleCat.Hom.hom f : k →ₗ[k] V) (1 : k)) h
  simp only [Functor.id_obj, Functor.id_map, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at h'
  refine h'.trans ?_
  simp

/-- Every 4-endomorphism of the identity 3-morphism of the identity 2-morphism of the
identity 1-morphism of the unit object is a scalar: a bimodule transformation of the identity
functor of the category of vector spaces is multiplication by some `z`. -/
theorem exists_unitFour_eq (η : (𝟙 (unitBimod k) : unitBimod k ⟶ _) ⟶ 𝟙 (unitBimod k)) :
    ∃ z : k, η = unitFour k z := by
  obtain ⟨z, hz⟩ := exists_smul_eq_of_natTrans_id (k := k) η.1
  refine ⟨z, BimoduleFunctor.hom_ext ?_⟩
  ext V
  exact hz V

/-- Every 4-endomorphism of the identity 3-morphism of the identity 2-morphism of the
identity 1-morphism of the unit object is the scalar `z` for exactly one `z`. -/
theorem existsUnique_unitFour_eq
    (η : (𝟙 (unitBimod k) : unitBimod k ⟶ _) ⟶ 𝟙 (unitBimod k)) : ∃! z : k, η = unitFour k z := by
  obtain ⟨z, hz⟩ := exists_unitFour_eq η
  exact ⟨z, hz, fun z' hz' => unitFour_injective (hz'.symm.trans hz)⟩

end Vect

/-! ### Loops read along equalities -/

section Looping

/-- The 4-fold looping of a 4-uple simplicial space `X` at an object `x`, written out: the
space of arrows from the identity arrow of the identity arrow of the identity arrow of `x` to
itself. -/
noncomputable abbrev loopFour (X : NUpleSimplicialSpace.{u} 4) (x : X.Obj) :
    NUpleSimplicialSpace.{u} 0 :=
  (((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).homSpace
    ((X.homSpace x x).idHom (X.idHom x)) ((X.homSpace x x).idHom (X.idHom x))).homSpace
    (((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).idHom
      ((X.homSpace x x).idHom (X.idHom x)))
    (((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).idHom
      ((X.homSpace x x).idHom (X.idHom x)))

/-- The `k`-fold looping of `A⟨1⟩` at the image of the object `e` of `A⟨0⟩`. -/
noncomputable abbrev unitLooping (k : ℕ) {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj) :
    NUpleSimplicialSpace.{u} n :=
  iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))

/-- The iterated identity of the image of the object `e` of `A⟨0⟩`, as a `k`-fold loop. -/
noncomputable abbrev unitLoopBase (k : ℕ) {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj) :
    UnitLoop k A e :=
  iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))

/-- The identity arrow of the object `x` of `A⟨1⟩`. -/
noncomputable abbrev idOne (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    (x : (A.obj (1 : ℕ)).Obj) : EndOne A x :=
  (A.obj (1 : ℕ)).idHom x

/-- The identity arrow of the arrow `f` of `A⟨1⟩` from an object to itself. -/
noncomputable abbrev idTwo (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    {x : (A.obj (1 : ℕ)).Obj} (f : EndOne A x) : EndTwo A f :=
  ((A.obj (1 : ℕ)).homSpace x x).idHom f

/-- The identity arrow of the arrow `g` from `f` to `f`. -/
noncomputable abbrev idThree (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} (g : EndTwo A f) : EndThree A g :=
  (((A.obj (1 : ℕ)).homSpace x x).homSpace f f).idHom g

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) (e : (A.obj (0 : ℕ)).Obj)

/-- The written-out 4-fold looping at the image of `e` is the 4-fold iterated looping. -/
theorem loopFour_eq_unitLooping :
    loopFour (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) = unitLooping 4 (n := 0) A e :=
  rfl

/-- Reading objects along an equality of spaces does not change their path components. -/
theorem π₀_mk_cast_eq_iff {W W' : NUpleSimplicialSpace.{u} 0} (h : W = W') (a b : W.Obj) :
    SSet.π₀.mk (cast (congrArg NUpleSimplicialSpace.Obj h) a) =
        SSet.π₀.mk (cast (congrArg NUpleSimplicialSpace.Obj h) b) ↔
      SSet.π₀.mk a = SSet.π₀.mk b := by
  subst h
  exact Iff.rfl

/-- Reading objects along an equality of spaces is a bijection. -/
theorem bijective_cast_obj {W W' : NUpleSimplicialSpace.{u} 0} (h : W = W') :
    Function.Bijective fun a : W.Obj => cast (congrArg NUpleSimplicialSpace.Obj h) a := by
  subst h
  exact Function.bijective_id

/-- The image of an object of `A⟨0⟩` and its iterated identity arrows are the unit cells at it. -/
theorem isUnitCellsAt_idHom :
    IsUnitCellsAt A e (gammaBase A e (1 : ℕ)) ((A.obj (1 : ℕ)).idHom _)
      (((A.obj (1 : ℕ)).homSpace _ _).idHom _)
      ((((A.obj (1 : ℕ)).homSpace _ _).homSpace _ _).idHom _) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Cells are not unit cells when the object is not the image of an object of the unit part,
whatever the arrows: in the `Γ`-object of the natural numbers, constant in the multi-index, whose
unit part has the object `0` alone, the object `1` with any arrows `f`, `g` and `h` gives the unit
cells at no object. -/
theorem not_isUnitCellsAt_gammaConst_ofElement_one
    (e : (((gammaConst 4).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj)
    (f : EndOne ((gammaConst 4).obj (AddCommMonCat.of ℕ)) (gammaConst.ofElement 4 _ (1 : ℕ)))
    (g : EndTwo _ f) (h : EndThree _ g) :
    ¬ IsUnitCellsAt ((gammaConst 4).obj (AddCommMonCat.of ℕ)) e
      (gammaConst.ofElement 4 _ (1 : ℕ)) f g h := by
  intro hp
  have h₁ : SegalGamma.unitHom (1 : ℕ) = SegalGamma.fromZero := SegalGamma.hom_zero_ext _ _
  have h₂ : gammaBase ((gammaConst 4).obj (AddCommMonCat.of ℕ)) e (1 : ℕ) = fun _ => 0 := by
    unfold gammaBase
    rw [h₁]
    exact gammaConst_map_fromZero (n := 4) (M := ℕ) e _ _
  have h₃ : (1 : ℕ) = 0 := congrFun (hp.1.trans h₂) 0
  exact one_ne_zero h₃

/-- In particular the object `1` with its iterated identity arrows gives the unit cells at no
object: iterated identities alone do not make unit cells. -/
theorem not_isUnitCellsAt_gammaConst_one
    (e : (((gammaConst 4).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj) :
    ¬ IsUnitCellsAt ((gammaConst 4).obj (AddCommMonCat.of ℕ)) e
      (gammaConst.ofElement 4 _ (1 : ℕ)) (idOne _ _) (idTwo _ _) (idThree _ _) :=
  not_isUnitCellsAt_gammaConst_ofElement_one e _ _ _

/-- The identity cells of the image of an object of `A⟨0⟩` are the unit and its identities. -/
theorem isUnitCells_idHom :
    IsStrictAtUnit.IsUnitCells A (gammaBase A e (1 : ℕ)) ((A.obj (1 : ℕ)).idHom _)
      (((A.obj (1 : ℕ)).homSpace _ _).idHom _)
      ((((A.obj (1 : ℕ)).homSpace _ _).homSpace _ _).idHom _) :=
  ⟨e, isUnitCellsAt_idHom A e⟩

/-- Cells over an object that is not the image of an object of the unit part are not the unit
and its identities, whatever the arrows, iterated identities or not: so it is for the object
`1` of the `Γ`-object of the natural numbers, constant in the multi-index. -/
theorem not_isUnitCells_gammaConst_ofElement_one
    (f : EndOne ((gammaConst 4).obj (AddCommMonCat.of ℕ)) (gammaConst.ofElement 4 _ (1 : ℕ)))
    (g : EndTwo _ f) (h : EndThree _ g) :
    ¬ IsStrictAtUnit.IsUnitCells ((gammaConst 4).obj (AddCommMonCat.of ℕ))
      (gammaConst.ofElement 4 _ (1 : ℕ)) f g h :=
  fun hp => hp.elim fun e he => not_isUnitCellsAt_gammaConst_ofElement_one e f g h he

/-- Cells over the unit whose arrow is not the identity arrow are not the unit and its
identities: in the `Γ`-object `B` of the bar construction of the natural numbers along the
first index, whose value at `⟨1⟩` is the category with one object and the natural numbers as
its arrows, the image of an object `e` of the unit part has an arrow `f` to itself, not its
identity arrow, such that this image with `f` and any `g`, `h` is not the unit with its
identities. -/
theorem exists_not_isUnitCells_of_eq_barInitGamma_one
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : B = (barInitGamma 1 4 (by decide)).obj (AddCommMonCat.of ℕ))
    (e : (B.obj (0 : ℕ)).Obj) :
    ∃ f : EndOne B (gammaBase B e (1 : ℕ)),
      f ≠ idOne B _ ∧
        ∀ (g : EndTwo B f) (h : EndThree B g),
          ¬ IsStrictAtUnit.IsUnitCells B (gammaBase B e (1 : ℕ)) f g h := by
  obtain ⟨f, hf⟩ := barInitGamma.exists_hom_ne_idHom (by decide) hB (gammaBase B e (1 : ℕ))
  exact ⟨f, hf, fun g h hu => hu.elim fun _ he => hf he.2.1⟩

/-- Cells over the unit and its identity arrow whose arrow of dimension two is not an identity
arrow are not the unit and its identities: in the `Γ`-object `B` of the bar construction of
the natural numbers along the first two indices, the identity arrow of the image of an object
`e` of the unit part has an arrow `g` to itself, not its identity arrow, such that the image,
its identity arrow, `g` and any `h` are not the unit with its identities. -/
theorem exists_not_isUnitCells_of_eq_barInitGamma_two
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : B = (barInitGamma 2 4 (by decide)).obj (AddCommMonCat.of ℕ))
    (e : (B.obj (0 : ℕ)).Obj) :
    ∃ g : EndTwo B (idOne B (gammaBase B e (1 : ℕ))),
      g ≠ idTwo B _ ∧
        ∀ h : EndThree B g,
          ¬ IsStrictAtUnit.IsUnitCells B (gammaBase B e (1 : ℕ)) (idOne B _) g h := by
  obtain ⟨g, hg⟩ := barInitGamma.exists_hom_idHom_ne_idHom (by decide) hB
    (gammaBase B e (1 : ℕ))
  exact ⟨g, hg, fun h hu => hu.elim fun _ he => hg he.2.2.1⟩

/-- Cells over the unit and its identity arrows whose arrow of dimension three is not an
identity arrow are not the unit and its identities: in the `Γ`-object `B` of the bar
construction of the natural numbers along the first three indices, the identity arrow of the
identity arrow of the image of an object `e` of the unit part has an arrow `h` to itself, not
its identity arrow, such that the image, its two identity arrows and `h` are not the unit
with its identities. -/
theorem exists_not_isUnitCells_of_eq_barInitGamma_three
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : B = (barInitGamma 3 4 (by decide)).obj (AddCommMonCat.of ℕ))
    (e : (B.obj (0 : ℕ)).Obj) :
    ∃ h : EndThree B (idTwo B (idOne B (gammaBase B e (1 : ℕ)))),
      h ≠ idThree B _ ∧
        ¬ IsStrictAtUnit.IsUnitCells B (gammaBase B e (1 : ℕ)) (idOne B _) (idTwo B _) h := by
  obtain ⟨h, hh⟩ := barInitGamma.exists_hom_idHom_idHom_ne_idHom (by decide) hB
    (gammaBase B e (1 : ℕ))
  exact ⟨h, hh, fun hu => hu.elim fun _ he => hh he.2.2.2⟩

variable {A e} {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} {g : EndTwo A f} {h : EndThree A g}
  (hp : IsUnitCellsAt A e x f g h)

/-- Read along the equalities, an arrow is itself: the 4-fold loop that an arrow from `h` to
`h` is, and the arrow, are equal as elements of types that are equal. -/
theorem loopOfEq_heq (y : EndFour A h) : HEq (loopOfEq A e x f g h hp y) y :=
  cast_heq _ y

/-- Every 4-fold loop at the unit is exactly one arrow read along the equalities. -/
theorem loopOfEq_bijective : Function.Bijective (loopOfEq A e x f g h hp) := by
  obtain ⟨hx, hf, hg, hh⟩ := hp
  subst hx hf hg hh
  exact bijective_cast_obj (loopFour_eq_unitLooping A e)

/-- A property that some 4-fold loop at the unit has is a property of some arrow read along
the equalities. -/
theorem exists_loopOfEq_of_exists {P : UnitLoop 4 (n := 0) A e → Prop} (hP : ∃ ℓ, P ℓ) :
    ∃ y, P (loopOfEq A e x f g h hp y) := by
  obtain ⟨ℓ, hℓ⟩ := hP
  obtain ⟨y, rfl⟩ := (loopOfEq_bijective hp).2 ℓ
  exact ⟨y, hℓ⟩

/-- Two arrows read along the equalities lie in one path component of the 4-fold looping
exactly when they lie in one path component of the space of arrows from `h` to `h`. -/
theorem π₀_mk_loopOfEq_eq_iff (y y' : EndFour A h) :
    SSet.π₀.mk (loopOfEq A e x f g h hp y) = SSet.π₀.mk (loopOfEq A e x f g h hp y') ↔
      SSet.π₀.mk y = SSet.π₀.mk y' := by
  obtain ⟨hx, hf, hg, hh⟩ := hp
  subst hx hf hg hh
  exact π₀_mk_cast_eq_iff (loopFour_eq_unitLooping A e) y y'

/-- The identity arrow of `h`, read along the equalities, is the iterated identity of the
unit. -/
theorem loopOfEq_idHom_eq_base :
    loopOfEq A e x f g h hp
        (((((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace g g).idHom h) =
      unitLoopBase 4 (n := 0) A e := by
  obtain ⟨hx, hf, hg, hh⟩ := hp
  subst hx hf hg hh
  refine eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj
    (?_ : (⟨_, _⟩ : Σ W : NUpleSimplicialSpace.{u} 0, W.Obj) =
      ⟨unitLooping 4 (n := 0) A e, unitLoopBase 4 (n := 0) A e⟩)).2)
  rfl

end Looping

section Pairs

/-- An object of the unit part is determined by its image in `A⟨1⟩`. -/
theorem gammaBase_injective (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4) :
    Function.Injective fun e : (A.obj (0 : ℕ)).Obj => gammaBase A e (1 : ℕ) := by
  intro e e' h
  have key : A.map (SegalGamma.unitHom (1 : ℕ)) ≫ A.map (SegalGamma.zeroHom (1 : ℕ)) = 𝟙 _ := by
    rw [← A.map_comp, SegalGamma.unitHom_comp_zeroHom, A.map_id]
  exact ((congrArg (fun s => objMap s e) key).symm.trans
    (congrArg (objMap (A.map (SegalGamma.zeroHom (1 : ℕ)))) h)).trans
    (congrArg (fun s => objMap s e') key)

/-- The `j`-fold loops of `A⟨m⟩` at the image of the object `e` of `A⟨0⟩`. -/
abbrev GammaLoop (j : ℕ) {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + j))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) : Type u :=
  (iteratedLooping j (A.obj m) (gammaBase A e m)).Obj

/-- The image in `A⟨1⟩` of a 4-fold loop of `A⟨m⟩` at the unit under a map of `Γ`. -/
noncomputable abbrev factorLoop (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 4))
    (e : (A.obj (0 : ℕ)).Obj) {m : SegalGamma} (f : m ⟶ (1 : ℕ))
    (t : GammaLoop 4 (n := 0) A e m) : UnitLoop 4 (n := 0) A e :=
  objMap (iteratedLoopingMap 4 (n := 0) (A.map f) (objMap_map_gammaBase A e f)) t

/-- A 4-morphism of `F⟨2⟩` is a pair of closed cells: it has the faces of the image of a cell
of the unit part `F⟨0⟩`. -/
abbrev IsClosedPair (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    (c : ((F.obj (2 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) : Prop :=
  ∃ d, HaveSameFaces (n := 0) 4 (F.obj (2 : ℕ)) (zeroIndex 0) (loopCell (X := F.obj (2 : ℕ)) c)
    (((F.map (SegalGamma.unitHom (2 : ℕ))).app (op (loopIndex 4 (zeroIndex 0)))).app (op ⦋0⦌) d)

/-- The threefold looping at the unit, with its iterated identity, is the space of arrows from
`g` to itself with `h`, for cells `x`, `f`, `g`, `h` that are the unit and its identities. -/
theorem sigma_base_three_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
    {e : (A.obj (0 : ℕ)).Obj} {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} {g : EndTwo A f}
    {h : EndThree A g} (hp : IsUnitCellsAt A e x f g h) :
    (⟨iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)),
        iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))⟩ :
      Σ X : NUpleSimplicialSpace.{u} 1, X.Obj) =
      ⟨(((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace g g, h⟩ := by
  obtain ⟨hx, hf, hg, hh⟩ := hp
  subst hx hf hg hh
  exact iteratedLooping.sigma_base_three (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))

end Pairs

/-! ### The multi-index of the 4-morphisms -/

section LoopCell

/-- Writing the multi-index `(1, 1, 1, 1)` as four entries `1` before the empty multi-index
loses nothing: the 4-morphisms correspond bijectively to the vertices of that level. -/
theorem loopCell_bijective (X : NUpleSimplicialSpace.{u} 4) :
    Function.Bijective (loopCell (X := X)) := by
  have key : ∀ {K L : Fin 4 → SimplexCategory} (h : K = L),
      Function.Bijective ((X.map (eqToHom h).op).app (op ⦋0⦌)) := by
    intro K L h
    subst h
    have h' : X.map (eqToHom (rfl : K = K)).op = 𝟙 _ := by
      rw [eqToHom_refl, op_id, X.map_id]
    rw [h']
    exact Function.bijective_id
  exact key (loopIndex_zeroIndex 4)

/-- A map of 4-uple simplicial spaces commutes with the rewriting of the multi-index of the
4-morphisms. -/
theorem loopCell_naturality {X Y : NUpleSimplicialSpace.{u} 4} (φ : X ⟶ Y)
    (p : (X.obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    loopCell (X := Y) ((φ.app (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))).app (op ⦋0⦌) p) =
      (φ.app (op (loopIndex 4 (zeroIndex 0)))).app (op ⦋0⦌) (loopCell (X := X) p) :=
  congrFun (congrArg (fun t => t.app (op ⦋0⦌))
    (φ.naturality (eqToHom (loopIndex_zeroIndex 4)).op)).symm p

/-- The image in `F⟨2⟩` of a cell of the unit part, as is a pair of empty manifolds, is a pair of
closed cells. -/
theorem isClosedPair_unitHom (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    (d : ((F.obj (0 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    IsClosedPair F (((F.map (SegalGamma.unitHom (2 : ℕ))).app
      (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))).app (op ⦋0⦌) d) := by
  refine ⟨loopCell (X := F.obj (0 : ℕ)) d, ?_⟩
  rw [loopCell_naturality]
  exact HaveSameFaces.refl 4 _ _ _

end LoopCell

/-! ### Values that are arrows between identities -/

section CellValue

variable {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
  {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} {g : EndTwo A f} {h : EndThree A g}

/-- Unit cells at two objects of `A⟨0⟩`: the two objects have the same image in `A⟨1⟩`. -/
theorem IsUnitCellsAt.gammaBase_eq {e e' : (A.obj (0 : ℕ)).Obj} (hp : IsUnitCellsAt A e x f g h)
    (hp' : IsUnitCellsAt A e' x f g h) : gammaBase A e (1 : ℕ) = gammaBase A e' (1 : ℕ) :=
  hp.1.symm.trans hp'.1

/-- Between cells that are not unit cells at any object of the unit part no arrow is a value:
only an endomorphism of the unit is the value of a closed cell. -/
theorem not_isCellValue_of_forall_not_isUnitCellsAt
    (hx : ∀ e : (A.obj (0 : ℕ)).Obj, ¬ IsUnitCellsAt A e x f g h)
    (y : EndFour A h) :
    ¬ IsCellValue Z p x f g h y :=
  fun ⟨e, hp, _⟩ => hx e hp

/-- Over the object `1` of the `Γ`-object of the natural numbers, constant in the multi-index,
which is not the image of an object of the unit part, no arrow `y` between any cells `f`, `g`,
`h` is a value of a map `W` at a 4-morphism `q`. -/
theorem not_isCellValue_gammaConst_ofElement_one {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (W : (symmMonoidalFun G ((gammaConst 4).obj (AddCommMonCat.of ℕ))).Obj)
    (q : ((G.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (f : EndOne ((gammaConst 4).obj (AddCommMonCat.of ℕ)) (gammaConst.ofElement 4 _ (1 : ℕ)))
    (g : EndTwo _ f) (h : EndThree _ g) (y : EndFour _ h) :
    ¬ IsCellValue W q (gammaConst.ofElement 4 _ (1 : ℕ)) f g h y :=
  not_isCellValue_of_forall_not_isUnitCellsAt W q
    (fun e => not_isUnitCellsAt_gammaConst_ofElement_one e f g h) y

variable {Z p} in
/-- A 4-morphism with a value between unit cells is closed: it has the faces of the unit cell
under it. -/
theorem IsCellValue.hasUnitFaces {y : EndFour A h}
    (hy : IsCellValue Z p x f g h y) :
    closedCells.HasUnitFaces (n := 0) 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p) :=
  hy.choose_spec.choose_spec.1

variable {Z p} in
/-- The value at a 4-morphism is unique up to paths: for a target with Kan levels and weakly
contractible levels of `A⟨0⟩`, two arrows between unit cells that are values of `Z` at `p` lie
in one path component of the space of arrows from `h` to `h`. -/
theorem IsCellValue.π₀_mk_eq (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    {y y' : EndFour A h}
    (hy : IsCellValue Z p x f g h y) (hy' : IsCellValue Z p x f g h y') :
    SSet.π₀.mk y = SSet.π₀.mk y' :=
  by
  obtain ⟨e, hp, hy⟩ := hy
  obtain ⟨e', hp', hy'⟩ := hy'
  obtain rfl : e' = e := gammaBase_injective A (hp'.1.symm.trans hp.1)
  exact (π₀_mk_loopOfEq_eq_iff hp y y').1
    (symmMonoidalFun.IsLoopValue.π₀_mk_eq (k := 4) kA cA hy hy')

/-- The value at a closed 4-morphism exists: let `A` have Kan levels and weakly contractible levels
of `A⟨0⟩`, let the
cells be unit cells and let `p` have the faces of the unit cell under it. Then some arrow from `h`
to `h` is the value of `Z` at `p`. -/
theorem exists_isCellValue (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    {e : (A.obj (0 : ℕ)).Obj} (hp : IsUnitCellsAt A e x f g h)
    (hF : closedCells.HasUnitFaces (n := 0) 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p)) :
    ∃ y : EndFour A h,
      IsCellValue Z p x f g h y := by
  obtain ⟨ℓ, hℓ⟩ := symmMonoidalFun.exists_isLoopValue (k := 4) Z _ kA cA e hF
  obtain ⟨y, rfl⟩ := (loopOfEq_bijective hp).2 ℓ
  exact ⟨y, e, hp, hℓ⟩

/-- No arrow between unit cells is the value at a 4-morphism that is not closed. -/
theorem not_isCellValue_of_not_hasUnitFaces
    (hF : ¬ closedCells.HasUnitFaces (n := 0) 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p))
    (y : EndFour A h) :
    ¬ IsCellValue Z p x f g h y :=
  fun hy => hF hy.hasUnitFaces

/-- An arrow from `h` to `h` between the unit cells at an object is the value of `Z` at `p`
exactly when the 4-fold loop that it is, is the value of `Z` at `p`. -/
theorem isCellValue_iff_isLoopValue {e : (A.obj (0 : ℕ)).Obj}
    (hp : IsUnitCellsAt A e x f g h) (y : EndFour A h) :
    IsCellValue Z p x f g h y ↔
      symmMonoidalFun.IsLoopValue 4 (n := 0) Z (loopCell (X := F.obj (1 : ℕ)) p) e
        (loopOfEq A e x f g h hp y) := by
  refine ⟨fun ⟨e', hp', hℓ⟩ => ?_, fun hℓ => ⟨e, hp, hℓ⟩⟩
  obtain rfl : e' = e := gammaBase_injective A (hp'.1.symm.trans hp.1)
  exact hℓ

/-- When the cells are unit cells: if some 4-fold loop at the unit is
the value of `Z` at `p` and some 4-fold loop is not, then some arrow from `h` to `h` is the value of
`Z` at `p` and some arrow is not. -/
theorem exists_isCellValue_and_not_isCellValue
    {e : (A.obj (0 : ℕ)).Obj} (hp : IsUnitCellsAt A e x f g h) {ℓ ℓ' : UnitLoop 4 (n := 0) A e}
    (hℓ : symmMonoidalFun.IsLoopValue 4 (n := 0) Z (loopCell (X := F.obj (1 : ℕ)) p) e ℓ)
    (hℓ' : ¬ symmMonoidalFun.IsLoopValue 4 (n := 0) Z (loopCell (X := F.obj (1 : ℕ)) p) e ℓ') :
    ∃ y y' : EndFour A h, IsCellValue Z p x f g h y ∧ ¬ IsCellValue Z p x f g h y' := by
  obtain ⟨y, rfl⟩ := (loopOfEq_bijective hp).2 ℓ
  obtain ⟨y', rfl⟩ := (loopOfEq_bijective hp).2 ℓ'
  exact ⟨y, y', (isCellValue_iff_isLoopValue Z p hp y).2 hℓ,
    fun H => hℓ' ((isCellValue_iff_isLoopValue Z p hp y').1 H)⟩

end CellValue

/-! ### The bar construction: a 4-category whose 4-morphisms are the elements of a monoid -/

section Bar

/-- Every element of a commutative monoid `M` is the scalar of a 4-morphism of its 4-fold bar
construction, the 4-category with one object, one morphism in the dimensions one to three and
the elements of `M` as 4-morphisms. -/
theorem exists_closedScalar_ofCell_loopCell_eq (M : Type u) [AddCommMonoid M] (a : M) :
    ∃ p : ((((barGamma (0 + 4)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj
        (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌,
      barGamma.closedScalar 4 M (closedCells.ofCell 4
        ((barGamma (0 + 4)).obj (AddCommMonCat.of M)) (zeroIndex 0) (loopCell p)
        (barGamma.hasUnitFaces 4 M _)) = a := by
  obtain ⟨p', hp'⟩ := barGamma.exists_closedScalar_ofCell_eq 4 M a
  obtain ⟨p, rfl⟩ := (loopCell_bijective _).2 p'
  exact ⟨p, hp'⟩

/-- For the map that the doubling of the natural numbers induces on their 4-fold bar construction
`B`, and the unit cells at an object: every 4-morphism has an arrow between these cells as its
value, and some arrow between them is not its value. -/
theorem exists_isCellValue_and_not_isCellValue_of_eq_barGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ)) {Z : (symmMonoidalFun B B).Obj}
    (hZ : HEq Z (symmMonoidalFun.ofNatTrans ((barGamma (0 + 4)).map
      (AddCommMonCat.ofHom (nsmulAddMonoidHom (α := ℕ) 2)))))
    {e : (B.obj (0 : ℕ)).Obj} {x} {f} {g} {h} (hp : IsUnitCellsAt B e x f g h)
    (p : ((B.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    ∃ y y', IsCellValue Z p x f g h y ∧ ¬ IsCellValue Z p x f g h y' := by
  subst hB
  obtain rfl := eq_of_heq hZ
  exact (barGamma.exists_closedScalar_ofLoop_eq 4 ℕ e _).elim fun ℓ hℓ =>
    (barGamma.exists_closedScalar_ofLoop_eq 4 ℕ e (_ + 1)).elim fun ℓ' hℓ' =>
      @exists_isCellValue_and_not_isCellValue _ _ _ p _ _ _ _
        e hp ℓ ℓ'
        ((barGamma.isLoopValue_iff 4 (nsmulAddMonoidHom (α := ℕ) 2) _ e ℓ).2 hℓ)
        fun H => Nat.succ_ne_self _ (hℓ'.symm.trans
          ((barGamma.isLoopValue_iff 4 (nsmulAddMonoidHom (α := ℕ) 2) _ e ℓ').1 H))

/-- The scalar of a 4-morphism `p` of the 4-fold bar construction `B` of the natural numbers:
the natural number that is the scalar of the closed cell on `p`. -/
noncomputable def _root_.PrTensor.barCellScalar {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ))
    (p : ((B.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) : ℕ := by
  subst hB
  exact barGamma.closedScalar 4 ℕ (closedCells.ofCell 4 _ (zeroIndex 0) (loopCell p)
    (barGamma.hasUnitFaces 4 ℕ _))

/-- The scalar of an arrow `y` between cells of the 4-fold bar construction `B` of the natural
numbers that are the unit cells at an object: the natural number that is the scalar of the closed
cell of the 4-fold loop that `y` is. -/
noncomputable def _root_.PrTensor.barArrowScalar {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ))
    {e : (B.obj (0 : ℕ)).Obj} {x} {f} {g} {h} (hp : IsUnitCellsAt B e x f g h)
    (y : EndFour B h) : ℕ := by
  subst hB
  exact barGamma.closedScalar 4 ℕ (objMap (closedCells.ofLoop 4 _ e)
    (loopOfEq _ e x f g h hp y))

/-- Every natural number is the scalar of a 4-morphism of the 4-fold bar construction. -/
theorem barCellScalar_surjective {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ)) :
    Function.Surjective (barCellScalar hB) := by
  subst hB
  exact fun a => exists_closedScalar_ofCell_loopCell_eq ℕ a

/-- Every natural number is the scalar of an arrow between unit cells. -/
theorem barArrowScalar_surjective {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ))
    {e : (B.obj (0 : ℕ)).Obj} {x} {f} {g} {h} (hp : IsUnitCellsAt B e x f g h) :
    Function.Surjective (barArrowScalar hB hp) := by
  subst hB
  intro a
  obtain ⟨ℓ, hℓ⟩ := barGamma.exists_closedScalar_ofLoop_eq 4 ℕ e a
  obtain ⟨y, rfl⟩ := (loopOfEq_bijective hp).2 ℓ
  exact ⟨y, hℓ⟩

/-- For the map that the doubling of the natural numbers induces on their 4-fold bar construction
`B`, and the unit cells at an object: an arrow `y` between these cells is the value at a 4-morphism
`p` if and only if the scalar of `y` is twice the scalar of `p`. -/
theorem isCellValue_iff_barArrowScalar_eq
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ)) {Z : (symmMonoidalFun B B).Obj}
    (hZ : HEq Z (symmMonoidalFun.ofNatTrans ((barGamma (0 + 4)).map
      (AddCommMonCat.ofHom (nsmulAddMonoidHom (α := ℕ) 2)))))
    {e : (B.obj (0 : ℕ)).Obj} {x} {f} {g} {h} (hp : IsUnitCellsAt B e x f g h)
    (p : ((B.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (y : EndFour B h) :
    IsCellValue Z p x f g h y ↔ barArrowScalar hB hp y = 2 * barCellScalar hB p := by
  subst hB
  obtain rfl := eq_of_heq hZ
  exact (@isCellValue_iff_isLoopValue _ _ _ p _ _ _ _
    e hp y).trans (barGamma.isLoopValue_iff 4 (nsmulAddMonoidHom (α := ℕ) 2) _ e _)

/-- For the doubling of the natural numbers the value depends on the 4-morphism: some arrow
between the unit cells is the value at one 4-morphism of the bar construction and is not the
value at another, as two manifolds may have different invariants. -/
theorem exists_isCellValue_ne_of_eq_barGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ)) {Z : (symmMonoidalFun B B).Obj}
    (hZ : HEq Z (symmMonoidalFun.ofNatTrans ((barGamma (0 + 4)).map
      (AddCommMonCat.ofHom (nsmulAddMonoidHom (α := ℕ) 2)))))
    {e : (B.obj (0 : ℕ)).Obj} {x} {f} {g} {h} (hp : IsUnitCellsAt B e x f g h) :
    ∃ p q y, IsCellValue Z p x f g h y ∧ ¬ IsCellValue Z q x f g h y := by
  obtain ⟨p, hp₀⟩ := barCellScalar_surjective hB 0
  obtain ⟨q, hq⟩ := barCellScalar_surjective hB 1
  obtain ⟨y, hy⟩ := barArrowScalar_surjective hB hp 0
  refine ⟨p, q, y, (isCellValue_iff_barArrowScalar_eq hB hZ hp p y).2 ?_, fun H => ?_⟩
  · rw [hy, hp₀]
  · have h₂ := (isCellValue_iff_barArrowScalar_eq hB hZ hp q y).1 H
    rw [hy, hq] at h₂
    exact absurd h₂ (by norm_num)

/-- The first factor of a 4-morphism `c` of `A⟨2⟩`: its image in `A⟨1⟩` under the first Segal
morphism `⟨2⟩ ⟶ ⟨1⟩`. -/
abbrev _root_.PrTensor.firstFactorCell (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    (c : ((A.obj (2 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    ((A.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌ :=
  ((A.map (SegalGamma.segalMorphism 2 0)).app _).app _ c

/-- The second factor of a 4-morphism `c` of `A⟨2⟩`: its image in `A⟨1⟩` under the second
Segal morphism `⟨2⟩ ⟶ ⟨1⟩`. -/
abbrev _root_.PrTensor.secondFactorCell (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    (c : ((A.obj (2 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    ((A.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌ :=
  ((A.map (SegalGamma.segalMorphism 2 1)).app _).app _ c

/-- The product of the two factors of a 4-morphism `c` of `A⟨2⟩`: its image in `A⟨1⟩` under
the fold map `⟨2⟩ ⟶ ⟨1⟩`, the map that induces the monoidal product of a `Γ`-object. -/
abbrev _root_.PrTensor.productCell (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    (c : ((A.obj (2 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    ((A.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌ :=
  ((A.map SegalGamma.fold).app _).app _ c

/-- In the 4-fold bar construction `B` of the natural numbers the scalar of the product of the
two factors of a 4-morphism of `B⟨2⟩` is the sum of the scalars of the factors. -/
theorem barCellScalar_productCell {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ))
    (c : ((B.obj (2 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    barCellScalar hB (productCell B c) =
      barCellScalar hB (firstFactorCell B c) + barCellScalar hB (secondFactorCell B c) := by
  subst hB
  exact ((barGamma.closedScalar_ofCell_congr 4 ℕ (loopCell_naturality _ c)).trans
    (barGamma.closedScalar_ofCell_map_fold 4 ℕ (loopCell c))).trans
    (congrArg₂ (· + ·) (barGamma.closedScalar_ofCell_congr 4 ℕ (loopCell_naturality _ c)).symm
      (barGamma.closedScalar_ofCell_congr 4 ℕ (loopCell_naturality _ c)).symm)

/-- The value is multiplicative in the model. For the map that the doubling of the natural numbers
induces on their 4-fold bar construction `B`, and the unit cells at an object, let `y₁` and `y₂` be
the values at the two factors of a 4-morphism `c` of `B⟨2⟩`. Then an arrow `y` is the value at the
product of the factors if and only if the scalar of `y` is the sum of the scalars of `y₁` and `y₂`:
the scalars are natural numbers here, and their product is the sum. -/
theorem isCellValue_productCell_iff_of_eq_barGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)}
    (hB : B = (barGamma (0 + 4)).obj (AddCommMonCat.of ℕ)) {Z : (symmMonoidalFun B B).Obj}
    (hZ : HEq Z (symmMonoidalFun.ofNatTrans ((barGamma (0 + 4)).map
      (AddCommMonCat.ofHom (nsmulAddMonoidHom (α := ℕ) 2)))))
    {e : (B.obj (0 : ℕ)).Obj} {x} {f} {g} {h} (hp : IsUnitCellsAt B e x f g h)
    (c : ((B.obj (2 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    {y₁ y₂ : EndFour B h} (h₁ : IsCellValue Z (firstFactorCell B c) x f g h y₁)
    (h₂ : IsCellValue Z (secondFactorCell B c) x f g h y₂) (y : EndFour B h) :
    IsCellValue Z (productCell B c) x f g h y ↔
      barArrowScalar hB hp y = barArrowScalar hB hp y₁ + barArrowScalar hB hp y₂ := by
  rw [isCellValue_iff_barArrowScalar_eq hB hZ hp, barCellScalar_productCell hB c,
    (isCellValue_iff_barArrowScalar_eq hB hZ hp _ _).1 h₁,
    (isCellValue_iff_barArrowScalar_eq hB hZ hp _ _).1 h₂, mul_add]

end Bar

/-! ### The scalars of a presentation that is strict at the unit -/

section StrictAtUnit

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}

/-- The presentation `P` is strict at the unit at the object `e` of `A⟨0⟩`: the cells that it
assigns to the unit object, to its identity 1-morphism, to the identity 2-morphism of that and to
the identity 3-morphism of this one are the image of `e` and its iterated identity arrows. -/
abbrev IsStrictAt (P : BrTensPresentation S A) (e : (A.obj (0 : ℕ)).Obj) : Prop :=
  IsUnitCellsAt A e (P.obj (unitObj S)) (P.one (unitOne S)) (P.two (unitTwo S))
    (P.three (unitThree S))

/-- The scalar `z` as a 4-fold loop of `A⟨1⟩` at the image of `e`, for a presentation that is strict
at the unit at `e`: the 4-morphism that `P` assigns to `z` times the identity transformation of the
identity functor of the category of vector spaces. -/
noncomputable def scalarLoop (P : BrTensPresentation S A) {e : (A.obj (0 : ℕ)).Obj}
    (h : IsStrictAt P e) (z : k) : UnitLoop 4 (n := 0) A e :=
  loopOfEq A e _ _ _ _ h
    (P.four (f := unitThree S) (g := unitThree S) (unitFour k z))

/-- The scalar `z` as a closed cell of dimension 4 of `A`, for a presentation that is strict at the
unit at `e`. -/
noncomputable def scalarCell (P : BrTensPresentation S A) {e : (A.obj (0 : ℕ)).Obj}
    (h : IsStrictAt P e) (z : k) : (closedCells (n := 0) 4 A).Obj :=
  objMap (closedCells.ofLoop 4 A e) (scalarLoop P h z)

/-- A presentation sends the product of two scalars to a composite of the 4-morphisms that it
assigns to them: the scalars multiply as the 4-endomorphisms of the identities of the unit
compose. -/
theorem isCompositeArrow_four_unitFour (P : BrTensPresentation S A) (z z' : k) :
    IsCompositeArrow _ (P.four (f := unitThree S) (g := unitThree S) (unitFour k z))
      (P.four (f := unitThree S) (g := unitThree S) (unitFour k z'))
      (P.four (f := unitThree S) (g := unitThree S) (unitFour k (z * z'))) := by
  have h₁ := P.four_comp (f := unitThree S) (g := unitThree S) (h := unitThree S)
    (unitFour k z) (unitFour k z')
  rw [← unitFour_mul] at h₁
  exact h₁

variable (P : BrTensPresentation S A) {e : (A.obj (0 : ℕ)).Obj} (h : IsStrictAt P e)

/-- For a presentation that is strict at the unit, distinct scalars give 4-fold loops at the unit in
distinct path components. -/
theorem eq_of_π₀_mk_scalarLoop_eq {z z' : k}
    (hz : SSet.π₀.mk (scalarLoop P h z) = SSet.π₀.mk (scalarLoop P h z')) : z = z' :=
  unitFour_injective
    (P.four_injective (f := unitThree S) (g := unitThree S) _ _
      ((π₀_mk_loopOfEq_eq_iff h _ _).1 hz))

/-- For a presentation that is strict at the unit, every 4-fold loop at the unit lies in the path
component of the loop of exactly one scalar: the 4-dimensional endomorphisms of the unit are the
scalars. -/
theorem existsUnique_π₀_mk_scalarLoop_eq
    (x : UnitLoop 4 (n := 0) A e) :
    ∃! z : k, SSet.π₀.mk (scalarLoop P h z) = SSet.π₀.mk x := by
  obtain ⟨y, rfl⟩ := (loopOfEq_bijective h).2 x
  obtain ⟨η, hη⟩ := P.four_surjective (f := unitThree S) (g := unitThree S) y
  obtain ⟨z, rfl⟩ := exists_unitFour_eq η
  exact ⟨z, (π₀_mk_loopOfEq_eq_iff h _ _).2 hη,
    fun z' hz' => eq_of_π₀_mk_scalarLoop_eq P h
      (hz'.trans ((π₀_mk_loopOfEq_eq_iff h _ _).2 hη).symm)⟩

/-- For a presentation that is strict at the unit, the loop of the scalar `1` lies in the path
component of the iterated identity of the unit. -/
theorem π₀_mk_scalarLoop_one :
    SSet.π₀.mk (scalarLoop P h 1) = SSet.π₀.mk (unitLoopBase 4 (n := 0) A e) := by
  have h₁ := P.four_id (unitThree S)
  have h₂ : unitFour k 1 = 𝟙 (unitThree S).1 := unitFour_one
  rw [← h₂] at h₁
  exact ((π₀_mk_loopOfEq_eq_iff h _ _).2 h₁).trans
    (congrArg SSet.π₀.mk (loopOfEq_idHom_eq_base h))

/-- Eckmann–Hilton for the scalars: a loop `t` of `A⟨2⟩` at the unit whose two factors are the
loops of `z` and `z'`, up to paths, has the loop of `z * z'` as its product. -/
theorem π₀_mk_factorLoop_fold_eq
    (t : GammaLoop 4 (n := 0) A e (2 : ℕ)) {z z' : k}
    (h₁ : SSet.π₀.mk (factorLoop A e (SegalGamma.segalMorphism 2 0) t) =
      SSet.π₀.mk (scalarLoop P h z))
    (h₂ : SSet.π₀.mk (factorLoop A e (SegalGamma.segalMorphism 2 1) t) =
      SSet.π₀.mk (scalarLoop P h z')) :
    SSet.π₀.mk (factorLoop A e SegalGamma.fold t) = SSet.π₀.mk (scalarLoop P h (z * z')) := by
  exact (P.symmetricMonoidal.fourLoop_pair_and_fold e (sigma_base_three_eq h)).2 t _ _ _ _ _ _
    (loopOfEq_heq h _) (loopOfEq_heq h _) (loopOfEq_heq h _) (isCompositeArrow_four_unitFour P z z')
    h₁ h₂

variable (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
  (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))

include kA cA in
/-- For a presentation, strict at the unit, of a functor with Kan levels and weakly contractible
levels of `A⟨0⟩`, the scalars correspond bijectively to the path components of the closed cells of
dimension 4: the closed cells of dimension 4 of a presented functor are the scalars. -/
theorem bijective_π₀_mk_scalarCell :
    Function.Bijective fun z : k => SSet.π₀.mk (scalarCell P h z) := by
  have hb := closedCells.bijective_mapπ₀_ofLoop 4 (n := 0) A e kA cA (op (zeroIndex 0))
  refine ⟨fun z z' hz => ?_, fun a => ?_⟩
  · refine eq_of_π₀_mk_scalarLoop_eq P h (hb.1 ?_)
    exact ((SSet.mapπ₀_mk _ _).trans hz).trans (SSet.mapπ₀_mk _ _).symm
  · obtain ⟨b, rfl⟩ := hb.2 a
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨z, hz, -⟩ := existsUnique_π₀_mk_scalarLoop_eq P h x
    exact ⟨z, (SSet.mapπ₀_mk _ _).symm.trans
      (congrArg (SSet.mapπ₀ ((closedCells.ofLoop 4 (n := 0) A e).app (op (zeroIndex 0)))) hz)⟩

include kA cA in
/-- For a presentation, strict at the unit, of a functor with Kan levels and weakly contractible
levels of `A⟨0⟩`, distinct scalars give closed cells in distinct path components. -/
theorem eq_of_π₀_mk_scalarCell_eq {z z' : k}
    (hz : SSet.π₀.mk (scalarCell P h z) = SSet.π₀.mk (scalarCell P h z')) : z = z' :=
  (bijective_π₀_mk_scalarCell P h kA cA).1 hz

include kA cA in
/-- For a presentation, strict at the unit, of a functor with Kan levels and weakly contractible
levels of `A⟨0⟩`, every closed cell of dimension 4 lies in the path component of the closed cell of
exactly one scalar. -/
theorem existsUnique_π₀_mk_scalarCell_eq (ω : (closedCells (n := 0) 4 A).Obj) :
    ∃! z : k, SSet.π₀.mk (scalarCell P h z) = SSet.π₀.mk ω :=
  (bijective_π₀_mk_scalarCell P h kA cA).existsUnique (SSet.π₀.mk ω)

end StrictAtUnit

end BrTensPresentation.IsScalarValue

/-! ### Scalar values -/

namespace BrTensPresentation

open IsScalarValue

section Value

variable {S : SubBrTens k} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
  (P : BrTensPresentation S A) (hP : BrTensPresentation.IsStrictAtUnit P)
  (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)

variable {P hP Z p} in
/-- A 4-morphism at which a field theory has a scalar value is closed: it has the faces of
the unit cell under it. -/
theorem IsScalarValue.hasUnitFaces {z : k} (hz : BrTensPresentation.IsScalarValue P hP Z p z) :
    closedCells.HasUnitFaces (n := 0) 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p) :=
  IsCellValue.hasUnitFaces hz

variable {P hP Z p} in
/-- If the value at `p` is the scalar `z`, then for every object at which the presentation is strict
at the unit, the value of `Z` at the closed cell on `p` is the closed cell of `z`. -/
theorem IsScalarValue.isClosedValue {z : k} (hz : BrTensPresentation.IsScalarValue P hP Z p z)
    {e : (A.obj (0 : ℕ)).Obj} (h : IsStrictAt P e)
    (hF : closedCells.HasUnitFaces (n := 0) 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p)) :
    symmMonoidalFun.IsClosedValue 4 Z
      (closedCells.ofCell 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p) hF)
      (scalarCell P h z) :=
  ((isCellValue_iff_isLoopValue Z p h _).1 hz).2

/-- The scalar value is the value of the field theory at the object at which the presentation
is strict at the unit, and nothing else: the value at `p` is the scalar `z` exactly when for
every such object `e` the 4-fold loop of `z` at the image of `e` is the value of `Z` at `p`. -/
theorem isScalarValue_iff_forall_isLoopValue (z : k) :
    BrTensPresentation.IsScalarValue P hP Z p z ↔
      ∀ (e : (A.obj (0 : ℕ)).Obj) (h : IsStrictAt P e),
        symmMonoidalFun.IsLoopValue 4 (n := 0) Z (loopCell (X := F.obj (1 : ℕ)) p) e
          (scalarLoop P h z) :=
  ⟨fun hz _ h => (isCellValue_iff_isLoopValue Z p h _).1 hz,
    fun H => hP.elim fun e h => ⟨e, h, H e h⟩⟩

/-- No value is a scalar at a 4-morphism that is not closed. -/
theorem not_isScalarValue_of_not_hasUnitFaces
    (hF : ¬ closedCells.HasUnitFaces (n := 0) 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p))
    (z : k) : ¬ BrTensPresentation.IsScalarValue P hP Z p z :=
  fun hz => hF hz.hasUnitFaces

/-- For a presentation that is strict at the unit, every field theory has the scalar `1` as its
value at the 4-morphisms of its source that come from the unit part `F⟨0⟩`, as the invariant of the
empty manifold is `1`. -/
theorem isScalarValue_unitHom_one
    (u : ((F.obj (0 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    BrTensPresentation.IsScalarValue P hP Z
      (((F.map (SegalGamma.unitHom (1 : ℕ))).app
        (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))).app (op ⦋0⦌) u) 1 := by
  obtain ⟨e', h'⟩ := id hP
  refine ⟨e', h', ?_⟩
  have h₁ := symmMonoidalFun.isLoopValue_unitHom_base (k := 4) Z
    (fun M => P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero M)
    (loopCell (X := F.obj (0 : ℕ)) u) e'
  rw [← loopCell_naturality] at h₁
  exact (symmMonoidalFun.isLoopValue_congr (k := 4) Z _ (π₀_mk_scalarLoop_one P h')).2 h₁

variable {P hP Z p} in
/-- The scalar value is unique: the value of `Z` at a 4-morphism is at most one scalar. The levels
of a presented functor are Kan complexes and its unit part is weakly contractible, as its values
are complete 4-fold Segal spaces and it is symmetric monoidal. -/
theorem IsScalarValue.unique {z z' : k} (hz : BrTensPresentation.IsScalarValue P hP Z p z)
    (hz' : BrTensPresentation.IsScalarValue P hP Z p z') : z = z' :=
  unitFour_injective
    (P.four_injective (f := unitThree S) (g := unitThree S) _ _
      (IsCellValue.π₀_mk_eq (fun m M => (P.complete_values m).2.1 M.unop)
        (fun M => P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero M) hz hz'))

/-- The invariant of the empty manifold is `1` and no other scalar: the value of a field theory
at a 4-morphism of its source that comes from the unit part `F⟨0⟩` is the scalar `z` exactly
when `z = 1`. -/
theorem isScalarValue_unitHom_iff
    (u : ((F.obj (0 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) (z : k) :
    BrTensPresentation.IsScalarValue P hP Z
        (((F.map (SegalGamma.unitHom (1 : ℕ))).app
          (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))).app (op ⦋0⦌) u) z ↔
      z = 1 :=
  ⟨fun hz => hz.unique (isScalarValue_unitHom_one P hP Z u),
    fun hz => hz ▸ isScalarValue_unitHom_one P hP Z u⟩

/-- A presentation is strict at the unit at one object of `A⟨0⟩` only: the morphism `⟨0⟩ ⟶ ⟨1⟩`
has a left inverse, so that an object of `A⟨0⟩` is determined by its image in `A⟨1⟩`. So asking
the value at every object at which the presentation is strict adds nothing. -/
theorem isStrictAt_unique {e e' : (A.obj (0 : ℕ)).Obj} (h : IsStrictAt P e)
    (h' : IsStrictAt P e') : e = e' :=
  gammaBase_injective A (h.1.symm.trans h'.1)

variable {P hP Z p} in
/-- The scalar value is read at the one object at which the presentation is strict. -/
theorem isScalarValue_iff_isLoopValue {e : (A.obj (0 : ℕ)).Obj} (h : IsStrictAt P e) (z : k) :
    BrTensPresentation.IsScalarValue P hP Z p z ↔
      symmMonoidalFun.IsLoopValue 4 (n := 0) Z (loopCell (X := F.obj (1 : ℕ)) p) e
        (scalarLoop P h z) :=
  isCellValue_iff_isLoopValue Z p h _

/-- The scalar value exists and is unique at a closed 4-morphism: if `p` has the faces of the unit
cell under it, then the value of `Z` at `p` is exactly one scalar. -/
theorem existsUnique_isScalarValue
    (hF : closedCells.HasUnitFaces (n := 0) 4 F (zeroIndex 0) (loopCell (X := F.obj (1 : ℕ)) p)) :
    ∃! z : k, BrTensPresentation.IsScalarValue P hP Z p z := by
  obtain ⟨e, h⟩ := hP
  obtain ⟨y, hy⟩ := exists_isCellValue Z p (fun m M => (P.complete_values m).2.1 M.unop)
    (fun M => P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero M) h hF
  obtain ⟨η, hη⟩ := P.four_surjective (f := unitThree S) (g := unitThree S) y
  obtain ⟨z, rfl⟩ := exists_unitFour_eq η
  have key : BrTensPresentation.IsScalarValue P ⟨e, h⟩ Z p z := ⟨e, h,
    (symmMonoidalFun.isLoopValue_congr (k := 4) Z _
      ((π₀_mk_loopOfEq_eq_iff h _ _).2 hη)).2 ((isCellValue_iff_isLoopValue Z p h y).1 hy)⟩
  exact ⟨z, key, fun z' hz' => hz'.unique key⟩

/-- The product of closed manifolds is multiplicative: let `c` be a 4-morphism of `F⟨2⟩` with the
faces of the image of a cell `d` of the unit part, as is a pair of closed manifolds, let `Z` have
the values `z₁` and `z₂` at its two factors. Then its value at their product, the image under the
fold map that gives the monoidal product, is `z₁ * z₂` and no other scalar. -/
theorem isScalarValue_productCell_iff
    (c : ((F.obj (2 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (hc : IsClosedPair F c) {z₁ z₂ : k}
    (h₁ : BrTensPresentation.IsScalarValue P hP Z (firstFactorCell F c) z₁)
    (h₂ : BrTensPresentation.IsScalarValue P hP Z (secondFactorCell F c) z₂) (z : k) :
    BrTensPresentation.IsScalarValue P hP Z (productCell F c) z ↔ z = z₁ * z₂ := by
  have key : BrTensPresentation.IsScalarValue P hP Z (productCell F c) (z₁ * z₂) := by
    have hS : BrTensPresentation.IsStrictAtUnit P := hP
    obtain ⟨e, h⟩ := hS
    have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) :=
      fun m M => (P.complete_values m).2.1 M.unop
    have cA := fun M => P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero M
    obtain ⟨d, hd⟩ := hc
    obtain ⟨t, ht⟩ := symmMonoidalFun.exists_forall_isLoopValue_map (k := 4) Z kA cA e
      (loopCell (X := F.obj (2 : ℕ)) c) d hd
    have hv : ∀ f, symmMonoidalFun.IsLoopValue 4 (n := 0) Z
        (loopCell (X := F.obj (1 : ℕ)) (((F.map f).app _).app _ c)) e (factorLoop A e f t) :=
      fun f => (loopCell_naturality (F.map f) c).symm ▸ ht f
    have e₁ := symmMonoidalFun.IsLoopValue.π₀_mk_eq (k := 4) kA cA (hv _) ((isScalarValue_iff_isLoopValue h _).1 h₁)
    have e₂ := symmMonoidalFun.IsLoopValue.π₀_mk_eq (k := 4) kA cA (hv _) ((isScalarValue_iff_isLoopValue h _).1 h₂)
    exact (isScalarValue_iff_isLoopValue h _).2 ((symmMonoidalFun.isLoopValue_congr (k := 4) Z _
      (π₀_mk_factorLoop_fold_eq P h t e₁ e₂)).1 (hv _))
  exact ⟨fun hz => hz.unique key, fun hz => hz ▸ key⟩

end Value

/-! ### Closed oriented 4-manifolds -/

section Bordism

open scoped Manifold ContDiff

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 4) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle 4 E).TotalSpace}
  {p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 4) M] {o : Manifold.Orientation (𝓡∂ 4) M}

/-- A closed oriented 4-manifold is a closed 4-morphism of the bordism category: it has the
faces of the unit cell under it, the empty bordism. -/
theorem hasUnitFaces_loopCell_of_isClosedOrientedManifold
    (hM : HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    closedCells.HasUnitFaces (n := 0) 4
      (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 0)
      (loopCell (X := (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)) p) :=
  hM.haveSameFaces (SegalGamma.zeroHom (1 : ℕ))

/-- Every field theory on the bordisms with an orientation has exactly one scalar as its value at
every closed oriented 4-manifold: asking the 4-morphism to be closed on the nose leaves out no
closed manifold. -/
theorem existsUnique_isScalarValue_of_isClosedOrientedManifold {k : Type} [Field k]
    {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (P : BrTensPresentation S A) (hP : BrTensPresentation.IsStrictAtUnit P)
    (Z : (symmMonoidalFun (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj)
    (hM : HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    ∃! z : k, BrTensPresentation.IsScalarValue P hP Z p z :=
  existsUnique_isScalarValue P hP Z p (hasUnitFaces_loopCell_of_isClosedOrientedManifold hM)

end Bordism

/-! ### Presentations that are strict at the unit -/

section StrictPresentation

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
  (P : BrTensPresentation S A)

variable {P} in
/-- A presentation that is strict at the unit takes the unit object, the category of vector spaces,
to the image in `A⟨1⟩` of an object of the unit part `A⟨0⟩`. -/
theorem IsStrictAtUnit.exists_obj_eq_gammaBase (hP : BrTensPresentation.IsStrictAtUnit P) :
    ∃ e : (A.obj (0 : ℕ)).Obj, P.obj (unitObj S) = gammaBase A e (1 : ℕ) :=
  hP.imp fun _ h => h.1

variable {P} in
/-- A presentation that is strict at the unit takes the identity 1-morphism of the unit object, the
regular central algebra of the category of vector spaces, to the identity arrow itself, not only to
an arrow equivalent to it. -/
theorem IsStrictAtUnit.one_eq_idHom (hP : BrTensPresentation.IsStrictAtUnit P) :
    P.one (unitOne S) = (A.obj (1 : ℕ)).idHom (P.obj (unitObj S)) :=
  hP.elim fun _ h => h.2.1

variable {P} in
/-- A presentation that is strict at the unit takes the identity 2-morphism of the identity
1-morphism of the unit object to the identity arrow of the arrow of that 1-morphism. -/
theorem IsStrictAtUnit.two_eq_idHom (hP : BrTensPresentation.IsStrictAtUnit P) :
    P.two (unitTwo S) =
      ((A.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))).idHom
        (P.one (unitOne S)) :=
  hP.elim fun _ h => h.2.2.1

variable {P} in
/-- A presentation that is strict at the unit takes the identity 3-morphism, the identity functor of
the category of vector spaces, to the identity arrow of the arrow of the identity 2-morphism. -/
theorem IsStrictAtUnit.three_eq_idHom (hP : BrTensPresentation.IsStrictAtUnit P) :
    P.three (unitThree S) =
      (((A.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))).homSpace
        (P.one (unitOne S)) (P.one (unitOne S))).idHom (P.two (unitTwo S)) :=
  hP.elim fun _ h => h.2.2.2

/-- A presentation is strict at the unit exactly when the cells that it assigns to the unit object
and to its three iterated identities are the unit cells at some object of the unit part `A⟨0⟩`. -/
theorem isStrictAtUnit_iff_exists_isUnitCellsAt :
    BrTensPresentation.IsStrictAtUnit P ↔
      ∃ e : (A.obj (0 : ℕ)).Obj,
        IsUnitCellsAt A e (P.obj (unitObj S)) (P.one (unitOne S)) (P.two (unitTwo S))
          (P.three (unitThree S)) :=
  ⟨fun hP => hP.elim fun e he => ⟨e, he⟩, fun hP => hP.elim fun e he => ⟨e, he⟩⟩

/-- A presentation whose cells for the unit object and its identities are the image of an object of
`A⟨0⟩` and its iterated identity arrows is strict at the unit. -/
theorem isStrictAtUnit_of_eq {e : (A.obj (0 : ℕ)).Obj}
    (h₀ : P.obj (unitObj S) = gammaBase A e (1 : ℕ))
    (h₁ : P.one (unitOne S) = idOne A (P.obj (unitObj S)))
    (h₂ : P.two (unitTwo S) = idTwo A (P.one (unitOne S)))
    (h₃ : P.three (unitThree S) = idThree A (P.two (unitTwo S))) :
    BrTensPresentation.IsStrictAtUnit P :=
  ⟨e, h₀, h₁, h₂, h₃⟩

/-- A presentation whose object for the unit object is not the image of an object of the unit part
`A⟨0⟩` is not strict at the unit, although that object is a unit object. -/
theorem not_isStrictAtUnit_of_forall_ne
    (h : ∀ e : (A.obj (0 : ℕ)).Obj, P.obj (unitObj S) ≠ gammaBase A e (1 : ℕ)) :
    ¬ BrTensPresentation.IsStrictAtUnit P ∧ IsUnitObj A (P.obj (unitObj S)) :=
  ⟨fun hP => hP.elim fun e he => h e he.1, P.obj_vect⟩

variable {P} in
/-- For a presentation that is strict at the unit the scalars are the 4-fold loops at the unit up to
paths, each once: every 4-fold loop of `A⟨1⟩` at the image of an object at which `P` is strict at
the unit lies in the path component of the loop of exactly one scalar. -/
theorem IsStrictAtUnit.exists_forall_existsUnique_π₀_mk_scalarLoop_eq
    (hP : BrTensPresentation.IsStrictAtUnit P) :
    ∃ (e : (A.obj (0 : ℕ)).Obj) (h : IsScalarValue.IsStrictAt P e),
      ∀ ℓ : UnitLoop 4 (n := 0) A e,
        ∃! z : k, SSet.π₀.mk (scalarLoop P h z) = SSet.π₀.mk ℓ :=
  hP.elim fun e h => ⟨e, h, fun ℓ => existsUnique_π₀_mk_scalarLoop_eq P h ℓ⟩

end StrictPresentation

/-! ### Two presentations -/

section TwoPresentations

variable {k' : Type u} [Field k'] {S : SubBrTens k} {S' : SubBrTens k'}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (P : BrTensPresentation S A)
  (Q : BrTensPresentation S' A)

/-- Scalars with the same closed cells, read through two presentations, have products with the
same closed cells. -/
theorem π₀_mk_scalarCell_mul_eq {e e' : (A.obj (0 : ℕ)).Obj} (h : IsStrictAt P e)
    (h' : IsStrictAt Q e') {z₁ z₂ : k} {w₁ w₂ : k'}
    (h₁ : SSet.π₀.mk (scalarCell Q h' w₁) = SSet.π₀.mk (scalarCell P h z₁))
    (h₂ : SSet.π₀.mk (scalarCell Q h' w₂) = SSet.π₀.mk (scalarCell P h z₂))
    {w : k'} (hw : SSet.π₀.mk (scalarCell Q h' w) = SSet.π₀.mk (scalarCell P h (z₁ * z₂))) :
    w = w₁ * w₂ := by
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) :=
    fun m M => (P.complete_values m).2.1 M.unop
  have cA := fun M => P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero M
  obtain ⟨t, ht₀, ht₁⟩ := (P.symmetricMonoidal.fourLoop_pair_and_fold e (sigma_base_three_eq h)).1
    (scalarLoop P h z₁) (scalarLoop P h z₂)
  exact eq_of_π₀_mk_scalarCell_eq Q h' kA cA
    (hw.trans (symmMonoidalFun.π₀_mk_ofLoop_eq_of_fold (k := 4) kA cA ht₀ ht₁
      (π₀_mk_factorLoop_fold_eq P h t ht₀ ht₁)
      (fun t' h₀ h₁' => π₀_mk_factorLoop_fold_eq Q h' t' h₀ h₁') h₁ h₂).symm)

/-- The scalar value depends on the presentation only through the multiplication of the field.
For two presentations of one functor that are strict at the unit there is one isomorphism `φ`
of multiplicative monoids, the same for all field theories and all 4-morphisms, such that the
value read through `P` is `z` exactly when the value read through `Q` is `φ z`. It is the
comparison of the closed cells of the scalars, so it is the identity for two presentations
with the same closed cells of scalars. -/
theorem exists_mulEquiv_isScalarValue_iff (hP : BrTensPresentation.IsStrictAtUnit P)
    (hQ : BrTensPresentation.IsStrictAtUnit Q) :
    ∃ φ : k ≃* k',
      (∀ {e e' : (A.obj (0 : ℕ)).Obj} (h : IsStrictAt P e) (h' : IsStrictAt Q e') (z : k),
        SSet.π₀.mk (scalarCell Q h' (φ z)) = SSet.π₀.mk (scalarCell P h z)) ∧
      ∀ {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (Z : (symmMonoidalFun F A).Obj)
        (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) (z : k),
        BrTensPresentation.IsScalarValue P hP Z p z ↔
          BrTensPresentation.IsScalarValue Q hQ Z p (φ z) := by
  have hP' : BrTensPresentation.IsStrictAtUnit P := hP
  have hQ' : BrTensPresentation.IsStrictAtUnit Q := hQ
  obtain ⟨e, h⟩ := hP'
  obtain ⟨e', h'⟩ := hQ'
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) :=
    fun m M => (P.complete_values m).2.1 M.unop
  have cA := fun M => P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero M
  have bP := bijective_π₀_mk_scalarCell P h kA cA
  have bQ := bijective_π₀_mk_scalarCell Q h' kA cA
  let φ₀ : k ≃ k' := (Equiv.ofBijective _ bP).trans (Equiv.ofBijective _ bQ).symm
  have hφ : ∀ z, SSet.π₀.mk (scalarCell Q h' (φ₀ z)) = SSet.π₀.mk (scalarCell P h z) := fun z =>
    (Equiv.ofBijective _ bQ).apply_symm_apply _
  have hmul : ∀ z₁ z₂, φ₀ (z₁ * z₂) = φ₀ z₁ * φ₀ z₂ := fun z₁ z₂ =>
    π₀_mk_scalarCell_mul_eq P Q h h' (hφ z₁) (hφ z₂) (hφ (z₁ * z₂))
  refine ⟨{ φ₀ with map_mul' := hmul }, fun {a a'} ha ha' z => ?_, fun {F} Z p z => ?_⟩
  · obtain rfl := isStrictAt_unique P ha h
    obtain rfl := isStrictAt_unique Q ha' h'
    exact hφ z
  · refine (isScalarValue_iff_isLoopValue h z).trans (Iff.trans ?_
      (isScalarValue_iff_isLoopValue h' (φ₀ z)).symm)
    exact exists_congr fun _ =>
      symmMonoidalFun.isClosedValue_congr (k := 4) Z rfl (hφ z).symm

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} {hP : BrTensPresentation.IsStrictAtUnit P}
  {hQ : BrTensPresentation.IsStrictAtUnit Q} {Z : (symmMonoidalFun F A).Obj}
  {p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌}

/-- Whether the scalar value is `0` does not depend on the presentation. -/
theorem isScalarValue_zero_iff :
    BrTensPresentation.IsScalarValue P hP Z p 0 ↔ BrTensPresentation.IsScalarValue Q hQ Z p 0 := by
  obtain ⟨φ, -, hφ⟩ := exists_mulEquiv_isScalarValue_iff P Q hP hQ
  rw [hφ Z p 0, map_zero φ]

/-- Whether the scalar value is `1` does not depend on the presentation. -/
theorem isScalarValue_one_iff :
    BrTensPresentation.IsScalarValue P hP Z p 1 ↔ BrTensPresentation.IsScalarValue Q hQ Z p 1 := by
  obtain ⟨φ, -, hφ⟩ := exists_mulEquiv_isScalarValue_iff P Q hP hQ
  rw [hφ Z p 1, map_one φ]

/-- Two presentations with the same closed cells of scalars read the same scalar values. -/
theorem isScalarValue_iff_of_π₀_mk_scalarCell_eq (Q : BrTensPresentation S A)
    {hQ : BrTensPresentation.IsStrictAtUnit Q}
    (hs : ∀ {e e' : (A.obj (0 : ℕ)).Obj} (h : IsStrictAt P e) (h' : IsStrictAt Q e') (z : k),
      SSet.π₀.mk (scalarCell P h z) = SSet.π₀.mk (scalarCell Q h' z)) (z : k) :
    BrTensPresentation.IsScalarValue P hP Z p z ↔ BrTensPresentation.IsScalarValue Q hQ Z p z := by
  have hP' : BrTensPresentation.IsStrictAtUnit P := hP
  have hQ' : BrTensPresentation.IsStrictAtUnit Q := hQ
  obtain ⟨e, h⟩ := hP'
  obtain ⟨e', h'⟩ := hQ'
  refine (isScalarValue_iff_isLoopValue h z).trans (Iff.trans ?_
    (isScalarValue_iff_isLoopValue h' z).symm)
  exact exists_congr fun _ => symmMonoidalFun.isClosedValue_congr (k := 4) Z rfl (hs h h' z)

end TwoPresentations

end BrTensPresentation

/-- A functor from Segal's category all of whose spaces of 4-morphisms at `⟨1⟩` are path
connected has no presentation as a sub-4-category of `BrTens`: the scalars `0` and `1` would
give the same 4-morphism. -/
theorem isEmpty_brTensPresentation_of_forall_isEquivalentObj {S : SubBrTens k}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4)
    (h : ∀ (a b : (A.obj (1 : ℕ)).Obj) (f g : ((A.obj (1 : ℕ)).homSpace a b).Obj)
      (φ ψ : (((A.obj (1 : ℕ)).homSpace a b).homSpace f g).Obj)
      (p q : ((((A.obj (1 : ℕ)).homSpace a b).homSpace f g).homSpace φ ψ).Obj)
      (x y : (((((A.obj (1 : ℕ)).homSpace a b).homSpace f g).homSpace φ ψ).homSpace p q).Obj),
      IsEquivalentObj (((((A.obj (1 : ℕ)).homSpace a b).homSpace f g).homSpace φ ψ).homSpace p q)
        x y) :
    IsEmpty (BrTensPresentation S A) :=
  ⟨fun P => zero_ne_one (α := k) (BrTensPresentation.IsScalarValue.unitFour_injective
    (P.four_injective (f := BrTensPresentation.IsScalarValue.unitThree S)
      (g := BrTensPresentation.IsScalarValue.unitThree S) _ _ (h _ _ _ _ _ _ _ _ _ _)))⟩

end PrTensor
