import Canon.Bordism.Higher.BordGamma
import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.LoopGamma.Sanity
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.StandardForms.AnySize.LiftedArrowSpaceBijective
import Canon.Lemmas.StandardForms.AnySize.LiftedHoCat
import Canon.Lemmas.StandardForms.AnySize.LiftedNerve
import Canon.StandardForms.AnySize.BordismComparison

/-!
# Tests for looped field theories with targets of any size

* Loopings. Without loopings the induced map is the map. Looping respects composition, with maps
  of targets and with lifts of small maps, and isomorphisms. The cell under the image of a loop is
  the image of the lift of the cell under the loop. In the lowest universe the isomorphism of a
  small `Γ`-object with its lift carries the induced map to the map of loopings `loopGammaMap`.
* Loops in commutative monoids. A homomorphism from a small commutative monoid to one in any
  universe is a symmetric monoidal functor between categories with one object. On loops, which are
  tuples of elements, the induced map applies the homomorphism to every entry. So different
  homomorphisms induce different maps of loopings.
* Homotopy categories. The induced functor sends an object to the image of its lift, and the
  morphism of an edge to the morphism of the image of the lifted edge. It respects composition on
  both sides. The identity of the lift induces an isomorphism of categories, and a Dwyer–Kan
  equivalence an essentially surjective functor. In the lowest universe the induced functor is
  `hoCat.map`.
* Nerves. For a functor `F` from a small category to one in any universe, the functor induced on
  the homotopy categories of the nerves is `F`.
* Bordisms. The theory that sends every bordism to itself induces the identity functor on the
  homotopy category of the looped bordisms.
-/

namespace StandardForms.AnySize.BordismComparisonSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace CobordismLurie LoopGammaSanity

universe v u w

/-! ### Loopings -/

section Looping

variable {n k : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + k)}
  {C D : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + k)}

/-- Without loopings the induced map is the map. -/
theorem liftedLoopGammaMap_zero {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (Z : liftGamma.{w} A ⟶ C)
    {e : (A.obj (0 : ℕ)).Obj} {c : (C.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin n => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e) = c) :
    liftedLoopGammaMap 0 Z h = Z :=
  rfl

/-- The map induced by `Z` followed by a map `W` is the one induced by `Z` followed by the looping
of `W`. -/
theorem liftedLoopGammaMap_comp (Z : liftGamma.{w} A ⟶ C) (W : C ⟶ D) {e : (A.obj (0 : ℕ)).Obj}
    {c : (C.obj (0 : ℕ)).Obj} {d : (D.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e) = c)
    (h' : ((W.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) c = d)
    (h'' : (((Z ≫ W).app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌)
      (ULift.up e) = d) :
    liftedLoopGammaMap k (Z ≫ W) h'' = liftedLoopGammaMap k Z h ≫ loopGammaMap k W h' :=
  NatTrans.ext (funext fun m => liftedLoopingMap_comp k (Z.app m) (W.app m) _ _ _)

/-- The map induced by the lift of a small map `g` followed by `Z` is the lift of the looping of `g`
followed by the map that `Z` induces. -/
theorem whiskerRight_comp_liftedLoopGammaMap (g : A ⟶ B) (Z : liftGamma.{w} B ⟶ C)
    {e : (A.obj (0 : ℕ)).Obj} {e' : (B.obj (0 : ℕ)).Obj} {c : (C.obj (0 : ℕ)).Obj}
    (h : ((g.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (h' : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e') = c)
    (h'' : (((Functor.whiskerRight g
      ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}) ≫ Z).app (0 : ℕ)).app
        (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e) = c) :
    liftedLoopGammaMap k (A := A) (Functor.whiskerRight g _ ≫ Z) h'' =
      Functor.whiskerRight (loopGammaMap k g h) _ ≫ liftedLoopGammaMap k Z h' :=
  NatTrans.ext (funext fun m => liftedLoopingMap_whiskerRight_comp k (g.app m) (Z.app m) _ _ _)

/-- The arrow under the image of an arrow with a path is the image of the lifted arrow. -/
theorem liftedHomSpaceMap_fst {X : NUpleSimplicialSpace.{0} (n + 1)}
    {Y : NUpleSimplicialSpace.{w} (n + 1)} (f : liftUple.{w} X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f (ULift.up x) = x') (hy : objMap f (ULift.up y) = y')
    (K : Fin n → SimplexCategory) :
    (liftedHomSpaceMap f hx hy).app (op K) ≫ hoPullback.fst _ _ =
      SSet.uliftFunctor.{w, 0}.map (hoPullback.fst _ _) ≫ f.app (op (loopIndex 1 K)) := by
  have h₁ : (liftArrow.{w} X x y).app (op K) ≫ hoPullback.fst _ _ =
      SSet.uliftFunctor.{w, 0}.map (hoPullback.fst _ _) := by
    dsimp only [liftArrow, liftedHoPullbackFunctorMap, liftedHoPullbackMap]
    erw [hoPullback.mk_fst]
    exact Category.comp_id _
  have h₂ : (homSpaceMapOfEq f hx hy).app (op K) ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ f.app (op (loopIndex 1 K)) := by
    dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
    exact hoPullback.map_fst _ _ _ _ _
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)))

/-- The cell under the image of an iterated loop is the image of the lifted cell. -/
theorem liftedLoopingMap_toCell (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + k)}
    {Y : NUpleSimplicialSpace.{w} (n + k)} (f : liftUple.{w} X ⟶ Y) {x : X.Obj} {y : Y.Obj}
    (h : objMap f (ULift.up x) = y) (K : Fin n → SimplexCategory) :
    (liftedLoopingMap k f h).app (op K) ≫ iteratedLooping.toCell k Y y K =
      SSet.uliftFunctor.{w, 0}.map (iteratedLooping.toCell k X x K) ≫
        f.app (op (loopIndex k K)) := by
  induction k with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ k ih =>
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hoPullback.fst _ _)
      (ih (liftedHomSpaceMap f h h) (liftedHomSpaceMap_idHom f h)))).trans ?_
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (liftedHomSpaceMap_fst f h h (loopIndex k K)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm)

/-- The cell under the image of a `k`-fold loop is the image under `Z` of the lift of the cell under
the loop. -/
theorem liftedLoopGammaMap_toCell (Z : liftGamma.{w} A ⟶ C) {e : (A.obj (0 : ℕ)).Obj}
    {c : (C.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e) = c)
    (m : SegalGamma) (K : Fin n → SimplexCategory) :
    ((liftedLoopGammaMap k Z h).app m).app (op K) ≫
        iteratedLooping.toCell k (C.obj m) (gammaBase C c m) K =
      SSet.uliftFunctor.{w, 0}.map (iteratedLooping.toCell k (A.obj m) (gammaBase A e m) K) ≫
        (Z.app m).app (op (loopIndex k K)) :=
  liftedLoopingMap_toCell k (Z.app m) _ K

/-- If `f` is an isomorphism, so is the map of iterated loopings that it induces. -/
theorem isIso_liftedLoopingMap (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + k)}
    {Y : NUpleSimplicialSpace.{w} (n + k)} (f : liftUple.{w} X ⟶ Y) [IsIso f] {x : X.Obj}
    {y : Y.Obj} (h : objMap f (ULift.up x) = y) : IsIso (liftedLoopingMap k f h) := by
  induction k with
  | zero => assumption
  | succ k ih =>
    have : IsIso (liftedHomSpaceMap f h h) := by
      subst h
      have : IsIso (homSpaceMapOfEq f (x := ULift.up x) (y := ULift.up x) rfl rfl) :=
        isIso_homSpaceMap f _ _
      exact IsIso.comp_isIso
    exact ih (liftedHomSpaceMap f h h) _

/-- Nothing is added or lost in the larger universe: if `Z` is an isomorphism, so is the map of
loopings that it induces. For the identity of a lifted `Γ`-object this says that the looping of the
lift is the lift of the looping. -/
theorem isIso_liftedLoopGammaMap (Z : liftGamma.{w} A ⟶ C) [IsIso Z] {e : (A.obj (0 : ℕ)).Obj}
    {c : (C.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e) = c) :
    IsIso (liftedLoopGammaMap k Z h) :=
  have (m : SegalGamma) : IsIso ((liftedLoopGammaMap k Z h).app m) :=
    @isIso_liftedLoopingMap k _ _ _ (Z.app m) ((NatTrans.isIso_iff_isIso_app Z).1 ‹_› m) _ _ _
  NatIso.isIso_of_isIso_app _

/-! ### The lowest universe -/

/-- In the lowest universe a small simplicial set maps to its lift. -/
def upSSet (X : SSet.{0}) : X ⟶ SSet.uliftFunctor.{0, 0}.obj X :=
  (AnyUniverseSanity.liftSSetIso X).inv

/-- In the lowest universe a small space maps to its lift. -/
def upUple {n : ℕ} (X : NUpleSimplicialSpace.{0} n) : X ⟶ liftUple.{0} X where
  app K := upSSet (X.obj K)
  naturality _ _ _ := rfl

/-- In the lowest universe the map of path spaces out of a lift is the map of path spaces. -/
theorem up_liftedPathMap {Z Z' : SSet.{0}} (γ : SSet.uliftFunctor.{0, 0}.obj Z ⟶ Z') :
    upSSet (pathSpace Z) ≫ liftedPathMap γ = (ihom Δ[1]).map (upSSet Z ≫ γ) := by
  apply MonoidalClosed.uncurry_injective
  refine (MonoidalClosed.uncurry_natural_left _ _).trans
    ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
      (Eq.trans ?_ (MonoidalClosed.uncurry_eq _).symm))
  exact Eq.trans (b := (ihom.ev Δ[1]).app Z ≫ upSSet Z ≫ γ) rfl
    (ihom.ev_naturality Δ[1] _).symm

/-- In the lowest universe the map of homotopy fibre products out of lifts is the map of homotopy
fibre products. -/
theorem up_liftedHoPullbackMap {X Y Z X' Y' Z' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} (α : SSet.uliftFunctor.{0, 0}.obj X ⟶ X')
    (β : SSet.uliftFunctor.{0, 0}.obj Y ⟶ Y') (γ : SSet.uliftFunctor.{0, 0}.obj Z ⟶ Z')
    (hf : SSet.uliftFunctor.{0, 0}.map f ≫ γ = α ≫ f')
    (hg : SSet.uliftFunctor.{0, 0}.map g ≫ γ = β ≫ g') :
    upSSet (hoPullback f g) ≫ liftedHoPullbackMap α β γ hf hg =
      hoPullback.map (upSSet X ≫ α) (upSSet Y ≫ β) (upSSet Z ≫ γ)
        (by rw [Category.assoc, ← hf]; rfl) (by rw [Category.assoc, ← hg]; rfl) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, liftedHoPullbackMap, hoPullback.mk_fst, hoPullback.map_fst]
    rfl
  · rw [Category.assoc, liftedHoPullbackMap, hoPullback.mk_snd, hoPullback.map_snd]
    rfl
  · rw [Category.assoc, liftedHoPullbackMap, hoPullback.mk_path, hoPullback.map_path,
      ← up_liftedPathMap]
    rfl

/-- In the lowest universe the lift of arrows is the map that the isomorphism with the lift induces
on spaces of arrows. -/
theorem upUple_liftArrow {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) (x y : X.Obj) :
    upUple (X.homSpace x y) ≫ liftArrow.{0} X x y =
      homSpaceMapOfEq (upUple X) (x := x) (y := y) (x' := ULift.up x) (y' := ULift.up y)
        rfl rfl := by
  ext K : 2
  exact up_liftedHoPullbackMap _ _ _ (by ext : 1; rfl) (by ext : 1; rfl)

/-- In the lowest universe the map of iterated loopings out of a lift is the map of iterated
loopings. -/
theorem upUple_liftedLoopingMap (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + k)}
    (f : liftUple.{0} X ⟶ Y) {x : X.Obj} {y : Y.Obj} (h : objMap f (ULift.up x) = y) :
    upUple (iteratedLooping k X x) ≫ liftedLoopingMap k f h =
      iteratedLoopingMap k (upUple X ≫ f) (x := x) h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine (ih (liftedHomSpaceMap f h h) (liftedHomSpaceMap_idHom f h)).trans
      (iteratedLoopingMap_congr k ?_ _ _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (upUple_liftArrow X x x)).trans
      (homSpaceMapOfEq_comp (upUple X) f rfl rfl h h h h).symm)

/-- In the lowest universe the isomorphism of a small `Γ`-object with its lift carries the induced
map to the map of loopings `loopGammaMap`. -/
theorem up_liftedLoopGammaMap {A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + k)}
    (Z : liftGamma.{0} A ⟶ C) {e : (A.obj (0 : ℕ)).Obj} {c : (C.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e) = c) :
    AnyUniverseSanity.up (loopGamma k A e) ≫ liftedLoopGammaMap k Z h =
      loopGammaMap k (AnyUniverseSanity.up A ≫ Z) h :=
  NatTrans.ext (funext fun m => upUple_liftedLoopingMap k (Z.app m) _)

end Looping

/-! ### Nerves -/

section Nerve

variable {C : Type} [Category.{0} C] {D : Type u} [Category.{v} D]

/-- The edge under the image of an arrow is the image of the edge under the arrow. -/
theorem homEdge_liftedNerveMap (F : C ⥤ D) {x y : (discreteSpace.obj (nerve C)).Obj}
    {x' y' : (discreteSpace.obj (nerve D)).Obj}
    (hx : objMap (liftedNerveMap F) (ULift.up x) = x')
    (hy : objMap (liftedNerveMap F) (ULift.up y) = y')
    (a : ((discreteSpace.obj (nerve C)).homSpace x y).Obj) :
    discreteSpace.homEdge (nerve D) x' y'
        (objMap (liftedHomSpaceMap (liftedNerveMap F) hx hy) (ULift.up.{max u v, 0} a)) =
      (discreteSpace.homEdge (nerve C) x y a ⋙ F : ComposableArrows D 1) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (liftedHomSpaceMap_fst (liftedNerveMap F) hx hy (zeroIndex 0)) (op ⦋0⦌))
    (ULift.up.{max u v, 0} a)

/-- If an edge of the nerve of `D` is the image under `F` of an edge of the nerve of `C`, so are the
morphisms that they are. -/
theorem homEquiv_eq_map_of_edge_eq (F : C ⥤ D) {x y : ComposableArrows C 0}
    (e : (nerve C).Edge x y) {x' y' : ComposableArrows D 0} (e' : (nerve D).Edge x' y')
    (hx : x' = (x ⋙ F : ComposableArrows D 0)) (hy : y' = (y ⋙ F : ComposableArrows D 0))
    (h : e'.edge = (e.edge ⋙ F : ComposableArrows D 1)) :
    nerve.homEquiv e' = eqToHom (congrArg nerveEquiv hx) ≫ F.map (nerve.homEquiv e) ≫
      eqToHom (congrArg nerveEquiv hy.symm) := by
  subst hx hy
  obtain ⟨s, hs, ht⟩ := e'
  subst h
  refine (nerve.homEquiv_apply _).trans (Eq.trans ?_
    (congrArg (fun t => eqToHom rfl ≫ F.map t ≫ eqToHom rfl) (nerve.homEquiv_apply e)).symm)
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Nerve

/-! ### Loops in commutative monoids -/

section Monoid

variable {M : Type} [AddCommMonoid M] {N : Type w} [AddCommMonoid N]

/-- On arrows, which are tuples, the map given by `φ` applies `φ` to every entry. -/
theorem homEquiv_liftedHomSpaceMap (φ : M →+ N) (m : ℕ)
    {x y : (discreteSpace.obj (nerve (SingleObj (Multiplicative (Fin m → M))))).Obj}
    {x' y' : (discreteSpace.obj (nerve (SingleObj (Multiplicative (Fin m → N))))).Obj}
    (hx : objMap (liftedNerveMap (tupleFunctor φ m)) (ULift.up x) = x')
    (hy : objMap (liftedNerveMap (tupleFunctor φ m)) (ULift.up y) = y')
    (a : ((discreteSpace.obj (nerve (SingleObj (Multiplicative (Fin m → M))))).homSpace x y).Obj) :
    deloopGamma.homEquiv N m x' y'
        (objMap (liftedHomSpaceMap (liftedNerveMap (tupleFunctor φ m)) hx hy)
          (ULift.up.{w, 0} a)) =
      φ ∘ deloopGamma.homEquiv M m x y a := by
  have key := homEquiv_eq_map_of_edge_eq (tupleFunctor φ m)
    (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin m → M)))) x y a)
    (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin m → N)))) x' y'
      (objMap (liftedHomSpaceMap (liftedNerveMap (tupleFunctor φ m)) hx hy) (ULift.up.{w, 0} a)))
    hx.symm hy.symm (homEdge_liftedNerveMap (tupleFunctor φ m) hx hy a)
  exact key.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- A loop, which is an arrow with paths, goes to the image of its lift. -/
theorem loopGammaObjEquiv_liftedLoopGammaMap {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (Z : liftGamma.{w} A ⟶ C)
    {e : (A.obj (0 : ℕ)).Obj} {c : (C.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e) = c)
    (m : SegalGamma) (u : ((loopGamma 1 A e).obj m).Obj) :
    loopGammaObjEquiv C c m (objMap ((liftedLoopGammaMap 1 Z h).app m) (ULift.up u)) =
      objMap (liftedHomSpaceMap (Z.app m)
        (objMap_app_gammaBase_of_eq (A := liftGamma.{w} A) Z h m)
        (objMap_app_gammaBase_of_eq (A := liftGamma.{w} A) Z h m))
        (ULift.up (loopGammaObjEquiv A e m u)) :=
  rfl

/-- The loops of a commutative monoid, regarded as a symmetric monoidal category with one object,
are its elements, in the value at `⟨m⟩` the `m`-tuples of elements. The map of loopings induced by
a homomorphism `φ` from a small monoid to one in any universe applies `φ` to every entry. -/
theorem loopDeloopEquiv_liftedLoopGammaMap (φ : M →+ N)
    {e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj}
    {e' : ((deloopGamma.obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj}
    (h : (((liftedDeloopMap φ).app (0 : ℕ)).app (op fun _ : Fin (0 + 1) => ⦋0⦌)).app (op ⦋0⦌)
      (ULift.up e) = e') (m : ℕ)
    (u : ((loopGamma 1 (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e).obj m).Obj) :
    loopDeloopEquiv N e' m
        (objMap ((liftedLoopGammaMap 1 (n := 0) (liftedDeloopMap φ) h).app m)
          (ULift.up.{w, 0} u)) =
      φ ∘ loopDeloopEquiv M e m u := by
  have h₁ := congrArg (deloopGamma.homEquiv N m _ _)
    (loopGammaObjEquiv_liftedLoopGammaMap (n := 0) (liftedDeloopMap φ) h m u)
  have hb : objMap (liftedNerveMap (tupleFunctor φ m))
      (ULift.up (gammaBase (deloopGamma.obj (AddCommMonCat.of M)) e m)) =
        gammaBase (deloopGamma.obj (AddCommMonCat.of N)) e' m :=
    objMap_app_gammaBase_of_eq (A := liftGamma.{w} (deloopGamma.obj (AddCommMonCat.of M)))
      (liftedDeloopMap φ) h m
  exact h₁.trans (homEquiv_liftedHomSpaceMap φ m hb hb
    (loopGammaObjEquiv (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) e m u))

/-- The map of loopings depends on more than the map on objects: different homomorphisms, which are
functors between categories with one object, induce different maps of loopings. -/
theorem eq_of_liftedLoopGammaMap_eq {φ ψ : M →+ N}
    {e : ((deloopGamma.obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj}
    {e' : ((deloopGamma.obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj}
    (hφ : (((liftedDeloopMap φ).app (0 : ℕ)).app (op fun _ : Fin (0 + 1) => ⦋0⦌)).app (op ⦋0⦌)
      (ULift.up e) = e')
    (hψ : (((liftedDeloopMap ψ).app (0 : ℕ)).app (op fun _ : Fin (0 + 1) => ⦋0⦌)).app (op ⦋0⦌)
      (ULift.up e) = e')
    (h : liftedLoopGammaMap 1 (n := 0) (liftedDeloopMap φ) hφ =
      liftedLoopGammaMap 1 (n := 0) (liftedDeloopMap ψ) hψ) : φ = ψ := by
  ext a
  have h₁ := congrArg (fun W => loopDeloopEquiv N e' 1 (objMap (W.app (1 : ℕ))
    (ULift.up.{w, 0} ((loopDeloopEquiv M e 1).symm fun _ => a)))) h
  have h₂ := (loopDeloopEquiv_liftedLoopGammaMap φ hφ 1 _).symm.trans
    (h₁.trans (loopDeloopEquiv_liftedLoopGammaMap ψ hψ 1 _))
  rw [Equiv.apply_symm_apply] at h₂
  exact congrFun h₂ 0

end Monoid

/-! ### Homotopy categories -/

section HomotopyCategory

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 1)} {Y Y' : NUpleSimplicialSpace.{w} (n + 1)}

/-- The induced functor sends an object to the image of its lift. -/
theorem liftedHoCatMap_obj_mk (f : liftUple.{w} X ⟶ Y) (x : X.Obj) :
    (liftedHoCatMap f).obj (hoCat.mk x) = hoCat.mk (objMap f (ULift.up x)) :=
  rfl

/-- The induced functor sends the class of an arrow to the class of the image of its lift. -/
theorem liftedHoCatMap_map_homMk (f : liftUple.{w} X ⟶ Y) {x y : X.Obj}
    (a : (X.homSpace x y).Obj) :
    (liftedHoCatMap f).map (hoCat.homMk a) =
      hoCat.homMk (objMap (liftedHomSpaceMap f rfl rfl) (ULift.up a)) :=
  (congrArg (hoCat.map f).map (liftHoCat_map_homMk a)).trans (hoCat.map_map_homMk f _)

/-- The functor induced by `f` followed by a map `g` is the one induced by `f` followed by the one
induced by `g`. -/
theorem liftedHoCatMap_comp (f : liftUple.{w} X ⟶ Y) (g : Y ⟶ Y') :
    liftedHoCatMap (f ≫ g) = liftedHoCatMap f ⋙ hoCat.map g :=
  (liftedHoCatMap_comp_map f g).symm

/-- The functor induced by the lift of a small map `g` followed by `f` is the one induced by `g`
followed by the one induced by `f`. -/
theorem whiskerRight_comp_liftedHoCatMap (g : X ⟶ X') (f : liftUple.{w} X' ⟶ Y) :
    liftedHoCatMap (X := X) (Functor.whiskerRight g SSet.uliftFunctor.{w, 0} ≫ f) =
      hoCat.map g ⋙ liftedHoCatMap f :=
  (map_comp_liftedHoCatMap g f).symm

/-- Nothing is added or lost in the larger universe: the functor that the identity of the lift of
`X` induces, from the homotopy category of `X` to that of its lift, is bijective on objects, full
and faithful. -/
theorem liftedHoCatMap_id_isEquivalence {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) :
    (liftedHoCatMap (X := X) (𝟙 (liftUple.{w} X))).IsEquivalence ∧
      Function.Bijective (liftedHoCatMap (X := X) (𝟙 (liftUple.{w} X))).obj := by
  -- the inverse functor
  let G : hoCat (liftUple.{w} X) ⥤ hoCat X :=
    hoCat.lift (fun x => hoCat.mk x.down)
      (fun x y => Quot.lift (fun b => hoCat.homMk ((liftArrowEquiv X x.down y.down).symm b))
        fun _ _ h => hoCat.homMk_eq_of_isEquivalentObj
          (isEquivalentObj_of_up (isEquivalentObj_objMap (inv (liftArrow X x.down y.down)) h)))
      (fun x => (congrArg hoCat.homMk
        ((Equiv.symm_apply_eq _).2 (liftArrow_idHom X x.down).symm)).trans (hoCat.homMk_idHom _))
      fun x y z t => by
        obtain ⟨s, e₁, e₂, e₃⟩ := exists_objMap_liftWitness t
        exact (congrArg₂ (fun a b => hoCat.homMk a ≫ hoCat.homMk b)
          ((Equiv.symm_apply_eq _).2 e₁) ((Equiv.symm_apply_eq _).2 e₂)).trans
            ((hoCat.homMk_comp s).trans (congrArg hoCat.homMk ((Equiv.symm_apply_eq _).2 e₃).symm))
  have hF : ∀ {x y : X.Obj} (a : (X.homSpace x y).Obj),
      (liftHoCat.{w} X).map (hoCat.homMk a) = hoCat.homMk (liftArrowEquiv X x y a) := fun a =>
    hoCat.lift_map_homMk _ _ _ _ a
  have hG : ∀ {x y : X.Obj} (b : ((liftUple.{w} X).homSpace (ULift.up x) (ULift.up y)).Obj),
      G.map (hoCat.homMk b) = hoCat.homMk ((liftArrowEquiv X x y).symm b) := fun b =>
    hoCat.lift_map_homMk _ _ _ _ b
  have h₁ : liftHoCat.{w} X ⋙ G = 𝟭 _ :=
    hoCat.functor_ext (fun _ => rfl) fun x y a => heq_of_eq ((congrArg G.map (hF a)).trans
      ((hG _).trans (congrArg hoCat.homMk (Equiv.symm_apply_apply _ a))))
  have h₂ : G ⋙ liftHoCat.{w} X = 𝟭 _ :=
    hoCat.functor_ext (fun _ => rfl) fun x y b => heq_of_eq
      ((congrArg (liftHoCat.{w} X).map (hG b)).trans
        ((hF _).trans (congrArg hoCat.homMk (Equiv.apply_symm_apply _ b))))
  rw [liftedHoCatMap, hoCat.map_id, Functor.comp_id]
  exact ⟨(CategoryTheory.Equivalence.mk _ G (eqToIso h₁.symm) (eqToIso h₂)).isEquivalence_functor,
    Function.bijective_iff_has_inverse.2 ⟨G.obj, fun _ => rfl, fun _ => rfl⟩⟩

/-- A Dwyer–Kan equivalence out of a lift induces an essentially surjective functor. -/
theorem essSurj_liftedHoCatMap (f : liftUple.{w} X ⟶ Y) (hf : IsDwyerKanEquivalence f) :
    (liftedHoCatMap f).EssSurj := by
  have := (liftedHoCatMap_id_isEquivalence.{w} X).1.essSurj
  have := HoCatSanity.hoCat.map_essSurj_of_isDwyerKanEquivalence f hf
  rw [← Category.id_comp f, liftedHoCatMap_comp]
  exact Functor.essSurj_comp _ _

/-- In the lowest universe the isomorphism of a small space with its lift carries the induced
functor to the functor `hoCat.map`. -/
theorem liftedHoCatMap_eq_map {X Y : NUpleSimplicialSpace.{0} (n + 1)} (f : liftUple.{0} X ⟶ Y) :
    liftedHoCatMap f = hoCat.map (upUple X ≫ f) := by
  refine hoCat.functor_ext (fun _ => rfl) fun x y a => heq_of_eq ?_
  refine (liftedHoCatMap_map_homMk f a).trans
    (Eq.trans ?_ (hoCat.map_map_homMk (upUple X ≫ f) a).symm)
  have h : upUple (X.homSpace x y) ≫ liftedHomSpaceMap f rfl rfl = homSpaceMap (upUple X ≫ f) x y :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (upUple_liftArrow X x y)).trans
      (homSpaceMapOfEq_comp (upUple X) f rfl rfl rfl rfl rfl rfl).symm)
  exact congrArg (fun φ => hoCat.homMk (objMap φ a)) h

/-- The induced functor sends the morphism of an edge to the morphism that `hoCat.map f` gives to
the lifted edge. -/
theorem liftedHoCatMap_map_homOfEdge (f : liftUple.{w} X ⟶ Y) {x y : X.Obj}
    (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice e = X.objZero x)
    (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    (liftedHoCatMap f).map (hoCat.homOfEdge e hs ht) =
      (hoCat.map f).map (hoCat.homOfEdge (X := liftUple.{w} X) (x := ULift.up x) (y := ULift.up y)
        (ULift.up e) (congrArg ULift.up hs) (congrArg ULift.up ht)) := by
  refine congrArg (hoCat.map f).map ((hoCat.lift_map_homMk _ _ _ _ _).trans (congrArg
    (fun a => hoCat.homMk (X := liftUple.{w} X) (x := ULift.up x) (y := ULift.up y) a) ?_))
  refine (liftedHoPullbackMap_up_lift _ _ _ _ (by ext : 1; rfl) (by ext : 1; rfl)).trans
    (congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ ?_ ?_))
  · rfl
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- On nerves, the functor induced by the map that a functor `F` gives is `F`, under the
identifications of the homotopy categories of the nerves with the categories. -/
theorem liftedHoCatMap_liftedNerveMap {C : Type} [Category.{0} C] {D : Type u} [Category.{v} D]
    (F : C ⥤ D) :
    liftedHoCatMap (liftedNerveMap F) ⋙ hoCat.ofNerve D = hoCat.ofNerve C ⋙ F := by
  refine hoCat.functor_ext (fun x => rfl) fun x y a => heq_of_eq ?_
  change (hoCat.ofNerve D).map ((liftedHoCatMap (liftedNerveMap F)).map (hoCat.homMk a)) =
    F.map ((hoCat.ofNerve C).map (hoCat.homMk a))
  refine ((congrArg (hoCat.ofNerve D).map (liftedHoCatMap_map_homMk _ a)).trans
    (hoCat.lift_map_homMk (X := discreteSpace.obj (nerve D)) (fun x => nerveEquiv x)
      (fun x y => nerveClassEquiv D x y) (nerveClassEquiv_idHom D) (nerveClassEquiv_comp D)
      _)).trans ?_
  refine Eq.trans ?_ (congrArg F.map
    (hoCat.lift_map_homMk (X := discreteSpace.obj (nerve C)) (fun x => nerveEquiv x)
      (fun x y => nerveClassEquiv C x y) (nerveClassEquiv_idHom C) (nerveClassEquiv_comp C)
      a)).symm
  refine (homEquiv_eq_map_of_edge_eq F (discreteSpace.homObjEquiv (nerve C) x y a)
    (discreteSpace.homObjEquiv (nerve D) _ _ _) rfl rfl
    (homEdge_liftedNerveMap F rfl rfl a)).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The theory that sends every bordism to itself has the bordism category `B` as its target. The
functor that its looping induces on homotopy categories is the identity of the homotopy category of
the looped bordisms. -/
theorem liftedHoCatMap_liftedLoopGammaMap_down (k : ℕ) (B : HigherBord.BordGamma (1 + k) (1 + k))
    (b : (B.obj.obj (0 : ℕ)).Obj) :
    liftedHoCatMap
        ((liftedLoopGammaMap k (AnyUniverseSanity.down B.obj) (e := b) rfl).app (1 : ℕ)) =
      𝟭 (hoCat ((loopGamma k B.obj b).obj (1 : ℕ))) := by
  refine (liftedHoCatMap_eq_map _).trans ?_
  have h := up_liftedLoopGammaMap (k := k) (n := 1) (AnyUniverseSanity.down B.obj) (e := b) rfl
  have h₁ := congrArg (fun W => hoCat.map (W.app (1 : ℕ))) (h.trans (loopGammaMap_id k B.obj b))
  exact h₁.trans (hoCat.map_id _)

end HomotopyCategory

end StandardForms.AnySize.BordismComparisonSanity
