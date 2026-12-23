import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.StandardForms.AnySize.LiftedArrowSpace

/-!
# Looped field theories, for targets of any size

The bordisms are small, while the target of a field theory may lie in any universe: a theory is a
map `Z` to its target from the lifted bordisms. This file gives what such a theory induces. It sends
loops of bordisms to loops in the target, and so it induces a functor from the homotopy category of
the looped bordisms to that of the looped target.

## Main definitions

* `StandardForms.AnySize.liftedLoopGammaMap k Z h`: the map of `k`-fold loopings induced by a map
  `Z` out of a lifted `Γ`-object.
* `StandardForms.AnySize.liftedHoCatMap f`: the functor of homotopy categories induced by a map `f`
  out of a lifted space.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

noncomputable section

namespace StandardForms.AnySize

section Looping

/-- The map from the lifted space of arrows from `x` to `y` induced by a map `f` out of a lifted
space: an arrow goes to the image of its lift. The images of the lifts of `x` and `y` have names. -/
def liftedHomSpaceMap {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    {Y : NUpleSimplicialSpace.{w} (n + 1)} (f : liftUple.{w} X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f (ULift.up x) = x') (hy : objMap f (ULift.up y) = y') :
    liftUple.{w} (X.homSpace x y) ⟶ Y.homSpace x' y' :=
  liftArrow X x y ≫ homSpaceMapOfEq f hx hy

/-- An identity arrow goes to an identity arrow. -/
theorem liftedHomSpaceMap_idHom {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    {Y : NUpleSimplicialSpace.{w} (n + 1)} (f : liftUple.{w} X ⟶ Y) {x : X.Obj} {x' : Y.Obj}
    (hx : objMap f (ULift.up x) = x') :
    objMap (liftedHomSpaceMap f hx hx) (ULift.up (X.idHom x)) = Y.idHom x' :=
  (congrArg (objMap (homSpaceMapOfEq f hx hx)) (liftArrow_idHom X x)).trans
    (objMap_homSpaceMapOfEq_idHom f hx)

/-- The map induced by `f` followed by a map `g` is the one induced by `f` followed by the one that
`g` induces. -/
theorem liftedHomSpaceMap_comp {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    {Y Y' : NUpleSimplicialSpace.{w} (n + 1)} (f : liftUple.{w} X ⟶ Y) (g : Y ⟶ Y') {x x' : X.Obj}
    {y y' : Y.Obj} {z z' : Y'.Obj} (hx : objMap f (ULift.up x) = y)
    (hx' : objMap f (ULift.up x') = y') (hy : objMap g y = z) (hy' : objMap g y' = z')
    (hz : objMap (f ≫ g) (ULift.up x) = z) (hz' : objMap (f ≫ g) (ULift.up x') = z') :
    liftedHomSpaceMap (f ≫ g) hz hz' = liftedHomSpaceMap f hx hx' ≫ homSpaceMapOfEq g hy hy' := by
  rw [liftedHomSpaceMap, liftedHomSpaceMap, homSpaceMapOfEq_comp f g hx hx' hy hy' hz hz',
    Category.assoc]

/-- The map induced by the lift of a small map `g` followed by `f` is the lift of the one that `g`
induces followed by the one that `f` induces. -/
theorem liftedHomSpaceMap_whiskerRight_comp {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 1)}
    {Y : NUpleSimplicialSpace.{w} (n + 1)} (g : X ⟶ X') (f : liftUple.{w} X' ⟶ Y) {x x' : X.Obj}
    {y y' : X'.Obj} {z z' : Y.Obj} (hx : objMap g x = y) (hx' : objMap g x' = y')
    (hy : objMap f (ULift.up y) = z) (hy' : objMap f (ULift.up y') = z')
    (hz : objMap (X := liftUple.{w} X) (Functor.whiskerRight g _ ≫ f) (ULift.up x) = z)
    (hz' : objMap (X := liftUple.{w} X) (Functor.whiskerRight g _ ≫ f) (ULift.up x') = z') :
    liftedHomSpaceMap (X := X) (Functor.whiskerRight g _ ≫ f) hz hz' =
      Functor.whiskerRight (homSpaceMapOfEq g hx hx') _ ≫ liftedHomSpaceMap f hy hy' := by
  rw [liftedHomSpaceMap, liftedHomSpaceMap, reassoc_of% liftArrow_naturality g hx hx',
    homSpaceMapOfEq_comp (X := liftUple.{w} X) (Y := liftUple.{w} X') (Functor.whiskerRight g _) f
      (congrArg ULift.up hx) (congrArg ULift.up hx') hy hy' hz hz']

/-- The map from the lifted `k`-fold looping at `x` induced by a map `f` out of a lifted space that
sends the lift of `x` to `y`: for `k = 0` it is `f`; for `k + 1` it is the map from the lifted
`k`-fold looping induced by the map that `f` induces from the lifted space of arrows from `x` to
`x`. -/
def liftedLoopingMap :
    (k : ℕ) → {n : ℕ} → {X : NUpleSimplicialSpace.{0} (n + k)} →
      {Y : NUpleSimplicialSpace.{w} (n + k)} → (f : liftUple.{w} X ⟶ Y) → {x : X.Obj} →
      {y : Y.Obj} → objMap f (ULift.up x) = y →
      (liftUple.{w} (iteratedLooping k X x) ⟶ iteratedLooping k Y y)
  | 0, _, _, _, f, _, _, _ => f
  | k + 1, _, _, _, f, _, _, h =>
      liftedLoopingMap k (liftedHomSpaceMap f h h) (liftedHomSpaceMap_idHom f h)

/-- The induced map on iterated loopings depends only on the map. -/
theorem liftedLoopingMap_congr (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + k)}
    {Y : NUpleSimplicialSpace.{w} (n + k)} {f g : liftUple.{w} X ⟶ Y} (hfg : f = g) {x : X.Obj}
    {y : Y.Obj} (hf : objMap f (ULift.up x) = y) (hg : objMap g (ULift.up x) = y) :
    liftedLoopingMap k f hf = liftedLoopingMap k g hg := by
  subst hfg
  rfl

/-- The map induced by `f` followed by a map `g` is the one induced by `f` followed by the looping
of `g`. -/
theorem liftedLoopingMap_comp :
    ∀ (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + k)}
      {Y Y' : NUpleSimplicialSpace.{w} (n + k)} (f : liftUple.{w} X ⟶ Y) (g : Y ⟶ Y') {x : X.Obj}
      {y : Y.Obj} {y' : Y'.Obj} (hf : objMap f (ULift.up x) = y) (hg : objMap g y = y')
      (hfg : objMap (f ≫ g) (ULift.up x) = y'),
      liftedLoopingMap k (f ≫ g) hfg = liftedLoopingMap k f hf ≫ iteratedLoopingMap k g hg
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, f, g, _, _, _, hf, hg, hfg => by
    have h := liftedHomSpaceMap_comp f g hf hf hg hg hfg hfg
    exact (liftedLoopingMap_congr k h _ (h ▸ liftedHomSpaceMap_idHom (f ≫ g) hfg)).trans
      (liftedLoopingMap_comp k _ _ _ _ _)

/-- The map induced by the lift of a small map `g` followed by `f` is the lifted looping of `g`
followed by the map that `f` induces. -/
theorem liftedLoopingMap_whiskerRight_comp :
    ∀ (k : ℕ) {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + k)}
      {Y : NUpleSimplicialSpace.{w} (n + k)} (g : X ⟶ X') (f : liftUple.{w} X' ⟶ Y) {x : X.Obj}
      {x' : X'.Obj} {y : Y.Obj} (hg : objMap g x = x') (hf : objMap f (ULift.up x') = y)
      (hgf : objMap (X := liftUple.{w} X) (Functor.whiskerRight g _ ≫ f) (ULift.up x) = y),
      liftedLoopingMap k (Functor.whiskerRight g _ ≫ f) hgf =
        Functor.whiskerRight (iteratedLoopingMap k g hg) _ ≫ liftedLoopingMap k f hf
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, X, X', _, g, f, _, _, _, hg, hf, hgf => by
    have h := liftedHomSpaceMap_whiskerRight_comp g f hg hg hf hf hgf hgf
    exact (liftedLoopingMap_congr k h _ (h ▸ liftedHomSpaceMap_idHom (X := X) _ hgf)).trans
      (liftedLoopingMap_whiskerRight_comp k _ _ _ _ _)

/-- The map of `k`-fold loopings induced by a map `Z` to `C` from the lift of a small `Γ`-object `A`
in (n+k)-uple simplicial spaces, such as a field theory on lifted bordisms: the natural
transformation to the `k`-fold looping of `C` at `c` from the lift of the `k`-fold looping of `A` at
an object `e` whose lift `Z` sends to `c`. Its component at `⟨m⟩` sends the lift of a `k`-fold loop
of `A⟨m⟩`, an iterated arrow with paths, to the image under `Z` of its lift.

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.23
Convention: A is small and enters the universe of C by liftGamma, level by level, and so does its looping; C is looped at the image c of the lifted base object, given with the equality h as an argument, on which the map does not depend. -/
def liftedLoopGammaMap {n : ℕ} (k : ℕ) {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + k)}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + k)} (Z : liftGamma.{w} A ⟶ C)
    {e : (A.obj (0 : ℕ)).Obj} {c : (C.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + k) => ⦋0⦌)).app (op ⦋0⦌) (ULift.up e) = c) :
    liftGamma.{w} (loopGamma k A e) ⟶ loopGamma k C c where
  app m := liftedLoopingMap k (Z.app m)
    (objMap_app_gammaBase_of_eq (A := liftGamma.{w} A) Z h m)
  naturality m m' g := by
    have h₀ : objMap (Z.app m ≫ C.map g) (ULift.up (gammaBase A e m)) = gammaBase C c m' :=
      (congrArg (objMap (C.map g)) (objMap_app_gammaBase_of_eq (A := liftGamma.{w} A) Z h m)).trans
        (objMap_map_gammaBase C c g)
    have h₁ := (congrArg (fun φ => objMap φ (ULift.up (gammaBase A e m))) (Z.naturality g)).trans h₀
    exact (liftedLoopingMap_whiskerRight_comp k (A.map g) (Z.app m') (objMap_map_gammaBase A e g) _
      h₁).symm.trans ((liftedLoopingMap_congr k (Z.naturality g) h₁ h₀).trans
        (liftedLoopingMap_comp k (Z.app m) (C.map g) _ (objMap_map_gammaBase C c g) h₀))

end Looping

section HomotopyCategory

variable {n : ℕ}

/-- The functor from the homotopy category of a small space `X` to that of its lift which sends an
object to its lift and the class of an arrow to the class of its lift. -/
def liftHoCat (X : NUpleSimplicialSpace.{0} (n + 1)) : hoCat X ⥤ hoCat (liftUple.{w} X) :=
  hoCat.lift (fun x => hoCat.mk (X := liftUple.{w} X) (ULift.up x))
    (fun x y => Quot.lift (fun a => hoCat.homMk (objMap (liftArrow X x y) (ULift.up a)))
      fun _ _ h => hoCat.homMk_eq_of_isEquivalentObj
        (isEquivalentObj_objMap (liftArrow X x y) (isEquivalentObj_up h)))
    (fun x => (congrArg hoCat.homMk (liftArrow_idHom X x)).trans (hoCat.homMk_idHom _))
    fun x y z t => by
      have c₁ := congrArg (fun φ => objMap φ (ULift.up t)) (liftWitness_compFirst.{w} X x y z)
      have c₂ := congrArg (fun φ => objMap φ (ULift.up t)) (liftWitness_compSecond.{w} X x y z)
      have c₃ := congrArg (fun φ => objMap φ (ULift.up t)) (liftWitness_compComposite.{w} X x y z)
      exact (congrArg₂ (fun a b => hoCat.homMk a ≫ hoCat.homMk b) c₁ c₂).trans
        ((hoCat.homMk_comp _).trans (congrArg hoCat.homMk c₃).symm)

/-- The functor between homotopy categories induced by a map `f` to `Y` from the lift of a small
(n+1)-uple simplicial space `X`: an object of `X` goes to the image under `f` of its lift, and the
class of an arrow to the class of the image of its lift.

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: stated for every map out of the lift of a small (n+1)-uple simplicial space; the source applies it to maps of n-fold Segal spaces, in one universe. -/
def liftedHoCatMap {X : NUpleSimplicialSpace.{0} (n + 1)} {Y : NUpleSimplicialSpace.{w} (n + 1)}
    (f : X ⋙ SSet.uliftFunctor.{w, 0} ⟶ Y) : hoCat X ⥤ hoCat Y :=
  liftHoCat X ⋙ hoCat.map f

end HomotopyCategory

end StandardForms.AnySize
