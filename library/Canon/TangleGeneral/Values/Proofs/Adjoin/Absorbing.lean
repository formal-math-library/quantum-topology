import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.TensorComplete
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.TangleGeneral.Values.Proofs.Adjoin.Retract

/-!
# A symmetric monoidal object around an `n`-fold Segal space without monoidal structure

The lemmas on universal caps are stated for symmetric monoidal targets, while the targets of the
tangle hypothesis have no such structure.  To a diagram `Y` we adjoin a unit and a sink, and let
the sum of any two elements of `Y` be the sink.  This is a strictly commutative monoid of
diagrams, hence a `Γ`-object, and `Y` is a summand of its value at `⟨1⟩`.  When `Y` is a complete
`n`-fold Segal space with an object, each value is a retract of a product of copies of `Y` and of
a discrete space, so that the `Γ`-object is symmetric monoidal complete.

## Main definitions

* `TangleGeneral.Values.Adjoined`: the commutative monoid on a type with a unit and a sink adjoined.
* `TangleGeneral.Values.adjoined Y`: the `Γ`-object, with `TangleGeneral.Values.adjoinedIn` the
  summand `Y`.

## Main results

* `TangleGeneral.Values.isSymmetricMonoidalComplete_adjoined`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat

namespace TangleGeneral.Values

/-- A type with a unit and a sink adjoined. -/
inductive Adjoined (α : Type u) : Type u
  | unit
  | sink
  | of (a : α)

namespace Adjoined

variable {α β γ : Type u}

/-- The sum: the unit is neutral and any other sum is the sink. -/
protected def add : Adjoined α → Adjoined α → Adjoined α
  | .unit, x => x
  | x, .unit => x
  | _, _ => .sink

instance : Zero (Adjoined α) := ⟨.unit⟩

instance : Add (Adjoined α) := ⟨Adjoined.add⟩

instance : AddCommMonoid (Adjoined α) where
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  zero_add x := by cases x <;> rfl
  add_zero x := by cases x <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  nsmul := nsmulRec

/-- Functoriality of the monoid. -/
def map (f : α → β) : Adjoined α →+ Adjoined β where
  toFun
    | .unit => .unit
    | .sink => .sink
    | .of a => .of (f a)
  map_zero' := rfl
  map_add' x y := by cases x <;> cases y <;> rfl

/-- The element of the type, or a given one for the two adjoined elements. -/
def getD (a : α) : Adjoined α → α
  | .of b => b
  | _ => a

/-- Which of the three kinds an element is. -/
def shape (x : Adjoined α) : Adjoined PUnit.{u + 1} :=
  map (fun _ => PUnit.unit) x

/-- The element of a given kind, made with a given element of the type. -/
def ofShape (a : α) (s : Adjoined PUnit.{u + 1}) : Adjoined α :=
  map (fun _ => a) s

/-- An element is recovered from its kind and its element of the type. -/
theorem ofShape_getD (a : α) (x : Adjoined α) : ofShape (getD a x) (shape x) = x := by
  cases x <;> rfl

/-- The element of the type commutes with maps. -/
theorem getD_map (f : α → β) (a : α) (x : Adjoined α) :
    getD (f a) (map f x) = f (getD a x) := by
  cases x <;> rfl

/-- The kind is kept by maps. -/
theorem shape_map (f : α → β) (x : Adjoined α) : shape (map f x) = shape x := by
  cases x <;> rfl

/-- Elements of a given kind commute with maps. -/
theorem map_ofShape (f : α → β) (a : α) (s : Adjoined PUnit.{u + 1}) :
    map f (ofShape a s) = ofShape (f a) s := by
  cases s <;> rfl

/-- The functor on types. -/
def functor : Type u ⥤ AddCommMonCat.{u} where
  obj α := AddCommMonCat.of (Adjoined α)
  map f := AddCommMonCat.ofHom (map f)
  map_id α := by
    ext x
    cases x <;> rfl
  map_comp f g := by
    ext x
    cases x <;> rfl

end Adjoined

variable {n : ℕ} (Y : NUpleSimplicialSpace.{u} n)

/-- The `Γ`-object of a diagram with a unit and a sink adjoined: at `⟨m⟩` and each level the
`m`-tuples of simplices or adjoined elements. -/
def adjoined : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  (Y ⋙ (Functor.whiskeringRight _ _ _).obj (Adjoined.functor ⋙ gammaSet) ⋙
    flipFunctor _ _ _).flip

/-- The summand `Y` of the value at `⟨1⟩`. -/
def adjoinedIn : Y ⟶ (adjoined Y).obj (1 : ℕ) where
  app k :=
    { app := fun l => ↾fun a _ => Adjoined.of a
      naturality := fun l l' θ => by
        ext a
        rfl }
  naturality k k' g := by
    ext l a
    rfl

variable {Y} (x : Y.Obj)

/-- The totally degenerate simplex of every level on an object. -/
def pointAt (k : (Fin n → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) : (Y.obj k).obj l :=
  (Y.map (toZero k.unop).op).app l
    ((Y.obj (op (zeroIndex n))).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x)

/-- Degenerate simplices restrict to degenerate simplices within a level. -/
theorem map_pointAt (k : (Fin n → SimplexCategory)ᵒᵖ) {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') :
    (Y.obj k).map θ (pointAt x k l) = pointAt x k l' := by
  refine (NatTrans.naturality_apply (Y.map (toZero k.unop).op) θ _).symm.trans
    (congrArg ((Y.map (toZero k.unop).op).app l') ?_)
  exact (Functor.map_comp_apply (Y.obj (op (zeroIndex n))) _ θ x).symm

/-- Degenerate simplices restrict to degenerate simplices between levels. -/
theorem app_pointAt {k k' : (Fin n → SimplexCategory)ᵒᵖ} (g : k ⟶ k')
    (l : SimplexCategoryᵒᵖ) : (Y.map g).app l (pointAt x k l) = pointAt x k' l := by
  have e : (toZero k.unop).op ≫ g = (toZero k'.unop).op :=
    Quiver.Hom.unop_inj (funext fun i =>
      (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm)
  rw [pointAt, pointAt, ← e, Functor.map_comp]
  rfl

/-- The retraction of the value at `⟨1⟩` onto the summand. -/
def adjoinedOut : (adjoined Y).obj (1 : ℕ) ⟶ Y where
  app k :=
    { app := fun l => ↾fun a : Fin 1 → Adjoined _ => Adjoined.getD (pointAt x k l) (a 0)
      naturality := fun l l' θ => by
        ext a
        change Adjoined.getD _ (Adjoined.map _ _) = _
        rw [← map_pointAt x k θ]
        exact Adjoined.getD_map _ _ _ }
  naturality k k' g := by
    ext l a
    change Adjoined.getD _ (Adjoined.map _ _) = _
    rw [← app_pointAt x g l]
    exact Adjoined.getD_map _ _ _

/-- The retraction restores the summand. -/
theorem adjoinedIn_adjoinedOut : adjoinedIn Y ≫ adjoinedOut x = 𝟙 Y := by
  ext k l a
  rfl

/-- The products of copies of `Y` and a discrete space with three points. -/
noncomputable def adjoinedPower (Y : NUpleSimplicialSpace.{u} n) :
    ℕ → NUpleSimplicialSpace.{u} n
  | 0 => NUpleSimplicialSpace.const n (discrete.obj PUnit)
  | m + 1 => (Y ⊗ NUpleSimplicialSpace.const n (discrete.obj (Adjoined PUnit))) ⊗
      adjoinedPower Y m

/-- Dropping the first entry of a tuple. -/
def adjoinedTail (Y : NUpleSimplicialSpace.{u} n) (m : ℕ) :
    (adjoined Y).obj (m + 1 : ℕ) ⟶ (adjoined Y).obj m where
  app k :=
    { app := fun l => ↾fun a => Fin.tail a
      naturality := fun l l' θ => by
        ext a
        rfl }
  naturality k k' g := by
    ext l a
    rfl

/-- The first entry of a tuple, as a simplex of `Y` and a kind. -/
def adjoinedHead (m : ℕ) :
    (adjoined Y).obj (m + 1 : ℕ) ⟶
      Y ⊗ NUpleSimplicialSpace.const n (discrete.obj (Adjoined PUnit)) :=
  lift
    { app := fun k =>
        { app := fun l => ↾fun a : Fin (m + 1) → Adjoined _ =>
            Adjoined.getD (pointAt x k l) (a 0)
          naturality := fun l l' θ => by
            ext a
            change Adjoined.getD _ (Adjoined.map _ _) = _
            rw [← map_pointAt x k θ]
            exact Adjoined.getD_map _ _ _ }
      naturality := fun k k' g => by
        ext l a
        change Adjoined.getD _ (Adjoined.map _ _) = _
        rw [← app_pointAt x g l]
        exact Adjoined.getD_map _ _ _ }
    { app := fun k =>
        { app := fun l => ↾fun a : Fin (m + 1) → Adjoined _ => Adjoined.shape (a 0)
          naturality := fun l l' θ => by
            ext a
            exact Adjoined.shape_map _ _ }
      naturality := fun k k' g => by
        ext l a
        exact Adjoined.shape_map _ _ }

/-- A pair of a first entry, read as a simplex and a kind, and a tail makes a tuple. -/
def adjoinedCons (Y : NUpleSimplicialSpace.{u} n) (m : ℕ) :
    (Y ⊗ NUpleSimplicialSpace.const n (discrete.obj (Adjoined PUnit))) ⊗ (adjoined Y).obj m ⟶
      (adjoined Y).obj (m + 1 : ℕ) where
  app k :=
    { app := fun l => ↾fun t => Fin.cons (Adjoined.ofShape t.1.1 t.1.2) t.2
      naturality := fun l l' θ => by
        ext t
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (Adjoined.map_ofShape ((Y.obj k).map θ) t.1.1 t.1.2).symm
        · rfl }
  naturality k k' g := by
    ext l t
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Adjoined.map_ofShape ((Y.map g).app l) t.1.1 t.1.2).symm
    · rfl

/-- The values of the `Γ`-object are retracts of the products. -/
theorem nonempty_retract_adjoinedPower (x : Y.Obj) :
    ∀ m : ℕ, Nonempty (Retract ((adjoined Y).obj m) (adjoinedPower Y m))
  | 0 => ⟨{
      i := { app := fun k => { app := fun l => ↾fun _ => PUnit.unit }
             naturality := fun k k' g => rfl }
      r := { app := fun k =>
               { app := fun l => ↾fun _ => (Fin.elim0 : Fin 0 → Adjoined ((Y.obj k).obj l))
                 naturality := fun l l' θ => by
                   ext a
                   funext i
                   exact i.elim0 }
             naturality := fun k k' g => by
               ext l a
               funext i
               exact i.elim0 }
      retract := by
        ext k l a
        funext i
        exact i.elim0 }⟩
  | m + 1 => by
      obtain ⟨h⟩ := nonempty_retract_adjoinedPower x m
      refine ⟨{ i := lift (adjoinedHead x m) (adjoinedTail Y m ≫ h.i)
                r := (_ ◁ h.r) ≫ adjoinedCons Y m
                retract := ?_ }⟩
      ext k l a
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Adjoined.ofShape_getD _ _
      · exact congrFun (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app h.retract k) l) (Fin.tail a)) j

/-- The values of the `Γ`-object of a complete `n`-fold Segal space with an object are complete
`n`-fold Segal spaces. -/
theorem isCompleteNFoldSegal_adjoined (hY : IsCompleteNFoldSegal Y) (x : Y.Obj) (m : ℕ) :
    IsCompleteNFoldSegal ((adjoined Y).obj m) := by
  obtain ⟨h⟩ := nonempty_retract_adjoinedPower x m
  refine isCompleteNFoldSegal_of_retract h ?_
  clear h
  induction m with
  | zero =>
    have := discrete_kanComplex (S := PUnit.{u + 1})
    exact isCompleteNFoldSegal_const_of_kanComplex n _
  | succ m ih =>
    have := discrete_kanComplex (S := Adjoined PUnit.{u + 1})
    exact (hY.tensor (isCompleteNFoldSegal_const_of_kanComplex n _)).tensor ih

variable (Y) in
/-- At every level the tuples are the product of their entries. -/
theorem isWeakEquivalence_segal_adjoined (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => ((adjoined Y).map (SegalGamma.segalMorphism m β)).app k) := by
  let p := fun β : Fin m => ((adjoined Y).map (SegalGamma.segalMorphism m β)).app k
  have e : ∀ (β : Fin m) (l : SimplexCategoryᵒᵖ) (a : Fin m → Adjoined ((Y.obj k).obj l)),
      (p β).app l a = fun _ => a β := fun β l a =>
    gammaConst_map_segalMorphism (n := n) m β a k l
  let c : Fan fun _ : Fin m => ((adjoined Y).obj (1 : ℕ)).obj k := Fan.mk _ p
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun s =>
      { app := fun l => ↾fun t β => ((s.proj β).app l t : Fin 1 → Adjoined _) 0
        naturality := fun l l' θ => by
          ext t
          funext β
          exact congrFun (NatTrans.naturality_apply (s.proj β) θ t) 0 })
    (fun s β => by
      ext l t
      refine (e β l _).trans (funext fun i => ?_)
      exact congrArg _ (Subsingleton.elim 0 i))
    fun s f hf => by
      ext l t
      funext β
      have := congrArg (fun q => q.app l t) (hf β)
      exact (congrFun (e β l (f.app l t)) 0).symm.trans (congrFun this 0)
  have h : (Pi.lift p) = (hc.conePointUniqueUpToIso (productIsProduct _)).hom :=
    Limits.Pi.hom_ext _ _ fun β => (Pi.lift_π p β).trans
      (hc.conePointUniqueUpToIso_hom_comp (productIsProduct _) ⟨β⟩).symm
  exact h ▸ isWeakEquivalence_of_isIso _

/-- The `Γ`-object of a complete `n`-fold Segal space with an object is a symmetric monoidal
complete `n`-fold Segal space. -/
theorem isSymmetricMonoidalComplete_adjoined (hY : IsCompleteNFoldSegal Y) (x : Y.Obj) :
    IsSymmetricMonoidalComplete (adjoined Y) :=
  ⟨⟨fun m => (isCompleteNFoldSegal_adjoined hY x m).1, isWeakEquivalence_segal_adjoined Y⟩,
    isCompleteNFoldSegal_adjoined hY x⟩

end TangleGeneral.Values
