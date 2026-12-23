import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Moves
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelBicategory
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelWords

/-!
# Charts of points of level diagrams at places

The restriction of a level diagram to a place has its points, which are a chart of a finite family
of categories.  A morphism of level diagrams and a morphism of places give a 1-cell of charts: a
point is sent to the restriction of its image.  So the charts are the values of a normal
pseudofunctor of two variables, a level diagram and a place.

## Main definitions

* `BraidedDualizability.TensModel.placeChart`: the points at a place, as a chart.
* `BraidedDualizability.TensModel.placeArrows`: the 1-cells of morphisms of level diagrams and of
  places.
* `BraidedDualizability.TensModel.levelCharts`: the pseudofunctor of two variables.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory PrTensor

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation (TwoVariableCore)
open ComparisonTheorems.TCPresentation.Points (Place Uses singleColour)

variable {k : Type w} [Field k] {m a : ℕ} {L M O : LevelData k m (Fin (a + 1))}

/-- A map of subsets, between the subsets that index level diagrams. -/
abbrev levelColour {m m' : ℕ} (φ : Canon.ColourMap m' m) : ColourMap m' m :=
  ⟨φ.toFun, φ.map_sum, φ.map_empty⟩

namespace LevelPoint

/-- The components of an equality of points of a level diagram. -/
theorem eqToHom_cell {n : ℕ} {P : Type} [Preorder P] {L : LevelData k n P} {x y : LevelPoint L}
    (h : x = y) (S : Fin n → Bool) {i j : P} (e : i ≤ j) :
    ((eqToHom h).app S).app i j e = eqToHom (congrArg (fun x => x.cell S e) h) := by
  subst h
  rfl

/-- Morphisms of points of a level diagram are equal if their cells are. -/
theorem hom_ext_cell {n : ℕ} {P : Type} [Preorder P] {L : LevelData k n P} {x y : LevelPoint L}
    {f g : x ⟶ y} (h : ∀ (S : Fin n → Bool) {i j : P} (e : i ≤ j),
      (f.app S).app i j e = (g.app S).app i j e) : f = g :=
  hom_ext fun S => CollagePoint.hom_ext fun _ _ e => h S e

section

variable {n : ℕ} {P : Type} [Preorder P] {L L' L'' : LevelData k n P}

/-- A morphism of points with given cells that are those of another morphism. -/
def homCopy {x y : LevelPoint L} (f : x ⟶ y)
    (c : ∀ (S : Fin n → Bool) (i j : P) (h : i ≤ j), x.cell S h ⟶ y.cell S h)
    (hc : ∀ S i j h, c S i j h = (f.app S).app i j h) : x ⟶ y where
  app S :=
    { app := c S
      comp_comm := fun h h' => by
        rw [hc, hc, hc]
        exact (f.app S).comp_comm h h'
      unit_comm := fun i => by
        rw [hc]
        exact (f.app S).unit_comm i }
  mulIso_comm s i j h := by
    change _ ≫ c _ i j h = (L.prod s).map h (c _ i j h) (c _ i j h) ≫ _
    rw [hc, hc, hc]
    exact f.mulIso_comm s h
  oneIso_comm hE i j h := by
    change _ ≫ c _ i j h = _
    rw [hc]
    exact f.oneIso_comm hE h

/-- The images of points under a composite are the images of their images. -/
def pushCompIso (F : LevelHom L L') (G : LevelHom L' L'') : push F ⋙ push G ≅ push (F.comp G) :=
  NatIso.ofComponents (fun x =>
    { hom := homCopy (eqToHom (pushObj_comp F G x)) (fun _ _ _ _ => 𝟙 _)
        fun S _ _ h => (eqToHom_cell (pushObj_comp F G x) S h).symm
      inv := homCopy (eqToHom (pushObj_comp F G x).symm) (fun _ _ _ _ => 𝟙 _)
        fun S _ _ h => (eqToHom_cell (pushObj_comp F G x).symm S h).symm
      hom_inv_id := hom_ext_cell fun _ _ _ _ => Category.comp_id _
      inv_hom_id := hom_ext_cell fun _ _ _ _ => Category.comp_id _ })
    fun _ => hom_ext_cell fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- The images of points under the identity are the points. -/
theorem push_id (L : LevelData k n P) : push (LevelHom.id L) = 𝟭 (LevelPoint L) :=
  CategoryTheory.Functor.ext pushObj_id fun x y u => hom_ext_cell fun S i j e => by
    refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ (u.app S).app i j e ≫ b)
      (eqToHom_cell (pushObj_id x) S e) (eqToHom_cell (pushObj_id y).symm S e)).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end

variable {n n' n'' r r' r'' : ℕ} {φ₀ : Canon.ColourMap n m} {f₀ : Fin (r + 1) →o Fin (a + 1)}
  {φ : Canon.ColourMap n' n} {f : Fin (r' + 1) →o Fin (r + 1)} {φ' : Canon.ColourMap n'' n'}
  {f' : Fin (r'' + 1) →o Fin (r' + 1)}

/-- The restriction of the image of a point under a morphism of level diagrams. -/
def move (F : LevelHom L M) : ∀ {φ₁ : Canon.ColourMap n' m} {f₁ : Fin (r' + 1) →o Fin (a + 1)},
    φ.comp φ₀ = φ₁ → f₀.comp f = f₁ →
      (LevelPoint (L.pullback (levelColour φ₀) f₀) ⥤ LevelPoint (M.pullback (levelColour φ₁) f₁))
  | _, _, rfl, rfl => push (F.pullback (levelColour φ₀) f₀) ⋙
      restrict (M.pullback (levelColour φ₀) f₀) (levelColour φ) f

/-- The transformation that an icon gives. -/
def moveMap {F G : LevelHom L M} (η : F ⟶ G) : ∀ {φ₁ : Canon.ColourMap n' m}
    {f₁ : Fin (r' + 1) →o Fin (a + 1)} (h : φ.comp φ₀ = φ₁) (h' : f₀.comp f = f₁),
      move F h h' ⟶ move G h h'
  | _, _, rfl, rfl => Functor.whiskerRight
      (pushIcon ((LevelHom.pullbackFunctor (levelColour φ₀) f₀).map η))
        (restrict (M.pullback (levelColour φ₀) f₀) (levelColour φ) f)

/-- The images of points under two morphisms and two restrictions are those under the composite. -/
def moveComp (F : LevelHom L M) (G : LevelHom M O) :
    ∀ {φ₁ : Canon.ColourMap n' m} {f₁ : Fin (r' + 1) →o Fin (a + 1)} {φ₂ : Canon.ColourMap n'' m}
      {f₂ : Fin (r'' + 1) →o Fin (a + 1)} (h₁ : φ.comp φ₀ = φ₁) (h₂ : f₀.comp f = f₁)
      (h₃ : φ'.comp φ₁ = φ₂) (h₄ : f₁.comp f' = f₂) (h₅ : (φ'.comp φ).comp φ₀ = φ₂)
      (h₆ : f₀.comp (f.comp f') = f₂), move F h₁ h₂ ⋙ move G h₃ h₄ ≅ move (F.comp G) h₅ h₆
  | _, _, _, _, rfl, rfl, rfl, rfl, _, _ => Functor.isoWhiskerRight
    (pushCompIso (F.pullback (levelColour φ₀) f₀) (G.pullback (levelColour φ₀) f₀))
      (restrict (O.pullback (levelColour φ₀) f₀) (levelColour (φ'.comp φ)) (f.comp f'))

end LevelPoint

variable {p q s : Place.{u} m a}

/-- The points of the restriction of a level diagram to a place, as a chart. -/
def placeChart (L : LevelData k m (Fin (a + 1))) (p : Place.{u} m a) : PrOp2.Chart k :=
  levelChart (L.pullback (levelColour p.colourMap) p.index) p.cells

/-- The restriction of the image of a point under a morphism of level diagrams, at places. -/
def placeMove (F : LevelHom L M) (u : p ⟶ q) :
    (placeChart L p).carrier ⥤ (placeChart M q).carrier :=
  LevelPoint.move F u.comp_colourMap u.comp_index

/-- The restriction of the image of a point is a 1-cell of charts. -/
theorem isHom_placeMove (F : LevelHom L M) (u : p ⟶ q) :
    PrOp2.Chart.IsHom (placeChart L p) (placeChart M q) (u.cellMap, placeMove F u) := by
  induction u using Place.Hom.ind with
  | _ φ f e α hα =>
    exact isHom_levelChart (L := L.pullback (levelColour p.colourMap) p.index) p.cells
      (F.pullback (levelColour p.colourMap) p.index) e (levelColour φ) f α hα

/-- The 1-cells between the charts of two level diagrams over a morphism of places. -/
def placeArrows (L M : LevelData k m (Fin (a + 1))) (u : p ⟶ q) :
    (L ⟶ M) ⥤ (placeChart L p ⟶ placeChart M q) where
  obj F := ⟨(u.cellMap, placeMove F u), isHom_placeMove F u⟩
  map η := ⟨LevelPoint.moveMap η u.comp_colourMap u.comp_index, rfl⟩
  map_id F := by
    induction u using Place.Hom.ind
    rfl
  map_comp η θ := by
    induction u using Place.Hom.ind
    rfl

/-- The 2-cells of composites. -/
def placeComp (F : L ⟶ M) (G : M ⟶ O) (u : p ⟶ q) (v : q ⟶ s) :
    (placeArrows L M u).obj F ≫ (placeArrows M O v).obj G ≅ (placeArrows L O (u ≫ v)).obj (F ≫ G) :=
  PrOp2.Chart.isoMk (F := (placeArrows L M u).obj F ≫ (placeArrows M O v).obj G)
    (G := (placeArrows L O (u ≫ v)).obj (F ≫ G))
    (LevelPoint.moveComp F G u.comp_colourMap u.comp_index v.comp_colourMap v.comp_index
      (u ≫ v).comp_colourMap (u ≫ v).comp_index) rfl

/-- The 2-cells between 1-cells of charts of level diagrams are equal if their cells are. -/
theorem placeHom_ext {f g : placeChart L p ⟶ placeChart M q} {η θ : f ⟶ g}
    (h : ∀ (x : LevelPoint (L.pullback (levelColour p.colourMap) p.index))
      (S : Fin q.colours → Bool) {i j : Fin (q.steps + 1)} (e : i ≤ j),
        ((η.natTrans.app x).app S).app i j e = ((θ.natTrans.app x).app S).app i j e) : η = θ :=
  PrOp2.Chart.hom₂_ext (NatTrans.ext (funext fun x => LevelPoint.hom_ext_cell fun S _ _ e =>
    h x S e))

/-- The cells of a 2-cell between 1-cells of charts of level diagrams are identities. -/
def HasIdentityCells {f g : placeChart L p ⟶ placeChart M q} (η : f ⟶ g) : Prop :=
  ∀ (x : LevelPoint (L.pullback (levelColour p.colourMap) p.index)) (S : Fin q.colours → Bool)
    {i j : Fin (q.steps + 1)} (e : i ≤ j),
    ∃ h : LevelPoint.cell (f.functor.obj x) S e = LevelPoint.cell (g.functor.obj x) S e,
      ((η.natTrans.app x).app S).app i j e = eqToHom h

namespace HasIdentityCells

variable {f g h : placeChart L p ⟶ placeChart M q} {η : f ⟶ g}

theorem eqToHom (e : f = g) : HasIdentityCells (eqToHom e) := by
  subst e
  exact fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem comp (hη : HasIdentityCells η) {θ : g ⟶ h} (hθ : HasIdentityCells θ) :
    HasIdentityCells (η ≫ θ) := fun x S _ _ e => by
  obtain ⟨h₁, e₁⟩ := hη x S e
  obtain ⟨h₂, e₂⟩ := hθ x S e
  exact ⟨h₁.trans h₂, (congrArg₂ (· ≫ ·) e₁ e₂).trans (eqToHom_trans _ _)⟩

theorem unique (hη : HasIdentityCells η) {θ : f ⟶ g} (hθ : HasIdentityCells θ) : η = θ :=
  placeHom_ext fun x S _ _ e => (hη x S e).choose_spec.trans (hθ x S e).choose_spec.symm

theorem whiskerLeft {f : placeChart L p ⟶ placeChart M q} {g h : placeChart M q ⟶ placeChart O s}
    {θ : g ⟶ h} (hθ : HasIdentityCells θ) : HasIdentityCells (f ◁ θ) :=
  fun x => hθ (f.functor.obj x)

theorem whiskerRight (hη : HasIdentityCells η) (F : M ⟶ O) (u : q ⟶ s) :
    HasIdentityCells (η ▷ (placeArrows M O u).obj F) := by
  induction u using Place.Hom.ind with
  | _ φ _ _ _ _ =>
    intro x S i j e
    obtain ⟨h, hη⟩ := hη x (φ.toFun S) _
    exact ⟨congrArg _ h, (congrArg ((F.hom _).app _ _ _).map hη).trans (eqToHom_map _ _)⟩

/-- The 2-cells of composites have identity cells. -/
theorem placeComp (F : L ⟶ M) (G : M ⟶ O) (u : p ⟶ q) (v : q ⟶ s) :
    HasIdentityCells (placeComp F G u v).hom ∧ HasIdentityCells (placeComp F G u v).inv := by
  induction u using Place.Hom.ind
  induction v using Place.Hom.ind
  exact ⟨fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- Icons whose cells are identities give 2-cells with identity cells. -/
theorem map {F G : L ⟶ M} (η : F ⟶ G) (h : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j)
    (X : (L.collage S).Cell i j e), ∃ h, LevelHom.Icon.cellApp η S e X = CategoryTheory.eqToHom h)
    (u : p ⟶ q) : HasIdentityCells ((placeArrows L M u).map η) := by
  induction u using Place.Hom.ind
  exact fun _ _ _ _ _ => h _ _ _

end HasIdentityCells

variable (k m a) in
/-- The charts of points of level diagrams at places, with their 1-cells and 2-cells. -/
def levelCore : TwoVariableCore (LevelData k m (Fin (a + 1))) (Place.{u} m a) (PrOp2.Chart k) where
  obj := placeChart
  map L M _ _ u := placeArrows L M u
  comp F G _ _ _ u v := (placeComp F G u v).symm
  map_id L p := PrOp2.Chart.hom_ext rfl (LevelPoint.push_id _)
  map_whiskerLeft F _ _ η _ _ _ u v := by
    induction u using Place.Hom.ind
    induction v using Place.Hom.ind
    exact placeHom_ext fun x S i j e => (cellApp_hcomp_left F η _ _ _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight η F _ _ _ u v := by
    induction u using Place.Hom.ind
    induction v using Place.Hom.ind
    exact placeHom_ext fun x S i j e => (cellApp_hcomp_right η F _ _ _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_leftUnitor F _ _ u := by
    refine HasIdentityCells.unique (.comp ?_ (.eqToHom _)) (.comp ?_ (.comp (.eqToHom _) ?_))
    · exact .map (λ_ F).hom (fun _ _ _ _ _ => ⟨rfl, rfl⟩) _
    · exact (HasIdentityCells.placeComp _ F _ u).2
    · exact fun _ _ _ _ _ => ⟨rfl, rfl⟩
  map_rightUnitor F _ _ u := by
    refine HasIdentityCells.unique (.comp ?_ (.eqToHom _)) (.comp ?_ (.comp (.eqToHom _) ?_))
    · exact .map (ρ_ F).hom (fun _ _ _ _ _ => ⟨rfl, rfl⟩) _
    · exact (HasIdentityCells.placeComp F _ u _).2
    · exact fun _ _ _ _ _ => ⟨rfl, rfl⟩
  map_associator F G H _ _ _ _ u v w := by
    refine HasIdentityCells.unique (.comp ?_ (.eqToHom _))
      (.comp ?_ (.comp ?_ (.comp ?_ (.comp ?_ ?_))))
    · exact .map (α_ F G H).hom (fun _ _ _ _ _ => ⟨rfl, rfl⟩) _
    · exact (HasIdentityCells.placeComp (F ≫ G) H (u ≫ v) w).2
    · exact (HasIdentityCells.placeComp F G u v).2.whiskerRight H w
    · exact fun _ _ _ _ _ => ⟨rfl, rfl⟩
    · exact (HasIdentityCells.placeComp G H v w).1.whiskerLeft
    · exact (HasIdentityCells.placeComp F (G ≫ H) u (v ≫ w)).1

variable (k m a) in
/-- The normal pseudofunctor of two variables that sends a level diagram and a place to the points
of the restriction of the level diagram to the place. -/
def levelCharts : StrictlyUnitaryPseudofunctor
    (LevelData k m (Fin (a + 1)) × LocallyDiscrete (Place.{u} m a)) (PrOp2.Chart k) :=
  (levelCore k m a).functor

end BraidedDualizability.TensModel
