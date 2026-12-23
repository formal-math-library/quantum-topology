import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Spine

/-!
# Families of 1-cells over a preorder and their spines

Let `o i` be objects of a bicategory for the elements `i` of a preorder.  A family of 1-cells along
these objects has a 1-cell for every pair `i ≤ j`, with coherent isomorphisms for composites and
units: it is a pseudofunctor from the preorder that has the given values on objects.  Over
`{0, …, r}` a family is determined by its 1-cells at the pairs of consecutive indices, and every
string of 1-cells occurs.

## Main definitions and results

* `PrTensor.OrderFamily o`: the category of families.
* `PrTensor.OrderFamily.restrict`: the restriction along a monotone map.
* `PrTensor.OrderFamily.spineEquivalence`: families over `{0, …, r}` are determined by their
  1-cells at the pairs of consecutive indices.
-/

universe w v u

open CategoryTheory Bicategory FreeBicategory

noncomputable section

namespace PrTensor

open ComparisonTheorems.TCPresentation (Chain Str associator_compare hcomp_compare hcomp_comp
  leftUnitor_compare lift_whiskerLeft lift_whiskerRight rightUnitor_compare)

variable {E : Type u} [Bicategory.{w, v} E] {P Q : Type} [Preorder P] [Preorder Q]

/-- A *family of 1-cells* along the objects `o i` of a bicategory, for the elements `i` of a
preorder: a 1-cell for every pair `i ≤ j` with coherent isomorphisms for composites and units. -/
structure OrderFamily (o : P → E) where
  /-- The 1-cell at a pair of indices. -/
  cell (i j : P) (h : i ≤ j) : o i ⟶ o j
  /-- The composites of the 1-cells. -/
  compIso {i j l : P} (h : i ≤ j) (h' : j ≤ l) : cell i j h ≫ cell j l h' ≅ cell i l (h.trans h')
  /-- The 1-cells over an index are identities. -/
  unitIso (i : P) : 𝟙 (o i) ≅ cell i i le_rfl
  compIso_assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) :
    (compIso h h').hom ▷ cell l p h'' ≫ (compIso (h.trans h') h'').hom =
      (α_ _ _ _).hom ≫ cell i j h ◁ (compIso h' h'').hom ≫ (compIso h (h'.trans h'')).hom
  compIso_lu {i j : P} (h : i ≤ j) :
    (unitIso i).hom ▷ cell i j h ≫ (compIso le_rfl h).hom = (λ_ (cell i j h)).hom
  compIso_ru {i j : P} (h : i ≤ j) :
    cell i j h ◁ (unitIso j).hom ≫ (compIso h le_rfl).hom = (ρ_ (cell i j h)).hom

namespace OrderFamily

variable {o : P → E}

/-- A morphism of families of 1-cells: 2-cells that respect composites and units. -/
@[ext]
structure Hom (x y : OrderFamily o) where
  /-- The 2-cell at a pair of indices. -/
  app (i j : P) (h : i ≤ j) : x.cell i j h ⟶ y.cell i j h
  comp_comm {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (x.compIso h h').hom ≫ app i l (h.trans h') =
      (app i j h ▷ x.cell j l h' ≫ y.cell i j h ◁ app j l h') ≫ (y.compIso h h').hom
  unit_comm (i : P) : (x.unitIso i).hom ≫ app i i le_rfl = (y.unitIso i).hom

/-- The families of 1-cells and their morphisms form a category. -/
instance : Category (OrderFamily o) where
  Hom := Hom
  id x := ⟨fun _ _ _ => 𝟙 _, fun h h' => by simp, fun _ => Category.comp_id _⟩
  comp f g := ⟨fun i j h => f.app i j h ≫ g.app i j h, fun h h' => by
    rw [← Category.assoc, f.comp_comm, Category.assoc, g.comp_comm, ← Category.assoc, hcomp_comp],
    fun i => by rw [← Category.assoc, f.unit_comm, g.unit_comm]⟩
  id_comp _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- Morphisms of families are equal if their 2-cells are. -/
@[ext]
theorem hom_ext {x y : OrderFamily o} {f g : x ⟶ y}
    (h : ∀ (i j : P) (h : i ≤ j), f.app i j h = g.app i j h) : f = g :=
  Hom.ext (funext fun i => funext fun j => funext fun l => h i j l)

/-- Invertible 2-cells that form a morphism of families form an invertible one. -/
def isoMk {x y : OrderFamily o} (u : ∀ (i j : P) (h : i ≤ j), x.cell i j h ≅ y.cell i j h)
    (comp_comm : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      (x.compIso h h').hom ≫ (u i l (h.trans h')).hom =
        ((u i j h).hom ▷ x.cell j l h' ≫ y.cell i j h ◁ (u j l h').hom) ≫ (y.compIso h h').hom)
    (unit_comm : ∀ i, (x.unitIso i).hom ≫ (u i i le_rfl).hom = (y.unitIso i).hom) : x ≅ y where
  hom := ⟨fun i j h => (u i j h).hom, comp_comm, unit_comm⟩
  inv := ⟨fun i j h => (u i j h).inv, fun {i j l} h h' => by
      rw [Iso.comp_inv_eq, Category.assoc, comp_comm, ← Category.assoc, hcomp_comp]
      simp, fun i => by rw [Iso.comp_inv_eq, unit_comm]⟩
  hom_inv_id := hom_ext fun i j h => (u i j h).hom_inv_id
  inv_hom_id := hom_ext fun i j h => (u i j h).inv_hom_id

variable (o) in
/-- The restriction of families along a monotone map. -/
@[simps]
def restrict (f : Q →o P) : OrderFamily o ⥤ OrderFamily (o ∘ f) where
  obj x :=
    { cell := fun i j h => x.cell (f i) (f j) (f.monotone h)
      compIso := fun h h' => x.compIso (f.monotone h) (f.monotone h')
      unitIso := fun i => x.unitIso (f i)
      compIso_assoc := fun h h' h'' =>
        x.compIso_assoc (f.monotone h) (f.monotone h') (f.monotone h'')
      compIso_lu := fun h => x.compIso_lu (f.monotone h)
      compIso_ru := fun h => x.compIso_ru (f.monotone h) }
  map u := ⟨fun i j h => u.app (f i) (f j) (f.monotone h),
    fun h h' => u.comp_comm (f.monotone h) (f.monotone h'), fun i => u.unit_comm (f i)⟩

/-! ### Families over `{0, …, r}` -/

section Spine

variable {r : ℕ} {o : Fin (r + 1) → E}

variable (o) in
/-- The spine of a family: its 1-cells at the pairs of consecutive indices. -/
@[simps]
def spine : OrderFamily o ⥤ Str o where
  obj x t := x.cell t.castSucc t.succ Fin.castSucc_lt_succ.le
  map f t := f.app t.castSucc t.succ Fin.castSucc_lt_succ.le

/-- The index `i` as an object of the free bicategory on the arrows of a string. -/
abbrev node (i : Fin (r + 1)) : FreeBicategory (Chain r) :=
  i

/-- The formal composite of the arrows from an index to a later one. -/
abbrev interval {i j : Fin (r + 1)} (h : i ≤ j) : node i ⟶ node j :=
  Chain.word h

/-- The composite of the composites over two intervals is the one over their union. -/
abbrev joinIso {i j l : Fin (r + 1)} (h : i ≤ j) (h' : j ≤ l) :
    interval h ≫ interval h' ≅ interval (h.trans h') :=
  Chain.isoOfHom _ _

/-- The composite over an interval without arrows is the identity. -/
abbrev emptyIso (i : Fin (r + 1)) : 𝟙 (node i) ≅ interval le_rfl :=
  Chain.isoOfHom _ _

/-- The first index of a formal composite is at most the second. -/
theorem node_le : ∀ {i j : Chain r} (_ : FreeBicategory.Hom i j), (show Fin (r + 1) from i) ≤ j
  | _, _, .of ⟨_, rfl, rfl⟩ => Fin.castSucc_lt_succ.le
  | _, _, .id _ => le_refl _
  | _, _, .comp v v' => (node_le v).trans (node_le v')

/-- The extension of a string to formal composites. -/
abbrev extend (s : Str o) : FreeBicategory (Chain r) ⥤ᵖ E :=
  FreeBicategory.lift s.toPrefunctor

/-- The family with a given spine: its 1-cells are the composites of those of the spine. -/
def ofStr (s : Str o) : OrderFamily o where
  cell _ _ h := (extend s).map (interval h)
  compIso h h' := (extend s).map₂Iso (joinIso h h')
  unitIso i := (extend s).map₂Iso (emptyIso i)
  compIso_assoc h h' h'' := by
    have e := congrArg (extend s).map₂ (Chain.hom_eq
      ((joinIso h h').hom ▷ interval h'' ≫ (joinIso (h.trans h') h'').hom)
      ((α_ _ _ _).hom ≫ interval h ◁ (joinIso h' h'').hom ≫ (joinIso h (h'.trans h'')).hom))
    exact (congrArg (· ≫ _) (lift_whiskerRight _ _ _)).symm.trans
      (((extend s).map₂_comp _ _).symm.trans (e.trans (((extend s).map₂_comp _ _).trans
        (congrArg (_ ≫ ·) (((extend s).map₂_comp _ _).trans
          (congrArg (· ≫ _) (lift_whiskerLeft _ _ _)))))))
  compIso_lu {i _} h := by
    have e := congrArg (extend s).map₂ (Chain.hom_eq
      ((emptyIso i).hom ▷ interval h ≫ (joinIso le_rfl h).hom) (λ_ _).hom)
    exact (congrArg (· ≫ _) (lift_whiskerRight _ _ _)).symm.trans
      (((extend s).map₂_comp _ _).symm.trans e)
  compIso_ru {_ j} h := by
    have e := congrArg (extend s).map₂ (Chain.hom_eq
      (interval h ◁ (emptyIso j).hom ≫ (joinIso h le_rfl).hom) (ρ_ _).hom)
    exact (congrArg (· ≫ _) (lift_whiskerLeft _ _ _)).symm.trans
      (((extend s).map₂_comp _ _).symm.trans e)

variable (o) in
/-- The families with given spines. -/
def ofSpine : Str o ⥤ OrderFamily o where
  obj := ofStr
  map f :=
    { app _ _ h := Str.mapHom f (interval h)
      comp_comm h h' := Str.map₂_mapHom f (joinIso h h').hom
      unit_comm i := (Str.map₂_mapHom f (emptyIso i).hom).trans (Category.id_comp _) }
  map_id _ := hom_ext fun _ _ _ => Str.mapHom_id _ _
  map_comp f g := hom_ext fun _ _ h => Str.mapHom_comp f g (interval h)

variable (o) in
/-- The spine of the family with a given spine is this spine. -/
theorem ofSpine_comp_spine : ofSpine o ⋙ spine o = 𝟭 (Str o) :=
  Functor.pi_ext _ _ fun t => congrArg (fun v => Str.compose o v) (Chain.word_step t)

section

variable (x : OrderFamily o)

/-- The composites of the 1-cells of the spine of a family are the 1-cells of the family. -/
def composeIso : ∀ {i j : Chain r} (v : FreeBicategory.Hom i j),
    liftHom ((spine o).obj x).toPrefunctor v ≅ x.cell i j (node_le v)
  | _, _, .of ⟨_, rfl, rfl⟩ => Iso.refl _
  | _, _, .id i => x.unitIso i
  | _, _, .comp v v' => whiskerRightIso (composeIso v) _ ≪≫ whiskerLeftIso _ (composeIso v') ≪≫
      x.compIso (node_le v) (node_le v')

/-- The identification of composites with 1-cells, for a composite of two formal composites. -/
theorem composeIso_mul {i j l : FreeBicategory (Chain r)} (v : i ⟶ j) (v' : j ⟶ l) :
    (composeIso x (v ≫ v')).hom = (composeIso x v).hom ▷ _ ≫
      x.cell _ _ (node_le v) ◁ (composeIso x v').hom ≫
        (x.compIso (node_le v) (node_le v')).hom :=
  rfl

/-- The identification of the composites with the 1-cells of a family is natural in the formal
composite. -/
theorem map₂_composeIso {i j : FreeBicategory (Chain r)} {v v' : i ⟶ j} (η : v ⟶ v') :
    (extend ((spine o).obj x)).map₂ η ≫ (composeIso x v').hom = (composeIso x v).hom := by
  rcases η with ⟨η'⟩
  clear η
  change liftHom₂ ((spine o).obj x).toPrefunctor η' ≫ (composeIso x _).hom =
    (composeIso x _).hom
  induction η' with
  | id => exact Category.id_comp _
  | vcomp η θ h h' => exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans h)
  | @whisker_left a b c v g g' η h =>
    change liftHom _ v ◁ liftHom₂ _ η ≫ (composeIso x (v ≫ g')).hom = (composeIso x (v ≫ g)).hom
    rw [composeIso_mul, composeIso_mul, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, h]
  | @whisker_right a b c g g' v η h =>
    change liftHom₂ _ η ▷ liftHom _ v ≫ (composeIso x (g' ≫ v)).hom = (composeIso x (g ≫ v)).hom
    rw [composeIso_mul, composeIso_mul, ← comp_whiskerRight_assoc, h]
  | associator f g h => exact associator_compare _ _ _ (x.compIso_assoc _ _ _)
  | associator_inv f g h =>
    exact (Iso.inv_comp_eq _).2 (associator_compare _ _ _ (x.compIso_assoc _ _ _)).symm
  | right_unitor f => exact rightUnitor_compare _ (x.compIso_ru _)
  | right_unitor_inv f =>
    exact (Iso.inv_comp_eq _).2 (rightUnitor_compare _ (x.compIso_ru _)).symm
  | left_unitor f => exact leftUnitor_compare _ (x.compIso_lu _)
  | left_unitor_inv f => exact (Iso.inv_comp_eq _).2 (leftUnitor_compare _ (x.compIso_lu _)).symm

end

/-- The identification of the composites with the 1-cells of a family is natural in the family. -/
theorem mapHom_composeIso {x y : OrderFamily o} (φ : x ⟶ y) {i j : Chain r}
    (v : FreeBicategory.Hom i j) :
    Str.mapHom ((spine o).map φ) v ≫ (composeIso y v).hom =
      (composeIso x v).hom ≫ φ.app i j (node_le v) := by
  induction v with
  | of a =>
    obtain ⟨t, rfl, rfl⟩ := a
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | id i => exact (Category.id_comp _).trans (φ.unit_comm i).symm
  | comp v v' h h' => exact hcomp_compare h h' (φ.comp_comm (node_le v) (node_le v'))

variable (o) in
/-- A family is the family with its spine, naturally. -/
def spineIso : spine o ⋙ ofSpine o ≅ 𝟭 (OrderFamily o) :=
  NatIso.ofComponents
    (fun x => isoMk (fun _ _ h => composeIso x (interval h))
      (fun h h' => (map₂_composeIso x (joinIso h h').hom).trans (Category.assoc _ _ _).symm)
      (fun i => map₂_composeIso x (emptyIso i).hom))
    fun φ => hom_ext fun _ _ h => mapHom_composeIso φ (interval h)

variable (o) in
/-- The families over `{0, …, r}` are determined by their spines. -/
def spineEquivalence : OrderFamily o ≌ Str o :=
  .mk (spine o) (ofSpine o) (spineIso o).symm (eqToIso (ofSpine_comp_spine o))

instance : (spine o).IsEquivalence :=
  inferInstanceAs (spineEquivalence o).functor.IsEquivalence

end Spine

end OrderFamily

end PrTensor
