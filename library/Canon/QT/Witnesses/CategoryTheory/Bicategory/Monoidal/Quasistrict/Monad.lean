import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict.Monad

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Quasistrict.Monad

/-- The locally discrete 2-category of the poset `(ℕ, ≤)`. -/
abbrev NatLE : Type := LocallyDiscrete ℕ

instance (a b : NatLE) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by rcases f with ⟨f⟩; rcases g with ⟨g⟩; congr; exact Subsingleton.elim _ _⟩

instance (a b : NatLE) (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  ⟨fun η θ => by rcases η with ⟨⟨η⟩⟩; rcases θ with ⟨⟨θ⟩⟩; rfl⟩

theorem obj_ext {a b : NatLE} (h : a.as = b.as) : a = b := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; cases h; rfl

/-- The 1-cell `a ⟶ b` for `a ≤ b`. -/
def le1 {a b : NatLE} (h : a.as ≤ b.as) : a ⟶ b := ⟨homOfLE h⟩

theorem le_of_hom {a b : NatLE} (f : a ⟶ b) : a.as ≤ b.as := leOfHom f.as

/-- The unique 2-isomorphism between parallel 1-cells. -/
def thinIso {a b : NatLE} (f g : a ⟶ b) : f ≅ g := eqToIso (Subsingleton.elim f g)

theorem heq₁ {a b c d : NatLE} (f : a ⟶ b) (g : c ⟶ d) (h₁ : a.as = c.as) (h₂ : b.as = d.as) :
    HEq f g := by
  obtain rfl := obj_ext h₁; obtain rfl := obj_ext h₂
  exact heq_of_eq (Subsingleton.elim _ _)

theorem heq₂ {a b c d : NatLE} {f g : a ⟶ b} {f' g' : c ⟶ d} (η : f ⟶ g) (θ : f' ⟶ g')
    (h₁ : a.as = c.as) (h₂ : b.as = d.as) : HEq η θ := by
  obtain rfl := obj_ext h₁; obtain rfl := obj_ext h₂
  obtain rfl := Subsingleton.elim f f'; obtain rfl := Subsingleton.elim g g'
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The pseudofunctor into `NatLE` given by a monotone map on objects. -/
def thinFunctor {B : Type*} [Bicategory B] (o : B → NatLE)
    (m : ∀ {a b : B}, (a ⟶ b) → (o a).as ≤ (o b).as) : B ⥤ᵖ NatLE where
  obj := o
  map f := le1 (m f)
  map₂ _ := eqToHom (Subsingleton.elim _ _)
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId _ := thinIso _ _
  mapComp _ _ := thinIso _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- A strong transformation between pseudofunctors into `NatLE`, pointwise `≤` on objects. -/
def thinTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ NatLE)
    (h : ∀ x, (F.obj x).as ≤ (G.obj x).as) : F ⟶ G where
  app x := le1 (h x)
  naturality _ := thinIso _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- Any two strong transformations into `NatLE` are isomorphic. -/
def thinModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ NatLE} (η θ : F ⟶ G) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => thinIso _ _) (fun _ => Subsingleton.elim _ _)

/-- Pseudofunctors into `NatLE` agreeing on objects are equivalent. -/
def thinEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ NatLE)
    (h : ∀ x, (F.obj x).as = (G.obj x).as) : F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := thinTrans F G fun x => (h x).le)
    (g := thinTrans G F fun x => (h x).ge) (thinModIso _ _) (thinModIso _ _)

/-- The tensor `+` with its associator. -/
def natS : TensorAssociator NatLE :=
  ⟨thinFunctor (fun p => ⟨p.1.as + p.2.as⟩) fun f => add_le_add (le_of_hom f.1) (le_of_hom f.2),
    thinEquiv _ _ fun _ => add_assoc _ _ _⟩

@[simp] theorem natS_tensorObj_as (a b : NatLE) : (natS.tensorObj a b).as = a.as + b.as := rfl

/-- The pentagonator. -/
def natπ : Pentagonator natS :=
  ⟨fun _ _ _ _ => thinIso _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem natπ_associahedron : natπ.Associahedron := fun _ _ _ _ _ => Subsingleton.elim _ _

/-- The unit `0` with its unitors. -/
def natU : TensorUnit natS :=
  ⟨⟨0⟩, thinEquiv _ _ fun _ => zero_add _, thinEquiv _ _ fun _ => add_zero _⟩

/-- The 2-unitors. -/
def natν : TwoUnitors natU :=
  ⟨fun _ _ => thinIso _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ => thinIso _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ => thinIso _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- The symmetric monoidal structure: braiding `a + b ≤ b + a` from commutativity. -/
def natSm : SymmetricMonoidalBicategory natS natπ natπ_associahedron natU natν :=
  ⟨⟨⟨thinEquiv _ _ fun _ => add_comm _ _,
    ⟨fun _ _ _ => thinIso _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => thinIso _ _, fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ _ => thinIso _ _, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

theorem nat_isCubical : natS.tensor.IsCubical :=
  ⟨fun _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩,
    fun _ _ _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩,
    fun _ _ _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩⟩

/-- `(NatLE, +, 0)` is a Gray monoid (a strict monoidal 2-category). -/
theorem nat_isGrayMonoid : IsGrayMonoid natS natπ natν := by
  constructor <;> intros <;> first
    | exact nat_isCubical
    | (apply obj_ext; simp [add_assoc]; try rfl)
    | exact Subsingleton.elim _ _
    | exact ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
    | exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- `(NatLE, +, 0)` with the symmetry `a + b ≤ b + a` is a Crans semistrict symmetric monoidal
2-category. -/
theorem nat_isCransSemistrict : IsCransSemistrict natSm := by
  constructor <;> intros <;> first
    | exact nat_isGrayMonoid
    | exact ⟨obj_ext (by simp [add_comm]; try rfl), Subsingleton.elim _ _⟩
    | exact ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩

/-- `(NatLE, +, 0)` with the symmetry `a + b ≤ b + a` is a quasistrict symmetric monoidal
2-category: the hexagonators, the syllepsis, the full twist, the braiding naturality cells at
identities and the interchangers at braiding components are all identities. -/
theorem nat_isQuasistrict : IsQuasistrict natSm := by
  constructor <;> intros <;> first
    | exact nat_isCransSemistrict
    | exact ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩

/-- `(NatLE, +, 0)`, bundled as a small quasistrict symmetric monoidal 2-category. -/
def natQuasistrict : QuasistrictSymmetricMonoidalBicat where
  carrier := NatLE
  tensor := natS
  pentagonator := natπ
  associahedron := natπ_associahedron
  unit := natU
  coherentUnitors := ⟨natν, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  str := natSm
  isQuasistrict := nat_isQuasistrict

end QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Quasistrict.Monad

