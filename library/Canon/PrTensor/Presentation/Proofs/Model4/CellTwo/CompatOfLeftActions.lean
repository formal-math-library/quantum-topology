import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.ExchangePivot
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompatActions

/-!
# Comparison data from comparisons of left actions

A morphism of collages with comparisons of the left actions of the images of a category on all
cells, respecting associativity, units and exchanges, respects the central systems: its
comparisons at the points are those at the units of the collage, and they give back all others.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem.LeftComparisons`: comparisons of left actions.
* `BraidedDualizability.BrTensModel.CentralSystem.LeftComparisons.compat`: the comparison data.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.LeftComparisons.actLeft_compat`: the data give
  back the comparisons.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B B' : Collage k Q}
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}

namespace LiesOver

variable {F : CollageHom B B'} {i j : Q} {h : i ≤ j}

/-- A map lies over a map if this holds after composing both with the unit on the right. -/
theorem of_mulRight_unit {X Y : B.Cell i j h} {X' Y' : B'.Cell i j h}
    {a : X' ⟶ (F.app i j h).obj X} {b : Y' ⟶ (F.app i j h).obj Y} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    (e : LiesOver F (pairMap F h le_rfl a (F.ε j).hom) (pairMap F h le_rfl b (F.ε j).hom)
      (B'.mulRight h le_rfl f' (B'.unit j)) (B.mulRight h le_rfl f (B.unit j))) :
    LiesOver F a b f' f := by
  have := ((rightUnitor a).symm.comp e).comp (rightUnitor b)
  rw [Category.assoc, Category.assoc, B'.ru_naturality, B.ru_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at this
  exact this

/-- A map lies over a map if this holds after composing both with the unit on the left. -/
theorem of_mulLeft_unit {X Y : B.Cell i j h} {X' Y' : B'.Cell i j h}
    {a : X' ⟶ (F.app i j h).obj X} {b : Y' ⟶ (F.app i j h).obj Y} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    (e : LiesOver F (pairMap F le_rfl h (F.ε i).hom a) (pairMap F le_rfl h (F.ε i).hom b)
      (B'.mulLeft le_rfl h (B'.unit i) f') (B.mulLeft le_rfl h (B.unit i) f)) :
    LiesOver F a b f' f := by
  have := ((leftUnitor a).symm.comp e).comp (leftUnitor b)
  rw [Category.assoc, Category.assoc, B'.lu_naturality, B.lu_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at this
  exact this

end LiesOver

namespace CentralSystem

variable (F : CollageHom B B') (S : CentralSystem B A br) (S' : CentralSystem B' A br)

/-- Comparisons of the left actions of the images of `A` on all cells, respecting associativity,
units and exchanges. -/
structure LeftComparisons where
  /-- The comparison at an object and a cell. -/
  act : ∀ {p q : Q} (g : p ≤ q) (a : A) (X : B.Cell p q g),
    B'.mul le_rfl g ((S'.obj p).obj a) ((F.app p q g).obj X) ≅
      (F.app p q g).obj (B.mul le_rfl g ((S.obj p).obj a) X)
  /-- It is natural in the object. -/
  naturality_left : ∀ {p q : Q} (g : p ≤ q) {a b : A} (f : a ⟶ b) (X : B.Cell p q g),
    B'.mulRight le_rfl g ((S'.obj p).map f) ((F.app p q g).obj X) ≫ (act g b X).hom =
      (act g a X).hom ≫ (F.app p q g).map (B.mulRight le_rfl g ((S.obj p).map f) X)
  /-- It is natural in the cell. -/
  naturality_right : ∀ {p q : Q} (g : p ≤ q) (a : A) {X Y : B.Cell p q g} (f : X ⟶ Y),
    B'.mulLeft le_rfl g ((S'.obj p).obj a) ((F.app p q g).map f) ≫ (act g a Y).hom =
      (act g a X).hom ≫ (F.app p q g).map (B.mulLeft le_rfl g ((S.obj p).obj a) f)
  /-- It respects associativity. -/
  assoc : ∀ {p q : Q} (g : p ≤ q) (a a' : A) (X : B.Cell p q g),
    LiesOver F (act g (a ⊗ a') X).hom
      (B'.mulLeft le_rfl g ((S'.obj p).obj a) (act g a' X).hom ≫
        (act g a (B.mul le_rfl g ((S.obj p).obj a') X)).hom)
      (B'.mulRight le_rfl g (S'.μ p a a').inv ((F.app p q g).obj X) ≫
        (B'.assoc le_rfl le_rfl g _ _ _).hom)
      (B.mulRight le_rfl g (S.μ p a a').inv X ≫ (B.assoc le_rfl le_rfl g _ _ _).hom)
  /-- It respects the unit. -/
  unit : ∀ {p q : Q} (g : p ≤ q) (X : B.Cell p q g),
    LiesOver F (act g (𝟙_ A) X).hom (𝟙 _)
      (B'.mulRight le_rfl g (S'.ε p).inv ((F.app p q g).obj X) ≫
        (B'.lu g ((F.app p q g).obj X)).hom)
      (B.mulRight le_rfl g (S.ε p).inv X ≫ (B.lu g X).hom)
  /-- It respects exchanges. -/
  exchange : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (a b : A) (X : B.Cell p q g)
    (Y : B.Cell q r g'),
    (S'.leftExchange g g' a b ((F.app p q g).obj X) ((F.app q r g').obj Y)).hom ≫
        pairMap F g g' (act g a X).hom (act g' b Y).hom =
      (B'.mulLeft le_rfl (g.trans g') ((S'.obj p).obj (a ⊗ b)) (F.μ g g' X Y).hom ≫
          (act (g.trans g') (a ⊗ b) (B.mul g g' X Y)).hom) ≫
        (F.app p r (g.trans g')).map (S.leftExchange g g' a b X Y).hom

namespace LeftComparisons

variable {F S S'} (c : LeftComparisons F S S') {p q r : Q} (g : p ≤ q)

/-- The comparison at a cell compared with a cell of the target. -/
def lcomp (a : A) {X : B.Cell p q g} {X' : B'.Cell p q g} (x : X' ⟶ (F.app p q g).obj X) :
    B'.mul le_rfl g ((S'.obj p).obj a) X' ⟶
      (F.app p q g).obj (B.mul le_rfl g ((S.obj p).obj a) X) :=
  B'.mulLeft le_rfl g ((S'.obj p).obj a) x ≫ (c.act g a X).hom

/-- Maps of cells that lie over maps lie over them after acting. -/
theorem lcomp_square (a : A) {X Y : B.Cell p q g} {X' Y' : B'.Cell p q g}
    {x : X' ⟶ (F.app p q g).obj X} {y : Y' ⟶ (F.app p q g).obj Y} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    (e : LiesOver F x y f' f) :
    LiesOver F (c.lcomp g a x) (c.lcomp g a y) (B'.mulLeft le_rfl g ((S'.obj p).obj a) f')
      (B.mulLeft le_rfl g ((S.obj p).obj a) f) := by
  unfold LiesOver lcomp
  rw [← B'.mulLeft_comp_assoc, e.eq, B'.mulLeft_comp, Category.assoc, c.naturality_right,
    Category.assoc]

/-- Images of maps of `A` lie over images. -/
theorem lcomp_map {a b : A} (f : a ⟶ b) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) :
    LiesOver F (c.lcomp g a x) (c.lcomp g b x) (B'.mulRight le_rfl g ((S'.obj p).map f) X')
      (B.mulRight le_rfl g ((S.obj p).map f) X) := by
  unfold LiesOver lcomp
  rw [← reassoc_of% (B'.exchange le_rfl g ((S'.obj p).map f) x), c.naturality_left,
    Category.assoc]

/-- The comparison respects the unit at a compared cell. -/
theorem unit_square {X : B.Cell p q g} {X' : B'.Cell p q g} (x : X' ⟶ (F.app p q g).obj X) :
    LiesOver F (c.lcomp g (𝟙_ A) x) x
      (B'.mulRight le_rfl g (S'.ε p).inv X' ≫ (B'.lu g X').hom)
      (B.mulRight le_rfl g (S.ε p).inv X ≫ (B.lu g X).hom) := by
  have h := (c.unit g X).eq
  rw [Category.comp_id] at h
  unfold LiesOver lcomp
  rw [Category.assoc, Category.assoc, ← h, ← B'.lu_naturality,
    reassoc_of% (B'.exchange le_rfl g (S'.ε p).inv x)]

/-- The comparison respects exchanges at compared cells. -/
theorem exchange_square (g' : q ≤ r) (a b : A) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) {Y : B.Cell q r g'} {Y' : B'.Cell q r g'}
    (y : Y' ⟶ (F.app q r g').obj Y) :
    LiesOver F (c.lcomp (g.trans g') (a ⊗ b) (pairMap F g g' x y))
      (pairMap F g g' (c.lcomp g a x) (c.lcomp g' b y))
      (S'.leftExchange g g' a b X' Y').hom (S.leftExchange g g' a b X Y).hom := by
  have h := S'.leftExchange_naturality g g' (𝟙 a) (𝟙 b) x y
  simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    CategoryTheory.Functor.map_id, Collage.mulHom_id_left] at h
  have h' : pairMap F g g' (c.lcomp g a x) (c.lcomp g' b y) =
      B'.mulHom g g' (B'.mulLeft le_rfl g ((S'.obj p).obj a) x)
          (B'.mulLeft le_rfl g' ((S'.obj q).obj b) y) ≫
        pairMap F g g' (c.act g a X).hom (c.act g' b Y).hom := by
    unfold pairMap lcomp
    rw [B'.mulHom_comp_assoc]
  have e : c.lcomp (g.trans g') (a ⊗ b) (pairMap F g g' x y) =
      B'.mulLeft le_rfl (g.trans g') ((S'.obj p).obj (a ⊗ b)) (B'.mulHom g g' x y) ≫
        B'.mulLeft le_rfl (g.trans g') ((S'.obj p).obj (a ⊗ b)) (F.μ g g' X Y).hom ≫
          (c.act (g.trans g') (a ⊗ b) (B.mul g g' X Y)).hom := by
    unfold pairMap lcomp
    rw [B'.mulLeft_comp, Category.assoc]
  unfold LiesOver
  rw [h', ← reassoc_of% h, e, c.exchange]
  simp only [Category.assoc]

/-- The comparison respects associativity at a compared cell. -/
theorem assoc_square (a a' : A) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) :
    LiesOver F (c.lcomp g (a ⊗ a') x) (c.lcomp g a (c.lcomp g a' x))
      (B'.mulRight le_rfl g (S'.μ p a a').inv X' ≫ (B'.assoc le_rfl le_rfl g _ _ _).hom)
      (B.mulRight le_rfl g (S.μ p a a').inv X ≫ (B.assoc le_rfl le_rfl g _ _ _).hom) := by
  have h := (c.assoc g a a' X).eq
  unfold LiesOver lcomp
  rw [B'.mulLeft_comp]
  simp only [Category.assoc] at h ⊢
  rw [← reassoc_of% (B'.assoc_naturality_right le_rfl le_rfl g _ _ x),
    ← reassoc_of% (B'.exchange le_rfl g (S'.μ p a a').inv x), h]

/-- The comparison at a point. -/
def iso (p : Q) (a : A) :
    (S'.obj p).obj a ≅ (F.app p p le_rfl).obj ((S.obj p).obj a) :=
  (B'.ru le_rfl ((S'.obj p).obj a)).symm ≪≫ B'.mulIso le_rfl le_rfl (Iso.refl _) (F.ε p) ≪≫
    c.act le_rfl a (B.unit p) ≪≫ (F.app p p le_rfl).mapIso (B.ru le_rfl ((S.obj p).obj a))

/-- The right unitor lies over the right unitor. -/
theorem ru_square (p : Q) (a : A) :
    LiesOver F (c.lcomp le_rfl a (F.ε p).hom) (c.iso p a).hom
      (B'.ru le_rfl ((S'.obj p).obj a)).hom (B.ru le_rfl ((S.obj p).obj a)).hom := by
  simp [LiesOver, lcomp, iso, Collage.mulIso_hom, Collage.mulHom_id_left]

/-- All comparisons come from those at the points. -/
theorem lcomp_eq (a : A) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) :
    c.lcomp g a x = pairMap F le_rfl g (c.iso p a).hom x := by
  have e₁ := (c.exchange_square le_rfl g a (𝟙_ A) (F.ε p).hom x).comp
    ((c.ru_square p a).mulHom (c.unit_square g x))
  rw [S'.leftExchange_outer, S.leftExchange_outer] at e₁
  have e₂ := (c.lcomp_map g (ρ_ a).hom (pairMap F le_rfl g (F.ε p).hom x)).comp
    (c.lcomp_square g a (LiesOver.leftUnitor x))
  have : IsIso (B'.mulHom le_rfl g ((S'.obj p).map (ρ_ a).hom) (B'.lu g X').hom) := by
    rw [show (S'.obj p).map (ρ_ a).hom = ((S'.obj p).mapIso (ρ_ a)).hom from rfl,
      ← B'.mulIso_hom]
    infer_instance
  exact (cancel_epi (B'.mulHom le_rfl g ((S'.obj p).map (ρ_ a).hom) (B'.lu g X').hom)).1
    (e₂.eq.trans e₁.eq.symm)

/-- The comparisons of left actions respect central systems. -/
def compat : Compat F S S' where
  iso := c.iso
  naturality p {a b} f := by
    have h := c.lcomp_map le_rfl f (F.ε p).hom
    rw [c.lcomp_eq, c.lcomp_eq] at h
    exact h.of_mulRight_unit.eq
  iso_μ p a a' := by
    have h := c.assoc_square le_rfl a a' (F.ε p).hom
    rw [c.lcomp_eq, c.lcomp_eq, c.lcomp_eq] at h
    have h' := h.comp (LiesOver.assoc (c.iso p a).hom (c.iso p a').hom (F.ε p).hom).symm
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    have e := (LiesOver.symm (f' := (S'.μ p a a').symm) (f := (S.μ p a a').symm)
      h'.of_mulRight_unit).eq
    unfold pairMap at e
    rw [Category.assoc] at e
    exact e.symm
  iso_ε p := by
    have h := c.unit_square le_rfl (F.ε p).hom
    rw [c.lcomp_eq] at h
    have h' := (LiesOver.rightUnitor (c.iso p (𝟙_ A)).hom).symm.comp h
    have hl : ∀ (C : Collage k Q) (W : C.Cell p p le_rfl) (e : W ⟶ C.unit p),
        (C.ru le_rfl W).inv ≫ C.mulRight le_rfl le_rfl e (C.unit p) ≫
          (C.lu le_rfl (C.unit p)).hom = e := fun C W e ↦ by
      have hu : (C.lu le_rfl (C.unit p)).hom = (C.ru le_rfl (C.unit p)).hom :=
        Bicategory.unitors_equal (a := pointObj C p)
      rw [hu, C.ru_naturality, Iso.inv_hom_id_assoc]
    rw [hl, hl] at h'
    exact (LiesOver.symm (f' := (S'.ε p).symm) (f := (S.ε p).symm) h').eq
  iso_cross {p q} g a X := by
    have e₁ := (c.exchange_square g le_rfl (𝟙_ A) a (𝟙 ((F.app p q g).obj X)) (F.ε q).hom).comp
      ((c.unit_square g (𝟙 ((F.app p q g).obj X))).mulHom (c.ru_square q a))
    rw [S'.leftExchange_inner, S.leftExchange_inner] at e₁
    have e₂ := (c.lcomp_map g (λ_ a).hom
        (pairMap F g le_rfl (𝟙 ((F.app p q g).obj X)) (F.ε q).hom)).comp
      (c.lcomp_square g a (LiesOver.rightUnitor (h := g) (𝟙 ((F.app p q g).obj X))))
    rw [c.lcomp_eq g a] at e₂
    have : IsIso (B'.mulHom le_rfl g ((S'.obj p).map (λ_ a).hom)
        (B'.ru g ((F.app p q g).obj X)).hom) := by
      rw [show (S'.obj p).map (λ_ a).hom = ((S'.obj p).mapIso (λ_ a)).hom from rfl,
        ← B'.mulIso_hom]
      infer_instance
    have key : pairMap F le_rfl g (c.iso p a).hom (𝟙 ((F.app p q g).obj X)) ≫
        (F.app p q g).map (S.cross g a X).hom =
        (S'.cross g a ((F.app p q g).obj X)).hom ≫
          pairMap F g le_rfl (𝟙 ((F.app p q g).obj X)) (c.iso q a).hom := by
      rw [← cancel_epi (B'.mulHom le_rfl g ((S'.obj p).map (λ_ a).hom)
        (B'.ru g ((F.app p q g).obj X)).hom)]
      have h₁ := e₁.eq
      rw [Category.assoc, Functor.map_comp, ← Category.assoc (c.lcomp _ _ _)] at h₁
      rw [h₁]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₂.eq)
    simpa [pairMap, Collage.mulHom_id_left, Collage.mulHom_id_right] using key

/-- The comparison data give back the comparisons of the actions. -/
theorem actLeft_compat (a : A) (X : B.Cell p q g) : c.compat.actLeft g a X = c.act g a X :=
  Iso.ext ((c.lcomp_eq g a (𝟙 ((F.app p q g).obj X))).symm.trans (by
    simp [lcomp, Collage.mulLeft]))

end LeftComparisons

end CentralSystem

end BraidedDualizability.BrTensModel

end
