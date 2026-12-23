import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CompatOfLeftActions

/-!
# Comparison data from comparisons of right actions

A morphism of collages with comparisons of the right actions of the images of a category on all
cells, respecting associativity, units and exchanges, respects the central systems.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem.RightComparisons`: comparisons of right actions.
* `BraidedDualizability.BrTensModel.CentralSystem.RightComparisons.compat`: the comparison data.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.RightComparisons.actRight_compat`: the data give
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

namespace CentralSystem

variable (F : CollageHom B B') (S : CentralSystem B A br) (S' : CentralSystem B' A br)

/-- Comparisons of the right actions of the images of `A` on all cells, respecting associativity,
units and exchanges. -/
structure RightComparisons where
  /-- The comparison at a cell and an object. -/
  act : ∀ {p q : Q} (g : p ≤ q) (X : B.Cell p q g) (a : A),
    B'.mul g le_rfl ((F.app p q g).obj X) ((S'.obj q).obj a) ≅
      (F.app p q g).obj (B.mul g le_rfl X ((S.obj q).obj a))
  /-- It is natural in the object. -/
  naturality_right : ∀ {p q : Q} (g : p ≤ q) (X : B.Cell p q g) {a b : A} (f : a ⟶ b),
    B'.mulLeft g le_rfl ((F.app p q g).obj X) ((S'.obj q).map f) ≫ (act g X b).hom =
      (act g X a).hom ≫ (F.app p q g).map (B.mulLeft g le_rfl X ((S.obj q).map f))
  /-- It is natural in the cell. -/
  naturality_left : ∀ {p q : Q} (g : p ≤ q) {X Y : B.Cell p q g} (f : X ⟶ Y) (a : A),
    B'.mulRight g le_rfl ((F.app p q g).map f) ((S'.obj q).obj a) ≫ (act g Y a).hom =
      (act g X a).hom ≫ (F.app p q g).map (B.mulRight g le_rfl f ((S.obj q).obj a))
  /-- It respects associativity. -/
  assoc : ∀ {p q : Q} (g : p ≤ q) (X : B.Cell p q g) (a a' : A),
    LiesOver F (act g X (a ⊗ a')).hom
      (B'.mulRight g le_rfl (act g X a).hom ((S'.obj q).obj a') ≫
        (act g (B.mul g le_rfl X ((S.obj q).obj a)) a').hom)
      (B'.mulLeft g le_rfl ((F.app p q g).obj X) (S'.μ q a a').inv ≫
        (B'.assoc g le_rfl le_rfl _ _ _).inv)
      (B.mulLeft g le_rfl X (S.μ q a a').inv ≫ (B.assoc g le_rfl le_rfl _ _ _).inv)
  /-- It respects the unit. -/
  unit : ∀ {p q : Q} (g : p ≤ q) (X : B.Cell p q g),
    LiesOver F (act g X (𝟙_ A)).hom (𝟙 _)
      (B'.mulLeft g le_rfl ((F.app p q g).obj X) (S'.ε q).inv ≫
        (B'.ru g ((F.app p q g).obj X)).hom)
      (B.mulLeft g le_rfl X (S.ε q).inv ≫ (B.ru g X).hom)
  /-- It respects exchanges. -/
  exchange : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (X : B.Cell p q g) (Y : B.Cell q r g')
    (a b : A),
    (S'.rightExchange g g' ((F.app p q g).obj X) ((F.app q r g').obj Y) a b).hom ≫
        pairMap F g g' (act g X a).hom (act g' Y b).hom =
      (B'.mulRight (g.trans g') le_rfl (F.μ g g' X Y).hom ((S'.obj r).obj (a ⊗ b)) ≫
          (act (g.trans g') (B.mul g g' X Y) (a ⊗ b)).hom) ≫
        (F.app p r (g.trans g')).map (S.rightExchange g g' X Y a b).hom

namespace RightComparisons

variable {F S S'} (c : RightComparisons F S S') {p q r : Q} (g : p ≤ q)

/-- The comparison at a cell compared with a cell of the target. -/
def rcomp {X : B.Cell p q g} {X' : B'.Cell p q g} (x : X' ⟶ (F.app p q g).obj X) (a : A) :
    B'.mul g le_rfl X' ((S'.obj q).obj a) ⟶
      (F.app p q g).obj (B.mul g le_rfl X ((S.obj q).obj a)) :=
  B'.mulRight g le_rfl x ((S'.obj q).obj a) ≫ (c.act g X a).hom

/-- Maps of cells that lie over maps lie over them after acting. -/
theorem rcomp_square (a : A) {X Y : B.Cell p q g} {X' Y' : B'.Cell p q g}
    {x : X' ⟶ (F.app p q g).obj X} {y : Y' ⟶ (F.app p q g).obj Y} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    (e : LiesOver F x y f' f) :
    LiesOver F (c.rcomp g x a) (c.rcomp g y a) (B'.mulRight g le_rfl f' ((S'.obj q).obj a))
      (B.mulRight g le_rfl f ((S.obj q).obj a)) := by
  unfold LiesOver rcomp
  rw [← B'.mulRight_comp_assoc, e.eq, B'.mulRight_comp, Category.assoc, c.naturality_left,
    Category.assoc]

/-- Images of maps of `A` lie over images. -/
theorem rcomp_map {a b : A} (f : a ⟶ b) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) :
    LiesOver F (c.rcomp g x a) (c.rcomp g x b) (B'.mulLeft g le_rfl X' ((S'.obj q).map f))
      (B.mulLeft g le_rfl X ((S.obj q).map f)) := by
  unfold LiesOver rcomp
  rw [reassoc_of% (B'.exchange g le_rfl x ((S'.obj q).map f)), c.naturality_right,
    Category.assoc]

/-- The comparison respects the unit at a compared cell. -/
theorem unit_square {X : B.Cell p q g} {X' : B'.Cell p q g} (x : X' ⟶ (F.app p q g).obj X) :
    LiesOver F (c.rcomp g x (𝟙_ A)) x
      (B'.mulLeft g le_rfl X' (S'.ε q).inv ≫ (B'.ru g X').hom)
      (B.mulLeft g le_rfl X (S.ε q).inv ≫ (B.ru g X).hom) := by
  have h := (c.unit g X).eq
  rw [Category.comp_id] at h
  unfold LiesOver rcomp
  rw [Category.assoc, Category.assoc, ← h, ← B'.ru_naturality,
    ← reassoc_of% (B'.exchange g le_rfl x (S'.ε q).inv)]

/-- The comparison respects exchanges at compared cells. -/
theorem exchange_square (g' : q ≤ r) (a b : A) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) {Y : B.Cell q r g'} {Y' : B'.Cell q r g'}
    (y : Y' ⟶ (F.app q r g').obj Y) :
    LiesOver F (c.rcomp (g.trans g') (pairMap F g g' x y) (a ⊗ b))
      (pairMap F g g' (c.rcomp g x a) (c.rcomp g' y b))
      (S'.rightExchange g g' X' Y' a b).hom (S.rightExchange g g' X Y a b).hom := by
  have h := S'.rightExchange_naturality g g' x y (𝟙 a) (𝟙 b)
  simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    CategoryTheory.Functor.map_id, Collage.mulHom_id_right] at h
  have h' : pairMap F g g' (c.rcomp g x a) (c.rcomp g' y b) =
      B'.mulHom g g' (B'.mulRight g le_rfl x ((S'.obj q).obj a))
          (B'.mulRight g' le_rfl y ((S'.obj r).obj b)) ≫
        pairMap F g g' (c.act g X a).hom (c.act g' Y b).hom := by
    unfold pairMap rcomp
    rw [B'.mulHom_comp_assoc]
  have e : c.rcomp (g.trans g') (pairMap F g g' x y) (a ⊗ b) =
      B'.mulRight (g.trans g') le_rfl (B'.mulHom g g' x y) ((S'.obj r).obj (a ⊗ b)) ≫
        B'.mulRight (g.trans g') le_rfl (F.μ g g' X Y).hom ((S'.obj r).obj (a ⊗ b)) ≫
          (c.act (g.trans g') (B.mul g g' X Y) (a ⊗ b)).hom := by
    unfold pairMap rcomp
    rw [B'.mulRight_comp, Category.assoc]
  unfold LiesOver
  rw [h', ← reassoc_of% h, e, c.exchange]
  simp only [Category.assoc]

/-- The comparison respects associativity at a compared cell. -/
theorem assoc_square (a a' : A) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) :
    LiesOver F (c.rcomp g x (a ⊗ a')) (c.rcomp g (c.rcomp g x a) a')
      (B'.mulLeft g le_rfl X' (S'.μ q a a').inv ≫ (B'.assoc g le_rfl le_rfl _ _ _).inv)
      (B.mulLeft g le_rfl X (S.μ q a a').inv ≫ (B.assoc g le_rfl le_rfl _ _ _).inv) := by
  have h := (c.assoc g X a a').eq
  have hn : (B'.assoc g le_rfl le_rfl X' ((S'.obj q).obj a) ((S'.obj q).obj a')).inv ≫
      B'.mulRight g le_rfl (B'.mulRight g le_rfl x ((S'.obj q).obj a)) ((S'.obj q).obj a') =
      B'.mulRight g le_rfl x (B'.mul le_rfl le_rfl ((S'.obj q).obj a) ((S'.obj q).obj a')) ≫
        (B'.assoc g le_rfl le_rfl ((F.app p q g).obj X) ((S'.obj q).obj a)
          ((S'.obj q).obj a')).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
    exact B'.assoc_naturality_left g le_rfl le_rfl x _ _
  unfold LiesOver rcomp
  rw [B'.mulRight_comp]
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% hn, reassoc_of% (B'.exchange g le_rfl x (S'.μ q a a').inv), h]

/-- The comparison at a point. -/
def iso (q : Q) (a : A) :
    (S'.obj q).obj a ≅ (F.app q q le_rfl).obj ((S.obj q).obj a) :=
  (B'.lu le_rfl ((S'.obj q).obj a)).symm ≪≫ B'.mulIso le_rfl le_rfl (F.ε q) (Iso.refl _) ≪≫
    c.act le_rfl (B.unit q) a ≪≫ (F.app q q le_rfl).mapIso (B.lu le_rfl ((S.obj q).obj a))

/-- The left unitor lies over the left unitor. -/
theorem lu_square (q : Q) (a : A) :
    LiesOver F (c.rcomp le_rfl (F.ε q).hom a) (c.iso q a).hom
      (B'.lu le_rfl ((S'.obj q).obj a)).hom (B.lu le_rfl ((S.obj q).obj a)).hom := by
  simp [LiesOver, rcomp, iso, Collage.mulIso_hom, Collage.mulHom_id_right]

/-- All comparisons come from those at the points. -/
theorem rcomp_eq (a : A) {X : B.Cell p q g} {X' : B'.Cell p q g}
    (x : X' ⟶ (F.app p q g).obj X) :
    c.rcomp g x a = pairMap F g le_rfl x (c.iso q a).hom := by
  have e₁ := (c.exchange_square g le_rfl (𝟙_ A) a x (F.ε q).hom).comp
    ((c.unit_square g x).mulHom (c.lu_square q a))
  rw [S'.rightExchange_outer, S.rightExchange_outer] at e₁
  have e₂ := (c.rcomp_square g (𝟙_ A ⊗ a) (LiesOver.rightUnitor (h := g) x)).comp
    (c.rcomp_map g (λ_ a).hom x)
  have : IsIso (B'.mulHom g le_rfl (B'.ru g X').hom ((S'.obj q).map (λ_ a).hom)) := by
    rw [show (S'.obj q).map (λ_ a).hom = ((S'.obj q).mapIso (λ_ a)).hom from rfl,
      ← B'.mulIso_hom]
    infer_instance
  exact (cancel_epi (B'.mulHom g le_rfl (B'.ru g X').hom ((S'.obj q).map (λ_ a).hom))).1
    (e₂.eq.trans e₁.eq.symm)

/-- The comparisons of right actions respect central systems. -/
def compat : Compat F S S' where
  iso := c.iso
  naturality q {a b} f := by
    have h := c.rcomp_map le_rfl f (F.ε q).hom
    rw [c.rcomp_eq, c.rcomp_eq] at h
    exact h.of_mulLeft_unit.eq
  iso_μ q a a' := by
    have h := c.assoc_square le_rfl a a' (F.ε q).hom
    rw [c.rcomp_eq, c.rcomp_eq, c.rcomp_eq] at h
    have h' := h.comp (LiesOver.assoc (F.ε q).hom (c.iso q a).hom (c.iso q a').hom)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
    have e := (LiesOver.symm (f' := (S'.μ q a a').symm) (f := (S.μ q a a').symm)
      h'.of_mulLeft_unit).eq
    unfold pairMap at e
    rw [Category.assoc] at e
    exact e.symm
  iso_ε q := by
    have h := c.unit_square le_rfl (F.ε q).hom
    rw [c.rcomp_eq] at h
    have h' := (LiesOver.leftUnitor (c.iso q (𝟙_ A)).hom).symm.comp h
    have hl : ∀ (C : Collage k Q) (W : C.Cell q q le_rfl) (e : W ⟶ C.unit q),
        (C.lu le_rfl W).inv ≫ C.mulLeft le_rfl le_rfl (C.unit q) e ≫
          (C.ru le_rfl (C.unit q)).hom = e := fun C W e ↦ by
      have hu : (C.ru le_rfl (C.unit q)).hom = (C.lu le_rfl (C.unit q)).hom :=
        (Bicategory.unitors_equal (a := pointObj C q)).symm
      rw [hu, C.lu_naturality, Iso.inv_hom_id_assoc]
    rw [hl, hl] at h'
    exact (LiesOver.symm (f' := (S'.ε q).symm) (f := (S.ε q).symm) h').eq
  iso_cross {p q} g a X := by
    have e₁ := (c.exchange_square le_rfl g a (𝟙_ A) (F.ε p).hom (𝟙 ((F.app p q g).obj X))).comp
      ((c.lu_square p a).mulHom (c.unit_square g (𝟙 ((F.app p q g).obj X))))
    rw [S'.rightExchange_inner, S.rightExchange_inner] at e₁
    have e₂ := (c.rcomp_square g (a ⊗ 𝟙_ A)
        (LiesOver.leftUnitor (h := g) (𝟙 ((F.app p q g).obj X)))).comp
      (c.rcomp_map g (ρ_ a).hom (𝟙 ((F.app p q g).obj X)))
    rw [c.rcomp_eq g a] at e₂
    have : IsIso (B'.mulHom g le_rfl (B'.lu g ((F.app p q g).obj X)).hom
        ((S'.obj q).map (ρ_ a).hom)) := by
      rw [show (S'.obj q).map (ρ_ a).hom = ((S'.obj q).mapIso (ρ_ a)).hom from rfl,
        ← B'.mulIso_hom]
      infer_instance
    have key : pairMap F g le_rfl (𝟙 ((F.app p q g).obj X)) (c.iso q a).hom ≫
        (F.app p q g).map (S.cross g a X).inv =
        (S'.cross g a ((F.app p q g).obj X)).inv ≫
          pairMap F le_rfl g (c.iso p a).hom (𝟙 ((F.app p q g).obj X)) := by
      rw [← cancel_epi (B'.mulHom g le_rfl (B'.lu g ((F.app p q g).obj X)).hom
        ((S'.obj q).map (ρ_ a).hom))]
      have h₁ := e₁.eq
      rw [Category.assoc, Functor.map_comp, ← Category.assoc (c.rcomp _ _ _)] at h₁
      rw [h₁]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₂.eq)
    have key' := (LiesOver.symm (F := F) (f' := (S'.cross g a ((F.app p q g).obj X)).symm)
      (f := (S.cross g a X).symm) key.symm).eq
    simpa [pairMap, Collage.mulHom_id_left, Collage.mulHom_id_right] using key'.symm

/-- The comparison data give back the comparisons of the actions. -/
theorem actRight_compat (X : B.Cell p q g) (a : A) : c.compat.actRight g X a = c.act g X a :=
  Iso.ext ((c.rcomp_eq g a (𝟙 ((F.app p q g).obj X))).symm.trans (by
    simp [rcomp, Collage.mulRight]))

end RightComparisons

end CentralSystem

end BraidedDualizability.BrTensModel

end
