import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ConstraintGlue
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ConstraintMaps

/-!
# Existence of glued associators and unitors

On a chain with two added top elements, associators between nested products of Morita collages,
and unitors for multiplication by a family of distinguished cells, which are given on the old
boxes and on those of the two last points, equal at the junction and compatible with composition,
come from such constraints on all boxes. These restrict exactly to the given ones.

## Main results

* `BraidedDualizability.BrTensModel.exists_glue_assoc`: associators.
* `BraidedDualizability.BrTensModel.exists_glue_leftUnitor`,
  `BraidedDualizability.BrTensModel.exists_glue_rightUnitor`: unitors.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]

namespace Multimorphism

variable {S : SourceCells k (WithTop (WithTop I))} {D : Collage k (WithTop (WithTop I))}
  {Φ Ψ : Multimorphism S D}

/-- Invertible comparisons on the two sides, equal at the junction, come from invertible
comparisons on all boxes. -/
theorem exists_glue_iso (hS : DeterminesAtJunction S)
    (ol : ∀ x y : WithTop I, ∀ h : x ≤ y, Φ.app _ _ (coeLe h) ≅ Ψ.app _ _ (coeLe h))
    (la : ∀ a b : WithTop PUnit.{1}, ∀ h : a ≤ b,
      Φ.app (Tail.lastPoints I a) (Tail.lastPoints I b) (lastLe h) ≅ Ψ.app _ _ (lastLe h))
    (hol : ∀ {x y w : WithTop I} (h : x ≤ y) (h' : y ≤ w),
      Compatible (ol x y h).hom (ol y w h').hom (ol x w (h.trans h')).hom)
    (hla : ∀ {a b c : WithTop PUnit.{1}} (h : a ≤ b) (h' : b ≤ c),
      Compatible (la a b h).hom (la b c h').hom (la a c (h.trans h')).hom)
    (hmid : ol ⊤ ⊤ le_rfl = la firstOfLast firstOfLast le_rfl) :
    ∃ τ : ∀ i j h, Φ.app i j h ≅ Ψ.app i j h,
      (∀ {i j l} (h : i ≤ j) (h' : j ≤ l),
        Compatible (τ i j h).hom (τ j l h').hom (τ i l (h.trans h')).hom) ∧
      (∀ x y h, τ _ _ (coeLe h) = ol x y h) ∧
      (∀ a b h, τ _ _ (lastLe h) = la a b h) := by
  obtain ⟨τ, hτ, hold, hlast, hiso⟩ := exists_glue_compar (fun x y h ↦ (ol x y h).hom)
    (fun a b h ↦ (la a b h).hom) hS hol hla (congrArg Iso.hom hmid)
  have := hiso (fun x y h ↦ inferInstance) (fun a b h ↦ inferInstance)
  exact ⟨fun i j h ↦ asIso (τ i j h), hτ, fun x y h ↦ Iso.ext (hold x y h),
    fun a b h ↦ Iso.ext (hlast a b h)⟩

end Multimorphism

section Assoc

variable {A B C AB BC D : Collage k (WithTop (WithTop I))}
  (Φ₁ : CollageProduct A B AB) (Φ₂ : CollageProduct AB C D) (Φ₃ : CollageProduct B C BC)
  (Φ₄ : CollageProduct A BC D)

/-- A family of isomorphisms between the two ways of nesting products on a box. -/
abbrev AssocOn {i j : WithTop (WithTop I)} (h : i ≤ j) : Type (u + 1) :=
  ∀ (X : A.Cell i j h) (Y : B.Cell i j h) (Z : C.Cell i j h),
    Φ₂.obj h (Φ₁.obj h X Y) Z ≅ Φ₄.obj h X (Φ₃.obj h Y Z)

/-- An associator on a box is natural. -/
abbrev AssocNatural {i j : WithTop (WithTop I)} {h : i ≤ j} (α : AssocOn Φ₁ Φ₂ Φ₃ Φ₄ h) : Prop :=
  ∀ {X X' : A.Cell i j h} (f : X ⟶ X') {Y Y' : B.Cell i j h} (f' : Y ⟶ Y')
    {Z Z' : C.Cell i j h} (f'' : Z ⟶ Z'),
    Φ₂.map h (Φ₁.map h f f') f'' ≫ (α X' Y' Z').hom =
      (α X Y Z).hom ≫ Φ₄.map h f (Φ₃.map h f' f'')

/-- Associators on two composable boxes and on the long one commute with composition. -/
abbrev AssocCompatible {i j l : WithTop (WithTop I)} {h : i ≤ j} {h' : j ≤ l}
    (α : AssocOn Φ₁ Φ₂ Φ₃ Φ₄ h) (α' : AssocOn Φ₁ Φ₂ Φ₃ Φ₄ h')
    (α'' : AssocOn Φ₁ Φ₂ Φ₃ Φ₄ (h.trans h')) : Prop :=
  ∀ (X : A.Cell i j h) (Y : B.Cell i j h) (Z : C.Cell i j h) (X' : A.Cell j l h')
    (Y' : B.Cell j l h') (Z' : C.Cell j l h'),
    (Φ₂.interchange h h' (Φ₁.obj h X Y) Z (Φ₁.obj h' X' Y') Z').hom ≫
        Φ₂.map (h.trans h') (Φ₁.interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (α'' (A.mul h h' X X') (B.mul h h' Y Y') (C.mul h h' Z Z')).hom =
      D.mulHom h h' (α X Y Z).hom (α' X' Y' Z').hom ≫
        (Φ₄.interchange h h' X (Φ₃.obj h Y Z) X' (Φ₃.obj h' Y' Z')).hom ≫
          Φ₄.map (h.trans h') (𝟙 _) (Φ₃.interchange h h' Y Z Y' Z').hom

variable {Φ₁ Φ₂ Φ₃ Φ₄}

/-- An associator on a box as an isomorphism of functors out of triples. -/
def assocNatIso {i j : WithTop (WithTop I)} {h : i ≤ j} {α : AssocOn Φ₁ Φ₂ Φ₃ Φ₄ h}
    (nat : AssocNatural Φ₁ Φ₂ Φ₃ Φ₄ α) :
    (Multimorphism.nestLeft Φ₁ Φ₂).app i j h ≅ (Multimorphism.nestRight Φ₃ Φ₄).app i j h :=
  NatIso.ofComponents (fun x ↦ α x.1 x.2.1 x.2.2) fun f ↦ nat f.1 f.2.1 f.2.2

variable (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram) (hC : C.IsMoritaDiagram)
include hA hB hC

/-- Natural associators on the two sides that commute with composition and are equal at the
junction come from natural associators on all boxes that commute with composition. -/
theorem exists_glue_assoc
    (ol : ∀ {x y : WithTop I} (h : x ≤ y), AssocOn Φ₁ Φ₂ Φ₃ Φ₄ (coeLe h))
    (la : ∀ {a b : WithTop PUnit.{1}} (h : a ≤ b), AssocOn Φ₁ Φ₂ Φ₃ Φ₄ (lastLe (I := I) h))
    (nol : ∀ {x y : WithTop I} (h : x ≤ y), AssocNatural Φ₁ Φ₂ Φ₃ Φ₄ (ol h))
    (nla : ∀ {a b : WithTop PUnit.{1}} (h : a ≤ b), AssocNatural Φ₁ Φ₂ Φ₃ Φ₄ (la h))
    (col : ∀ {x y w : WithTop I} (h : x ≤ y) (h' : y ≤ w),
      AssocCompatible Φ₁ Φ₂ Φ₃ Φ₄ (ol h) (ol h') (ol (h.trans h')))
    (cla : ∀ {a b c : WithTop PUnit.{1}} (h : a ≤ b) (h' : b ≤ c),
      AssocCompatible Φ₁ Φ₂ Φ₃ Φ₄ (la h) (la h') (la (h.trans h')))
    (hmid : ∀ X Y Z, ol (le_refl (⊤ : WithTop I)) X Y Z = la (le_refl firstOfLast) X Y Z) :
    ∃ α : ∀ {i j : WithTop (WithTop I)} (h : i ≤ j), AssocOn Φ₁ Φ₂ Φ₃ Φ₄ h,
      (∀ {i j : WithTop (WithTop I)} (h : i ≤ j), AssocNatural Φ₁ Φ₂ Φ₃ Φ₄ (α h)) ∧
      (∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l),
        AssocCompatible Φ₁ Φ₂ Φ₃ Φ₄ (α h) (α h') (α (h.trans h'))) ∧
      (∀ {x y : WithTop I} (h : x ≤ y) X Y Z, α (coeLe h) X Y Z = ol h X Y Z) ∧
      (∀ {a b : WithTop PUnit.{1}} (h : a ≤ b) X Y Z, α (lastLe h) X Y Z = la h X Y Z) := by
  obtain ⟨τ, hτ, hold, hlast⟩ := Multimorphism.exists_glue_iso
    (fun x ↦ SourceCells.triple_determines (hA.universal _ _) (hB.universal _ _)
      (hC.universal _ _))
    (fun x y h ↦ assocNatIso (nol h)) (fun a b h ↦ assocNatIso (nla h))
    (fun h h' x y ↦ (Category.assoc _ _ _).trans (col h h' x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2))
    (fun h h' x y ↦ (Category.assoc _ _ _).trans (cla h h' x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2))
    (Iso.ext (NatTrans.ext (funext fun x ↦ congrArg Iso.hom (hmid x.1 x.2.1 x.2.2))))
  refine ⟨fun {i j} h X Y Z ↦ (τ i j h).app (X, (Y, Z)), fun {i j} h {X X'} f {Y Y'} f' {Z Z'} f''
    ↦ (τ i j h).hom.naturality (Prod.mkHom f (Prod.mkHom f' f'')),
    fun {i j l} h h' X Y Z X' Y' Z' ↦
      (Category.assoc _ _ _).symm.trans (hτ h h' (X, (Y, Z)) (X', (Y', Z'))),
    fun {x y} h X Y Z ↦ ?_, fun {a b} h X Y Z ↦ ?_⟩
  · exact Iso.ext (congr_app (congrArg Iso.hom (hold x y h)) (X, (Y, Z)))
  · exact Iso.ext (congr_app (congrArg Iso.hom (hlast a b h)) (X, (Y, Z)))

end Assoc

section Unitor

variable {A E : Collage k (WithTop (WithTop I))} (hA : A.IsMoritaDiagram)
  {e : CollagePoint E}
include hA

/-- Left unitors on the two sides that commute with composition and are equal at the junction
come from left unitors on all boxes that commute with composition. -/
theorem exists_glue_leftUnitor {Φ : CollageProduct E A A}
    (ol : ∀ {x y : WithTop I} (h : x ≤ y),
      (Φ.functor _ _ (coeLe h)).obj (e.cell _ _ (coeLe h)) ≅ 𝟭 _)
    (la : ∀ {a b : WithTop PUnit.{1}} (h : a ≤ b),
      (Φ.functor _ _ (lastLe (I := I) h)).obj (e.cell _ _ (lastLe h)) ≅ 𝟭 _)
    (col : ∀ {x y w : WithTop I} (h : x ≤ y) (h' : y ≤ w) (X : A.Cell _ _ (coeLe h))
        (X' : A.Cell _ _ (coeLe h')),
      (Φ.interchange (coeLe h) (coeLe h') (e.cell _ _ (coeLe h)) X
            (e.cell _ _ (coeLe h')) X').hom ≫
          Φ.map _ (e.compIso (coeLe h) (coeLe h')).hom (𝟙 _) ≫
            (ol (h.trans h')).hom.app (A.mul (coeLe h) (coeLe h') X X') =
        A.mulHom (coeLe h) (coeLe h') ((ol h).hom.app X) ((ol h').hom.app X'))
    (cla : ∀ {a b c : WithTop PUnit.{1}} (h : a ≤ b) (h' : b ≤ c)
        (X : A.Cell _ _ (lastLe (I := I) h)) (X' : A.Cell _ _ (lastLe (I := I) h')),
      (Φ.interchange (lastLe h) (lastLe h') (e.cell _ _ (lastLe h)) X
            (e.cell _ _ (lastLe h')) X').hom ≫
          Φ.map _ (e.compIso (lastLe h) (lastLe h')).hom (𝟙 _) ≫
            (la (h.trans h')).hom.app (A.mul (lastLe h) (lastLe h') X X') =
        A.mulHom (lastLe h) (lastLe h') ((la h).hom.app X) ((la h').hom.app X'))
    (hmid : ol (le_refl (⊤ : WithTop I)) = la (le_refl firstOfLast)) :
    ∃ l : ∀ {i j : WithTop (WithTop I)} (h : i ≤ j),
        (Φ.functor i j h).obj (e.cell i j h) ≅ 𝟭 _,
      (∀ {i j l' : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l') (X : A.Cell i j h)
          (X' : A.Cell j l' h'),
        (Φ.interchange h h' (e.cell i j h) X (e.cell j l' h') X').hom ≫
            Φ.map (h.trans h') (e.compIso h h').hom (𝟙 _) ≫
              (l (h.trans h')).hom.app (A.mul h h' X X') =
          A.mulHom h h' ((l h).hom.app X) ((l h').hom.app X')) ∧
      (∀ {x y : WithTop I} (h : x ≤ y), l (coeLe h) = ol h) ∧
      (∀ {a b : WithTop PUnit.{1}} (h : a ≤ b), l (lastLe h) = la h) := by
  obtain ⟨τ, hτ, hold, hlast⟩ := Multimorphism.exists_glue_iso
    (Φ := Multimorphism.leftMul Φ e) (Ψ := Multimorphism.idMap A)
    (fun x ↦ SourceCells.single_determines (hA.universal _ _)) (fun _ _ h ↦ ol h)
    (fun _ _ h ↦ la h)
    (fun h h' X X' ↦ (Category.assoc _ _ _).trans
      ((col h h' X X').trans (Category.comp_id _).symm))
    (fun h h' X X' ↦ (Category.assoc _ _ _).trans
      ((cla h h' X X').trans (Category.comp_id _).symm))
    hmid
  exact ⟨fun {i j} h ↦ τ i j h, fun {i j l'} h h' X X' ↦
    (Category.assoc _ _ _).symm.trans ((hτ h h' X X').trans (Category.comp_id _)),
    fun {x y} h ↦ hold x y h, fun {a b} h ↦ hlast a b h⟩

/-- Right unitors on the two sides that commute with composition and are equal at the junction
come from right unitors on all boxes that commute with composition. -/
theorem exists_glue_rightUnitor {Φ : CollageProduct A E A}
    (ol : ∀ {x y : WithTop I} (h : x ≤ y),
      (Φ.functor _ _ (coeLe h)).flip.obj (e.cell _ _ (coeLe h)) ≅ 𝟭 _)
    (la : ∀ {a b : WithTop PUnit.{1}} (h : a ≤ b),
      (Φ.functor _ _ (lastLe (I := I) h)).flip.obj (e.cell _ _ (lastLe h)) ≅ 𝟭 _)
    (col : ∀ {x y w : WithTop I} (h : x ≤ y) (h' : y ≤ w) (X : A.Cell _ _ (coeLe h))
        (X' : A.Cell _ _ (coeLe h')),
      (Φ.interchange (coeLe h) (coeLe h') X (e.cell _ _ (coeLe h)) X'
            (e.cell _ _ (coeLe h'))).hom ≫
          Φ.map _ (𝟙 _) (e.compIso (coeLe h) (coeLe h')).hom ≫
            (ol (h.trans h')).hom.app (A.mul (coeLe h) (coeLe h') X X') =
        A.mulHom (coeLe h) (coeLe h') ((ol h).hom.app X) ((ol h').hom.app X'))
    (cla : ∀ {a b c : WithTop PUnit.{1}} (h : a ≤ b) (h' : b ≤ c)
        (X : A.Cell _ _ (lastLe (I := I) h)) (X' : A.Cell _ _ (lastLe (I := I) h')),
      (Φ.interchange (lastLe h) (lastLe h') X (e.cell _ _ (lastLe h)) X'
            (e.cell _ _ (lastLe h'))).hom ≫
          Φ.map _ (𝟙 _) (e.compIso (lastLe h) (lastLe h')).hom ≫
            (la (h.trans h')).hom.app (A.mul (lastLe h) (lastLe h') X X') =
        A.mulHom (lastLe h) (lastLe h') ((la h).hom.app X) ((la h').hom.app X'))
    (hmid : ol (le_refl (⊤ : WithTop I)) = la (le_refl firstOfLast)) :
    ∃ r : ∀ {i j : WithTop (WithTop I)} (h : i ≤ j),
        (Φ.functor i j h).flip.obj (e.cell i j h) ≅ 𝟭 _,
      (∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h)
          (X' : A.Cell j l h'),
        (Φ.interchange h h' X (e.cell i j h) X' (e.cell j l h')).hom ≫
            Φ.map (h.trans h') (𝟙 _) (e.compIso h h').hom ≫
              (r (h.trans h')).hom.app (A.mul h h' X X') =
          A.mulHom h h' ((r h).hom.app X) ((r h').hom.app X')) ∧
      (∀ {x y : WithTop I} (h : x ≤ y), r (coeLe h) = ol h) ∧
      (∀ {a b : WithTop PUnit.{1}} (h : a ≤ b), r (lastLe h) = la h) := by
  obtain ⟨τ, hτ, hold, hlast⟩ := Multimorphism.exists_glue_iso
    (Φ := Multimorphism.rightMul Φ e) (Ψ := Multimorphism.idMap A)
    (fun x ↦ SourceCells.single_determines (hA.universal _ _)) (fun _ _ h ↦ ol h)
    (fun _ _ h ↦ la h)
    (fun h h' X X' ↦ (Category.assoc _ _ _).trans
      ((col h h' X X').trans (Category.comp_id _).symm))
    (fun h h' X X' ↦ (Category.assoc _ _ _).trans
      ((cla h h' X X').trans (Category.comp_id _).symm))
    hmid
  exact ⟨fun {i j} h ↦ τ i j h, fun {i j l} h h' X X' ↦
    (Category.assoc _ _ _).symm.trans ((hτ h h' X X').trans (Category.comp_id _)),
    fun {x y} h ↦ hold x y h, fun {a b} h ↦ hlast a b h⟩

end Unitor

end BraidedDualizability.BrTensModel

end
