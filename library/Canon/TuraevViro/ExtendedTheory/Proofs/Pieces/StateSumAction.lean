/-
The action of paragraphs on the state-sum system of pieces is functorial and respects unions.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem

/-!
# Functoriality of the state-sum system

When the values of the generating 2-cells are classes of isomorphisms, paragraphs act on a
state-sum system of pieces functorially, identities as identities, formal inverses as inverses and
tensor products as tensor products.

## Main results

* `PieceChoice.isDiffeoClass_evalParagraph`: the values of all paragraphs.
* `PieceChoice.act_cons`, `act_id`, `act_ofSym_ofSymInv`, `act_ofSymInv_ofSym`, `act_tensor`:
  the first laws of a coherent system.
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped TensorProduct DirectSum

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

namespace Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f g : BordismB M N}

/-- The value of a union of isomorphisms, read at equal colours. -/
theorem IsUnion.value_sum_rangeCast {M' N' : BordismB.ClosedOrientedManifold 1}
    {A' : MarkedCurve M'} {B' : MarkedCurve N'} {f' g' : BordismB M' N'}
    {U : Piece (A.sum A') (B.sum B') (f.sum f')} {P : Piece A B f} {Q : Piece A' B' f'}
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {V : Piece (A.sum A') (B.sum B') (g.sum g')} {P' : Piece A B g} {Q' : Piece A' B' g'}
    {i₁' : Fin P'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    {i₂' : Fin Q'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    (hD₀ : D.1 ≠ 0) (h : IsUnion U P Q i₁ i₂) (h' : IsUnion V P' Q' i₁' i₂')
    (p : CollarDiffeo f g) (q : CollarDiffeo f' g') {Y : B.Letter → Center C}
    {Y' : B'.Letter → Center C} {X : A.Letter → Center C} {X' : A'.Letter → Center C}
    {Y₂ : (B.sum B').Letter → Center C} {X₂ : (A.sum A').Letter → Center C}
    (hY : Sum.elim Y Y' = Y₂) (hX : Sum.elim X X' = X₂)
    (a : P.space k ⟨r.1, r.2.1⟩ Y X) (b : Q.space k ⟨r.1, r.2.1⟩ Y' X') :
    U.value k r D V Y₂ X₂ (Class.ofDiffeo (p.sum q))
        (rangeCast k U.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hX)
          (h.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X' (a ⊗ₜ b))) =
      rangeCast k V.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hX)
        (h'.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
          (P.value k r D P' Y X (Class.ofDiffeo p) a ⊗ₜ
            Q.value k r D Q' Y' X' (Class.ofDiffeo q) b)) := by
  subst hY hX
  exact IsUnion.value_sum k r D hD₀ h h' p q Y Y' X X' a b

end Piece

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
  (ht : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    IsDiffeoClass (t₂ e))

namespace PieceChoice

section Values

include ht

set_option linter.unusedSectionVars false in
-- the two theorems use the hypothesis through each other
mutual

/-- **The value of every paragraph is the class of an isomorphism.** -/
theorem isDiffeoClass_evalParagraph : ∀ {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
      IsDiffeoClass ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ p)
  | _, _, _, _, .single x => isDiffeoClass_evalAtom x
  | _, _, _, _, .cons x p => (isDiffeoClass_evalParagraph p).comp (isDiffeoClass_evalAtom x)

/-- The value of every atom is the class of an isomorphism. -/
theorem isDiffeoClass_evalAtom : ∀ {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
      IsDiffeoClass ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ (.single x))
  | _, _, _, _, .word (.gen e) => ht e
  | _, _, _, _, .word (.sym x) => isDiffeoClass_evalSymbol₂ x
  | _, _, _, _, .word (.symInv x) => (isDiffeoClass_evalSymbol₂ x).iso_inv
  | _, _, _, _, .hcomp p p' =>
    (isDiffeoClass_evalParagraph p').hcomp (isDiffeoClass_evalParagraph p)
  | _, _, _, _, .tensor p p' =>
    (isDiffeoClass_evalParagraph p).tensor (isDiffeoClass_evalParagraph p')

end

end Values

variable {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ) {a b a' b' : FreeMonoidalCategory PUnit.{1}}
  (hD₀ : D.1 ≠ 0)

include ht in
/-- Concatenations act as composites. -/
theorem act_cons {f g h : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ g h)
    (p : Paragraph G₂ f g) (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b)
    (v : (P.system D hD₀ t₂).space f X Y) :
    (P.system D hD₀ t₂).act (.cons x p) X Y v =
      (P.system D hD₀ t₂).act (.single x) X Y ((P.system D hD₀ t₂).act p X Y v) := by
  obtain ⟨q, hq⟩ := isDiffeoClass_evalParagraph t₂ ht p
  obtain ⟨q', hq'⟩ := isDiffeoClass_evalAtom t₂ ht x
  have hc : (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ (.cons x p) =
      Class.ofDiffeo (q.trans q') :=
    (congrArg₂ (fun u w => u ≫ w) hq hq').trans (Class.vcomp_ofDiffeo q q')
  simp only [system]
  rw [hc, hq, hq']
  exact (Piece.value_comp k r D (P.piece f) (P.piece g) (P.piece h) _ _ hD₀ q q' v).symm

/-- Identities act as identities. -/
theorem act_id (f : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (Y : WordColour κ.Colour b) (v : (P.system D hD₀ t₂).space f X Y) :
    (P.system D hD₀ t₂).act (.ofSym (.id f)) X Y v = v :=
  LinearMap.congr_fun (Piece.value_refl k r D (P.piece f) _ _ hD₀) v

include ht in
/-- Formal inverses of symbols are inverses. -/
theorem act_ofSym_ofSymInv {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g)
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (v : (P.system D hD₀ t₂).space g X Y) :
    (P.system D hD₀ t₂).act (.ofSym x) X Y ((P.system D hD₀ t₂).act (.ofSymInv x) X Y v) = v := by
  rw [← P.act_cons D t₂ ht hD₀]
  refine Eq.trans ?_ (LinearMap.congr_fun (Piece.value_refl k r D (P.piece g) _ _ hD₀) v)
  exact LinearMap.congr_fun (congrArg ((P.piece g).value k r D (P.piece g) _ _)
    ((BordismBicat 1).evalSymbol₂ (fun _ : PUnit.{1} => circle) m x).inv_hom_id) v

include ht in
/-- Symbols are inverse to their formal inverses. -/
theorem act_ofSymInv_ofSym {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g)
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (v : (P.system D hD₀ t₂).space f X Y) :
    (P.system D hD₀ t₂).act (.ofSymInv x) X Y ((P.system D hD₀ t₂).act (.ofSym x) X Y v) = v := by
  rw [← P.act_cons D t₂ ht hD₀]
  refine Eq.trans ?_ (LinearMap.congr_fun (Piece.value_refl k r D (P.piece f) _ _ hD₀) v)
  exact LinearMap.congr_fun (congrArg ((P.piece f).value k r D (P.piece f) _ _)
    ((BordismBicat 1).evalSymbol₂ (fun _ : PUnit.{1} => circle) m x).hom_inv_id) v

include hD₀ ht in
set_option maxHeartbeats 800000 in
-- the spaces of the tensor products are compared with those of the unions
/-- Tensor products of paragraphs act on unions factor by factor. -/
theorem act_tensor {f g : BinarySentence G₁ a b} {f' g' : BinarySentence G₁ a' b'}
    (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g') (X : WordColour κ.Colour a)
    (Y : WordColour κ.Colour b) (X' : WordColour κ.Colour a') (Y' : WordColour κ.Colour b')
    (v : (P.system D hD₀ t₂).space f X Y) (w : (P.system D hD₀ t₂).space f' X' Y') :
    (P.system D hD₀ t₂).act (p.tensor p') (X, X') (Y, Y')
        ((P.system D hD₀ t₂).union f f' X Y X' Y' v w) =
      (P.system D hD₀ t₂).union g g' X Y X' Y' ((P.system D hD₀ t₂).act p X Y v)
        ((P.system D hD₀ t₂).act p' X' Y' w) := by
  obtain ⟨q, hq⟩ := isDiffeoClass_evalParagraph t₂ ht p
  obtain ⟨q', hq'⟩ := isDiffeoClass_evalParagraph t₂ ht p'
  have hc : (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ (p.tensor p') =
      Class.ofDiffeo (q.sum q') :=
    (congrArg₂ (fun u w => tensorMap₂ (BordismBicat 1).monoidal.tensor u w) hq hq').trans
      (Class.sum_ofDiffeo q q')
  show (P.piece (f.tensor f')).value k r D (P.piece (g.tensor g'))
      (κ.obj ∘ letterColour (b.tensor b') (Y, Y')) (κ.dual ∘ letterColour (a.tensor a') (X, X'))
      ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ (p.tensor p'))
      (P.unionEquiv D hD₀ f f' X Y X' Y' (v ⊗ₜ[k] w)) =
    P.unionEquiv D hD₀ g g' X Y X' Y'
      ((P.piece f).value k r D (P.piece g) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
          ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ p) v ⊗ₜ[k]
        (P.piece f').value k r D (P.piece g') (κ.obj ∘ letterColour b' Y')
          (κ.dual ∘ letterColour a' X')
          ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ p') w)
  rw [hc, hq, hq']
  have h₀ : Class.ofDiffeo ((CollarDiffeo.refl _).trans (q.sum q')) =
      Class.ofDiffeo ((q.sum q').trans (CollarDiffeo.refl _)) := by
    rw [← Class.vcomp_ofDiffeo, ← Class.vcomp_ofDiffeo, Class.ofDiffeo_refl,
      Class.ofDiffeo_refl, Class.id_vcomp, Class.vcomp_id]
  refine (Piece.value_comp k r D (P.united f f') (P.piece (f.tensor f')) (P.piece (g.tensor g'))
    _ _ hD₀ (CollarDiffeo.refl _) (q.sum q') _).trans ?_
  refine (LinearMap.congr_fun (congrArg ((P.united f f').value k r D (P.piece (g.tensor g')) _ _) h₀)
    _).trans ?_
  refine (Piece.value_comp k r D (P.united f f') (P.united g g') (P.piece (g.tensor g'))
    _ _ hD₀ (q.sum q') (CollarDiffeo.refl _) _).symm.trans ?_
  exact congrArg ((P.united g g').value k r D (P.piece (g.tensor g')) _ _
      (Class.ofDiffeo (CollarDiffeo.refl _)))
    (Piece.IsUnion.value_sum_rangeCast D hD₀ (P.isUnion f f') (P.isUnion g g') q q'
      (comp_letterColour_tensor κ.obj Y Y') (comp_letterColour_tensor κ.dual X X') v w)

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
