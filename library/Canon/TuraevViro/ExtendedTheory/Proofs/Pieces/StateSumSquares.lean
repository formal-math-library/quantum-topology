/-
The law of a square on the system of pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CylinderGlue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SquareHypothesis
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SquareLaw
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumHcomp
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StructuralVectors
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitAbsorbed

/-!
# Squares on the state-sum system

A diffeomorphism of the values of two sentences over the diffeomorphisms of two structure symbols
gives a 2-morphism of their composites with the symbols, whose value carries a vector glued with
the vector of the outgoing symbol to the moved vector glued with that of the incoming one.

## Main results

* `PieceChoice.glue_value`: gluing of carried vectors.
* `PieceChoice.value_square`: the law of a square with marks.
* `PieceChoice.carriesSquares`: **the system carries squares.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0) {a b c a' b' : FreeMonoidalCategory PUnit.{1}}

namespace PieceChoice

omit [Unique A₀.Letter] in
set_option maxHeartbeats 800000 in
-- the spaces of the composites are compared with those of the glued pieces
/-- **Gluing of carried vectors**: vectors carried to the chosen pieces by isomorphisms glue to
the carried glued vector. -/
theorem glue_value (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b)
    {f₀ : BordismB (circles a) (circles b)} {g₀ : BordismB (circles b) (circles c)}
    {P₀ : Piece (wordCurve A₀ a) (wordCurve A₀ b) f₀}
    {Q₀ : Piece (wordCurve A₀ b) (wordCurve A₀ c) g₀}
    {R : Piece (wordCurve A₀ a) (wordCurve A₀ c)
      (BordismB.glue (BordismB.glue f₀ (BordismB.cylinder (circles b))) g₀)}
    {gA : Fin P₀.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q₀.T.numVertices → Fin R.T.numVertices}
    (hR : Piece.IsPrismPiece R P₀ Q₀ (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR f₀ (BordismB.cylinder (circles b))) gA gR)
    (q' : CollarDiffeo f₀ (valueBordism (fun _ : PUnit.{1} => circle) m s))
    (q : CollarDiffeo g₀ (valueBordism (fun _ : PUnit.{1} => circle) m t))
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (v : colourSpace r κ P₀ X z) (w : colourSpace r κ Q₀ z Y) :
    P.glue D hD₀ t s X z Y (P₀.value k r D (P.piece s) _ _ (Class.ofDiffeo q') v)
        (Q₀.value k r D (P.piece t) _ _ (Class.ofDiffeo q) w) =
      R.value k r D (P.piece (t.comp s)) (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((glueDiffeo (glueDiffeo q' (CollarDiffeo.refl _)) q).trans
          (seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
            (valueBordism (fun _ : PUnit.{1} => circle) m t))))
        ((hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
          ⟨r.1, r.2.1⟩ r.2.2.1).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
          (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
          (fun j => κ.pairing (letterColour b z j)) v w) := by
  obtain ⟨gA', gR', hR', e'⟩ := P.exists_glued_eq t s
  have key := Piece.IsPrismPiece.value_glue.{0} k r D hR (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hR' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl rfl
    q' q (glueDiffeo (glueDiffeo q' (CollarDiffeo.refl _)) q)
    (fun x => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _)))
    (glueDiffeo_glueR _ _) (fun x => (glueDiffeo_glueL _ _ _).trans
      (congrArg _ (glueDiffeo_glueR _ _ _))) hD₀
    (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
    (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b z j)) v w
  show (P.joined t s).value k r D (P.piece (t.comp s)) _ _ (Class.ofDiffeo (seamDiffeo _ _))
      (P.joinedGlue t s X z Y _ _) = _
  refine Eq.trans (congrArg ((P.joined t s).value k r D (P.piece (t.comp s)) _ _
    (Class.ofDiffeo (seamDiffeo _ _))) ?_) (Piece.value_comp k r D R (P.joined t s)
      (P.piece (t.comp s)) _ _ hD₀ _ (seamDiffeo _ _) _)
  exact (congrArg (fun G : Glued.{0} k ⟨r.1, r.2.1⟩ (P.piece s) (P.piece t) (P.joined t s) =>
    G.glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
      (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b z j)) _ _) e').trans key.symm

end PieceChoice

/-- Absorbing the seam before or after isomorphisms of the two bordisms gives one class. -/
theorem ofDiffeo_seamedDiffeo_natural {f₀ : BordismB (circles a) (circles b)}
    {g₀ : BordismB (circles b) (circles c)}
    {f : BordismB (circles a) (circles b)} {g : BordismB (circles b) (circles c)}
    (p : CollarDiffeo f₀ f) (q : CollarDiffeo g₀ g) :
    Class.ofDiffeo ((glueDiffeo (glueDiffeo p (CollarDiffeo.refl (BordismB.cylinder (circles b))))
        q).trans (seamDiffeo f g)) =
      Class.ofDiffeo ((seamedDiffeo f₀ g₀).trans (glueDiffeo p q)) :=
  (ofDiffeo_seam_natural (X := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
    (Y := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
    (Z := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c)
    (rightUnitDiffeo f₀ 1 one_pos) rfl (exists_rightUnitorDiffeo f).choose
    (exists_rightUnitorDiffeo f).choose_spec p q).symm

/-- A class between the marks of a square reads on the glued bordism as that of the square. -/
theorem ofDiffeo_marked_eq {f : BordismB (circles a) (circles b)}
    {g : BordismB (circles a') (circles b')} {y y₀ : BordismB (circles b) (circles b')}
    {x x₀ : BordismB (circles a) (circles a')} (my : CollarDiffeo y y₀) (mx : CollarDiffeo x x₀)
    (sqd : CollarDiffeo (BordismB.glue f y₀) (BordismB.glue x₀ g))
    (K : CollarDiffeo (BordismB.glue f y) (BordismB.glue x g))
    (hK : Class.ofDiffeo K = Class.vcomp (Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl f) my))
      (Class.vcomp (Class.ofDiffeo sqd)
        (Class.ofDiffeo (glueDiffeo mx.symm (CollarDiffeo.refl g))))) :
    Class.ofDiffeo (((glueDiffeo (glueDiffeo (CollarDiffeo.refl f)
        (CollarDiffeo.refl (BordismB.cylinder (circles b)))) my.symm).trans
      (seamDiffeo f y)).trans K) =
      Class.ofDiffeo (((seamedDiffeo f y₀).trans sqd).trans
        (glueDiffeo mx.symm (CollarDiffeo.refl g))) := by
  refine (Class.vcomp_ofDiffeo _ _).symm.trans
    ((congrArg₂ Class.vcomp (ofDiffeo_seamedDiffeo_natural _ _) hK).trans ?_)
  refine (congrArg (Class.vcomp _) ((congrArg (Class.vcomp _) (Class.vcomp_ofDiffeo _ _)).trans
    (Class.vcomp_ofDiffeo _ _))).trans ((Class.vcomp_ofDiffeo _ _).trans ?_)
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun z => ?_)
  refine congrArg (glueDiffeo mx.symm (CollarDiffeo.refl g)) (congrArg sqd ?_)
  show glueDiffeo (CollarDiffeo.refl f) my
    (glueDiffeo (CollarDiffeo.refl f) my.symm (seamedDiffeo f y₀ z)) = seamedDiffeo f y₀ z
  generalize seamedDiffeo f y₀ z = v
  rcases glue_cases f y₀ v with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (congrArg _ (glueDiffeo_glueL _ _ w)).trans (glueDiffeo_glueL _ _ _)
  · exact (congrArg _ (glueDiffeo_glueR _ _ w)).trans ((glueDiffeo_glueR _ _ _).trans
      (congrArg _ (my.apply_symm_apply w)))

/-- The 2-morphism of a square over two structure symbols is the class of the isomorphism glued
from the isomorphisms of the marks and that of the square. -/
theorem symbolSquare_eq_ofDiffeo (x : BinaryWord₁.Symbol PUnit.{1} a a')
    (y : BinaryWord₁.Symbol PUnit.{1} b b') (s : BinarySentence G₁ a b)
    (s' : BinarySentence G₁ a' b')
    (e : CoreDiffeo ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s)
      ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s'))
    (he : BordismB.IsOver (symbolTight (fun _ : PUnit.{1} => circle) x).1
      (symbolTight (fun _ : PUnit.{1} => circle) y).1 e)
    (p : CollarDiffeo (BordismB.glue (valueBordism (fun _ : PUnit.{1} => circle) m s)
        (companion (symbolTight (fun _ : PUnit.{1} => circle) y)))
      (BordismB.glue (companion (symbolTight (fun _ : PUnit.{1} => circle) x))
        (valueBordism (fun _ : PUnit.{1} => circle) m s')))
    (hp : squareHom e he = Class.ofDiffeo p) :
    symbolSquare m x y s s' e he = Class.ofDiffeo
      ((glueDiffeo (CollarDiffeo.refl (valueBordism (fun _ : PUnit.{1} => circle) m s))
          (structuralDiffeo (fun _ : PUnit.{1} => circle) m (.word (.sym y)) trivial)).trans
        (p.trans (glueDiffeo
          (structuralDiffeo (fun _ : PUnit.{1} => circle) m (.word (.sym x)) trivial).symm
          (CollarDiffeo.refl (valueBordism (fun _ : PUnit.{1} => circle) m s'))))) := by
  refine Eq.trans ?_ ((congrArg (Class.vcomp _) (Class.vcomp_ofDiffeo _ _)).trans
    (Class.vcomp_ofDiffeo _ _))
  refine congrArg₂ Class.vcomp ((congrArg (Class.hglue (Class.id _))
    (structuralMark_hom _ _ _ _)).trans ?_) (congrArg₂ Class.vcomp hp
      ((congrArg (fun c => Class.hglue c (Class.id _)) (inv_eq_ofDiffeo _ _
        (structuralMark_hom _ _ _ _))).trans ?_))
  · exact (congrArg (fun c => Class.hglue c _) (Class.ofDiffeo_refl _).symm).trans
      (Class.hglue_ofDiffeo _ _)
  · exact (congrArg (Class.hglue _) (Class.ofDiffeo_refl _).symm).trans
      (Class.hglue_ofDiffeo _ _)

namespace PieceChoice

variable (U : UnitVectors A₀ r κ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
-- the pieces of the two readings are compared through their carriers
omit [Unique A₀.Letter] in
/-- **The law of a square with marks.**  Two sentences with marks `my`, `mx` as cylinders of
diffeomorphisms and a diffeomorphism `e` over these between the values of `s` and `s'`: the
class of any isomorphism `K` which is the cell of `e` between the marks carries a vector glued
with the moved unit of the first to the moved vector glued with the moved unit of the second. -/
theorem value_square {φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a')}
    {ψ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b')}
    (hca : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ a') φ.1))
    (hcb : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ b) (wordCurve A₀ b') ψ.1))
    (hma : hca.some.KeepsOrder) (hmb : hcb.some.KeepsOrder)
    (t : BinarySentence G₁ b b') (t' : BinarySentence G₁ a a')
    (my : CollarDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m t) (BordismB.ofDiffeo ψ.1 ψ.2))
    (mx : CollarDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m t')
      (BordismB.ofDiffeo φ.1 φ.2))
    (s : BinarySentence G₁ a b) (s' : BinarySentence G₁ a' b')
    (e : CoreDiffeo ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s)
      ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s'))
    (he : BordismB.IsOver φ.1 ψ.1 e)
    (hin : ∀ t x, e ((valueBordism (fun _ : PUnit.{1} => circle) m s).inCollar (t, x)) =
      (valueBordism (fun _ : PUnit.{1} => circle) m s').inCollar (t, φ.1 x))
    (V : SentencePiece A₀ m s) (W : SentencePiece A₀ m s')
    {σ : Fin V.surface.triangulation.numVertices ≃ Fin W.surface.triangulation.numVertices}
    (R : IsRelabelling V.surface.closure W.surface.closure σ
      (hcb.some.letters.sumCongr hca.some.letters))
    (hfaces : ∀ s, s.image σ ∈ W.surface.triangulation.faces ↔
      s ∈ V.surface.triangulation.faces)
    (hpt : ∀ (z : V.surface.triangulation.complex.stdRealization)
      (z' : W.surface.triangulation.complex.stdRealization),
      (∀ u, (z' : Fin W.surface.triangulation.numVertices → ℝ) (σ u) =
        (z : Fin V.surface.triangulation.numVertices → ℝ) u) →
      W.surface.triangulation.toHomeomorph z' = e (V.surface.triangulation.toHomeomorph z))
    (sqd : CollarDiffeo (BordismB.glue (valueBordism (fun _ : PUnit.{1} => circle) m s)
        (BordismB.ofDiffeo ψ.1 ψ.2))
      (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2) (valueBordism (fun _ : PUnit.{1} => circle) m s')))
    (hsqd : squareHom e he = Class.ofDiffeo sqd)
    (K : CollarDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m (t.comp s))
      (valueBordism (fun _ : PUnit.{1} => circle) m (s'.comp t')))
    (hK : Class.ofDiffeo K = Class.vcomp (Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl
        (valueBordism (fun _ : PUnit.{1} => circle) m s)) my)) (Class.vcomp (Class.ofDiffeo sqd)
      (Class.ofDiffeo (glueDiffeo mx.symm (CollarDiffeo.refl
        (valueBordism (fun _ : PUnit.{1} => circle) m s'))))))
    {X : WordColour κ.Colour a} {X' : WordColour κ.Colour a'} {Y : WordColour κ.Colour b}
    {Y' : WordColour κ.Colour b'}
    (hX : letterColour a' X' ∘ hca.some.letters = letterColour (A₀ := A₀) a X)
    (hY : letterColour b' Y' ∘ hcb.some.letters = letterColour (A₀ := A₀) b Y)
    (hunitIn : ∀ v : colourSpace r κ V X Y,
      (Piece.seamPiece (U.piece a) V).value k r D V (κ.obj ∘ letterColour b Y)
          (κ.dual ∘ letterColour a X)
          (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles a))
            (valueBordism (fun _ : PUnit.{1} => circle) m s)).trans
              (leftUnitDiffeo _ 1 one_pos)))
          (Piece.seamGlue (U.piece a) V X X Y (U.vec a X) v) = v)
    (hunitOut : ∀ v : colourSpace r κ V X Y,
      (Piece.seamPiece V (U.piece b)).value k r D V (κ.obj ∘ letterColour b Y)
          (κ.dual ∘ letterColour a X)
          (Class.ofDiffeo ((seamedDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
            (BordismB.cylinder (circles b))).trans (rightUnitDiffeo _ 1 one_pos)))
          (Piece.seamGlue V (U.piece b) X Y Y v (U.vec b Y)) = v)
    (u : colourSpace r κ V X Y) :
    (P.piece (t.comp s)).value k r D (P.piece (s'.comp t')) (κ.obj ∘ letterColour b' Y')
        (κ.dual ∘ letterColour a X) (Class.ofDiffeo K)
        (P.glue D hD₀ t s X Y Y'
          (V.value k r D (P.piece s) _ _ (Class.ofDiffeo (CollarDiffeo.refl _)) u)
          ((U.movedPiece ψ hcb).value k r D (P.piece t) _ _ (Class.ofDiffeo my.symm)
            (U.moved ψ hcb hY))) =
      P.glue D hD₀ s' t' X X' Y'
        ((U.movedPiece φ hca).value k r D (P.piece t') _ _ (Class.ofDiffeo mx.symm)
          (U.moved φ hca hX))
        (W.value k r D (P.piece s') _ _ (Class.ofDiffeo (CollarDiffeo.refl _))
          (Piece.moveVector k ⟨r.1, r.2.1⟩ R (congrArg (κ.obj ∘ ·) hY).symm
            (congrArg (κ.dual ∘ ·) hX).symm u)) := by
  have hJ := (Piece.exists_isPrismPiece_seamPiece (U.piece a) V).choose_spec.choose_spec
  have hJ' := (Piece.exists_isPrismPiece_seamPiece V (U.piece b)).choose_spec.choose_spec
  have hJ₁ := (Piece.exists_isPrismPiece_seamPiece (U.movedPiece φ hca) W).choose_spec.choose_spec
  have hJ₂ := (Piece.exists_isPrismPiece_seamPiece V (U.movedPiece ψ hcb)).choose_spec.choose_spec
  delta Piece.seamGlue Piece.seamGlued colourSpace at hunitIn hunitOut
  have hZl := nonempty_piece (A := wordCurve A₀ a) (B := wordCurve A₀ b')
    (BordismB.glue (valueBordism (fun _ : PUnit.{1} => circle) m s) (BordismB.ofDiffeo ψ.1 ψ.2))
  obtain ⟨Zl⟩ := hZl
  have hZr := nonempty_piece (A := wordCurve A₀ a) (B := wordCurve A₀ b')
    (BordismB.glue (BordismB.ofDiffeo φ.1 φ.2) (valueBordism (fun _ : PUnit.{1} => circle) m s'))
  obtain ⟨Zr⟩ := hZr
  have hπ : ∀ (i j : κ.Colour) (_ : i = j) (h₁ : κ.obj i = κ.obj j) (h₂ : κ.dual i = κ.dual j),
      κ.pairing i = castPairing h₁ h₂ (κ.pairing j) := by
    rintro i j rfl h₁ h₂
    exact (Category.id_comp _).symm
  have key := Piece.value_squareCell.{0} (cA := hca.some) (cB := hcb.some) (Zl := Zl) (Zr := Zr)
    k r D hD₀ he hin hma hmb R hfaces hpt
    (U.isRelabelling_movedPiece φ hca) (U.mem_faces_movedPiece φ hca) (U.point_movedPiece φ hca)
    (U.isRelabelling_movedPiece ψ hcb) (U.mem_faces_movedPiece ψ hcb) (U.point_movedPiece ψ hcb)
    hJ hJ' hJ₁ hJ₂ (Yc := κ.obj ∘ letterColour b Y) (z' := κ.dual ∘ letterColour a X)
    (z := κ.obj ∘ letterColour a X) (Y₁ := κ.obj ∘ letterColour b' Y')
    (w' := κ.dual ∘ letterColour a' X') (w := κ.obj ∘ letterColour a' X')
    (y' := κ.dual ∘ letterColour b Y)
    (congrArg (κ.obj ∘ ·) hY).symm (congrArg (κ.dual ∘ ·) hX).symm (congrArg (κ.obj ∘ ·) hX).symm
    (fun j => κ.pairing (letterColour a X j)) (fun j => κ.pairing (letterColour a' X' j))
    (fun j => hπ _ _ (congrFun hX j).symm _ _)
    (fun j => κ.pairing (letterColour b Y j)) (U.vec a X) (U.vec b Y) u
  have key' := key (by with_reducible_and_instances exact hunitIn u)
    (by with_reducible_and_instances exact hunitOut u)
  clear key hJ hJ' hunitIn hunitOut
  delta UnitVectors.moved colourSpace
  refine (congrArg ((P.piece (t.comp s)).value k r D (P.piece (s'.comp t')) _ _ (Class.ofDiffeo K))
    (P.glue_value D hD₀ t s hJ₂ (CollarDiffeo.refl _) my.symm X Y Y' u _)).trans ?_
  refine (Piece.value_comp k r D (Piece.seamPiece V (U.movedPiece ψ hcb)) (P.piece (t.comp s))
    (P.piece (s'.comp t')) _ _ hD₀ _ K _).trans ?_
  have hcl : Class.ofDiffeo (((glueDiffeo (glueDiffeo
        (CollarDiffeo.refl (valueBordism (fun _ : PUnit.{1} => circle) m s))
        (CollarDiffeo.refl (BordismB.cylinder (circles b)))) my.symm).trans
      (seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
        (valueBordism (fun _ : PUnit.{1} => circle) m t))).trans K) =
      Class.ofDiffeo (((seamedDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
        (BordismB.ofDiffeo ψ.1 ψ.2)).trans sqd).trans (glueDiffeo mx.symm (CollarDiffeo.refl
          (valueBordism (fun _ : PUnit.{1} => circle) m s')))) := by
    exact ofDiffeo_marked_eq my mx sqd K hK
  refine (congrArg (fun c => (Piece.seamPiece V (U.movedPiece ψ hcb)).value k r D
    (P.piece (s'.comp t')) (κ.obj ∘ letterColour b' Y') (κ.dual ∘ letterColour a X) c _)
      hcl).trans ?_
  refine (Piece.value_comp k r D (Piece.seamPiece V (U.movedPiece ψ hcb)) Zr
    (P.piece (s'.comp t')) _ _ hD₀ _ _ _).symm.trans ?_
  refine (congrArg (Zr.value k r D (P.piece (s'.comp t')) _ _ (Class.ofDiffeo _))
    (Piece.value_comp k r D (Piece.seamPiece V (U.movedPiece ψ hcb)) Zl Zr _ _ hD₀ _ _
      _).symm).trans ?_
  delta squareHom at hsqd
  replace key' := (LinearMap.congr_fun (congrArg (Zl.value k r D Zr
    (κ.obj ∘ letterColour b' Y') (κ.dual ∘ letterColour a X)) hsqd.symm) _).trans key'
  simp only [key']
  refine (Piece.value_comp k r D (Piece.seamPiece (U.movedPiece φ hca) W) Zr
    (P.piece (s'.comp t')) _ _ hD₀ _ _ _).trans ?_
  refine Eq.trans ?_ (P.glue_value D hD₀ s' t' hJ₁ mx.symm (CollarDiffeo.refl _) X X' Y' _ _).symm
  with_reducible_and_instances
    exact congrArg (fun c =>
    (Piece.seamPiece (U.movedPiece φ hca) W).value k r D (P.piece (s'.comp t'))
      (κ.obj ∘ letterColour b' Y') (κ.dual ∘ letterColour a X) c _)
      (ofDiffeo_seamedDiffeo_natural mx.symm (CollarDiffeo.refl _)).symm

section System

variable {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
-- the marks and the units of the two symbols are compared with those of the square
/-- **The system of pieces carries squares**, when the vectors of the structure symbols are
moved units and the system has both unit laws. -/
theorem carriesSquares
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : WordColour κ.Colour a),
      P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)
    (hright : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence G₁ a b)
      (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b)
      (v : (P.system D hD₀ t₂).space f X Y),
      (P.system D hD₀ t₂).act (.ofSym (.rightUnitComp f)) X Y
        ((P.system D hD₀ t₂).glue f (BinarySentence.id a) X X Y
          ((P.system D hD₀ t₂).symVec (.id a) X) v) = v)
    (hleft : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence G₁ a b)
      (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b)
      (v : (P.system D hD₀ t₂).space f X Y),
      (P.system D hD₀ t₂).act (.ofSym (.leftUnitComp f)) X Y
        ((P.system D hD₀ t₂).glue (BinarySentence.id b) f X Y Y v
          ((P.system D hD₀ t₂).symVec (.id b) Y)) = v) :
    P.CarriesSquares D hD₀ := by
  intro a b a' b' x y s s' e he hin V W σ R hfaces hpt _ X Y u
  have hla := MarkedCurve.Correspondence.letters_eq
    (Nonempty.intro (structuralCorrespondence (A₀ := A₀)
      (BinarySentence.word (G₁ := G₁) (.sym x)) trivial)).some
    (symbolCorrespondence x) (by cases x <;> rfl) (MarkedCurve.injective_point _)
  have hlb := MarkedCurve.Correspondence.letters_eq
    (Nonempty.intro (structuralCorrespondence (A₀ := A₀)
      (BinarySentence.word (G₁ := G₁) (.sym y)) trivial)).some
    (symbolCorrespondence y) (by cases y <;> rfl) (MarkedCurve.injective_point _)
  have hmove : ∀ (ea : (wordCurve A₀ a).Letter ≃ (wordCurve A₀ a').Letter)
      (eb : (wordCurve A₀ b).Letter ≃ (wordCurve A₀ b').Letter),
      ea = (symbolCorrespondence x).letters → eb = (symbolCorrespondence y).letters →
      ∀ (hX : letterColour a' (symbolPerm x X) ∘ ea = letterColour a X)
        (hY : letterColour b' (symbolPerm y Y) ∘ eb = letterColour b Y),
      ∃ RF : IsRelabelling V.surface.closure W.surface.closure σ (eb.sumCongr ea),
        Piece.moveVector k ⟨r.1, r.2.1⟩ RF (Y := κ.obj ∘ letterColour b' (symbolPerm y Y))
            (X := κ.dual ∘ letterColour a' (symbolPerm x X)) (congrArg (κ.obj ∘ ·) hY).symm
            (congrArg (κ.dual ∘ ·) hX).symm u =
          Piece.moveVector k ⟨r.1, r.2.1⟩ R
            (congrArg (κ.obj ∘ ·) (letterColour_symbolPerm y Y)).symm
            (congrArg (κ.dual ∘ ·) (letterColour_symbolPerm x X)).symm u := by
    rintro ea eb rfl rfl hX hY
    exact ⟨R, rfl⟩
  have hX : letterColour a' (symbolPerm x X) ∘ (Nonempty.intro (structuralCorrespondence
      (A₀ := A₀) (BinarySentence.word (G₁ := G₁) (.sym x)) trivial)).some.letters =
      letterColour a X :=
    letterColour_some (A₀ := A₀) (κ := κ) (BinarySentence.word (G₁ := G₁) (.sym x)) trivial X
  have hY : letterColour b' (symbolPerm y Y) ∘ (Nonempty.intro (structuralCorrespondence
      (A₀ := A₀) (BinarySentence.word (G₁ := G₁) (.sym y)) trivial)).some.letters =
      letterColour b Y :=
    letterColour_some (A₀ := A₀) (κ := κ) (BinarySentence.word (G₁ := G₁) (.sym y)) trivial Y
  have h := hmove _ _ hla hlb hX hY
  obtain ⟨RF, hRF⟩ := h
  have hp : IsDiffeoClass (squareHom e he) := IsDiffeoClass.cell _ _ _
  obtain ⟨p, hp⟩ := hp
  have hc := symbolSquare_eq_ofDiffeo (m := m) x y s s' e he p hp
  refine Eq.trans ?_ ((P.value_square D hD₀ U
    (φ := structuralTight (fun _ : PUnit.{1} => circle)
      (BinarySentence.word (G₁ := G₁) (.sym x)) trivial)
    (ψ := structuralTight (fun _ : PUnit.{1} => circle)
      (BinarySentence.word (G₁ := G₁) (.sym y)) trivial)
    ⟨structuralCorrespondence (BinarySentence.word (G₁ := G₁) (.sym x)) trivial⟩
    ⟨structuralCorrespondence (BinarySentence.word (G₁ := G₁) (.sym y)) trivial⟩
    (keepsOrder_of_structuralTight (BinarySentence.word (G₁ := G₁) (.sym x)) trivial _)
    (keepsOrder_of_structuralTight (BinarySentence.word (G₁ := G₁) (.sym y)) trivial _)
    (BinarySentence.word (G₁ := G₁) (.sym y)) (BinarySentence.word (G₁ := G₁) (.sym x))
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m
      (BinarySentence.word (G₁ := G₁) (.sym y)) trivial)
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m
      (BinarySentence.word (G₁ := G₁) (.sym x)) trivial)
    s s' e he hin V W RF hfaces hpt p
    hp _ ((congrArg (Class.vcomp _) (Class.vcomp_ofDiffeo _ _)).trans
      (Class.vcomp_ofDiffeo _ _)).symm hX hY
    (fun v => by
      delta Piece.seamGlue Piece.seamGlued colourSpace at *
      with_reducible_and_instances
        exact P.value_unitIn D t₂ U hD₀ hsym s X Y (hright s X Y) V
          (Piece.exists_isPrismPiece_seamPiece (U.piece a) V).choose_spec.choose_spec v)
    (fun v => by
      delta Piece.seamGlue Piece.seamGlued colourSpace at *
      with_reducible_and_instances
        exact P.value_unitOut D t₂ U hD₀ hsym s X Y (hleft s X Y) V
          (Piece.exists_isPrismPiece_seamPiece V (U.piece b)).choose_spec.choose_spec v)
    u).trans ?_)
  · rw [hsym y Y]
    delta PieceChoice.structuralVec
    exact congrArg (fun c => (P.piece ((BinarySentence.word (G₁ := G₁) (.sym y)).comp s)
          ).value k r D
        (P.piece (s'.comp (BinarySentence.word (G₁ := G₁) (.sym x))))
        (κ.obj ∘ letterColour b' (symbolPerm y Y)) (κ.dual ∘ letterColour a X) c _) hc
  · rw [hsym x X, ← hRF]
    delta PieceChoice.structuralVec
    rfl

end System

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
