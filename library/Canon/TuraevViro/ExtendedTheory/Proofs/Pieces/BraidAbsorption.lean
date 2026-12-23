/-
The exchange glued to the pair of pants is absorbed.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AbsorbedUnit
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidAbsorbed
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedTrans

/-!
# The absorption of the exchange

In a choice of pieces whose vectors of the symbols are moved units, the expansion of the exchange
carries a vector of the pair of pants glued with the vector of the exchange to the vector moved to
exchanged legs, as soon as the unit of two circles is absorbed on the pair of pants with exchanged
legs.

## Main results

* `UnitVectors.value_absorb_seamGlue`: a moved unit glued at an incoming end is absorbed.
* `PieceChoice.value_glue_of_eq`: the glued vector read on pieces of equal bordisms.
* `PieceChoice.value_absorb_glue_braid`: **the absorption.**
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Function Bicategory BordismB DefectTQFT TuraevViro TuraevViro.Excision
open BordismPresentation BordismPresentation.Model
open BordismPresentation.Surfaces (circles)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- A relabelling is undone by the inverse renumbering. -/
theorem isRelabelling_symm {n n' : ℕ} {ι ι' : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {K' : PreAbstractSimplicialComplex (Fin n')}
    {P : Set (Fin 3 → Fin n)} {P' : Set (Fin 3 → Fin n')} {v : ι → Fin n} {v' : ι' → Fin n'}
    {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
    (h : IsRelabelling S S' σ e) : IsRelabelling S' S σ.symm e.symm where
  edge_iff a b hab := by
    simpa using (h.edge_iff (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab)).symm
  rot d d' hd := by
    have hd' : d.1 = (σ d'.1.1, σ d'.1.2) := by simp [hd]
    have e' := h.rot d' d hd'
    simp [e']
  discBase a := by
    obtain ⟨a, rfl⟩ := e.surjective a
    simp [h.discBase a]

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {A₀ : MarkedCurve circle}
  {κ : CircleColours k C} {I : BuildInput} (U : UnitVectors A₀ r κ)

set_option maxHeartbeats 1000000 in
-- the glued pieces are compared through their carriers
/-- A moved unit glued to a piece at its incoming end is absorbed, the piece moving along the
diffeomorphism of the words, when the unit is absorbed on the moved piece. -/
theorem UnitVectors.value_absorb_seamGlue {a b c : FreeMonoidalCategory PUnit.{1}}
    (φ : Oriented.CobBicat.Tight (m := 1)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
    (g : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c)
    (hc : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1))
    (hmono : ∀ u v, (wordCurve A₀ a).letter u = (wordCurve A₀ a).letter v → u < v →
      hc.some.ends.e u < hc.some.ends.e v)
    (hD₀ : D.1 ≠ 0) (Pg : Piece (wordCurve A₀ b) (wordCurve A₀ c) g)
    (Q : Piece (wordCurve A₀ a) (wordCurve A₀ c) (BordismB.readIn g φ))
    {τ : Fin Pg.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices}
    {ea : (wordCurve A₀ b).Letter ≃ (wordCurve A₀ a).Letter} (hea : ea = hc.some.letters.symm)
    (RQ : IsRelabelling Pg.surface.closure Q.surface.closure τ
      ((Equiv.refl (wordCurve A₀ c).Letter).sumCongr ea))
    (hfaces : ∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔
      s ∈ Pg.surface.triangulation.faces)
    (hpt : ∀ (y : Pg.surface.triangulation.complex.stdRealization)
      (y' : Q.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin Pg.surface.triangulation.numVertices → ℝ) u) →
      Q.surface.triangulation.toHomeomorph y' = Pg.surface.triangulation.toHomeomorph y)
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (hz : letterColour b z ∘ hc.some.letters = letterColour (A₀ := A₀) a X)
    (hz' : κ.dual ∘ letterColour b z =
      (κ.dual ∘ letterColour (A₀ := A₀) a X) ∘ ea)
    (hunit : ∀ x : colourSpace r κ Q X Y,
      (Piece.seamPiece (U.piece a) Q).value k r D Q (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles a)) (BordismB.readIn g φ)).trans
          (leftUnitDiffeo (BordismB.readIn g φ) 1 one_pos)))
        (Piece.seamGlue (U.piece a) Q X X Y (U.vec a X) x) = x)
    (w : colourSpace r κ Pg z Y) :
    (Piece.seamPiece (U.movedPiece φ hc) Pg).value k r D Q (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((seamedDiffeo (BordismB.ofDiffeo φ.1 φ.2) g).trans (absorbDiffeo φ g)))
        (Piece.seamGlue (U.movedPiece φ hc) Pg X z Y (U.moved φ hc hz) w) =
      Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ (Y₀ := κ.obj ∘ letterColour c Y)
        (Y := κ.obj ∘ letterColour c Y) rfl hz' w := by
  subst hea
  have hQfaces : ∀ t, t.image τ.symm ∈ Pg.surface.triangulation.faces ↔
      t ∈ Q.surface.triangulation.faces := fun t => by
    rw [← hfaces, Finset.image_image, τ.self_comp_symm, Finset.image_id]
  have hQpt : ∀ (x : Q.surface.triangulation.complex.stdRealization)
      (x' : Pg.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin Pg.surface.triangulation.numVertices → ℝ) (τ.symm u) =
        (x : Fin Q.surface.triangulation.numVertices → ℝ) u) →
      Pg.surface.triangulation.toHomeomorph x' =
        Q.surface.triangulation.toHomeomorph x := fun x x' hx =>
    (hpt x' x fun u => by rw [← hx (τ u), τ.symm_apply_apply]).symm
  let cB : MarkedCurve.Correspondence (wordCurve A₀ c) (wordCurve A₀ c)
      ⇑(Oriented.CobBicat.Tight.refl (m := 1)
        ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c)).1 :=
    MarkedCurve.Correspondence.refl (wordCurve A₀ c)
  have hl : ((Equiv.refl (wordCurve A₀ c).Letter).sumCongr hc.some.letters.symm).symm =
      cB.letters.sumCongr hc.some.letters :=
    Equiv.ext fun x => by rcases x with x | x <;> rfl
  have RF := hl ▸ isRelabelling_symm RQ
  have hdual : κ.dual ∘ letterColour (A₀ := A₀) a X =
      (κ.dual ∘ letterColour b z) ∘ hc.some.letters := by
    rw [← hz]
    rfl
  have hpair : ∀ {p q : κ.Colour} (h : p = q), κ.pairing p =
      castPairing (congrArg κ.obj h) (congrArg κ.dual h) (κ.pairing q) := fun {p q} h => by
    subst h
    simp [castPairing]
  delta Piece.seamGlue Piece.seamGlued at hunit ⊢
  have key := Piece.value_absorbIn.{0}
    (e := (CollarDiffeo.refl (M := circles b) (N := circles c) g).toDiffeomorph)
    (X := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
    (X' := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
    (Y := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c)
    (Y' := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c)
    (A := wordCurve A₀ a) (A' := wordCurve A₀ b)
    (B := wordCurve A₀ c) (B' := wordCurve A₀ c)
    (φ := φ) (ψ := Oriented.CobBicat.Tight.refl _) (f := BordismB.readIn g φ)
    (g := g) (σZ := Equiv.refl _) (PF := Q) (PG := Pg) (Z := Q) hc.some cB k r D
    ⟨Manifold.Orientation.Preserves.id _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩
    hmono (fun _ _ _ h => h) RF hQfaces hQpt hD₀ (fun _ _ => rfl)
    (U.isRelabelling_movedPiece φ hc) (U.mem_faces_movedPiece φ hc) (U.point_movedPiece φ hc)
    Piece.isRelabelling_self (fun t => Iff.of_eq (congrArg (fun s => s ∈ _) Finset.image_id))
    (fun x x' hx => congrArg _ (Subtype.ext (funext hx)))
    (Piece.exists_isPrismPiece_seamPiece (U.piece a) Q).choose_spec.choose_spec
    (Piece.exists_isPrismPiece_seamPiece (U.movedPiece φ hc) Pg).choose_spec.choose_spec
    (Yc := κ.obj ∘ letterColour c Y) (z' := κ.dual ∘ letterColour a X)
    (z := κ.obj ∘ letterColour a X) (Y₁ := κ.obj ∘ letterColour c Y)
    (w' := κ.dual ∘ letterColour b z)
    (w := κ.obj ∘ letterColour b z) rfl hdual (congrArg (κ.obj ∘ ·) hz).symm
    (fun l => κ.pairing (letterColour a X l))
    (fun l => κ.pairing (letterColour b z l))
    (fun l => hpair (congrFun hz l).symm) (U.vec a X)
    (Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ (Y₀ := κ.obj ∘ letterColour c Y)
      (Y := κ.obj ∘ letterColour c Y) rfl hz' w)
    (by with_reducible exact hunit _)
  have hinv : Piece.moveVector k ⟨r.1, r.2.1⟩
      (eb := cB.letters) RF
      (Y₀ := κ.obj ∘ letterColour c Y) (Y := κ.obj ∘ letterColour c Y) rfl hdual
      (Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ (Y₀ := κ.obj ∘ letterColour c Y)
        (Y := κ.obj ∘ letterColour c Y) rfl hz' w) = w := by
    have e := (Piece.moveVector_trans k ⟨r.1, r.2.1⟩ r.2.2.1 (Y₀ := κ.obj ∘ letterColour c Y)
      (X₀ := κ.dual ∘ letterColour b z) (Y := κ.obj ∘ letterColour c Y)
      (X := κ.dual ∘ letterColour a X) (Y' := κ.obj ∘ letterColour c Y)
      (X' := κ.dual ∘ letterColour b z) RQ RF Piece.isRelabelling_self
      (fun u => (τ.symm_apply_apply u).symm)
      (fun x => (hc.some.letters.apply_symm_apply x).symm) (fun _ => rfl) rfl hz' rfl hdual rfl rfl
      w).trans (Piece.moveVector_self k r (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) w)
    with_reducible exact e
  refine Eq.trans (congrArg _ (congrArg _ hinv.symm)) ?_
  delta UnitVectors.moved
  have key' := key.trans (Piece.moveVector_self k r (κ.obj ∘ letterColour c Y)
    (κ.dual ∘ letterColour a X) _)
  with_reducible exact key'

set_option maxHeartbeats 1000000 in
-- the pieces of the sentences are compared with those of the bordisms
/-- The vector of a composition carried along a diffeomorphism is the glued vector of any pieces of
bordisms equal to the values of the parts. -/
theorem PieceChoice.value_glue_of_eq {G₁ : FreeMonoidalCategory PUnit.{1} →
      FreeMonoidalCategory PUnit.{1} → Type}
    {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
        (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
    (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0) {a b c : FreeMonoidalCategory PUnit.{1}}
    (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b)
    {f₀ : BordismB (circles a) (circles b)} {g₀ : BordismB (circles b) (circles c)}
    (hf : Generation.valueBordism (fun _ : PUnit.{1} => circle) m s = f₀)
    (hg : Generation.valueBordism (fun _ : PUnit.{1} => circle) m t = g₀)
    (P₀ : Piece (wordCurve A₀ a) (wordCurve A₀ b) f₀)
    (PT : Piece (wordCurve A₀ b) (wordCurve A₀ c) g₀)
    (hPT : PT = hg ▸ P.piece t)
    {h : BordismB (circles a) (circles c)} (S : Piece (wordCurve A₀ a) (wordCurve A₀ c) h)
    (p : CollarDiffeo (BordismB.glue f₀ g₀) h)
    {p₁ : CollarDiffeo (Generation.valueBordism (fun _ : PUnit.{1} => circle) m (t.comp s)) h}
    (hp : HEq p₁ p)
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (x : colourSpace r κ P₀ X z) {u : colourSpace r κ (P.piece s) X z}
    (hu : ∀ Ps : Piece (wordCurve A₀ a) (wordCurve A₀ b) f₀, HEq Ps (P.piece s) →
      HEq u (P₀.value k r D Ps (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
        (Class.id f₀) x))
    (w : colourSpace r κ PT z Y) {w₁ : colourSpace r κ (P.piece t) z Y} (hw : HEq w₁ w) :
    (P.piece (t.comp s)).value k r D S (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo p₁) (P.glue D hD₀ t s X z Y u w₁) =
      (Piece.seamPiece P₀ PT).value k r D S (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((glueDiffeo (rightUnitDiffeo f₀ 1 one_pos)
          (CollarDiffeo.refl g₀)).trans p))
        (Piece.seamGlue P₀ PT X z Y x w) := by
  subst hf hg hPT
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hw
  have hu' := eq_of_heq (hu _ HEq.rfl)
  have fin := P.value_glue D hD₀ t s P₀ S p₁ X z Y x hu' w₁
  with_reducible exact fin

open RibbonGen₁ (A) in
set_option maxHeartbeats 1000000 in
-- the pieces of the sentences are compared with those of the bordisms
/-- **The absorption of the exchange.** The expansion of the exchange carries a vector of the pair
of pants glued with the vector of the exchange to the vector moved to exchanged legs, when the unit
of two circles is absorbed on the pieces of the pair of pants with exchanged legs. -/
theorem PieceChoice.value_absorb_glue_braid (hD₀ : D.1 ≠ 0)
    (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : WordColour κ.Colour a),
      P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)
    (hunit : ∀ (Q : Piece (wordCurve A₀ (A.tensor A)) (wordCurve A₀ A)
      (BordismB.readIn (M' := circles (A.tensor A)) (M := circles (A.tensor A)) (N := circles A)
        I.mul legSwap))
      (i j y : κ.Colour)
      (x : colourSpace r κ (a := A.tensor A) (b := A) Q (i, j) y),
      (Piece.seamPiece (a := A.tensor A) (b := A.tensor A) (c := A)
          (U.piece (A.tensor A)) Q).value k r D Q (κ.obj ∘ letterColour A y)
        (κ.dual ∘ letterColour (A.tensor A) (i, j))
        (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles (A.tensor A)))
            (BordismB.readIn (M' := circles (A.tensor A)) (M := circles (A.tensor A))
              (N := circles A) I.mul legSwap)).trans
          (leftUnitDiffeo (BordismB.readIn (M' := circles (A.tensor A))
            (M := circles (A.tensor A)) (N := circles A) I.mul legSwap) 1 one_pos)))
        (Piece.seamGlue (a := A.tensor A) (b := A.tensor A) (c := A) (U.piece (A.tensor A)) Q
          (i, j) (i, j) y (U.vec (A.tensor A) (i, j)) x) = x)
    {Q : Piece (A₀.sum A₀) A₀ (BordismB.readIn I.mul legSwap)}
    {τ : Fin (P.piece RibbonGen₁.m).surface.triangulation.numVertices ≃
      Fin Q.surface.triangulation.numVertices}
    (RQ : IsRelabelling (P.piece RibbonGen₁.m).surface.closure Q.surface.closure τ
      ((Equiv.refl A₀.Letter).sumCongr (Equiv.sumComm A₀.Letter A₀.Letter)))
    (hfaces : ∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔
      s ∈ (P.piece RibbonGen₁.m).surface.triangulation.faces)
    (hpt : ∀ (y : (P.piece RibbonGen₁.m).surface.triangulation.complex.stdRealization)
      (y' : Q.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin (P.piece RibbonGen₁.m).surface.triangulation.numVertices → ℝ) u) →
      Q.surface.triangulation.toHomeomorph y' =
        (P.piece RibbonGen₁.m).surface.triangulation.toHomeomorph y)
    (i j y : κ.Colour) (w : colourSpace r κ (P.piece RibbonGen₁.m) (j, i) y) :
    (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)).value k r D Q (κ.obj ∘ letterColour _ y)
        (κ.dual ∘ letterColour (A.tensor A) (i, j))
        (Class.ofDiffeo (absorbDiffeo legSwap I.mul))
        (P.glue D hD₀ RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
          (P.symVec (.braid A A) (i, j)) w) =
      Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ
        (Y := κ.obj ∘ letterColour A y) rfl (letterColour_exchange κ.dual i j) w := by
  have hc : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ (A.tensor A))
      (wordCurve A₀ (A.tensor A)) legSwap.1) := ⟨MarkedCurve.Correspondence.sumSwap A₀ A₀⟩
  have hlet : hc.some.letters = Equiv.sumComm A₀.Letter A₀.Letter :=
    MarkedCurve.Correspondence.letters_eq hc.some (MarkedCurve.Correspondence.sumSwap A₀ A₀) rfl
      (MarkedCurve.injective_point _)
  have hz : letterColour (A.tensor A) (j, i) ∘ hc.some.letters =
      letterColour (A₀ := A₀) (A.tensor A) (i, j) := by
    rw [hlet]
    exact funext fun x => by rcases x with x | x <;> rfl
  refine (P.value_glue_of_eq D hD₀ RibbonGen₁.m RibbonGen₁.σ
    (g₀ := I.mul) (by rfl) rfl (U.movedPiece (a := A.tensor A) (b := A.tensor A) legSwap hc)
    (P.piece RibbonGen₁.m) rfl
    (h := BordismB.readIn (M' := circles (A.tensor A)) (M := circles (A.tensor A))
      (N := circles A) I.mul legSwap) Q
    (absorbDiffeo (X' := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (A.tensor A)))
      (X := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (A.tensor A)))
      (Y := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) A)) legSwap I.mul)
    HEq.rfl (i, j) (j, i) y
    (U.moved (a := A.tensor A) (b := A.tensor A) legSwap hc hz)
    (fun Ps hPs => by
      obtain rfl := eq_of_heq hPs
      exact heq_of_eq (P.symVec_braid D U hsym hc i j hz)) w HEq.rfl).trans ?_
  have hmono : ∀ u v, (wordCurve A₀ (A.tensor A)).letter u =
      (wordCurve A₀ (A.tensor A)).letter v → u < v → hc.some.ends.e u < hc.some.ends.e v :=
    fun u v hl' h => by
      rw [MarkedCurve.Correspondence.ends_eq hc.some
        (MarkedCurve.Correspondence.sumSwap A₀ A₀) rfl]
      exact MarkedCurve.Correspondence.keepsOrder_sumSwap A₀ A₀ u v hl' h
  have hu := hunit Q i j y
  refine Eq.trans ?_ (U.value_absorb_seamGlue D (a := A.tensor A) (b := A.tensor A) (c := A)
    legSwap I.mul hc hmono hD₀ (P.piece RibbonGen₁.m) Q
    (ea := Equiv.sumComm A₀.Letter A₀.Letter) (by rw [hlet]; rfl) RQ hfaces hpt (i, j) (j, i) y hz
    (letterColour_exchange κ.dual i j) (by with_reducible exact hu) w)
  delta seamedDiffeo
  with_reducible rfl

end ShortProofs.TuraevViroExtended.Pieces

end
