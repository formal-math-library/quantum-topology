/-
The associator on values read from glued pieces of the two trees of pants.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedDirections
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedEnds
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentenceSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Trees.ScaledValues

/-!
# The paragraph of `α` read on seamed trees

The value of `α` is a regrouping of the trees of pants followed by the expansion of the
regrouping of the legs.  When that expansion carries a vector glued with the vector of the
regrouping to the vector moved to regrouped legs, readings of a piece of the seamed right tree which
send glued vectors to composites, and vectors regrouped from the seamed left tree to composites with
the associator, give values of the right tree on which `α` is the associator.

## Main results

* `exists_regroupedLegs`: a piece with regrouped legs.
* `exists_scaledTreeValues_of_readings`: **the values of the right tree.**
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Function Bicategory BordismB DefectTQFT TuraevViro StringNet
open BordismPresentation BordismPresentation.Model
open Oriented Oriented.CobBicat

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

/-- The colours of the regrouped legs. -/
theorem letterColour_regroup {I : Type} {α : Type*} {A₀ : MarkedCurve circle} (c : I → α)
    (i j l : I) :
    c ∘ letterColour (RibbonGen₁.A.tensor (RibbonGen₁.A.tensor RibbonGen₁.A)) (i, (j, l)) =
      (c ∘ letterColour (A₀ := A₀) ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A)
        ((i, j), l)) ∘ (Equiv.sumAssoc A₀.Letter A₀.Letter A₀.Letter).symm :=
  funext fun x => by rcases x with x | x | x <;> rfl

/-- **A piece with regrouped legs**, on the same triangulation. -/
theorem Piece.exists_regroupedLegs {A : MarkedCurve circle} {B : MarkedCurve circle}
    {W : BordismB (circle.sum (circle.sum circle)) circle} (P : Piece (A.sum (A.sum A)) B W) :
    ∃ (Q : Piece ((A.sum A).sum A) B
        (W.readIn (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))))
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices),
      IsRelabelling P.surface.closure Q.surface.closure τ
        ((Equiv.refl B.Letter).sumCongr (Equiv.sumAssoc A.Letter A.Letter A.Letter).symm) ∧
      (∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces) ∧
      (∀ (y : P.surface.triangulation.complex.stdRealization)
        (y' : Q.surface.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
        Q.surface.triangulation.toHomeomorph y' = P.surface.triangulation.toHomeomorph y) ∧
      ∀ i, ∀ d ∈ walk P.surface.closure.toMap (P.surface.closure.base.1 (Sum.inr i)),
        (d.1.2 < d.1.1 ↔ τ d.1.2 < τ d.1.1) := by
  obtain ⟨Q, τ, hτ, hfaces, hpt⟩ := P.exists_transport
    (f' := W.readIn (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))
    (Diffeomorph.refl _ W.carrier _) (Manifold.Orientation.Preserves.id _)
    (MarkedCurve.Correspondence.sumAssoc A A A) (MarkedCurve.Correspondence.refl B)
    (fun x => rfl) fun x => rfl
  have hl : ((MarkedCurve.Correspondence.refl B).letters.sumCongr
      (MarkedCurve.Correspondence.sumAssoc A A A).letters).symm =
      (Equiv.refl B.Letter).sumCongr (Equiv.sumAssoc A.Letter A.Letter A.Letter).symm :=
    Equiv.ext fun x => by rcases x with x | x <;> rfl
  refine ⟨Q, τ, hl ▸ hτ, hfaces, hpt, ?_⟩
  refine Piece.lt_iff_of_monotone (P := P) (P₁ := Q) (p := fun x => x) hpt
    (MarkedCurve.Correspondence.sumAssoc A A A).symm
    (MarkedCurve.Correspondence.refl B) (fun x => ?_) (fun _ => rfl)
    (MarkedCurve.Correspondence.KeepsOrder.symm
      (MarkedCurve.Correspondence.keepsOrder_sumAssoc A A A))
    (MarkedCurve.Correspondence.keepsOrder_refl B)
  rcases x with x | x | x <;> rfl

/-- The identity is a map of a bordism onto the same bordism with regrouped legs. -/
theorem Piece.isOver_regrouped (W : BordismB (circle.sum (circle.sum circle)) circle) :
    BordismB.IsOver (S := W) (T := W.readIn (Tight.sumAssoc (CobBicat.of circle)
      (CobBicat.of circle) (CobBicat.of circle)))
      (ClosedOrientedManifold.OrientedDiffeo.sumAssoc circle circle circle).symm.1
      (ClosedOrientedManifold.OrientedDiffeo.refl circle).1
      (Diffeomorph.refl _ _ _) :=
  ⟨Manifold.Orientation.Preserves.id _, 1, one_pos, fun q _ =>
    (congrArg (fun y => W.inCollar (q.1, y))
      (ClosedOrientedManifold.OrientedDiffeo.apply_symm_apply
        (ClosedOrientedManifold.OrientedDiffeo.sumAssoc circle circle circle) q.2)).symm,
    fun _ _ => rfl⟩

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {κ : CircleColours k C} {I : BuildInput}
  {A₀ : MarkedCurve circle} [Unique A₀.Letter]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
-- the spaces of the system are unfolded to those of the pieces
open Classical in
/-- **The values of the right tree.**  `L` is a piece of the seamed left tree and `R'` the piece
`R` of the seamed right tree moved to regrouped legs; `T` reads the vectors of `R'`, up to scalars
`γ` of the identity legs. -/
theorem exists_scaledTreeValues_of_readings (hD₀ : D.1 ≠ 0)
    (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
    (z : κ.Colour → DrinfeldCenter C)
    (Φ : ∀ i j y : κ.Colour, colourSpace r κ (P.piece RibbonGen₁.m) (i, j) y →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ ((HasRightDual.rightDual (z i) : DrinfeldCenter C) ⊗
        (HasRightDual.rightDual (z j) : DrinfeldCenter C))))
    {G : CollarDiffeo (Model.leftTree I.mul) (BordismB.readIn (Model.rightTree I.mul)
      (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))}
    (hα : dataHom₂ I.data RibbonGen₂.alpha = Class.ofDiffeo (G.trans (absorbDiffeo
      (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))
      (Model.rightTree I.mul)).symm))
    (habs : ∀ {Q : Piece ((A₀.sum A₀).sum A₀) A₀ (BordismB.readIn (Model.rightTree I.mul)
        (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))}
      {τ : Fin (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
          RibbonGen₁.m))).surface.triangulation.numVertices ≃
        Fin Q.surface.triangulation.numVertices}
      (RQ : IsRelabelling (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
          RibbonGen₁.m))).surface.closure Q.surface.closure τ
        ((Equiv.refl A₀.Letter).sumCongr
          (Equiv.sumAssoc A₀.Letter A₀.Letter A₀.Letter).symm)),
      (∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔
        s ∈ (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
          RibbonGen₁.m))).surface.triangulation.faces) →
      (∀ (x : (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
          RibbonGen₁.m))).surface.triangulation.complex.stdRealization)
        (x' : Q.surface.triangulation.complex.stdRealization),
        (∀ u, (x' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
          (x : Fin (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
            RibbonGen₁.m))).surface.triangulation.numVertices → ℝ) u) →
        Q.surface.triangulation.toHomeomorph x' =
          (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
            RibbonGen₁.m))).surface.triangulation.toHomeomorph x) →
      ∀ (i j l y : κ.Colour) (g : colourSpace r κ (P.piece (RibbonGen₁.m.comp
          ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))) (i, (j, l)) y),
        (P.piece ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
            RibbonGen₁.m)).comp RibbonGen₁.a)).value k r D Q (κ.obj ∘ letterColour _ y)
            (κ.dual ∘ letterColour ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A)
              ((i, j), l))
            (Class.ofDiffeo (absorbDiffeo
              (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))
              (Model.rightTree I.mul)))
            (P.glue D hD₀ (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
              RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
              (P.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l)) g) =
          Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ
            (Y := κ.obj ∘ letterColour RibbonGen₁.A y) rfl (letterColour_regroup κ.dual i j l) g)
    {L : Piece ((A₀.sum A₀).sum A₀) A₀ (seamedLeft I.mul)}
    {R : Piece (A₀.sum (A₀.sum A₀)) A₀ (BordismB.glue (BordismB.glue
      (homSum (𝟙 (CobBicat.of circle)) I.mul) (BordismB.cylinder (circle.sum circle))) I.mul)}
    {R' : Piece ((A₀.sum A₀).sum A₀) A₀ (seamedRight I.mul)}
    {σ : Fin R.surface.triangulation.numVertices ≃ Fin R'.surface.triangulation.numVertices}
    (RR : IsRelabelling R.surface.closure R'.surface.closure σ
      ((Equiv.refl A₀.Letter).sumCongr (Equiv.sumAssoc A₀.Letter A₀.Letter A₀.Letter).symm))
    (hfaces : ∀ s, s.image σ ∈ R'.surface.triangulation.faces ↔
      s ∈ R.surface.triangulation.faces)
    (hpt : ∀ (x : R.surface.triangulation.complex.stdRealization)
      (x' : R'.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin R'.surface.triangulation.numVertices → ℝ) (σ u) =
        (x : Fin R.surface.triangulation.numVertices → ℝ) u) →
      R'.surface.triangulation.toHomeomorph x' = R.surface.triangulation.toHomeomorph x) :
    let S := P.system D hD₀ (G₂ := CylinderCell.{0}) fun c : CylinderCell _ _ =>
      dataHom₂ I.data c.1
    let W : κ.Colour → DrinfeldCenter C := fun x => HasRightDual.rightDual (z x)
    ∀ γ : κ.Colour → k, (∀ i, γ i ≠ 0) →
    (∀ i j l y : κ.Colour, ∃ (K : k)
      (T : colourSpace r κ (a := (RibbonGen₁.A.tensor
          RibbonGen₁.A).tensor RibbonGen₁.A) (b := RibbonGen₁.A) R' ((i, j), l) y →ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l)))), K ≠ 0 ∧
      (∀ (x : κ.Colour) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
        T (Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RR
          (Y := κ.obj ∘ letterColour RibbonGen₁.A y) rfl (letterColour_regroup κ.dual i j l)
          ((P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
              RibbonGen₁.m))).value k r D R (κ.obj ∘ letterColour RibbonGen₁.A y)
            (κ.dual ∘ letterColour (RibbonGen₁.A.tensor (RibbonGen₁.A.tensor RibbonGen₁.A))
              (i, (j, l)))
            (Class.ofDiffeo (seamedDiffeo (homSum (𝟙 (CobBicat.of circle)) I.mul) I.mul).symm)
            (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
              (i, x) y
              (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
                (S.symVec (.id RibbonGen₁.A) i) v) w))) =
          (K * γ i) •
            (Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v)))) ∧
      ∀ (x : κ.Colour) (v : S.space RibbonGen₁.m (i, j) x) (w : S.space RibbonGen₁.m (x, l) y),
        T (L.value k r D R' (κ.obj ∘ letterColour RibbonGen₁.A y)
            (κ.dual ∘ letterColour ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A)
              ((i, j), l)) (Class.ofDiffeo (regroupSeamed G))
          ((P.piece (RibbonGen₁.m.comp (RibbonGen₁.m.tensor
              (RibbonGen₁.one RibbonGen₁.A)))).value k r D L (κ.obj ∘ letterColour RibbonGen₁.A y)
            (κ.dual ∘ letterColour ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A)
              ((i, j), l)) (Class.ofDiffeo (seamedLeftMap I.mul).symm) (S.leftTree v w))) =
          (K * γ l) • (Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
            (α_ (W i) (W j) (W l)).hom))) →
    ∃ T : ∀ i j l y : κ.Colour, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one
          RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
      (∀ (i j l x y : κ.Colour) (v : S.space RibbonGen₁.m (j, l) x)
          (w : S.space RibbonGen₁.m (i, x) y),
        T i j l y (S.rightTree v w) =
          Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) ∧
      ∀ (i j l x y : κ.Colour) (v : S.space RibbonGen₁.m (i, j) x)
          (w : S.space RibbonGen₁.m (x, l) y),
        T i j l y (S.act assocCell ((i, j), l) y (S.leftTree v w)) =
          (γ l / γ i) • (Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
            (α_ (W i) (W j) (W l)).hom)) := by
  intro S W γ hγ hread
  choose K T hK hR hL using hread
  obtain ⟨Q, τ, RQ, hQf, hQp, hQd⟩ := Piece.exists_regroupedLegs (A := A₀) (B := A₀)
    (W := Model.rightTree I.mul)
    (P.piece (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m)))
  have habs' := habs RQ hQf hQp
  let X := fun i j l : κ.Colour =>
    κ.dual ∘ letterColour (A₀ := A₀)
      ((RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A) ((i, j), l)
  let q := (absorbDiffeo
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))
    (Model.rightTree I.mul)).trans (seamedRightMap I.mul).symm
  refine ⟨fun i j l y => (K i j l y * γ i)⁻¹ • (T i j l y ∘ₗ (P.piece ((RibbonGen₁.m.comp
      ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a)).value k r D R'
      (κ.obj ∘ letterColour RibbonGen₁.A y) (X i j l) (Class.ofDiffeo q)),
    fun i j l x y v w => ?_, fun i j l x y v w => ?_⟩
  · refine (congrArg ((K i j l y * γ i)⁻¹ • ·) ((congrArg (T i j l y) ?_).trans
      (hR i j l y x v w))).trans (inv_smul_smul₀ (mul_ne_zero (hK i j l y) (hγ i)) _)
    refine (Piece.value_comp k r D _ Q _ _ _ hD₀ _ _ _).symm.trans ?_
    refine (congrArg (Q.value k r D R' _ _ (Class.ofDiffeo (seamedRightMap I.mul).symm))
      (habs' i j l y _)).trans ?_
    exact Piece.value_moveVector k r D (Piece.isOver_regrouped _) (Piece.isOver_regrouped _) RQ
      hQf hQp RR hfaces hpt hQd hD₀
      (seamedDiffeo (homSum (𝟙 (CobBicat.of circle)) I.mul) I.mul).symm
      (seamedRightMap I.mul).symm (fun _ => rfl) rfl (letterColour_regroup κ.dual i j l) _
  · have key : ∀ u, (P.piece ((RibbonGen₁.m.comp ((RibbonGen₁.one
          RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a)).value k r D R'
          (κ.obj ∘ letterColour RibbonGen₁.A y) (X i j l) (Class.ofDiffeo q)
          (S.act assocCell ((i, j), l) y u) =
        L.value k r D R' (κ.obj ∘ letterColour RibbonGen₁.A y) (X i j l)
          (Class.ofDiffeo (regroupSeamed G))
          ((P.piece (RibbonGen₁.m.comp (RibbonGen₁.m.tensor
            (RibbonGen₁.one RibbonGen₁.A)))).value k r D L _ _
              (Class.ofDiffeo (seamedLeftMap I.mul).symm) u) := by
      intro u
      refine (congrArg (fun cl => (P.piece ((RibbonGen₁.m.comp ((RibbonGen₁.one
        RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a)).value k r D R' _ _
          (Class.ofDiffeo q) ((P.piece (RibbonGen₁.m.comp (RibbonGen₁.m.tensor
            (RibbonGen₁.one RibbonGen₁.A)))).value k r D (P.piece ((RibbonGen₁.m.comp
              ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m)).comp RibbonGen₁.a)) _ _ cl u))
        hα).trans ?_
      refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ _).trans ?_
      refine Eq.trans ?_ (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ _).symm
      refine congrArg (fun p => (P.piece (RibbonGen₁.m.comp (RibbonGen₁.m.tensor
        (RibbonGen₁.one RibbonGen₁.A)))).value k r D R' _ _ (Class.ofDiffeo p) u)
        (CollarDiffeo.ext fun x => ?_)
      exact congrArg (seamedRightMap I.mul).symm
        (((absorbDiffeo (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
          (CobBicat.of circle)) (Model.rightTree I.mul)).apply_symm_apply _).trans
          (congrArg G ((seamedLeftMap I.mul).apply_symm_apply x).symm))
    refine (congrArg ((K i j l y * γ i)⁻¹ • ·) ((congrArg (T i j l y) (key _)).trans
      (hL i j l y x v w))).trans ?_
    rw [smul_smul]
    refine congrArg (· • _) ?_
    have := hK i j l y
    have := hγ i
    field_simp

end ShortProofs.TuraevViroExtended.Pieces

end
