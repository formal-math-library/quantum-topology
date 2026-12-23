/-
Cut pants and cut cylinders as pieces with values.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AnnulusValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutSurfacePiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedIdentity
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PantsSystemValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpines

/-!
# Cut pants and cut cylinders as pieces

The surface of the values of pants of a system, cut through the circles and the arcs of the
braiding, is the surface of a piece, and the values are read there through the value of the
identity.  So is the surface on which the vectors of the identity symbol are multiples of the
coevaluation.

## Main results

* `Piece.value_id_eq_rangeValue_of_mk`: the value of the identity on every cobordism of its class.
* `IsPiecePantsValues.exists_cutPiece`: **the piece of cut pants.**
* `exists_cutCylinderPiece`: **the piece of the cut cylinder.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet
open Set Function BordismB DefectTQFT TuraevViro TuraevViro.Surfaces
open Bicategory BordismPresentation BordismPresentation.Model
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Value

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N} {P P' : Piece A B f}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- The value of the identity is the state sum of every triangulated cobordism of its class. -/
theorem Piece.value_id_eq_rangeValue_of_mk (hD₀ : D.1 ≠ 0) {E : TwoBordism f.bendIn f.bendIn}
    (hE : Class.mk E = Class.id f.bendIn) (K : CobordismTriangulation E P.surface P'.surface)
    (Y : B.Letter → Center C) (X : A.Letter → Center C) :
    P.value k r D P' Y X (Class.id f) =
      ShortProofs.TuraevViro.rangeValue k r D K (Sum.elim Y X) := by
  rw [← Class.ofDiffeo_refl f]
  exact Piece.value_ofDiffeo k r D Y X hD₀ (hE.trans ((Class.ofDiffeo_refl _).symm.trans
    (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)))) K

end Value

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {I : BuildInput} {κ : CircleColours k C}

section Pants

variable {n : ℕ} {hN : 3 ≤ n + 1}
  {P : PieceChoice (steppedCircle (n + 1) hN) (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ}
  {σ₀ : κ.Colour → TensorCat.SimpleClass (DrinfeldCenter C)}
  {Φ : ∀ i j y : κ.Colour, colourSpace r κ (P.piece RibbonGen₁.m) (i, j) y ≃ₗ[k]
    (𝟙_ (DrinfeldCenter C) ⟶ ((σ₀ y).out : DrinfeldCenter C) ⊗
      ((HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) ⊗
        (HasRightDual.rightDual (σ₀ j).out : DrinfeldCenter C)))}

set_option maxHeartbeats 800000 in
-- the spaces of the system are unfolded to those of the pieces
open Classical in
/-- **The piece of cut pants.**  Values of pants of a system are read on the piece of their cut
surface, through the value of the identity. -/
theorem IsPiecePantsValues.exists_cutPiece (hΦ : IsPiecePantsValues D P σ₀ Φ) (hD₀ : D.1 ≠ 0) :
    let A := steppedCircle (n + 1) hN
    ∃ (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
      (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
      (ι : BordismB.carrier I.mul → ℂ) (γ : Fin 3 → ℝ → (BordismB.bendIn I.mul).carrier)
      (hN' : 2 < n + 1) (P₀ : Piece (A.sum A) A I.mul)
      (φ : Fin (3 * (n + 1)) → Fin P₀.surface.triangulation.numVertices)
      (v : Fin 3 → ℕ → Fin P₀.surface.triangulation.numVertices)
      (z : Fin P₀.surface.triangulation.numVertices → ℂ)
      (Q : Fin 6 → Fin (n + 1) →
        P₀.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
      (IsStandardPants I.mul ι ∧
        (∃ κ₀, (BordismBicat.monoidalCells 1).IsCircleCells I.mul ι κ₀ I.assoc.hom
          I.leftUnit.hom I.rightUnit.hom I.braid.hom I.twist.hom) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t)) ∧
        ∀ i, γ i 0 = (BordismB.bendIn I.mul).outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
          γ i 1 = (BordismB.bendIn I.mul).outCollar
            (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) ∧
      (IsCutThrough P₀.surface pantsLoops γ (n + 1) φ v ∧
        (∀ i a, a < n + 1 → (v i a < v i (a + 1) ↔ a + 1 ≠ n + 1)) ∧
        IsStraight P₀.surface.triangulation z ∧
        (∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ P₀.surface.triangulation.faces →
          (P₀.surface.triangulation.IsPositiveOrdering (BordismB.bendIn I.mul).orientation
              ![a, b, c] ↔
            0 < area z a b c)) ∧
        IsBraidOrdered z hN' φ v) ∧
      ((∀ a, (Q 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
          (Q 1 a).1 = (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
          (Q 2 a).1 = (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
          (Q 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (Q 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
          (Q 5 a).1 = (v 2 a, v 2 (a + 1))) ∧
        IsBraidTurns P₀.surface.closure.toMap (spineEdges P₀.surface φ v Finset.univ) Q ∧
        (∀ i a, P₀.surface.closure.toMap.face (Q i a) ∈ range Sum.inl) ∧
        (∀ i a, P₀.surface.closure.toMap.face (P₀.surface.closure.toMap.flip (Q i a)) ∈
          range Sum.inl ↔ 3 ≤ i) ∧
        ∀ x, P₀.surface.closure.toMap.vert (P₀.surface.closure.base.1 (Sum.inr x)) =
          P₀.surface.closure.toMap.vert (Q ((pantsLetters x).castLE (by omega)) 0)) ∧
      ∀ i j y, ∃ Φ₀, IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ P₀.surface.closure
          (Sum.elim (κ.obj ∘ letterColour (A₀ := A) RibbonGen₁.A y)
            (κ.dual ∘ letterColour (A₀ := A) (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j)))
          (spineEdges P₀.surface φ v {0, 1}) (fun l => Q (![4, 3, 1, 2, 0] l))
          (pantsLetters.symm 0) (pantsLetters.symm 1) (pantsLetters.symm 2) (eqToIso (hobj y))
          (eqToIso (hdual i)) (eqToIso (hdual j)) Φ₀ ∧
        ∀ x, Φ i j y x = Φ₀ ((P.piece RibbonGen₁.m).value k r D P₀
          (κ.obj ∘ letterColour RibbonGen₁.A y)
          (κ.dual ∘ letterColour (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j)) (Class.id _) x) := by
  intro A
  obtain ⟨hobj, hdual, ι, γ, hN', U, φ, v, z, E, K, Q, ⟨hs, hcells, hγ, hends⟩,
    ⟨-, hcut, hup, hstr, hP, hord, hclass⟩, hE, -, hQ, hΦ₀⟩ := hΦ
  obtain ⟨P₀, rfl⟩ := Piece.exists_of_cutThrough (A := A.sum A) (B := A) (f := I.mul) hclass
    isCircleLoops_pantsLoops (by omega) (isSteppedAlong_pants hN) hcut
    (isApart_braid hs hγ hends n.succ_pos hcut).notMem_range
  refine ⟨hobj, hdual, ι, γ, hN', P₀, φ, v, z, Q, ⟨hs, hcells, hγ, hends⟩,
    ⟨hcut, hup, hstr, hP, hord⟩, hQ, fun i j y => ?_⟩
  obtain ⟨Φ₀, hΦ₁, hΦ₁x⟩ := hΦ₀ i j y
  exact ⟨Φ₀, hΦ₁, fun x => (hΦ₁x x).trans (congrArg Φ₀ (LinearMap.congr_fun
    (Piece.value_id_eq_rangeValue_of_mk k r D hD₀ hE K _ _) x).symm)⟩

end Pants

set_option maxHeartbeats 800000 in
-- the spaces of the system are unfolded to those of the pieces
open Classical in
/-- **The piece of the cut cylinder.**  For all large `N` the vectors of the identity symbol are
read on the piece of a cut cylinder, through the value of the identity, as nonzero multiples of
the coevaluation. -/
theorem exists_cutCylinderPiece (hD₀ : D.1 ≠ 0) :
    ∃ N₀, ∀ n, N₀ ≤ n → ∀ (hN : 3 ≤ n + 1)
      (P : PieceChoice (steppedCircle (n + 1) hN) (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
      (σ₀ : κ.Colour → TensorCat.SimpleClass (DrinfeldCenter C))
      (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
      (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)),
      (∀ i, P.symVec (.id RibbonGen₁.A) i ≠ 0) →
      let A := steppedCircle (n + 1) hN
      ∃ (γ : Fin 2 → ℝ → (BordismB.cylinder circle).bendIn.carrier) (hN' : 2 < n + 1)
        (P₂ : Piece A A (BordismB.cylinder circle))
        (φ : Fin (2 * (n + 1)) → Fin P₂.surface.triangulation.numVertices)
        (v : Fin 2 → ℕ → Fin P₂.surface.triangulation.numVertices)
        (z : Fin P₂.surface.triangulation.numVertices → ℂ),
        ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, twistArc i t =
            annulusModel (S := BordismB.cylinder circle) (cylinderDiffeomorph circle).symm
              (γ i t)) ∧
          ∀ i, γ i 0 =
              (BordismB.cylinder circle).bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
            γ i 1 =
              (BordismB.cylinder circle).bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0)) ∧
        (IsCutThrough P₂.surface annulusLoops γ (n + 1) φ v ∧
          IsStraight P₂.surface.triangulation z ∧
          (∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ P₂.surface.triangulation.faces →
            (P₂.surface.triangulation.IsPositiveOrdering
                (BordismB.cylinder circle).bendIn.orientation ![a, b, c] ↔
              0 < area z a b c)) ∧
          IsTwistOrdered z hN' φ v ∧
          ∀ i a, a < n + 1 → (v i (n + 1 - a) < v i (n + 1 - (a + 1)) ↔ a + 1 ≠ n + 1)) ∧
        ∀ i, ∃ (Q : Fin 3 →
              List P₂.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
            (c₀ : k),
          (Q 0).map (·.1) = (List.ofFn fun a : Fin (n + 1) => (v 0 (a + 1), v 0 a)).reverse ∧
          (Q 1).map (·.1) = (List.ofFn fun a : Fin (n + 1) =>
            (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a)))) ∧
          (Q 2).map (·.1) = (List.ofFn fun a : Fin (n + 1) =>
            (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev)))) ∧
          c₀ ≠ 0 ∧
          IsAnnulusValue ⟨r.1, r.2.1⟩ D.1⁻¹ P₂.surface.closure
            (Sum.elim (κ.obj ∘ letterColour (A₀ := A) RibbonGen₁.A i)
              (κ.dual ∘ letterColour (A₀ := A) RibbonGen₁.A i))
            (spineEdges P₂.surface φ v {0}) (annulusLetters.symm 0) (annulusLetters.symm 1)
            (eqToIso (hobj i)) (eqToIso (hdual i)) Q
            ((P.piece (BinarySentence.id RibbonGen₁.A)).value k r D P₂
              (κ.obj ∘ letterColour RibbonGen₁.A i) (κ.dual ∘ letterColour RibbonGen₁.A i)
              (Class.id _) (P.symVec (.id RibbonGen₁.A) i)) c₀ := by
  obtain ⟨N₀, h⟩ := exists_symVec_annulusValue (r := r) (κ := κ) (I := I) D hD₀
  refine ⟨N₀, fun n hn hN P σ₀ hobj hdual hsym => ?_⟩
  obtain ⟨γ, hN', U, φ, v, z, E, K, ⟨-, hγ, hends⟩, ⟨-, hcut, hstr, hP, hord, hclass, hup⟩, hE, -,
    hval⟩ := h n hn hN P σ₀ hobj hdual hsym
  obtain ⟨P₂, rfl⟩ := Piece.exists_of_cutThrough (A := steppedCircle (n + 1) hN)
    (B := steppedCircle (n + 1) hN) (f := BordismB.cylinder circle) hclass
    isCircleLoops_annulusLoops (by omega) (isSteppedAlong_annulus hN) hcut
    (isApart_twist hγ hends n.succ_pos hcut).notMem_range
  refine ⟨γ, hN', P₂, φ, v, z, ⟨hγ, hends⟩, ⟨hcut, hstr, hP, hord, hup⟩, fun i => ?_⟩
  obtain ⟨Q, c₀, h0, h1, h2, hc, hann⟩ := hval i
  refine ⟨Q, c₀, h0, h1, h2, hc, ?_⟩
  rw [show (P.piece (BinarySentence.id RibbonGen₁.A)).value k r D P₂
      (κ.obj ∘ letterColour RibbonGen₁.A i) (κ.dual ∘ letterColour RibbonGen₁.A i)
      (Class.id _) (P.symVec (.id RibbonGen₁.A) i) =
    ShortProofs.TuraevViro.rangeValue k r D K _ (P.symVec (.id RibbonGen₁.A) i) from
    LinearMap.congr_fun (Piece.value_id_eq_rangeValue_of_mk k r D hD₀ hE K _ _) _]
  exact hann

end ShortProofs.TuraevViroExtended.Pieces

end
