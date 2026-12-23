/-
One family of values of the pieces of pants of a system.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PantsValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem

/-!
# The values of pants of a system of pieces

The values of the piece of the generator of the pants in a choice of pieces on a stepped circle,
coloured by simple objects of the centre: the values of pants on one cut surface, read through one
triangulated identity class.  The laws of the associator and of the braiding are stated for every
such family, so that one family satisfies both.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.IsPiecePantsValues`: such families.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_isPiecePantsValues`: they exist for fine circles.
-/

open Set Function CategoryTheory Bicategory MonoidalCategory TensorCat StringNet BordismB
open DefectTQFT TuraevViro TuraevViro.Surfaces BordismPresentation BordismPresentation.Model
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {I : BuildInput} {κ : CircleColours k C} {n : ℕ} {hN : 3 ≤ n + 1}
  (P : PieceChoice (steppedCircle (n + 1) hN) (fun x => dataHom I.data x) r κ)
  (σ₀ : κ.Colour → TensorCat.SimpleClass (DrinfeldCenter C))

open Classical in
/-- **Values of pants on the pieces of a system**: on one surface cut through the circles and the
arcs of the braiding, reached by one triangulated identity class, they are values of pants along
the circles and the arcs `0`, `1`, carried to the simple objects and their duals.  The model of
the pants is one on which the data have cells of the circle. -/
def IsPiecePantsValues (Φ : ∀ i j y : κ.Colour,
    colourSpace r κ (P.piece RibbonGen₁.m) (i, j) y ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ ((σ₀ y).out : DrinfeldCenter C) ⊗
        ((HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) ⊗
          (HasRightDual.rightDual (σ₀ j).out : DrinfeldCenter C)))) : Prop :=
  let f := Generation.valueBordism (fun _ : PUnit.{1} => circle) (fun x => dataHom I.data x)
    RibbonGen₁.m
  ∃ (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
    (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
    (ι : f.carrier → ℂ) (γ : Fin 3 → ℝ → f.bendIn.carrier) (hN' : 2 < n + 1)
    (U : SurfaceTriangulation false f.bendIn ((steppedCircle (n + 1) hN).sum
      ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).reverse).point)
    (φ : Fin (3 * (n + 1)) → Fin U.triangulation.numVertices)
    (v : Fin 3 → ℕ → Fin U.triangulation.numVertices)
    (z : Fin U.triangulation.numVertices → ℂ) (E : TwoBordism f.bendIn f.bendIn)
    (K : CobordismTriangulation E (Piece.surface (A := (steppedCircle (n + 1) hN).sum
      (steppedCircle (n + 1) hN)) (B := steppedCircle (n + 1) hN) (f := f)
      (P.piece RibbonGen₁.m)) U)
    (Q : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
    (IsStandardPants f ι ∧
      (∃ κ₀, (BordismBicat.monoidalCells 1).IsCircleCells I.mul ι κ₀ I.assoc.hom I.leftUnit.hom
        I.rightUnit.hom I.braid.hom I.twist.hom) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t)) ∧
      ∀ i, γ i 0 = f.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
        γ i 1 = f.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) ∧
    (U.IsChordFree ∧ IsCutThrough U pantsLoops γ (n + 1) φ v ∧
      (∀ i a, a < n + 1 → (v i a < v i (a + 1) ↔ a + 1 ≠ n + 1)) ∧
      IsStraight U.triangulation z ∧
      (∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
        (U.triangulation.IsPositiveOrdering f.bendIn.orientation ![a, b, c] ↔
          0 < area z a b c)) ∧
      IsBraidOrdered z hN' φ v ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1) ∧
    TwoBordism.Class.mk E = TwoBordism.Class.id f.bendIn ∧
    (∀ Y, Bijective (ShortProofs.TuraevViro.rangeValue k r D K Y)) ∧
    ((∀ a, (Q 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
        (Q 1 a).1 = (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
        (Q 2 a).1 = (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
        (Q 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (Q 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
        (Q 5 a).1 = (v 2 a, v 2 (a + 1))) ∧
      IsBraidTurns U.closure.toMap (spineEdges U φ v Finset.univ) Q ∧
      (∀ i a, U.closure.toMap.face (Q i a) ∈ range Sum.inl) ∧
      (∀ i a, U.closure.toMap.face (U.closure.toMap.flip (Q i a)) ∈ range Sum.inl ↔ 3 ≤ i) ∧
      ∀ x, U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) =
        U.closure.toMap.vert (Q ((pantsLetters x).castLE (by omega)) 0)) ∧
    ∀ i j y, ∃ Φ₀, IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure
        (Sum.elim (κ.obj ∘ letterColour (A₀ := steppedCircle (n + 1) hN) RibbonGen₁.A y)
          (κ.dual ∘ letterColour (A₀ := steppedCircle (n + 1) hN)
            (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j)))
        (spineEdges U φ v {0, 1}) (fun l => Q (![4, 3, 1, 2, 0] l)) (pantsLetters.symm 0)
        (pantsLetters.symm 1) (pantsLetters.symm 2) (eqToIso (hobj y)) (eqToIso (hdual i))
        (eqToIso (hdual j)) Φ₀ ∧
      ∀ x, Φ i j y x = Φ₀ (ShortProofs.TuraevViro.rangeValue k r D K _ x)

omit P in
/-- **For all large numbers of steps every choice of pieces has values of pants.** -/
theorem exists_isPiecePantsValues (hI : I.IsCircleInput) (hD₀ : D.1 ≠ 0) :
    ∃ N₀, ∀ n, N₀ ≤ n → ∀ (hN : 3 ≤ n + 1)
      (P : PieceChoice (steppedCircle (n + 1) hN) (fun x => dataHom I.data x) r κ)
      (σ₀ : κ.Colour → TensorCat.SimpleClass (DrinfeldCenter C)),
      (∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C)) →
      (∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)) →
      ∃ Φ, IsPiecePantsValues D P σ₀ Φ := by
  obtain ⟨ι, κ₀, hcells⟩ := hI.circleCells
  obtain ⟨⟨-, -, W₀, ι₀, hW₀, hWW, hιι⟩, -⟩ := id hcells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨γ, hγ, hends, N₀, h⟩ := exists_pantsPieceValue r D hW₀ hD₀
  refine ⟨N₀, fun n hn hN P σ₀ hobj hdual => ?_⟩
  obtain ⟨hN', U, φ, v, z, E, K, Q, hU, hE, hbij, hQ, hΦ⟩ := h n hn hN (P.piece RibbonGen₁.m)
  have key := fun i j y : κ.Colour => hΦ
    (Sum.elim (κ.obj ∘ letterColour (A₀ := steppedCircle (n + 1) hN) RibbonGen₁.A y)
      (κ.dual ∘ letterColour (A₀ := steppedCircle (n + 1) hN)
        (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j)))
    (y := (σ₀ y).out) (L := HasRightDual.rightDual (σ₀ i).out)
    (R := HasRightDual.rightDual (σ₀ j).out) (eqToIso (hobj y)) (eqToIso (hdual i))
    (eqToIso (hdual j))
  choose Φ₀ hΦ₀ using key
  exact ⟨fun i j y => (LinearEquiv.ofBijective _ (hbij _)) ≪≫ₗ Φ₀ i j y, hobj, hdual, ι, γ, hN',
    U, φ, v, z, E, K, Q, ⟨hW₀, ⟨κ₀, hcells⟩, hγ, hends⟩, hU, hE, hbij, hQ,
    fun i j y => ⟨(Φ₀ i j y).toLinearMap, hΦ₀ i j y, fun _ => rfl⟩⟩

end ShortProofs.TuraevViroExtended.Pieces

end
