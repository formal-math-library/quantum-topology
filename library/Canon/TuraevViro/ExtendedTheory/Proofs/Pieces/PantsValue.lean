/-
The values of the pieces of pants.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidPants
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.MonotoneArcs

/-!
# The values of the pieces of pants

A piece of a standard pair of pants on circles in equal steps has the space of a surface cut
through the circles and the arcs of the braiding, by a triangulated identity class, and so the
values of pants: a linear equivalence with the morphisms of the centre from the unit to the
colours of the outer, the first and the second circle.

## Main results

* `pantsLetters`: the three letters of the bent pants as circles.
* `ShortProofs.TuraevViroExtended.Pieces.exists_pantsPieceValue`: **the values.**
-/

open Set Function CategoryTheory MonoidalCategory TensorCat StringNet BordismB DefectTQFT
open TuraevViro TuraevViro.Surfaces
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- The outer, the first and the second letter as the circles `0`, `1`, `2`. -/
def pantsLetters : PUnit.{1} ⊕ (PUnit.{1} ⊕ PUnit.{1}) ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)
  invFun := ![Sum.inl ⟨⟩, Sum.inr (Sum.inl ⟨⟩), Sum.inr (Sum.inr ⟨⟩)]
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv i := by fin_cases i <;> rfl

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- **The values of the pieces of pants.**  For a standard pair of pants and all large `N`, every
piece on the circles in `N` steps has a `C¹` surface `U` cut through the circles and the arcs of the
braiding and a triangulated identity class to it whose value identifies the spaces, and for all
colours the band along the circles and the arcs `0`, `1` of `U` gives values of pants. -/
theorem exists_pantsPieceValue {f : BordismB (circle.sum circle) circle} {ι : f.carrier → ℂ}
    (h : IsStandardPants f ι) (hD₀ : D.1 ≠ 0) :
    ∃ γ : Fin 3 → ℝ → f.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t)) ∧
      (∀ i, γ i 0 = f.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
        γ i 1 = f.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) ∧
      ∃ N₀, ∀ n, N₀ ≤ n → ∀ (hN : 3 ≤ n + 1)
        (P : Piece ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
          (steppedCircle (n + 1) hN) f),
        ∃ (hN' : 2 < n + 1) (U : SurfaceTriangulation false f.bendIn
            ((steppedCircle (n + 1) hN).sum
              ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).reverse).point)
          (φ : Fin (3 * (n + 1)) → Fin U.triangulation.numVertices)
          (v : Fin 3 → ℕ → Fin U.triangulation.numVertices)
          (z : Fin U.triangulation.numVertices → ℂ) (E : TwoBordism f.bendIn f.bendIn)
          (K : CobordismTriangulation E P.surface U)
          (Q : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
          (U.IsChordFree ∧ IsCutThrough U pantsLoops γ (n + 1) φ v ∧
            (∀ i a, a < n + 1 → (v i a < v i (a + 1) ↔ a + 1 ≠ n + 1)) ∧
            IsStraight U.triangulation z ∧
            (∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering f.bendIn.orientation ![a, b, c] ↔
                0 < area z a b c)) ∧
            IsBraidOrdered z hN' φ v ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1) ∧
          TwoBordism.Class.mk E = TwoBordism.Class.id f.bendIn ∧
          (∀ Y, Bijective (ShortProofs.TuraevViro.rangeValue k r D K Y)) ∧
          ((∀ a, (Q 0 a).1 =
                (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
              (Q 1 a).1 =
                (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
              (Q 2 a).1 =
                (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
              (Q 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (Q 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
              (Q 5 a).1 = (v 2 a, v 2 (a + 1))) ∧
            IsBraidTurns U.closure.toMap (spineEdges U φ v Finset.univ) Q ∧
            (∀ i a, U.closure.toMap.face (Q i a) ∈ range Sum.inl) ∧
            (∀ i a, U.closure.toMap.face (U.closure.toMap.flip (Q i a)) ∈ range Sum.inl ↔ 3 ≤ i) ∧
            ∀ x, U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) =
              U.closure.toMap.vert (Q ((pantsLetters x).castLE (by omega)) 0)) ∧
          ∀ (Y : (steppedCircle (n + 1) hN).Letter ⊕
              ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).Letter → Center C)
            {y L R : DrinfeldCenter C} (a : (Y (pantsLetters.symm 0) : DrinfeldCenter C) ≅ y)
            (b : (Y (pantsLetters.symm 1) : DrinfeldCenter C) ≅ L)
            (c : (Y (pantsLetters.symm 2) : DrinfeldCenter C) ≅ R),
            ∃ Φ : LinearMap.range (U.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
                (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (L ⊗ R)),
              IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure Y (spineEdges U φ v {0, 1})
                (fun i => Q (![4, 3, 1, 2, 0] i)) (pantsLetters.symm 0) (pantsLetters.symm 1)
                (pantsLetters.symm 2) a b c Φ.toLinearMap := by
  have hdim := categoryDim_ne_zero k D.2 hD₀
  let q : PUnit.{1} ⊕ (PUnit.{1} ⊕ PUnit.{1}) → (circle.sum (circle.sum circle).reverse).carrier :=
    Sum.map (fun _ => (1 : Circle)) (Sum.map (fun _ => (1 : Circle)) fun _ => (1 : Circle))
  have hq : ∀ x, q x = pantsLoops (pantsLetters x) 0 := by
    have h1 : (1 : Circle) = Circle.exp (2 * Real.pi * 0) := by rw [mul_zero, Circle.exp_zero]
    rintro (_ | _ | _)
    exacts [congrArg Sum.inl h1, congrArg (fun y => Sum.inr (Sum.inl y)) h1,
      congrArg (fun y => Sum.inr (Sum.inr y)) h1]
  obtain ⟨γ, hγ, hends, N₀, hU⟩ :=
    exists_braidSurface_numberedAlike h (q := q) pantsLetters hq
  refine ⟨γ, hγ, hends, N₀, fun n hn hN P => ?_⟩
  obtain ⟨hN', U, hfree, hclass, φ, v, hcut, hstep, z, hstr, hP, hord⟩ := hU (n + 1) (by omega)
  obtain ⟨E, hE⟩ : ∃ E, TwoBordism.Class.mk E = TwoBordism.Class.id f.bendIn := ⟨_, rfl⟩
  obtain ⟨K⟩ := (P.nonempty_triangulation_cutThrough isCircleLoops_pantsLoops n.succ_pos
    (isSteppedAlong_pants hN) hcut E hfree).1
  obtain ⟨Q, hQ, hT, hY, hY', hbase, hΦ⟩ := hord.exists_pantsValue h pantsLetters hq hγ
    hends hcut hstr hP hdim ⟨r.1, r.2.1⟩ (inv_ne_zero hD₀)
  exact ⟨hN', U, φ, v, z, E, K, Q, ⟨hfree, hcut, hstep, hstr, hP, hord, hclass⟩, hE,
    P.bijective_rangeValue_cutThrough k r D hfree hD₀ hE K, ⟨hQ, hT, hY, hY', hbase⟩, hΦ⟩

end ShortProofs.TuraevViroExtended.Pieces

end
