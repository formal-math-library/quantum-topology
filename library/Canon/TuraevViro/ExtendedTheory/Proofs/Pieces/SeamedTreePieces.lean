/-
Pieces of the two seamed trees glued from cut pants and cut cylinders.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.JoinedSpine
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.GluedLabels
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.CutTreePaths
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AnnulusValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutSurfacePiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PantsValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.RegroupedPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcHanging
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpines

/-!
# Pieces of the seamed trees with paths

A piece of pants cut through the arcs of the braiding and a piece of the cylinder cut through
those of the twist make a piece of each seamed tree, glued along prisms, in which the cut arcs
give the three paths of the tree.

## Main results

* `Piece.exists_leftSeamedPiece`, `Piece.exists_rightSeamedPiece`: **the pieces and their paths.**
-/

open Set Function Manifold CategoryTheory BordismB Oriented Oriented.CobBicat DefectTQFT
open AbstractSimplicialComplex BordismPresentation.Model PlanarDomain TriangulationB
open TuraevViro TuraevViro.Surfaces ShortProofs.TuraevViro
open scoped Manifold ContDiff ComplexConjugate unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open DiscMoves

/-- The vertex at a mark of a curve is at the marked point. -/
theorem point_mark {M : BordismB.ClosedOrientedManifold 1} (A : MarkedCurve M) (a : A.Letter) :
    {A.mark a} ∈ A.triangulation.faces ∧
      ∀ hu : Pi.single (A.mark a) (1 : ℝ) ∈ A.triangulation.complex.stdRealization,
        A.triangulation.toHomeomorph ⟨_, hu⟩ = A.point a :=
  ⟨A.triangulation.singleton_mem _, fun hu => (A.simplex_mark a).le
    ⟨⟨_, hu⟩, DiscMoves.single_mem_closedFace (Finset.mem_singleton_self _), rfl⟩⟩

/-- The marks of the bent pair of stepped pants are the starts of its loops. -/
theorem pants_point {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (x : ((steppedCircle N hN).sum
      ((steppedCircle N hN).sum (steppedCircle N hN)).reverse).Letter) :
    ((steppedCircle N hN).sum ((steppedCircle N hN).sum (steppedCircle N hN)).reverse).point x =
      pantsLoops (pantsLetters x) 0 := by
  have h0 : Circle.exp (2 * Real.pi * 0) = 1 := by rw [mul_zero, Circle.exp_zero]
  rcases x with _ | _ | _
  exacts [(congrArg Sum.inl h0).symm, (congrArg (Sum.inr ∘ Sum.inl) h0).symm,
    (congrArg (Sum.inr ∘ Sum.inr) h0).symm]

/-- The marks of the bent stepped cylinder are the starts of its loops. -/
theorem annulus_point {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (x : ((steppedCircle N hN).sum (steppedCircle N hN).reverse).Letter) :
    ((steppedCircle N hN).sum (steppedCircle N hN).reverse).point x =
      annulusLoops (annulusLetters x) 0 := by
  have h0 : Circle.exp (2 * Real.pi * 0) = 1 := by rw [mul_zero, Circle.exp_zero]
  rcases x with _ | _
  exacts [(congrArg Sum.inl h0).symm, (congrArg Sum.inr h0).symm]

variable {κ : Type} {n k₀ N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k₀ → ℝ → S.carrier} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k₀ → ℕ → Fin U.triangulation.numVertices} {st en : Fin k₀ → Fin n}

/-- An arc of a cut surface runs from the mark of the disc at its first loop to that at its
last. -/
theorem arc_ends_marked (hcut : IsCutThrough U ℓ γ N φ v) (hap : IsApart φ v st en) (hN : 0 < N)
    (e : κ ≃ Fin n) (hq : ∀ x, q x = ℓ (e x) 0) (i : Fin k₀) :
    v i 0 = U.marked (e.symm (st i)) ∧ v i N = U.marked (e.symm (en i)) := by
  have key : ∀ j, U.marked (e.symm j) = φ (finProdFinEquiv (j, ⟨0, hN⟩)) := fun j =>
    hcut.marked_eq_of_point hN ((hq _).trans (by rw [e.apply_symm_apply]))
  exact ⟨(hap.start i hN).trans (key _).symm, (hap.finish i hN).trans (key _).symm⟩

/-- A broken line keeps its curve when the vertices are renamed with their points. -/
theorem isPathCurve_relabel {X : Type*} [TopologicalSpace X] {T T' : TriangulationB X}
    (τ : Fin T.numVertices ≃ Fin T'.numVertices)
    (hfaces : ∀ s, s.image τ ∈ T'.faces ↔ s ∈ T.faces)
    (hpt : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ u, (y' : Fin T'.numVertices → ℝ) (τ u) = (y : Fin T.numVertices → ℝ) u) →
      T'.toHomeomorph y' = T.toHomeomorph y)
    {L : ℕ} (hL : 0 < L) {w : Fin (L + 1) → Fin T.numVertices}
    (hw : ∀ a : Fin L, ({w a.castSucc, w a.succ} : Finset _) ∈ T.faces) {α : ℝ → X}
    (h : IsPathCurve (L := T.complex) T.toHomeomorph w α) :
    IsPathCurve (L := T'.complex) T'.toHomeomorph (τ ∘ w) α := fun t ht => by
  obtain ⟨hy, e⟩ := h t ht
  have hy' := pathPoint_mem_stdRealization (L := T'.complex) (v := τ ∘ w) hL (fun a => by
    simpa [Finset.image_insert] using (hfaces _).2 (hw a)) ht
  exact ⟨hy', e.trans (hpt ⟨_, hy⟩ ⟨_, hy'⟩ fun u => by
    simp [pathPoint, Finset.sum_apply, Pi.single_apply, τ.injective.eq_iff]).symm⟩

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {n : ℕ} {hN : 3 ≤ n + 1}
  {P₀ : Piece ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
    (steppedCircle (n + 1) hN) m}
  {P₂ : Piece (steppedCircle (n + 1) hN) (steppedCircle (n + 1) hN) (BordismB.cylinder circle)}
  {γ : Fin 3 → ℝ → (BordismB.bendIn m).carrier}
  {φ : Fin (3 * (n + 1)) → Fin P₀.surface.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin P₀.surface.triangulation.numVertices}
  {γ' : Fin 2 → ℝ → (BordismB.cylinder circle).bendIn.carrier}
  {φ' : Fin (2 * (n + 1)) → Fin P₂.surface.triangulation.numVertices}
  {v' : Fin 2 → ℕ → Fin P₂.surface.triangulation.numVertices}
  (hM : IsTreeModels m ι ιC ιL ιR) (hs : IsStandardPants m ι)
  (hcut : IsCutThrough P₀.surface pantsLoops γ (n + 1) φ v)
  (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
  (hends : ∀ i, γ i 0 = (BordismB.bendIn m).outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
    γ i 1 = (BordismB.bendIn m).outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
  (hup : ∀ i a, a < n + 1 → (v i a < v i (a + 1) ↔ a + 1 ≠ n + 1))
  (hcut' : IsCutThrough P₂.surface annulusLoops γ' (n + 1) φ' v')
  (hγ' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t =
    annulusModel (S := BordismB.cylinder circle) (cylinderDiffeomorph circle).symm (γ' i t))
  (hends' : ∀ i, γ' i 0 =
      (BordismB.cylinder circle).bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
    γ' i 1 = (BordismB.cylinder circle).bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0))
  (hup' : ∀ i a, a < n + 1 → (v' i (n + 1 - a) < v' i (n + 1 - (a + 1)) ↔ a + 1 ≠ n + 1))

include hM hs hcut hγ hends hup hcut' hγ' hends' hup' in
/-- **A piece of the seamed left tree** from a cut pair of pants and a cut cylinder, with the
paths of the tree. -/
theorem Piece.exists_leftSeamedPiece :
    let A := steppedCircle (n + 1) hN
    let vR : Fin 2 → Fin (n + 1 + 1) → Fin P₀.surface.triangulation.numVertices :=
      fun i c => v i.castSucc c
    let vI : Fin (n + 1 + 1) → Fin P₂.surface.triangulation.numVertices :=
      fun c => v' 0 (n + 1 - (c : ℕ))
    ∃ (L : Piece ((A.sum A).sum A) A (seamedLeft m))
      (P : Piece ((A.sum A).sum A) (A.sum A) (homSum m (𝟙 (CobBicat.of circle))))
      (i₁ : Fin P₀.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices)
      (i₂ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices)
      (gA : Fin P.T.numVertices → Fin L.T.numVertices)
      (gR : Fin P₀.T.numVertices → Fin L.T.numVertices)
      (V : Fin 3 → Fin (n + 1 + (n + 1) + 1 + 1) → Fin L.surface.triangulation.numVertices)
      (α : Fin 3 → ℝ → (seamedLeft m).carrier),
      Piece.IsUnion (f := m) (f' := BordismB.cylinder circle) P P₀ P₂ i₁ i₂ ∧
      Piece.IsPrismPiece L P P₀
        (glueL _ m ∘ glueL (homSum m (𝟙 (CobBicat.of circle)))
          (BordismB.cylinder (circle.sum circle))) (glueR _ m)
        (glueL _ m ∘ glueR (homSum m (𝟙 (CobBicat.of circle)))
          (BordismB.cylinder (circle.sum circle))) gA gR ∧
      V = ![gluedPath (P.surfaceMap L gA) (P₀.surfaceMap L gR) (i₁ ∘ vR 1) (vR 1),
        gluedPath (P.surfaceMap L gA) (P₀.surfaceMap L gR) (i₁ ∘ vR 0) (vR 1),
        gluedPath (P.surfaceMap L gA) (P₀.surfaceMap L gR) (i₂ ∘ vI) (vR 0)] ∧
      ((∀ l, Function.Injective (V l)) ∧
      (∀ l, IsPathCurve (L := L.surface.triangulation.complex)
        L.surface.triangulation.toHomeomorph (V l) (α l)) ∧
      (∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
        ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l)) ∧
      (∀ l, (ιL ∘ seamedLeftMap m) (leftMark m l) = ((leftCentres l + 1 / 144 : ℝ) : ℂ) ∧
        leftMark m l ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144) ∧
      (∀ l, l ≠ 0 → leftCentres l + 1 / 144 ∈ Ioo (leftCentres 0 + 1 / 144) 1 ∧
        ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 0 '' Icc 0 1) ∧
          ∀ s ∈ Ioo t 1, α l s ∉ α 0 '' Icc 0 1) ∧
      (∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j →
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t) ∧
      (∀ c : Fin (n + 1 + (n + 1)), V 1 c.castSucc.succ ∉ range (V 2)) ∧
      ∀ l (c : Fin (n + 1 + (n + 1) + 1)), V l c.castSucc < V l c.succ ↔
        (c : ℕ) + 1 ≠ n + 1 ∧ (c : ℕ) + 1 ≠ n + 1 + (n + 1) + 1) := by
  intro A vR vI
  classical
  have hap := isApart_braid hs hγ hends n.succ_pos hcut
  have hap' := isApart_twist hγ' hends' n.succ_pos hcut'
  have hend := arc_ends_marked hcut hap n.succ_pos pantsLetters (pants_point hN)
  have hend' := arc_ends_marked hcut' hap' n.succ_pos annulusLetters (annulus_point hN)
  obtain ⟨P, i₁, i₂, hU⟩ := Piece.exists_isUnion P₀ P₂
  obtain ⟨L, gA, gR, hL⟩ := Piece.exists_isPrismPiece
    (isGluing_glueL_glueR (homSum m (𝟙 (CobBicat.of circle)))
      (BordismB.cylinder (circle.sum circle))) (isGluing_glueL_glueR _ m) P P₀
  have hR : IsPantsPaths ι (P₀.surface.triangulation : TriangulationB (BordismB.carrier m)) vR :=
    isPantsPaths_cut hs n.succ_pos hcut hγ hends
  have hI : IsAxisPath
      (P₂.surface.triangulation : TriangulationB (BordismB.cylinder circle).carrier) vI :=
    isAxisPath_cut n.succ_pos hcut' (hγ' 0) (hends' 0).1
  obtain ⟨V, α, hV, hVi, -, hαv, hα, hmark, hbranch, hapart⟩ := exists_leftTree_paths hM hs
    hU.isSumSurface.triangulation hL.isPrismGlued hR hR hI
    (x₁ := (A.sum A).mark (Sum.inl ⟨⟩)) (x₂ := (A.sum A).mark (Sum.inr ⟨⟩))
    ((hend 1).2.trans (P₀.marked_in (Sum.inl ⟨⟩)))
    ((congrArg i₁ (hend 0).1).trans ((TuraevViro.Excision.marked_of_part
      hU.isSumSurface.closure.left (Sum.inl ⟨⟩)).symm.trans (P.marked_out (Sum.inl ⟨⟩))))
    ((hend 0).2.trans (P₀.marked_in (Sum.inr ⟨⟩)))
    ((congrArg i₂ ((congrArg (v' 0) (Nat.sub_zero (n + 1))).trans (hend' 0).2)).trans
      ((TuraevViro.Excision.marked_of_part hU.isSumSurface.closure.right (Sum.inl ⟨⟩)).symm.trans
        (P.marked_out (Sum.inr ⟨⟩))))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> refine (point_mark _ _).imp_right fun h hu => ?_ <;>
        rw [h hu] <;> rfl)
  obtain ⟨hupV, hv₁⟩ := leftTree_label_inputs hU.isSumSurface.triangulation hL.isPrismGlued hR
    (vP := vR) (fun i d => hup _ _ d.isLt) (fun i d => hup _ _ d.isLt) (fun d => hup' 0 _ d.isLt)
    hV
  exact ⟨L, P, i₁, i₂, gA, gR, V, α, hU, hL, hV, hVi, hαv, hα, hmark, hbranch, hapart, hv₁, hupV⟩

include hM hs hcut hγ hends hup hcut' hγ' hends' hup' in
/-- **A piece of the seamed right tree** from a cut pair of pants and a cut cylinder, and the same
piece with regrouped legs, with the paths of the tree. -/
theorem Piece.exists_rightSeamedPiece :
    let A := steppedCircle (n + 1) hN
    let vR : Fin 2 → Fin (n + 1 + 1) → Fin P₀.surface.triangulation.numVertices :=
      fun i c => v i.castSucc c
    let vI : Fin (n + 1 + 1) → Fin P₂.surface.triangulation.numVertices :=
      fun c => v' 0 (n + 1 - (c : ℕ))
    ∃ (R : Piece (A.sum (A.sum A)) A (glue (glue (homSum (𝟙 (CobBicat.of circle)) m)
        (BordismB.cylinder (circle.sum circle))) m))
      (P : Piece (A.sum (A.sum A)) (A.sum A) (homSum (𝟙 (CobBicat.of circle)) m))
      (i₁ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices)
      (i₂ : Fin P₀.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices)
      (gA : Fin P.T.numVertices → Fin R.T.numVertices)
      (gR : Fin P₀.T.numVertices → Fin R.T.numVertices)
      (R' : Piece ((A.sum A).sum A) A (seamedRight m))
      (τ : Fin R.surface.triangulation.numVertices ≃ Fin R'.surface.triangulation.numVertices)
      (W : Fin 3 → Fin (n + 1 + (n + 1) + 1 + 1) → Fin R.surface.triangulation.numVertices)
      (β : Fin 3 → ℝ → (seamedRight m).carrier),
      Piece.IsUnion (f := BordismB.cylinder circle) (f' := m) P P₂ P₀ i₁ i₂ ∧
      Piece.IsPrismPiece R P P₀
        (glueL _ m ∘ glueL (homSum (𝟙 (CobBicat.of circle)) m)
          (BordismB.cylinder (circle.sum circle))) (glueR _ m)
        (glueL _ m ∘ glueR (homSum (𝟙 (CobBicat.of circle)) m)
          (BordismB.cylinder (circle.sum circle))) gA gR ∧
      (StrictMono τ ∧
        IsRelabelling R.surface.closure R'.surface.closure τ
          ((Equiv.refl A.Letter).sumCongr (Equiv.sumAssoc A.Letter A.Letter A.Letter).symm) ∧
        (∀ s, s.image τ ∈ R'.surface.triangulation.faces ↔
          s ∈ R.surface.triangulation.faces) ∧
        ∀ (x : R.surface.triangulation.complex.stdRealization)
          (x' : R'.surface.triangulation.complex.stdRealization),
          (∀ u, (x' : Fin R'.surface.triangulation.numVertices → ℝ) (τ u) =
            (x : Fin R.surface.triangulation.numVertices → ℝ) u) →
          R'.surface.triangulation.toHomeomorph x' = R.surface.triangulation.toHomeomorph x) ∧
      W = ![gluedPath (P.surfaceMap R gA) (P₀.surfaceMap R gR) (i₁ ∘ vI) (vR 1),
        gluedPath (P.surfaceMap R gA) (P₀.surfaceMap R gR) (i₂ ∘ vR 1) (vR 0),
        gluedPath (P.surfaceMap R gA) (P₀.surfaceMap R gR) (i₂ ∘ vR 0) (vR 0)] ∧
      ((∀ l, Function.Injective (τ ∘ W l)) ∧
      (∀ l, IsPathCurve (L := R'.surface.triangulation.complex)
        R'.surface.triangulation.toHomeomorph (τ ∘ W l) (β l)) ∧
      (∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
        ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (β l)) ∧
      (∀ l, (ιR ∘ seamedRightMap m) (rightMark m l) = ((rightCentres l + 1 / 144 : ℝ) : ℂ) ∧
        rightMark m l ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144) ∧
      (∀ l, l ≠ 1 → l ≠ 0 → rightCentres l + 1 / 144 ∈ Ioo (rightCentres 1 + 1 / 144) 1 ∧
        ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (β l) (Icc 0 t) (β 1 '' Icc 0 1) ∧
          ∀ s ∈ Ioo t 1, β l s ∉ β 1 '' Icc 0 1) ∧
      (∀ i j, i ≠ j → i = 0 ∨ j = 0 →
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t) ∧
      (∀ c : Fin (n + 1 + (n + 1)), τ (W 0 c.castSucc.succ) ∉ range (τ ∘ W 2)) ∧
      τ (W 0 0) = τ (W 2 0) ∧
      (∀ c : Fin (n + 1 + (n + 1) + 1 + 1), (c : ℕ) ≤ n + 1 + 1 → τ (W 1 c) = τ (W 2 c)) ∧
      (∀ c : Fin (n + 1 + (n + 1)), n + 1 + 1 ≤ (c : ℕ) →
        τ (W 1 c.castSucc.succ) ∉ range (τ ∘ W 2)) ∧
      ∀ l (c : Fin (n + 1 + (n + 1) + 1)), τ (W l c.castSucc) < τ (W l c.succ) ↔
        (c : ℕ) + 1 ≠ n + 1 ∧ (c : ℕ) + 1 ≠ n + 1 + (n + 1) + 1) := by
  intro A vR vI
  classical
  have hap := isApart_braid hs hγ hends n.succ_pos hcut
  have hap' := isApart_twist hγ' hends' n.succ_pos hcut'
  have hend := arc_ends_marked hcut hap n.succ_pos pantsLetters (pants_point hN)
  have hend' := arc_ends_marked hcut' hap' n.succ_pos annulusLetters (annulus_point hN)
  obtain ⟨P, i₁, i₂, hU⟩ := Piece.exists_isUnion P₂ P₀
  obtain ⟨R, gA, gR, hRp⟩ := Piece.exists_isPrismPiece
    (isGluing_glueL_glueR (homSum (𝟙 (CobBicat.of circle)) m)
      (BordismB.cylinder (circle.sum circle))) (isGluing_glueL_glueR _ m) P P₀
  obtain ⟨R', τ, hτmono, hτ, hfaces, hpt⟩ := Piece.exists_regroupedLegs_strictMono R
  have hR : IsPantsPaths ι (P₀.surface.triangulation : TriangulationB (BordismB.carrier m)) vR :=
    isPantsPaths_cut hs n.succ_pos hcut hγ hends
  have hI : IsAxisPath
      (P₂.surface.triangulation : TriangulationB (BordismB.cylinder circle).carrier) vI :=
    isAxisPath_cut n.succ_pos hcut' (hγ' 0) (hends' 0).1
  obtain ⟨W, β, hW, hWi, hWe, hβw, hβ, hmark, hbranch, hapart⟩ := exists_rightTree_paths hM hs
    hU.isSumSurface.triangulation hRp.isPrismGlued hR hI hR
    (x₁ := (A.sum A).mark (Sum.inl ⟨⟩)) (x₂ := (A.sum A).mark (Sum.inr ⟨⟩))
    ((hend 1).2.trans (P₀.marked_in (Sum.inl ⟨⟩)))
    ((congrArg i₁ ((congrArg (v' 0) (Nat.sub_zero (n + 1))).trans (hend' 0).2)).trans
      ((TuraevViro.Excision.marked_of_part hU.isSumSurface.closure.left (Sum.inl ⟨⟩)).symm.trans
        (P.marked_out (Sum.inl ⟨⟩))))
    ((hend 0).2.trans (P₀.marked_in (Sum.inr ⟨⟩)))
    ((congrArg i₂ (hend 0).1).trans ((TuraevViro.Excision.marked_of_part
      hU.isSumSurface.closure.right (Sum.inl ⟨⟩)).symm.trans (P.marked_out (Sum.inr ⟨⟩))))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> refine (point_mark _ _).imp_right fun h hu => ?_ <;>
        rw [h hu] <;> rfl)
  obtain ⟨hupW, hw₀, hw₀', hshared, hw₁⟩ := rightTree_label_inputs hU.isSumSurface.triangulation
    hRp.isPrismGlued hR hR (vI := vI) (fun i d => hup _ _ d.isLt) (fun i d => hup _ _ d.isLt)
    (fun d => hup' 0 _ d.isLt) hW
  have hrange : ∀ (u : Fin R.surface.triangulation.numVertices),
      u ∉ range (W 2) → τ u ∉ range (τ ∘ W 2) := fun u hu ⟨c, hc⟩ =>
    hu ⟨c, τ.injective hc⟩
  exact ⟨R, P, i₁, i₂, gA, gR, R', τ, W, β, hU, hRp, ⟨hτmono, hτ, hfaces, hpt⟩, hW,
    fun l => τ.injective.comp (hWi l),
    fun l => isPathCurve_relabel τ hfaces hpt (Nat.succ_pos _) (hWe l) (hβw l), hβ, hmark,
    hbranch, hapart, fun c => hrange _ (hw₀ c), congrArg τ hw₀',
    fun c hc => congrArg τ (hshared c hc), fun c hc => hrange _ (hw₁ c hc),
    fun l c => hτmono.lt_iff_lt.trans (hupW l c)⟩

end ShortProofs.TuraevViroExtended.Pieces
