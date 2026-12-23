/-
The linear readings of the seamed trees at pieces, and bands of moved pieces pulled back.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandPullback
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamedRowValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionRelabel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueEquiv

/-!
# Readings of the pieces of the seamed trees

The vectors of pieces of the two seamed trees are read linearly in the row of their discs, and the
value of the regrouping carries one reading to the other up to the weights of the slid branches.
A band on a moved piece is pulled back to the piece, reading the moved vectors in the same way.

## Main results

* `Piece.exists_pullback_band`: **the pulled back band.**
* `Piece.exists_rowValues_of_seamed_pieces`: **the two readings.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open BordismB Oriented Oriented.CobBicat BordismPresentation.Model PlanarDomain
open ShortProofs.TuraevViro TuraevViro.Surfaces DefectTQFT
open TuraevViro.Excision (leftDualColours)
open scoped Manifold ContDiff ComplexConjugate unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open TreeShape DiscMoves

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}

section Pullback

variable {M N M₁ N₁ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁} {f : BordismB M N} {f₁ : BordismB M₁ N₁}
  {P : Piece A B f} {P₁ : Piece A₁ B₁ f₁}
  {ν : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  {ea : A.Letter ≃ A₁.Letter} {eb : B.Letter ≃ B₁.Letter}

open Classical in
/-- A band pulled back along a monotone relabelling, at equal colours. -/
private theorem exists_pullback_range {n n' : ℕ} {ι ι' : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {O : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K' : PreAbstractSimplicialComplex (Fin n')} {O' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
    {T : DiscClosure K O v} {T' : DiscClosure K' O' v'} {ν : Fin n ≃ Fin n'} {e : ι ≃ ι'}
    (R : IsRelabelling T T' ν e) (hν : StrictMono ν) {Z₀ : ι → Center C} {Z : ι' → Center C}
    (hZ : Z₀ = Z ∘ e) {Rm : Type} [Finite Rm] {κ : Type} [Fintype κ] {S : BandShape C Rm κ}
    {Γ : Set K'.OrdEdge} {j : Rm → K'.Dart} {idx : κ → ι'}
    (h : IsBandIn S T'.toMap T'.orientation T'.base (T'.colours Z) Γ j fun i => Sum.inr (idx i))
    (hs : h.cutRim.IsCutSphere k C T'.orientation T'.base) (b₀ : Rm) :
    ∃ (j₀ : Rm → K.Dart)
      (h₀ : IsBandIn S T.toMap T.orientation T.base (T.colours Z₀) (R.cells.edge ⁻¹' Γ) j₀
        fun i => Sum.inr (e.symm (idx i)))
      (hs₀ : h₀.cutRim.IsCutSphere k C T.orientation T.base),
      (∀ b, (j b).1 = (ν (j₀ b).1.1, ν (j₀ b).1.2)) ∧
        ∀ g θ w (x : LinearMap.range (T.projector k Z₀ ⟨r.1, r.2.1⟩)),
          h.bandFunctional hs g θ r.1 w
              (R.rangeRelabel k ⟨r.1, r.2.1⟩ Z (Piece.rangeCast k T ⟨r.1, r.2.1⟩ hZ x)).1 =
            h₀.bandFunctional hs₀ g θ r.1 w x.1 := by
  subst hZ
  obtain ⟨j₀, disc₀, h₀, hs₀, hj, hdisc, hval⟩ := h.exists_pullback_state
    (o := T.orientation) (o' := T'.orientation) (base := T.base) R.cells ⟨r.1, r.2.1⟩ r.2.2.1
      (R.colours_face Z)
    (fun _ => decide_eq_decide.2 hν.lt_iff_lt.symm) (R.base_face Z) hs
    (b₀ := b₀) (fun e => (j b₀).2.1 e)
  obtain rfl : disc₀ = fun i => Sum.inr (e.symm (idx i)) := funext fun i =>
    R.cells.face.injective ((hdisc i).trans ((R.cells_face_inr _).trans
      (congrArg Sum.inr (e.apply_symm_apply (idx i)))).symm)
  exact ⟨j₀, h₀, hs₀, fun b => (congrArg Subtype.val (hj b)).symm,
    fun g θ w x => hval g θ w x.1⟩

open Classical in
/-- **A band of a moved piece pulled back.**  It has the same shape on the sides and discs which
go to those of the band, and reads a vector as the band reads the moved vector. -/
theorem exists_pullback_band
    (RR : IsRelabelling P.surface.closure P₁.surface.closure ν (eb.sumCongr ea)) (hν : StrictMono ν)
    {Y₀ : B.Letter → Center C} {X₀ : A.Letter → Center C} {Y : B₁.Letter → Center C}
    {X : A₁.Letter → Center C} (hY : Y₀ = Y ∘ eb) (hX : X₀ = X ∘ ea)
    {Rm : Type} [Finite Rm] {κ : Type} [Fintype κ] {S : BandShape C Rm κ}
    {Γ : Set P₁.surface.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {j : Rm → P₁.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    {idx : κ → B₁.Letter ⊕ A₁.Letter}
    (h : IsBandIn S P₁.surface.closure.toMap P₁.surface.closure.orientation
      P₁.surface.closure.base (P₁.surface.closure.colours (Sum.elim Y X)) Γ j
      fun i => Sum.inr (idx i))
    (hs : h.cutRim.IsCutSphere k C P₁.surface.closure.orientation P₁.surface.closure.base)
    (b₀ : Rm) :
    ∃ (j₀ : Rm → P.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
      (h₀ : IsBandIn S P.surface.closure.toMap P.surface.closure.orientation
        P.surface.closure.base (P.surface.closure.colours (Sum.elim Y₀ X₀))
        (RR.cells.edge ⁻¹' Γ) j₀ fun i => Sum.inr ((eb.sumCongr ea).symm (idx i)))
      (hs₀ : h₀.cutRim.IsCutSphere k C P.surface.closure.orientation P.surface.closure.base),
      (∀ b, (j b).1 = (ν (j₀ b).1.1, ν (j₀ b).1.2)) ∧
        ∀ g θ w (x : P.space k ⟨r.1, r.2.1⟩ Y₀ X₀),
          h.bandFunctional hs g θ r.1 w (moveVector k ⟨r.1, r.2.1⟩ RR hY hX x).1 =
            h₀.bandFunctional hs₀ g θ r.1 w x.1 := by
  exact exists_pullback_range RR hν (colours_sumCongr hY hX) h hs b₀

end Pullback

variable {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ιm : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))}
  {A : MarkedCurve ((circle.sum circle).sum circle)} {B : MarkedCurve circle}
  {L : Piece A B (seamedLeft m)} {R' : Piece A B (seamedRight m)}
  {Y : B.Letter → Center C} {X : A.Letter → Center C} {N : ℕ}
  {RmL RmR κL κR : Type} [Finite RmL] [Finite RmR] [Fintype κL] [Fintype κR] [Nonempty κL]
  [Nonempty κR]

set_option maxHeartbeats 1000000 in
-- the spaces of the pieces are those of their surfaces
open Classical in
/-- **The readings of the pieces of the seamed trees.** -/
theorem exists_rowValues_of_seamed_pieces [Nonempty (B.sum A.reverse).Letter]
    [T2Space (seamedLeft m).carrier] [PreconnectedSpace (seamedLeft m).carrier]
    [T2Space (seamedRight m).carrier] [PreconnectedSpace (seamedRight m).carrier] (hD : D.1 ≠ 0)
    (hM : IsTreeModels m ιm ιC ιL ιR) {F : ℂ → ℂ} (hF : ∀ z, F (conj z) = conj (F z))
    (hP : ∀ z, ιR (P z) = F (ιL z))
    {φ : Fin L.surface.triangulation.numVertices → Fin R'.surface.triangulation.numVertices}
    (hφ : SurfaceTriangulation.IsCircleMap L.surface R'.surface φ) (hN : 2 ≤ N)
    -- the paths
    {v : Fin 3 → Fin (N + N + 1 + 1) → Fin L.surface.triangulation.numVertices}
    {w : Fin 3 → Fin (N + N + 1 + 1) → Fin R'.surface.triangulation.numVertices}
    (hv : ∀ l, Function.Injective (v l)) (hw : ∀ l, Function.Injective (w l))
    {α : Fin 3 → ℝ → (seamedLeft m).carrier} {β : Fin 3 → ℝ → (seamedRight m).carrier}
    (hαv : ∀ l,
      IsPathCurve (L := L.surface.triangulation.complex) L.surface.triangulation.toHomeomorph
        (v l) (α l))
    (hβw : ∀ l,
      IsPathCurve (L := R'.surface.triangulation.complex) R'.surface.triangulation.toHomeomorph
        (w l) (β l))
    (hα : ∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l))
    (hβ : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (β l))
    (hmarkL : ∀ l, (ιL ∘ seamedLeftMap m) (leftMark m l) = ((leftCentres l + 1 / 144 : ℝ) : ℂ) ∧
      leftMark m l ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144)
    (hmarkR : ∀ l, (ιR ∘ seamedRightMap m) (rightMark m l) =
        ((rightCentres l + 1 / 144 : ℝ) : ℂ) ∧
      rightMark m l ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144)
    (hbranchL : ∀ l, l ≠ 0 → leftCentres l + 1 / 144 ∈ Ioo (leftCentres 0 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 0 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, α l s ∉ α 0 '' Icc 0 1)
    (hbranchR : ∀ l, l ≠ 1 → l ≠ 0 → rightCentres l + 1 / 144 ∈ Ioo (rightCentres 1 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (β l) (Icc 0 t) (β 1 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, β l s ∉ β 1 '' Icc 0 1)
    (hapartL : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hapartR : ∀ i j, i ≠ j → i = 0 ∨ j = 0 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t)
    (hv₁ : ∀ c : Fin (N + N), v 1 c.castSucc.succ ∉ range (v 2))
    (hw₀ : ∀ c : Fin (N + N), w 0 c.castSucc.succ ∉ range (w 2)) (hw₀' : w 0 0 = w 2 0)
    (hshared : ∀ c : Fin (N + N + 1 + 1), (c : ℕ) ≤ N + 1 → w 1 c = w 2 c)
    (hw₁ : ∀ c : Fin (N + N), N + 1 ≤ (c : ℕ) → w 1 c.castSucc.succ ∉ range (w 2))
    (hupv : ∀ l (c : Fin (N + N + 1)),
      v l c.castSucc < v l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1)
    (hupw : ∀ l (c : Fin (N + N + 1)),
      w l c.castSucc < w l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1)
    -- the spines
    {ΓL : Set L.surface.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfullL : IsFullSpine L.surface.closure.toMap (range Sum.inl) ΓL)
    (hsL : IsSphereSpine L.surface.closure.toMap (range Sum.inl) ΓL)
    (hveL : ∀ l (a : Fin (N + N + 1)),
      ∃ d : L.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ ΓL ∧ d.1 = (v l a.castSucc, v l a.succ))
    (hcovL : ∀ d : L.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈
      ΓL →
      (∃ l, ∃ a : Fin (N + N + 1),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      L.surface.OnCircles {d.1.1, d.1.2})
    {ΓR : Set R'.surface.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfullR : IsFullSpine R'.surface.closure.toMap (range Sum.inl) ΓR)
    (hsR : IsSphereSpine R'.surface.closure.toMap (range Sum.inl) ΓR)
    (hveR : ∀ l (a : Fin (N + N + 1)),
      ∃ d : R'.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ ΓR ∧ d.1 = (w l a.castSucc, w l a.succ))
    (hcovR : ∀ d : R'.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈
      ΓR →
      (∃ l, ∃ a : Fin (N + N + 1),
        ({d.1.1, d.1.2} : Finset _) = {w l a.castSucc, w l a.succ}) ∨
      R'.surface.OnCircles {d.1.1, d.1.2})
    -- the bands
    {ShL : BandShape C RmL κL} {idxL : κL → B.Letter ⊕ A.Letter}
    {jL : RmL → L.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hL : IsBandIn ShL L.surface.closure.toMap L.surface.closure.orientation L.surface.closure.base
      (L.surface.closure.colours (Sum.elim Y X))
      ΓL jL fun i => Sum.inr (idxL i))
    (hcutL : hL.cutRim.IsCutSphere k C L.surface.closure.orientation L.surface.closure.base)
    {pairL : RmL → RmL} {bL : RmL}
    {oL c₁L c₂L c₃L APL AQL RL QL : List RmL} {csL : List κL}
    (hrimL : IsSubdividedRim ShL pairL bL
      ((leaf nil).append (spike (spike (leaf nil) (spike (leaf nil) nil)) (spike (leaf nil) nil)))
      [APL, AQL, RL, QL] csL
      [oL, APL, AQL, c₁L, (AQL.map pairL).reverse, RL, c₂L, (RL.map pairL).reverse,
        (APL.map pairL).reverse, QL, c₃L, (QL.map pairL).reverse])
    (hcircL : [oL, c₁L, c₂L, c₃L] = csL.map fun i => (ShL.side i).reverse)
    (hpL : ∀ b, pairL b ≠ b → L.surface.closure.toMap.flip (jL b) = jL (pairL b))
    (hpL' : ∀ b, pairL b = b →
      L.surface.closure.colours (Sum.elim Y X) (L.surface.closure.toMap.face
        (L.surface.closure.toMap.flip (jL b))) ≠ none)
    (hv₀L : (APL ++ AQL).map (fun b => (jL b).1) = pairs (List.ofFn (v 0)))
    (hv₁L : (APL ++ RL).map (fun b => (jL b).1) = pairs (List.ofFn (v 1)))
    (hv₂L : QL.map (fun b => (jL b).1) = pairs (List.ofFn (v 2)))
    (hlongL : APL.tail ≠ []) (hQL : AQL.tail ≠ [])
    {ShR : BandShape C RmR κR} {idxR : κR → B.Letter ⊕ A.Letter}
    {jR : RmR → R'.surface.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hR : IsBandIn ShR R'.surface.closure.toMap R'.surface.closure.orientation
      R'.surface.closure.base
      (R'.surface.closure.colours (Sum.elim Y X))
      ΓR jR fun i => Sum.inr (idxR i))
    (hcutR : hR.cutRim.IsCutSphere k C R'.surface.closure.orientation R'.surface.closure.base)
    {pairR : RmR → RmR} {bR : RmR}
    {oR c₁R c₂R c₃R PR APR AQR RR : List RmR} {csR : List κR}
    (hrimR : IsSubdividedRim ShR pairR bR
      ((leaf (spike (leaf nil) nil)).append (spike (spike (leaf nil) (spike (leaf nil) nil)) nil))
      [PR, APR, AQR, RR] csR
      [oR, PR, c₁R, (PR.map pairR).reverse, APR, AQR, c₂R, (AQR.map pairR).reverse, RR, c₃R,
        (RR.map pairR).reverse, (APR.map pairR).reverse])
    (hcircR : [oR, c₁R, c₂R, c₃R] = csR.map fun i => (ShR.side i).reverse)
    (hpR : ∀ b, pairR b ≠ b → R'.surface.closure.toMap.flip (jR b) = jR (pairR b))
    (hpR' : ∀ b, pairR b = b →
      R'.surface.closure.colours (Sum.elim Y X) (R'.surface.closure.toMap.face
        (R'.surface.closure.toMap.flip (jR b))) ≠ none)
    (hw₀R : PR.map (fun b => (jR b).1) = pairs (List.ofFn (w 0)))
    (hw₁R : (APR ++ AQR).map (fun b => (jR b).1) = pairs (List.ofFn (w 1)))
    (hw₂R : (APR ++ RR).map (fun b => (jR b).1) = pairs (List.ofFn (w 2)))
    (hlongR : APR.tail ≠ []) (hQR : AQR.tail ≠ [])
    -- the circles
    (hcircles : [oR, c₁R, c₂R, c₃R].map (·.map fun b => (jR b).1) =
      [oL, c₁L, c₂L, c₃L].map (·.map fun b => (φ (jL b).1.1, φ (jL b).1.2)))
    (hcs : csR.map idxR = csL.map idxL)
    :
    let zL : κL → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (ShL.colour i)) i)
    let zR : κR → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (ShR.colour i)) i)
    ∃ (ΨL : LinearMap.range (L.surface.closure.projector k (Sum.elim Y X) ⟨r.1, r.2.1⟩) →ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ listObj id (csL.map zL)))
      (ΨR : LinearMap.range (R'.surface.closure.projector k (Sum.elim Y X) ⟨r.1, r.2.1⟩) →ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ listObj id (csR.map zR)))
      (hrow : csL.map zL = csR.map zR),
      (∀ (x : LinearMap.range (L.surface.closure.projector k (Sum.elim Y X) ⟨r.1, r.2.1⟩))
        (T' : TreeShape)
          (s t : RmL → RmL) (d : RmL → κL) (a : List RmL),
        (∀ b ∈ a, pairL (ShL.next b) ≠ ShL.next b) →
        IsTreePathShape { ShL with sign := rimSign pairL [APL, AQL, RL, QL] } pairL
          (((csL.map fun i => (ShL.side i).reverse).map fun A => A.tail.reverse).flatten ++ a)
          bL T' s t d →
        ∀ (f : 𝟙_ C ⟶ (T'.block s (fun b => zL (d b)) bL).1)
          (e : (T'.leaves s bL).map (fun b => zL (d b)) = csL.map zL),
        IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ ShL pairL bL (rimSign pairL [APL, AQL, RL, QL])
          (((csL.map fun i => (ShL.side i).reverse).map fun A => A.tail.reverse).flatten ++ a) T'
          (fun g θ => hL.bandFunctional hcutL g θ r.1 D.1⁻¹ x.1)
          (T'.block s (fun b => zL (d b)) bL) f →
        (DrinfeldCenter.forget C).map (ΨL x) =
          f ≫ ((TreeShape.flatIso s (fun b => zL (d b)) T' bL).hom ≫
            eqToHom (congrArg (listObj id) e)).f) ∧
      (∀ (x : LinearMap.range (R'.surface.closure.projector k (Sum.elim Y X) ⟨r.1, r.2.1⟩))
        (T' : TreeShape)
          (s t : RmR → RmR) (d : RmR → κR) (a : List RmR),
        (∀ b ∈ a, pairR (ShR.next b) ≠ ShR.next b) →
        IsTreePathShape { ShR with sign := rimSign pairR [PR, APR, AQR, RR] } pairR
          (((csR.map fun i => (ShR.side i).reverse).map fun A => A.tail.reverse).flatten ++ a)
          bR T' s t d →
        ∀ (f : 𝟙_ C ⟶ (T'.block s (fun b => zR (d b)) bR).1)
          (e : (T'.leaves s bR).map (fun b => zR (d b)) = csR.map zR),
        IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ ShR pairR bR (rimSign pairR [PR, APR, AQR, RR])
          (((csR.map fun i => (ShR.side i).reverse).map fun A => A.tail.reverse).flatten ++ a) T'
          (fun g θ => hR.bandFunctional hcutR g θ r.1 D.1⁻¹ x.1)
          (T'.block s (fun b => zR (d b)) bR) f →
        (DrinfeldCenter.forget C).map (ΨR x) =
          f ≫ ((TreeShape.flatIso s (fun b => zR (d b)) T' bR).hom ≫
            eqToHom (congrArg (listObj id) e)).f) ∧
      ∀ x : L.space k ⟨r.1, r.2.1⟩ Y X,
        D.1⁻¹ ^ AQL.tail.length • (ΨL x ≫ eqToHom (congrArg (listObj id) hrow)) =
          D.1⁻¹ ^ AQR.tail.length •
            ΨR (L.value k r D R' Y X (TwoBordism.Class.ofDiffeo (regroupSeamed P)) x) := by
  intro zL zR
  obtain ⟨W₁, hW₁⟩ := (TwoBordism.Class.id (seamedLeft m).bendIn).exists_rep
  obtain ⟨W, hW⟩ := (TwoBordism.Class.ofDiffeo
    (Pieces.bendInDiffeo (regroupSeamed P))).exists_rep
  obtain ⟨KL⟩ := L.nonempty_triangulation L W₁
  obtain ⟨KR⟩ := L.nonempty_triangulation R' W
  obtain ⟨ΨL, ΨR, hrow, hΨL, hΨR, key⟩ := exists_rowValues_of_seamed_trees (r := r) hD
    L.isChordFree_surface hM hF hP
    (hW.trans ((congrArg (TwoBordism.Class.vcomp · _) hW₁).trans
      (TwoBordism.Class.id_vcomp _)).symm)
    KL KR hφ hN hv hw hαv hβw hα hβ hmarkL hmarkR hbranchL hbranchR hapartL hapartR hv₁ hw₀ hw₀'
    hshared hw₁ hupv hupw hfullL hsL hveL hcovL hfullR hsR hveR hcovR hL hcutL hrimL hcircL hpL
    hpL' hv₀L hv₁L hv₂L hlongL hQL hR hcutR hrimR hcircR hpR hpR' hw₀R hw₁R hw₂R hlongR hQR
    hcircles hcs
  refine ⟨ΨL, ΨR, hrow, hΨL, hΨR, fun x => ?_⟩
  have hid : rangeValue k r D KL (Sum.elim Y X) x = x :=
    LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_eq_id k r D hD KL
      (projector_comp_map_identity k r D hD hW₁ KL _)) x
  have hval := LinearMap.congr_fun (value_ofDiffeo k r D Y X hD hW KR) x
  rw [hval]
  exact (congrArg (fun t => D.1⁻¹ ^ AQL.tail.length •
    (ΨL t ≫ eqToHom (congrArg (listObj id) hrow))) hid).symm.trans (key x)

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
