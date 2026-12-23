/-
The readings of the two seamed trees agree.
-/
import Canon.Lemmas.Bordism.ConnectedRange
import Canon.Lemmas.PlanarDomain.Connected
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.CircleBases
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamedReadings
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TreeSpines

/-!
# The readings of the two seamed trees

Cut pants and a cut cylinder make a piece of each seamed tree.  On each of the two there is a band
along the spine joined twice from those of the parts, and the vectors of the piece are read along
it in the row of the four discs.  The value of the regrouping of the trees keeps these readings.

## Main definitions

* `IsRowReading`: a reading of the states of a surface in the row of its discs.

## Main results

* `IsBandIn.side_of_isCircleMap`: circle maps carry the sides of the discs of bands.
* `Piece.exists_treeReadings`: **the readings of the two trees.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet PreAbstractSimplicialComplex
open Set Function BordismB TriangulationB AbstractSimplicialComplex DefectTQFT TuraevViro
open SurfaceTriangulation
open TuraevViro.Excision TuraevViro.Surfaces
open Oriented Oriented.CobBicat BordismPresentation.Model PlanarDomain
open scoped Manifold ContDiff ComplexConjugate unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Circles

variable {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices}
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Y Y' : ι → Center C} {Rm Rm' : Type} {Sh : BandShape C Rm ι} {Sh' : BandShape C Rm' ι}
  {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
  {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  {Γ' : Set T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
  {j' : Rm' → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart}

/-- **A circle map carries the sides of the discs** of a band to those of a band on the other end
of a cobordism. -/
theorem IsBandIn.side_of_isCircleMap {W : TwoBordism S S'} (K : CobordismTriangulation W T T')
    (hφ : IsCircleMap T T' φ)
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y) Γ j
      fun i => Sum.inr i)
    (h' : IsBandIn Sh' T'.closure.toMap T'.closure.orientation T'.closure.base
      (T'.closure.colours Y') Γ' j' fun i => Sum.inr i) (i : ι) :
    (Sh'.side i).map (fun b => (j' b).1) =
      (Sh.side i).map fun b => (φ (j b).1.1, φ (j b).1.2) := by
  have : Nonempty (Fin T'.triangulation.numVertices) := ⟨(T'.closure.base.1 (Sum.inr i)).1.1⟩
  obtain ⟨ψ, hψ, hKψ⟩ := K.exists_isCircleMap
  have hon : ∀ b ∈ Sh.side i, T.OnCircles {(j b).1.1} ∧ T.OnCircles {(j b).1.2} := fun b hb => by
    have hm : T.closure.toMap.flip (j b) ∈ walk T.closure.toMap (T.closure.base.1 (Sum.inr i)) :=
      h.side_eq i ▸ List.mem_map_of_mem hb
    obtain ⟨x, y, hxy, hpos⟩ := (onCircles_pair_iff (j b)).2 (Or.inr ⟨i,
      (mem_walk_base_iff T.closure.toMap T.closure.base.2 _ _).1 hm⟩)
    exact ⟨hxy.onCircles_singleton (hpos _ (by simp)), hxy.onCircles_singleton (hpos _ (by simp))⟩
  have e := K.relative.disc_sides i
  rw [← h.side_eq i, ← h'.side_eq i, List.map_map, List.map_map] at e
  refine List.map_injective_iff.2 (K.relative.target_strictMono.injective.prodMap
    K.relative.target_strictMono.injective) ?_
  rw [List.map_map, List.map_map]
  have e' := congrArg (List.map Prod.swap) e.symm
  rw [List.map_map, List.map_map] at e'
  refine e'.trans (List.map_congr_left fun b hb => ?_)
  obtain ⟨h₁, h₂⟩ := hon b hb
  exact Prod.ext ((hKψ _ h₁).symm.trans (congrArg _ (hψ.eqOn hφ h₁)))
    ((hKψ _ h₂).symm.trans (congrArg _ (hψ.eqOn hφ h₂)))

end Circles

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Reading

variable {n : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)

/-- The row of the colours of discs. -/
abbrev discRow (Y : ι → Center C) (cs : List ι) : DrinfeldCenter C :=
  listObj id (cs.map fun i => treeColour (leftDualColours (fun i => some (Y i)) i))

open Classical in
/-- **A reading of states in the row of the discs** `cs`: along some band on the spine `Γ` whose
rim starts at the side `q`, every tree value of a state is its image under `Ψ`, grouped. -/
def IsRowReading (T : DiscClosure K P v) (Y : ι → Center C) (Γ : Set K.OrdEdge)
    (q : Fin n × Fin n) (cs : List ι)
    (Ψ : LinearMap.range (T.projector k Y r) →ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ discRow Y cs)) :
    Prop :=
  ∃ (Rm : Type) (_ : Finite Rm) (next : Equiv.Perm Rm) (sign : Rm → Bool) (side : ι → List Rm)
    (j : Rm → K.Dart)
    (h : IsBandIn ⟨next, sign, Y, side⟩ T.toMap T.orientation T.base (T.colours Y) Γ j
      fun i => Sum.inr i)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base)
    (pair : Rm → Rm) (b₀ : Rm) (Tr : TreeShape) (arcs segs : List (List Rm)),
    let S : BandShape C Rm ι := ⟨next, sign, Y, side⟩
    let z : ι → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (Y i)) i)
    IsSubdividedRim S pair b₀ Tr arcs cs segs ∧
    (∀ b, pair b ≠ b → T.toMap.flip (j b) = j (pair b)) ∧ (j b₀).1 = q ∧
    ∀ (x : LinearMap.range (T.projector k Y r)) (T₁ : TreeShape) (s t : Rm → Rm) (d : Rm → ι)
      (a : List Rm), (∀ b ∈ a, pair (S.next b) ≠ S.next b) →
      IsTreePathShape { S with sign := rimSign pair arcs } pair
        (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ a)
        b₀ T₁ s t d →
      ∀ (f : 𝟙_ C ⟶ (T₁.block s (fun b => z (d b)) b₀).1)
        (e : (T₁.leaves s b₀).map (fun b => z (d b)) = cs.map z),
      IsBandTreeValue k r w S pair b₀ (rimSign pair arcs)
        (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ a) T₁
        (fun g θ => h.bandFunctional hs g θ r.1 w x.1)
        (T₁.block s (fun b => z (d b)) b₀) f →
      (DrinfeldCenter.forget C).map (Ψ x) =
        f ≫ ((TreeShape.flatIso s (fun b => z (d b)) T₁ b₀).hom ≫
          eqToHom (congrArg (listObj id) e)).f

end Reading

namespace Pieces

open DiscMoves TreeShape

variable
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {G : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))}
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

/-- A bordism with a holed disc as model is connected. -/
theorem preconnectedSpace_of_isHoledDisc {M N : BordismB.ClosedOrientedManifold 1}
    (W : BordismB M N) {l : ℕ} {κ : W.carrier → ℂ} {c r : Fin l → ℝ} (h : IsHoledDisc κ c r) :
    PreconnectedSpace W.carrier :=
  (W.connectedSpace_of_range h.continuous h.injective
    (h.range_eq ▸ PlanarDomain.isConnected_region (a := fun i => (c i : ℂ))
      (fun i => Complex.ofReal_im _) fun i => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (h.inside i).2.le)).toPreconnectedSpace

/-- The steps of a path along a list of vertices. -/
theorem pairs_ofFn_path {U : Type} {N : ℕ} (w : ℕ → U) :
    pairs (List.ofFn fun c : Fin (N + 1) => w c) = List.ofFn fun a : Fin N => (w a, w (a + 1)) := by
  rw [pairs_ofFn]
  rfl

/-- The steps of a path back along a list of vertices. -/
theorem pairs_ofFn_back {U : Type} {N : ℕ} (w : ℕ → U) :
    (List.ofFn fun a : Fin N => (w (a + 1), w a)).reverse =
      pairs (List.ofFn fun c : Fin (N + 1) => w (N - c)) := by
  rw [pairs_ofFn_path fun c => w (N - c)]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < N := by simpa using h₂
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Prod.mk.injEq]
  exact ⟨congrArg w (by omega), congrArg w (by omega)⟩

set_option maxHeartbeats 1000000 in
-- the readings of the two pieces have long hypotheses
open Classical in
/-- **The readings of the two seamed trees.** -/
theorem Piece.exists_treeReadings (hD₀ : D.1 ≠ 0)
    (hM : IsTreeModels m ι ιC ιL ιR) {F : ℂ → ℂ} (hF : ∀ z, F (conj z) = conj (F z))
    (hG : ∀ z, ιR (G z) = F (ιL z)) (hs : IsStandardPants m ι)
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
    -- values on the parts
    {Y₀ : PUnit.{1} ⊕ (PUnit.{1} ⊕ PUnit.{1}) → Center C}
    {Q₀ : Fin 5 → Fin (n + 1) → P₀.complex.Dart} {y₀ L₀ R₀ : DrinfeldCenter C}
    {a₀ : (Y₀ (pantsLetters.symm 0) : DrinfeldCenter C) ≅ y₀}
    {b₀ : (Y₀ (pantsLetters.symm 1) : DrinfeldCenter C) ≅ L₀}
    {c₀ : (Y₀ (pantsLetters.symm 2) : DrinfeldCenter C) ≅ R₀}
    {Φ₀ : LinearMap.range (P₀.surface.closure.projector k Y₀ ⟨r.1, r.2.1⟩) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y₀ ⊗ (L₀ ⊗ R₀))}
    (hΦ₀ : IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ P₀.surface.closure Y₀
      (spineEdges P₀.surface φ v {0, 1}) Q₀ (pantsLetters.symm 0) (pantsLetters.symm 1)
      (pantsLetters.symm 2) a₀ b₀ c₀ Φ₀)
    (hQ₀ : ∀ a, (Q₀ 0 a).1 = (v 1 a, v 1 (a + 1)) ∧ (Q₀ 1 a).1 = (v 0 a, v 0 (a + 1)))
    {Y₂ : PUnit.{1} ⊕ PUnit.{1} → Center C} {x₂ : DrinfeldCenter C}
    {a₂ : (Y₂ (annulusLetters.symm 0) : DrinfeldCenter C) ≅ x₂}
    {q₂ : (Y₂ (annulusLetters.symm 1) : DrinfeldCenter C) ≅ (x₂ᘁ : DrinfeldCenter C)}
    {Q₂ : Fin 3 → List P₂.complex.Dart}
    {V₂ : LinearMap.range (P₂.surface.closure.projector k Y₂ ⟨r.1, r.2.1⟩)} {e₂ : k}
    (hV₂ : IsAnnulusValue ⟨r.1, r.2.1⟩ D.1⁻¹ P₂.surface.closure Y₂
      (spineEdges P₂.surface φ' v' {0}) (annulusLetters.symm 0) (annulusLetters.symm 1) a₂ q₂ Q₂
      V₂ e₂)
    (hQ₂ : (Q₂ 0).map (·.1) = (List.ofFn fun a : Fin (n + 1) => (v' 0 (a + 1), v' 0 a)).reverse) :
    let A := steppedCircle (n + 1) hN
    let Γ₀ := spineEdges P₀.surface φ v {0, 1}
    let Γ₂ := spineEdges P₂.surface φ' v' {0}
    let cs : List (PUnit.{1} ⊕ ((PUnit.{1} ⊕ PUnit.{1}) ⊕ PUnit.{1})) :=
      [Sum.inl ⟨⟩, Sum.inr (Sum.inl (Sum.inl ⟨⟩)), Sum.inr (Sum.inl (Sum.inr ⟨⟩)),
        Sum.inr (Sum.inr ⟨⟩)]
    ∃ (L : Piece ((A.sum A).sum A) A (seamedLeft m))
      (P : Piece ((A.sum A).sum A) (A.sum A) (homSum m (𝟙 (CobBicat.of circle))))
      (i₁ : Fin P₀.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices)
      (i₂ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices)
      (gA : Fin P.T.numVertices → Fin L.T.numVertices)
      (gR : Fin P₀.T.numVertices → Fin L.T.numVertices) (Γ : Set L.complex.OrdEdge)
      (R : Piece (A.sum (A.sum A)) A (glue (glue (homSum (𝟙 (CobBicat.of circle)) m)
        (BordismB.cylinder (circle.sum circle))) m))
      (P' : Piece (A.sum (A.sum A)) (A.sum A) (homSum (𝟙 (CobBicat.of circle)) m))
      (i₁' : Fin P₂.surface.triangulation.numVertices → Fin P'.surface.triangulation.numVertices)
      (i₂' : Fin P₀.surface.triangulation.numVertices → Fin P'.surface.triangulation.numVertices)
      (gA' : Fin P'.T.numVertices → Fin R.T.numVertices)
      (gR' : Fin P₀.T.numVertices → Fin R.T.numVertices) (Δ : Set R.complex.OrdEdge)
      (R' : Piece ((A.sum A).sum A) A (seamedRight m))
      (τ : Fin R.surface.triangulation.numVertices ≃ Fin R'.surface.triangulation.numVertices)
      (hτ : IsRelabelling R.surface.closure R'.surface.closure τ
        ((Equiv.refl A.Letter).sumCongr (Equiv.sumAssoc A.Letter A.Letter A.Letter).symm)),
      (Piece.IsUnion (f := m) (f' := BordismB.cylinder circle) P P₀ P₂ i₁ i₂ ∧
        Piece.IsPrismPiece L P P₀
          (glueL _ m ∘ glueL (homSum m (𝟙 (CobBicat.of circle)))
            (BordismB.cylinder (circle.sum circle))) (glueR _ m)
          (glueL _ m ∘ glueR (homSum m (𝟙 (CobBicat.of circle)))
            (BordismB.cylinder (circle.sum circle))) gA gR ∧
        IsTwiceJoined L.surface.closure Γ P₂.surface.closure Γ₂ (annulusLetters.symm 0)
          (P.surfaceMap L gA ∘ i₂) P₀.surface.closure Γ₀ (pantsLetters.symm 0)
          (P.surfaceMap L gA ∘ i₁) P₀.surface.closure Γ₀ (pantsLetters.symm 2)
          (pantsLetters.symm 1) (P₀.surfaceMap L gR)) ∧
      (Piece.IsUnion (f := BordismB.cylinder circle) (f' := m) P' P₂ P₀ i₁' i₂' ∧
        Piece.IsPrismPiece R P' P₀
          (glueL _ m ∘ glueL (homSum (𝟙 (CobBicat.of circle)) m)
            (BordismB.cylinder (circle.sum circle))) (glueR _ m)
          (glueL _ m ∘ glueR (homSum (𝟙 (CobBicat.of circle)) m)
            (BordismB.cylinder (circle.sum circle))) gA' gR' ∧
        IsTwiceJoined R.surface.closure Δ P₀.surface.closure Γ₀ (pantsLetters.symm 0)
          (P'.surfaceMap R gA' ∘ i₂') P₂.surface.closure Γ₂ (annulusLetters.symm 0)
          (P'.surfaceMap R gA' ∘ i₁') P₀.surface.closure Γ₀ (pantsLetters.symm 2)
          (pantsLetters.symm 1) (P₀.surfaceMap R gR')) ∧
      (StrictMono τ ∧ (∀ s, s.image τ ∈ R'.surface.triangulation.faces ↔
          s ∈ R.surface.triangulation.faces) ∧
        ∀ (x : R.surface.triangulation.complex.stdRealization)
          (x' : R'.surface.triangulation.complex.stdRealization),
          (∀ u, (x' : Fin R'.surface.triangulation.numVertices → ℝ) (τ u) =
            (x : Fin R.surface.triangulation.numVertices → ℝ) u) →
          R'.surface.triangulation.toHomeomorph x' = R.surface.triangulation.toHomeomorph x) ∧
      ∀ (Y : A.Letter → Center C) (X : ((A.sum A).sum A).Letter → Center C),
        ∃ (ΨL : L.space k ⟨r.1, r.2.1⟩ Y X →ₗ[k]
            (𝟙_ (DrinfeldCenter C) ⟶ discRow (Sum.elim Y X) cs))
          (ΨR : R'.space k ⟨r.1, r.2.1⟩ Y X →ₗ[k]
            (𝟙_ (DrinfeldCenter C) ⟶ discRow (Sum.elim Y X) cs)),
          IsRowReading ⟨r.1, r.2.1⟩ D.1⁻¹ L.surface.closure (Sum.elim Y X) Γ
            (Prod.map (P₀.surfaceMap L gR) (P₀.surfaceMap L gR) (Q₀ 4 0).1) cs ΨL ∧
          IsRowReading ⟨r.1, r.2.1⟩ D.1⁻¹ R'.surface.closure (Sum.elim Y X)
            (hτ.cells.edge '' Δ)
            (Prod.map (τ ∘ P₀.surfaceMap R gR') (τ ∘ P₀.surfaceMap R gR') (Q₀ 4 0).1) cs ΨR ∧
          ∀ x, ΨL x = ΨR (L.value k r D R' Y X (TwoBordism.Class.ofDiffeo (regroupSeamed G)) x) := by
  intro A Γ₀ Γ₂ cs
  have hdim := ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀
  obtain ⟨L, P, i₁, i₂, gA, gR, V, α, hU, hL, hV, hVi, hαv, hα, hmarkL, hbranchL, hapartL, hv₁,
    hupV⟩ := Piece.exists_leftSeamedPiece hM hs hcut hγ hends hup hcut' hγ' hends' hup'
  obtain ⟨R, P', i₁', i₂', gA', gR', R', τ, W, β, hU', hR, ⟨hτm, hτ, hfaces, hpt⟩, hW, hWi, hβw,
    hβ, hmarkR, hbranchR, hapartR, hw₀, hw₀', hshared, hw₁, hupW⟩ :=
    Piece.exists_rightSeamedPiece hM hs hcut hγ hends hup hcut' hγ' hends' hup'
  -- the spines
  have hspine := Piece.isPantsSpine hs hcut hγ hends
  have hspine' := Piece.isCylinderSpine hcut' hγ' hends'
  obtain ⟨Γ, hΓ⟩ := hL.exists_isTwiceJoined k ⟨r.1, r.2.1⟩ hU
    (isGluing_glueL_glueR (homSum m (𝟙 (CobBicat.of circle)))
      (BordismB.cylinder (circle.sum circle)))
    (isGluing_glueL_glueR (glue (homSum m (𝟙 (CobBicat.of circle)))
      (BordismB.cylinder (circle.sum circle))) m) rfl hdim r.2.2.1 (b := ⟨⟩) (b' := ⟨⟩)
    (fun _ => rfl) (fun _ => rfl) hspine hspine' hspine
  obtain ⟨Δ, hΔ⟩ := hR.exists_isTwiceJoined k ⟨r.1, r.2.1⟩ hU'
    (isGluing_glueL_glueR (homSum (𝟙 (CobBicat.of circle)) m)
      (BordismB.cylinder (circle.sum circle)))
    (isGluing_glueL_glueR (glue (homSum (𝟙 (CobBicat.of circle)) m)
      (BordismB.cylinder (circle.sum circle))) m) rfl hdim r.2.2.1 (b := ⟨⟩) (b' := ⟨⟩)
    (fun _ => rfl) (fun _ => rfl) hspine' hspine hspine
  refine ⟨L, P, i₁, i₂, gA, gR, Γ, R, P', i₁', i₂', gA', gR', Δ, R', τ, hτ, ⟨hU, hL, hΓ⟩,
    ⟨hU', hR, hΔ⟩, ⟨hτm, hfaces, hpt⟩, fun Y X => ?_⟩
  -- the bands of the parts
  have hap := isApart_braid hs hγ hends n.succ_pos hcut
  have hend := arc_ends_marked hcut hap n.succ_pos pantsLetters (pants_point hN)
  obtain ⟨Rm₀, _, Sh₀, j₀, h₀, hs₀, pair₀, b₁, b₁', A₁, A₂, CL, CR, CU, -, -, -, hr₀, hQe, hp₀,
    -, -, -⟩ := hΦ₀
  obtain ⟨Rm₂, _, Sh₂, j₂, h₂, hs₂, pair₂, b₂, B, C₀, C₁, -, -, hr₂, hQe₂, hp₂, -, -⟩ := hV₂
  have hQl : List.ofFn Q₀ = [Q₀ 0, Q₀ 1, Q₀ 2, Q₀ 3, Q₀ 4] := rfl
  have hQl₂ : List.ofFn Q₂ = [Q₂ 0, Q₂ 1, Q₂ 2] := rfl
  rw [hQl] at hQe
  rw [hQl₂] at hQe₂
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hQe hQe₂
  obtain ⟨hA₁, hA₂, -, -, hCU⟩ := hQe
  have hpath : ∀ (i : Fin 5) (l : Fin 2) (E : List Rm₀), E.map j₀ = List.ofFn (Q₀ i) →
      (∀ a, (Q₀ i a).1 = (v l.castSucc a, v l.castSucc (a + 1))) →
      E.map (fun b => (j₀ b).1) =
        pairs (List.ofFn fun c : Fin (n + 1 + 1) => v l.castSucc c) := fun i l E hE hQ => by
    rw [pairs_ofFn_path, show E.map (fun b => (j₀ b).1) = (E.map j₀).map Subtype.val by
      rw [List.map_map]; rfl, hE, List.map_ofFn]
    exact congrArg List.ofFn (funext hQ)
  have hF₁ := hpath 0 1 A₁ hA₁ fun a => (hQ₀ a).1
  have hF₂ := hpath 1 0 A₂ hA₂ fun a => (hQ₀ a).2
  have hB : B.map (fun b => (j₂ b).1) =
      pairs (List.ofFn fun c : Fin (n + 1 + 1) => v' 0 (n + 1 - (c : ℕ))) := by
    rw [show B.map (fun b => (j₂ b).1) = (B.map j₂).map (·.1) by rw [List.map_map]; rfl, hQe₂.1,
      hQ₂, pairs_ofFn_back]
  -- the bands of the trees
  obtain ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, c, Γ₁, hJ₁, hJ, hm, hside, hface⟩ := hΓ
  obtain ⟨hfullL, hsL, hveL, hcovL, RmL, _, ShL, jL, hbL, hcutL, pairL, bL, CU', AP, AQ, CL', AR,
    CR', ST, CI', csL, hrimL, hcircL, hcsL, hfirstL, hpL, hpL', hv₀L, hv₁L, hv₂L, hAPL, hAQL, -⟩ :=
    Piece.exists_leftSeamedBand (vP := fun i c => v i.castSucc c)
      (vI := fun c => v' 0 (n + 1 - (c : ℕ))) hdim h₀ hr₀ hp₀ h₀ hr₀ hp₀ h₂ hr₂ hp₂
      ((hend 1).1.trans (hend 0).1.symm) hF₁ hF₂ hF₁ hF₂ hB hU hL hV (Sum.elim Y X) hJ₁ hJ hm hside
      hface
  obtain ⟨n₁', ι₁', K₁', P₁', v₁', T₁', i', c', Γ₁', hJ₁', hJ', hm', hside', hface'⟩ := hΔ
  obtain ⟨hfullR, hsR, hveR, hcovR, RmR, _, ShR, jR, hbR, hcutR, pairR, bR, DU, ST', DI, AP', AQ',
    DL, AR', DR, csR, hrimR, hcircR, hcsR, hfirstR, hpR, hpR', hw₀R, hw₁R, hw₂R, hAPR, hAQR, -⟩ :=
    Piece.exists_rightSeamedBand (vP := fun i c => v i.castSucc c)
      (vI := fun c => v' 0 (n + 1 - (c : ℕ))) hdim h₀ hr₀ hp₀ h₀ hr₀ hp₀ h₂ hr₂ hp₂
      ((hend 1).1.trans (hend 0).1.symm) hF₁ hF₂ hF₁ hF₂ hB hU' hR hτm hτ hfaces hW (Sum.elim Y X)
      hJ₁' hJ' hm' hside' hface'
  -- the shapes have the colours of the discs
  obtain ⟨nextL, signL, colL, sideL⟩ := ShL
  obtain rfl : colL = Sum.elim Y X :=
    funext fun i => (Option.some_injective _ (hbL.colour_eq i)).symm
  obtain ⟨nextR, signR, colR, sideR⟩ := ShR
  obtain rfl : colR = Sum.elim Y X :=
    funext fun i => (Option.some_injective _ (hbR.colour_eq i)).symm
  subst hcsL hcsR
  -- the circles
  have : Nonempty (Fin R'.surface.triangulation.numVertices) := ⟨τ (W 0 0)⟩
  obtain ⟨W₀, -⟩ := (TwoBordism.Class.ofDiffeo (bendInDiffeo (regroupSeamed G))).exists_rep
  obtain ⟨K⟩ := L.nonempty_triangulation R' W₀
  obtain ⟨χ, hχ, -⟩ := K.exists_isCircleMap
  have hcircles : [DU, DI, DL, DR].map (·.map fun b => (jR b).1) =
      [CU', CL', CR', CI'].map (·.map fun b => (χ (jL b).1.1, χ (jL b).1.2)) := by
    rw [hcircR, hcircL, List.map_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, Function.comp_apply, List.map_reverse, List.map_reverse]
    exact congrArg List.reverse (hbL.side_of_isCircleMap K hχ hbR i)
  have hlen : AQ.tail.length = n ∧ AQ'.tail.length = n := by
    rw [List.length_tail, List.length_tail, hAQL, hAQR]
    exact ⟨rfl, rfl⟩
  have hQL : AQ.tail ≠ [] := fun e => by
    have := hlen.1
    rw [e, List.length_nil] at this
    omega
  have hQR : AQ'.tail ≠ [] := fun e => by
    have := hlen.2
    rw [e, List.length_nil] at this
    omega
  have : PreconnectedSpace (seamedLeft m).carrier :=
    preconnectedSpace_of_isHoledDisc _ (isHoledDisc_seamedLeft hM)
  have : PreconnectedSpace (seamedRight m).carrier :=
    preconnectedSpace_of_isHoledDisc _ (isHoledDisc_seamedRight hM)
  have : Nonempty (A.sum ((A.sum A).sum A).reverse).Letter := ⟨Sum.inl ⟨⟩⟩
  obtain ⟨ΨL, ΨR, hrow, hΨL, hΨR, key⟩ := Piece.exists_rowValues_of_seamed_pieces (D := D) hD₀ hM hF
    hG hχ (by omega : 2 ≤ n + 1) hVi hWi hαv hβw hα hβ hmarkL hmarkR hbranchL hbranchR hapartL
    hapartR hv₁ hw₀ hw₀' hshared hw₁ hupV hupW hfullL hsL hveL hcovL hfullR hsR hveR hcovR hbL
    hcutL hrimL hcircL hpL hpL' hv₀L hv₁L hv₂L hAPL hQL hbR hcutR hrimR hcircR hpR hpR' hw₀R hw₁R
    hw₂R hAPR hQR hcircles rfl
  have hCU₀ : j₀ (CU.head hr₀.ne_nil.2.2.2) = Q₀ 4 0 := by
    have e := congrArg List.head? hCU
    rw [List.head?_map, List.head?_eq_some_head hr₀.ne_nil.2.2.2, List.ofFn_succ] at e
    exact Option.some_injective _ e
  rw [hCU₀] at hfirstL hfirstR
  refine ⟨ΨL, ΨR, ⟨RmL, ‹_›, nextL, signL, sideL, jL, hbL, hcutL, pairL, bL, _, _, _, hrimL, hpL,
    hfirstL, hΨL⟩, ⟨RmR, ‹_›, nextR, signR, sideR, jR, hbR, hcutR, pairR, bR, _, _, _, hrimR, hpR,
    hfirstR, hΨR⟩, fun x => ?_⟩
  have e := key x
  rw [hlen.1, hlen.2] at e
  exact (Category.comp_id (ΨL x)).symm.trans
    (smul_right_injective _ (pow_ne_zero n (inv_ne_zero hD₀)) e)

end Pieces

end ShortProofs.TuraevViroExtended

end
