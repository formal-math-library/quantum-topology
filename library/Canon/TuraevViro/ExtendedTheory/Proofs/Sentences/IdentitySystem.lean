/-
The insertion systems of the identity surfaces of circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.IdentityValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.Insertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.KeptSquare
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.CurveSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.KeptInsertion

/-!
# The insertion systems of identity surfaces

Any surfaces bounded by `n` circles have chord-free triangulations with one pattern on the circles
such that for every pattern they extend, by one kept triangulation of the identity surface, to an
insertion system of the identity surface whose glued surfaces cut the circles in that pattern.

## Main results

* `ShortProofs.TuraevViroExtended.exists_identitySystem`: the systems.
* `ShortProofs.TuraevViroExtended.exists_identitySystems`: triangulations with such systems.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro DefectTQFT
open Supplements (circleProduct)
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve Piece)

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)
  [e.functor.Additive] [e.functor.Linear k]

/-- The values on a kept identity piece, in the form an insertion system takes them. -/
theorem exists_identityPairs (hD₀ : D.1 ≠ 0) {n : ℕ}
    (R : SurfaceTriangulation false
      (BordismB.cylinder (Oriented.CobBicat.as (TuraevViro.circles n))).bendIn
      (Sum.map (markedPoint n) (markedPoint n))) :
    ∃ J : ∀ Y i : Fin n → DrinfeldCenter C,
        ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
            (middleMap Z (𝟙 (TuraevViro.circles n))).functor.obj
              ((circleProduct Z n).obj fun j => e.functor.obj ((i j)ᘁ))) →ₗ[k]
          LinearMap.range (R.closure.projector k (pieceColours Y i) ⟨r.1, r.2.1⟩),
      (∀ (Y Y' i : Fin n → DrinfeldCenter C) (f : ∀ j, Y j ⟶ Y' j)
        (H : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
          (middleMap Z (𝟙 (TuraevViro.circles n))).functor.obj
            ((circleProduct Z n).obj fun j => e.functor.obj ((i j)ᘁ))),
        (J Y' i ((circleProduct Z n).map (fun j => e.functor.map ((f j)ᘁ)) ≫ H)).1 =
          R.closure.colourMap k (TuraevViro.Excision.sumHom (fun j => f j) fun q =>
            𝟙 (((i q)ᘁ : DrinfeldCenter C) : Center C)) (J Y i H).1) ∧
      ∀ Y i, Function.Bijective (J Y i) := by
  obtain ⟨J, hJ⟩ := exists_identityPiece Z e (⟨r.1, r.2.1⟩ : {r : TensorCat.SimpleClass C → k //
    ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (categoryDim_ne_zero k D.2 hD₀) R
  refine ⟨fun Y i => (J Y i).toLinearMap, fun Y Y' i f H => ?_, fun Y i => (J Y i).bijective⟩
  have hf : (fun j => (Sum.rec f (fun b => 𝟙 ((i b)ᘁ)) j :
      identityColours Y i j ⟶ identityColours Y' i j)) =
      fun j => TuraevViro.Excision.sumHom (X := fun j => (Y j : Center C))
        (X' := fun j => (Y' j : Center C)) (fun j => f j)
        (fun q => 𝟙 (((i q)ᘁ : DrinfeldCenter C) : Center C)) j :=
    funext fun j => by cases j <;> rfl
  exact (hJ Y Y' i f H).trans
    (congrArg (fun G => R.closure.colourMap k G (J Y i H).1) hf)

/-- **The insertion systems of the identity surface of `n` circles**, on surfaces with full
ends on one triangulation of class `C¹` of the circles. -/
theorem exists_identitySystem (hD₀ : D.1 ≠ 0) {S' : Type t} [Finite S']
    (z : S' → DrinfeldCenter C)
    (hglue : ∀ A B : C, Function.Bijective (tubeGlue k (fun x => (z x : Center C))
      (fun x => (((z x)ᘁ : DrinfeldCenter C) : Center C)) (fun x => (evalPairing (z x)).f) A B))
    {n : ℕ} [DecidableEq (Fin n → S')] {σ : Type*}
    {F : σ → ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)}
    {T₁ : TriangulationB (Oriented.CobBicat.as (TuraevViro.circles n)).carrier}
    {mk₁ : Fin n → Fin T₁.numVertices} {col₁ : Fin T₁.numVertices → Fin n}
    (hC1 : T₁.IsOfClass (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))) 1)
    (hs₁ : ∀ j, T₁.simplex {mk₁ j} = {markedPoint n j}) (hmk₁ : ∀ j, col₁ (mk₁ j) = j)
    (hadj₁ : ∀ u x, {u, x} ∈ T₁.faces → col₁ u = col₁ x)
    (hconn₁ : ∀ u x, col₁ u = col₁ x → Relation.ReflTransGen (fun a b => {a, b} ∈ T₁.faces) u x)
    {T₀ : TriangulationB (BordismB.ClosedOrientedManifold.empty 1).carrier}
    (T : ∀ o, SurfaceTriangulation false (F o) (markedPoint n))
    (A₀ : ∀ o, FullEndsTriangulation (F o) T₀ T₁) (hTA : ∀ o, (T o).triangulation = (A₀ o).T)
    {o₀ : σ} (U₀ : SurfaceTriangulation false (F o₀) (markedPoint n)) :
    ∃ A : InsertionSystem r D Z (𝟙 (TuraevViro.circles n)) e F T
      (fun (l : Fin n → S') j => z (l j)), ∀ o', (A.surface o').AgreeOnCircles U₀ := by
  obtain ⟨Tb, j, hj, hptU⟩ := TuraevViro.Surfaces.exists_restriction U₀
  obtain ⟨mk, col, hmk, hp, hadj, hconn⟩ := TuraevViro.Surfaces.exists_circleLabels Tb
    (TuraevViro.Surfaces.exists_marked_vertex U₀ Tb j hj.injective hptU)
  let A₁ : MarkedCurve (Oriented.CobBicat.as (TuraevViro.circles n)) :=
    ⟨T₁, hC1, Fin n, markedPoint n, mk₁, hs₁, col₁, hmk₁, hadj₁, hconn₁⟩
  obtain ⟨eb, hC1', hs, P₀, R, e₀, bot, hkept⟩ := TuraevViro.Surfaces.exists_keptGluing
    (TuraevViro.Surfaces.hasRegularArcs_circles n) A₁
    (BordismB.cylinder (Oriented.CobBicat.as (TuraevViro.circles n))) Tb col mk hmk hp hadj hconn
  choose ιA G eT iR hG using fun o => hkept (S := F o) (T o) (A₀ o) (hTA o)
  have hagree : ∀ o, (G o).AgreeOnCircles U₀ := fun o =>
    TuraevViro.Surfaces.agreeOnCircles_of_curve (Tb := Tb)
      ((hG o).strictMono_piece.comp P₀.strictMono₁) hj (hG o).circlePoint hptU
  obtain ⟨J, hJ, hJb⟩ := exists_identityPairs r D Z e hD₀ P₀.surface
  rcases isEmpty_or_nonempty A₁.Letter with hn | hn
  · obtain ⟨c, j₁, j₂, hj₂, hUW, hIW⟩ := TuraevViro.Surfaces.exists_keptInsertions_of_isEmpty.{t}
      (Tb := Tb) (tb := P₀.ι₁) (mk := mk) k r (fun _ => rfl) P₀.surface P₀.surface_triangulation hG
    obtain rfl : j₂ = Sum.elim id (fun q => isEmptyElim q) := funext fun x => by
      rcases x with x | x
      exacts [hj₂ x, isEmptyElim x]
    refine ⟨insertionSystemOfPiece r D Z (𝟙 (TuraevViro.circles n)) e P₀.surface.closure
      J hJ F T G hIW z hglue (fun Y l => hJb Y _) hUW fun hX K U₁ hc ha => ?_, fun o => hagree o⟩
    exact exists_kept_square r D hG hIW hUW c
      (fun o o' _ _ _ _ _ q q' _ _ hrep _ hk => ⟨_, q, q', hrep, hk, fun _ _ => rfl⟩)
      hX K U₁ hc ha
  · obtain ⟨c, W, ins, hUW, hIW, hrepl⟩ := TuraevViro.Surfaces.exists_keptInsertions.{t}
      (Tb := Tb) (tb := P₀.ι₁) (mk := mk) k r D (fun _ => rfl) P₀.surface P₀.surface_triangulation
      hG
    refine ⟨insertionSystemOfPiece r D Z (𝟙 (TuraevViro.circles n)) e P₀.surface.closure
      J hJ F T G hIW z hglue (fun Y l => hJb Y _) hUW fun hX K U₁ hc ha => ?_, fun o => hagree o⟩
    exact exists_kept_square r D hG hIW hUW c
      (fun o o' _ _ _ _ _ q q' _ _ hrep hb hk =>
        let ⟨M₀, h₀, H⟩ := hrepl o o' hb hrep
        ⟨M₀, q, q', h₀, fun x => hk x, H⟩)
      hX K U₁ hc ha

/-- **Triangulations of any surfaces of the circles with their insertion systems.** -/
theorem exists_identitySystems (hD₀ : D.1 ≠ 0) {S' : Type t} [Finite S']
    (z : S' → DrinfeldCenter C)
    (hglue : ∀ A B : C, Function.Bijective (tubeGlue k (fun x => (z x : Center C))
      (fun x => (((z x)ᘁ : DrinfeldCenter C) : Center C)) (fun x => (evalPairing (z x)).f) A B))
    {n : ℕ} [DecidableEq (Fin n → S')] {σ : Type*}
    (F : σ → ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)) :
    ∃ T : ∀ o, SurfaceTriangulation false (F o) (markedPoint n),
      (∀ o, (T o).IsChordFree) ∧ (∀ o o', (T o).AgreeOnCircles (T o')) ∧
      ∀ o (U : SurfaceTriangulation false (F o) (markedPoint n)), U.IsChordFree →
        ∃ A : InsertionSystem r D Z (𝟙 (TuraevViro.circles n)) e F T
          (fun (l : Fin n → S') j => z (l j)), ∀ o', (A.surface o').AgreeOnCircles U := by
  obtain ⟨T₁, mk₁, col₁, hC1, hs₁, hmk₁, hadj₁, hconn₁⟩ :=
    TuraevViro.Surfaces.exists_curveTriangulation n
  choose T A₀ hTA using fun o =>
    TuraevViro.Surfaces.exists_curveSurface hC1 hs₁ hmk₁ hadj₁ hconn₁ (F o)
  have hT := fun o => TuraevViro.Surfaces.endMap_of_fullEnd (T o) (A₀ o) (hTA o)
  refine ⟨T, fun o => (hT o).1, fun o o' => ?_, fun o U _ =>
    exists_identitySystem r D Z e hD₀ z hglue hC1 hs₁ hmk₁ hadj₁ hconn₁ T A₀ hTA U⟩
  obtain ⟨φ, hφ, hpt⟩ := (hT o).2
  obtain ⟨φ', hφ', hpt'⟩ := (hT o').2
  exact TuraevViro.Surfaces.agreeOnCircles_of_curve hφ hφ' hpt hpt'

end ShortProofs.TuraevViroExtended

end
