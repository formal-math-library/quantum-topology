/-
The state sum of a whiskered class between surfaces glued onto one kept surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.ExactBanded
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandChain
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.KeptSurface

/-!
# Whiskering by a kept surface

Surfaces glued onto one kept surface from triangulated surfaces of the same middle pattern are
exchanged by whiskered cobordisms: the state sum is that of a cylinder followed by the map of a
replacement under which the banded surfaces agree, the piece staying in place.

## Main results

* `ShortProofs.TuraevViroExtended.exists_kept_whiskering`: **the whiskered state sum.**
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory BordismB TensorCat TuraevViro
open TuraevViro.Excision TuraevViro.Surfaces
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve Piece)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {M N : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) M} {κ ι : Type}
  {q₀ : κ → M.carrier} {p : ι → N.carrier} {h : BordismB M N} {A₁ : MarkedCurve M}
  {B₁ : MarkedCurve N} {P₀ : Piece A₁ B₁ h} {R : TriangulationB h.carrier}
  {e₀ : Fin P₀.T.numVertices → Fin R.numVertices}
  {bot : Fin A₁.triangulation.numVertices → Fin R.numVertices} {Tb : TriangulationB N.carrier}
  {tb : Fin Tb.numVertices → Fin P₀.T.numVertices} {mk : ι → Fin Tb.numVertices}
  {T : SurfaceTriangulation false S q₀} {T' : SurfaceTriangulation false S' q₀}
  {ιA : Fin A₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {ιA' : Fin A₁.triangulation.numVertices → Fin T'.triangulation.numVertices}
  {U₁ U : SurfaceTriangulation false (glue S h) p} {U' : SurfaceTriangulation false (glue S' h) p}
  {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices}
  {e' : Fin T'.triangulation.numVertices → Fin U'.triangulation.numVertices}
  {iR : Fin R.numVertices → Fin U.triangulation.numVertices}
  {iR' : Fin R.numVertices → Fin U'.triangulation.numVertices}
  {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **The state sum of a whiskered class** between surfaces glued onto one kept surface is that of
a cylinder followed by the map of a replacement under which the banded surfaces agree. -/
theorem exists_kept_whiskering (hU : IsKeptGluing P₀ R e₀ bot Tb tb mk T ιA U e iR)
    (hU' : IsKeptGluing P₀ R e₀ bot Tb tb mk T' ιA' U' e' iR') {η : TwoBordism.Class S S'}
    {W : BordismB.TwoBordism S S'} (hW : TwoBordism.Class.mk W = η)
    (K : CobordismTriangulation W T T') (hchord : U₁.IsChordFree)
    (hagree : U₁.AgreeOnCircles U) :
    ∃ (X₀ : BordismB.TwoBordism (glue S h) (glue S h)) (L : CobordismTriangulation X₀ U₁ U)
      (X₁ : BordismB.TwoBordism (glue S h) (glue S' h)) (K₁ : CobordismTriangulation X₁ U₁ U'),
      TwoBordism.Class.mk X₀ = TwoBordism.Class.id (glue S h) ∧
      TwoBordism.Class.mk X₁ = TwoBordism.Class.hglue η (TwoBordism.Class.id h) ∧
      ∃ (mM : ℕ) (Mc : PreAbstractSimplicialComplex (Fin mM))
        (q : Fin U.triangulation.numVertices → Fin mM)
        (q' : Fin U'.triangulation.numVertices → Fin mM)
        (g : Fin K.triangulation.numVertices → Fin mM)
        (hrep : IsReplacement K.relative U.closure U'.closure Mc e e' q q' g),
        (∀ Y : ι → Center C, K₁.relative.map k Y r D =
          hrep.partialMap k Y r D ∘ₗ L.relative.map k Y r D) ∧
        (∀ x, q (iR (e₀ x)) = q' (iR' (e₀ x))) ∧
        IsBandedReplacement T.triangulation.complex.toPreAbstractSimplicialComplex
          T'.triangulation.complex.toPreAbstractSimplicialComplex e e' q q'
          U.triangulation.complex.toPreAbstractSimplicialComplex
          {s | U.triangulation.IsPositiveOrdering (glue S h).orientation s}
          (imageUnion T.triangulation.complex.toPreAbstractSimplicialComplex
            P₀.T.complex.toPreAbstractSimplicialComplex e (iR ∘ e₀))
          (e ∘ ιA) ((iR ∘ e₀) ∘ P₀.ι₀)
          U'.triangulation.complex.toPreAbstractSimplicialComplex
          {s | U'.triangulation.IsPositiveOrdering (glue S' h).orientation s}
          (imageUnion T'.triangulation.complex.toPreAbstractSimplicialComplex
            P₀.T.complex.toPreAbstractSimplicialComplex e' (iR' ∘ e₀))
          (e' ∘ ιA') ((iR' ∘ e₀) ∘ P₀.ι₀) := by
  classical
  obtain ⟨X₀, L, X₁, K₁, h₀, h₁, mM, Mc, q, q', g, hrep, hmap, hkept, hswap⟩ :=
    exists_whiskered_map r D hW K hagree hchord.haveNoCommonChord hU.exact_gluing hU'.exact_gluing
  refine ⟨X₀, L, X₁, K₁, h₀, h₁, mM, Mc, q, q', g, hrep, hmap, fun x => hkept _,
    hswap.isBandedReplacement (fun x => hkept _) (fun u => ?_) fun u => hkept _⟩
  -- a vertex of the middle curve is one vertex of the cobordism
  let y := A₁.triangulation.complex.vertex u
  have hy : (⟨y, A₁.triangulation.complex.realization_subset_stdSimplex y.2⟩ :
      stdSimplex ℝ (Fin A₁.triangulation.numVertices)) = stdSimplex.vertex u :=
    Subtype.ext (AbstractSimplicialComplex.coe_vertex A₁.triangulation.complex u)
  have hT := hU.circlePoint_part y
  have hT' := hU'.circlePoint_part y
  rw [hy, stdSimplex.map_vertex] at hT hT'
  have hK := K.source_eq_target_of_vertex hT hT'
  exact (hswap.left.comp_eq _).trans ((congrArg g hK).trans (hswap.right.comp_eq _).symm)

end ShortProofs.TuraevViroExtended
