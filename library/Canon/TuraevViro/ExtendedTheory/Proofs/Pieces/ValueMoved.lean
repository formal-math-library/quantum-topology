/-
The values of isomorphisms commute with moving pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedTriangulation
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnbentPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionRelabel

/-!
# Values of moved pieces

Diffeomorphisms of two bordisms over one pair of diffeomorphisms of their ends carry an
isomorphism between the bordisms to one between the images.  When two pieces move along them and
keep the directions of the sides at the ends, the value of the isomorphism commutes with moving.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.bendOver`: a diffeomorphism over diffeomorphisms of the
  ends as an isomorphism of bent bordisms.

## Main results

* `Piece.value_moveVector`: **values commute with moving.**
-/

universe w v u

noncomputable section

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViro (bendTwo rangeValue)
open scoped Manifold ContDiff

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)
open BordismB.ClosedOrientedManifold (OrientedDiffeo)

section Ends

variable {M N M₁ N₁ : BordismB.ClosedOrientedManifold 1}

/-- Diffeomorphisms of the two ends as one of the end of the bent bordism. -/
def overEnds (φ : OrientedDiffeo M M₁) (ψ : OrientedDiffeo N N₁) :
    OrientedDiffeo (N.sum M.reverse) (N₁.sum M₁.reverse) :=
  ⟨ClosedOrientedManifold.sumCongr (M' := M.reverse) (N' := M₁.reverse) ψ.1 φ.1,
    ClosedOrientedManifold.preserves_sumCongr (M' := M.reverse) (N' := M₁.reverse) ψ.2
      (preserves_orientBy φ.2)⟩

variable {f : BordismB M N} {f₁ : BordismB M₁ N₁}

/-- A diffeomorphism over diffeomorphisms of the ends as an isomorphism of the bent bordisms. -/
def bendOver (φ : OrientedDiffeo M M₁) (ψ : OrientedDiffeo N N₁)
    (p : f.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ f₁.carrier) (hp : BordismB.IsOver φ.1 ψ.1 p) :
    CollarDiffeo (f.bendIn.readOut (overEnds φ ψ)) f₁.bendIn :=
  ⟨p, hp.1, ⟨1, one_pos, fun x => isEmptyElim x.2⟩, by
    obtain ⟨ε, hε, hi, ho⟩ := hp.2
    refine ⟨ε, hε, ?_⟩
    rintro ⟨t, y | y⟩ ht
    · show p (f.outCollar (t, ψ.1.symm y)) = f₁.outCollar (t, y)
      exact (ho (t, ψ.1.symm y) ht).trans
        (congrArg (fun z => f₁.outCollar (t, z)) (ψ.1.apply_symm_apply y))
    · show p (f.inCollar (t, φ.1.symm y)) = f₁.inCollar (t, y)
      exact (hi (t, φ.1.symm y) ht).trans
        (congrArg (fun z => f₁.inCollar (t, z)) (φ.1.apply_symm_apply y))⟩

@[simp]
theorem bendOver_apply (φ : OrientedDiffeo M M₁) (ψ : OrientedDiffeo N N₁)
    (p : f.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ f₁.carrier) (hp : BordismB.IsOver φ.1 ψ.1 p)
    (x : f.carrier) : bendOver φ ψ p hp x = p x :=
  rfl

end Ends

namespace Piece

variable {M N M₁ N₁ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁} {f g : BordismB M N} {f₁ g₁ : BordismB M₁ N₁}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {P : Piece A B f} {Q : Piece A B g} {P₁ : Piece A₁ B₁ f₁} {Q₁ : Piece A₁ B₁ g₁}
  {φ : OrientedDiffeo M M₁} {ψ : OrientedDiffeo N N₁}
  {pf : f.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ f₁.carrier} {pg : g.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ g₁.carrier}
  (hpf : BordismB.IsOver φ.1 ψ.1 pf) (hpg : BordismB.IsOver φ.1 ψ.1 pg)
  {σP : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  {σQ : Fin Q.surface.triangulation.numVertices ≃ Fin Q₁.surface.triangulation.numVertices}
  {ea : A.Letter ≃ A₁.Letter} {eb : B.Letter ≃ B₁.Letter}
  (RP : IsRelabelling P.surface.closure P₁.surface.closure σP (eb.sumCongr ea))
  (hPfaces : ∀ s, s.image σP ∈ P₁.surface.triangulation.faces ↔
    s ∈ P.surface.triangulation.faces)
  (hPpt : ∀ (x : P.surface.triangulation.complex.stdRealization)
    (x' : P₁.surface.triangulation.complex.stdRealization),
    (∀ u, (x' : Fin P₁.surface.triangulation.numVertices → ℝ) (σP u) =
      (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
    P₁.surface.triangulation.toHomeomorph x' = pf (P.surface.triangulation.toHomeomorph x))
  (RQ : IsRelabelling Q.surface.closure Q₁.surface.closure σQ (eb.sumCongr ea))
  (hQfaces : ∀ s, s.image σQ ∈ Q₁.surface.triangulation.faces ↔
    s ∈ Q.surface.triangulation.faces)
  (hQpt : ∀ (x : Q.surface.triangulation.complex.stdRealization)
    (x' : Q₁.surface.triangulation.complex.stdRealization),
    (∀ u, (x' : Fin Q₁.surface.triangulation.numVertices → ℝ) (σQ u) =
      (x : Fin Q.surface.triangulation.numVertices → ℝ) u) →
    Q₁.surface.triangulation.toHomeomorph x' = pg (Q.surface.triangulation.toHomeomorph x))
  (hdisc : ∀ j, ∀ d ∈ walk P.surface.closure.toMap (P.surface.closure.base.1 (Sum.inr j)),
    (d.1.2 < d.1.1 ↔ σP d.1.2 < σP d.1.1))

include hpf hpg hPfaces hPpt hQfaces hQpt hdisc in
/-- **Values commute with moving.** -/
theorem value_moveVector (hD₀ : D.1 ≠ 0) (q : CollarDiffeo f g) (q₁ : CollarDiffeo f₁ g₁)
    (hq : ∀ x, q₁ (pf x) = pg (q x)) {Y₀ : B.Letter → Center C} {X₀ : A.Letter → Center C}
    {Y : B₁.Letter → Center C} {X : A₁.Letter → Center C} (hY : Y₀ = Y ∘ eb) (hX : X₀ = X ∘ ea)
    (x : P.space k ⟨r.1, r.2.1⟩ Y₀ X₀) :
    P₁.value k r D Q₁ Y X (Class.ofDiffeo q₁) (moveVector k ⟨r.1, r.2.1⟩ RP hY hX x) =
      moveVector k ⟨r.1, r.2.1⟩ RQ hY hX (P.value k r D Q Y₀ X₀ (Class.ofDiffeo q) x) := by
  obtain ⟨W, hW⟩ := (Class.ofDiffeo (bendInDiffeo q)).exists_rep
  obtain ⟨K⟩ := P.nonempty_triangulation Q W
  obtain ⟨W₁, K₁, hW₁, hmap⟩ := exists_movedTriangulation k r D (overEnds φ ψ)
    (bendOver φ ψ pf hpf) (bendOver φ ψ pg hpg) RP RQ hPfaces hQfaces hPpt hQpt hdisc
    (P₁.agreeOnCircles_surface Q₁) P₁.isChordFree_surface.haveNoCommonChord K
  have hW₁' : Class.mk W₁ = Class.ofDiffeo (bendInDiffeo q₁) := by
    refine hW₁.trans ?_
    refine Eq.trans (congrArg (fun c => Class.vcomp (Class.ofDiffeo (bendOver φ ψ pf hpf).symm)
      (Class.vcomp c (Class.ofDiffeo (bendOver φ ψ pg hpg))))
      ((congrArg (fun c => Class.relabelOut c (overEnds φ ψ)) hW).trans
        (Class.relabelOut_ofDiffeo _ _))) ?_
    refine (congrArg (Class.vcomp _) (Class.vcomp_ofDiffeo _ _)).trans
      ((Class.vcomp_ofDiffeo _ _).trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun y => ?_)))
    exact (hq (pf.symm y)).symm.trans (congrArg q₁ (pf.apply_symm_apply y))
  refine (LinearMap.congr_fun (value_ofDiffeo k r D Y X hD₀ hW₁' K₁) _).trans ?_
  refine Eq.trans ?_ (congrArg (moveVector k ⟨r.1, r.2.1⟩ RQ hY hX)
    (LinearMap.congr_fun (value_ofDiffeo k r D Y₀ X₀ hD₀ hW K) x)).symm
  refine (congrArg (rangeValue k r D K₁ (Sum.elim Y X))
    (moveVector_apply k ⟨r.1, r.2.1⟩ RP hY hX x)).trans ?_
  refine (hmap (Sum.elim Y X) _).trans ?_
  refine Eq.trans (congrArg (RQ.rangeRelabel k ⟨r.1, r.2.1⟩ (Sum.elim Y X))
    (rangeValue_rangeCast k r D K (colours_sumCongr hY hX) x).symm) ?_
  exact (moveVector_apply k ⟨r.1, r.2.1⟩ RQ hY hX _).symm

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
