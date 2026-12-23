/-
The value of an isomorphism between pieces, through the carried surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.MappingCylinder
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Value

/-!
# Values through carried surfaces

The state sum of an isomorphism from one piece to another is the identification with the surface
carried by the isomorphism, followed by a state sum of the identity class.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.exists_value_ofDiffeo_carried`: the factorisation.
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open ShortProofs.TuraevViro (rangeValue)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open TwoBordism (Class)

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f g : BordismB M N} (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  {D : {D : k // TensorCat.IsGlobalDimension k C D}} (P : Piece A B f) (Q : Piece A B g)
  (Y : B.Letter → Center C) (X : A.Letter → Center C)

/-- The identification with the carried surface keeps the images of the projectors. -/
theorem transportEquiv_mem_range (q : CollarDiffeo f g)
    (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    transportEquiv P.surface (bendInDiffeo q) k (Sum.elim Y X) x.1 ∈
      LinearMap.range ((transportSurface P.surface (bendInDiffeo q)).closure.projector k
        (Sum.elim Y X) ⟨r.1, r.2.1⟩) := by
  obtain ⟨z, hz⟩ := x.2
  exact ⟨_, (transportEquiv_projector P.surface (bendInDiffeo q) k (Sum.elim Y X) _ z).symm.trans
    (congrArg _ hz)⟩

/-- **An isomorphism acts as the carrying of the surface followed by the identity class.** -/
theorem exists_value_ofDiffeo_carried (hD₀ : D.1 ≠ 0) (q : CollarDiffeo f g) :
    ∃ (W : TwoBordism g.bendIn g.bendIn)
      (K : CobordismTriangulation W (transportSurface P.surface (bendInDiffeo q)) Q.surface),
      Class.mk W = Class.id g.bendIn ∧ ∀ x,
        P.value k r D Q Y X (Class.ofDiffeo q) x =
          rangeValue k r D K (Sum.elim Y X) ⟨_, transportEquiv_mem_range k r P Y X q x⟩ := by
  obtain ⟨W₀, hW₀⟩ := (Class.ofDiffeo (bendInDiffeo q)).exists_rep
  obtain ⟨K₀⟩ := P.nonempty_triangulation Q W₀
  obtain ⟨W, hW⟩ := (Class.id g.bendIn).exists_rep
  obtain ⟨K, hK⟩ := exists_value_ofDiffeo_vcomp k (Sum.elim Y X) r D K₀ (bendInDiffeo q)
    (hW.trans ((Class.vcomp_ofDiffeo_symm' (bendInDiffeo q)).symm.trans
      (congrArg (Class.vcomp _) hW₀.symm)))
  refine ⟨W, K, hW, fun x => ?_⟩
  rw [value_ofDiffeo k r D Y X hD₀ hW₀ K₀]
  exact Subtype.ext (hK x.1).symm

end ShortProofs.TuraevViroExtended.Pieces.Piece
