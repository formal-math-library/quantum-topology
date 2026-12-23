/-
Tests of the isomorphism between the twisted arrows of a simplicial set and of its opposite.
-/
import Canon.Published2.TwistedArrow.Opposite

/-!
# Tests

The isomorphism exchanges the sources and the targets of the arrows, applied twice it is the
identity, and no other isomorphism is natural in the simplicial set.
-/

namespace Published2.TwistedArrow.OpIsoTests

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SimplexCategory
  AugmentedSimplexCategory

private theorem rev_map_inr' (n : SimplexCategory) : rev.map (inr' n n) = inl' n n := by
  ext i : 3
  refine (congrArg Fin.rev (inr'_eval n n i.rev)).trans
    (Eq.trans (Fin.ext ?_) (inl'_eval n n i).symm)
  simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, len_mk]
  omega

/-- The source in `X` of the arrow that belongs to an arrow of the opposite is the target of the
latter. -/
theorem source_eq (X : SSet.{u}) :
    opIso.hom.app X ≫ SSet.twistedDiagonal X ≫ fst X.op X =
      SSet.twistedDiagonal X.op ≫ snd X.op.op X.op := by
  ext n x
  exact congrArg (fun g => X.map (Quiver.Hom.op g) x) (rev_map_inr' n.unop).symm

/-- The target in `X` of the arrow that belongs to an arrow of the opposite is the source of the
latter. -/
theorem target_eq (X : SSet.{u}) :
    opIso.hom.app X ≫ SSet.twistedDiagonal X ≫ snd X.op X =
      SSet.twistedDiagonal X.op ≫ fst X.op.op X.op ≫ SSet.opFunctorCompOpFunctorIso.hom.app X := by
  ext n x
  refine congrArg (fun g => X.map (Quiver.Hom.op g) x)
    (?_ : inr' n.unop n.unop = rev.map (inl' n.unop n.unop))
  rw [← rev_map_inr', rev_map_rev_map]

/-- Taken for the opposite and then for the simplicial set, the isomorphism is the identity. -/
theorem involutive (X : SSet.{u}) :
    opIso.hom.app X.op ≫ opIso.hom.app X =
      SSet.edgewiseSubdivision.map (SSet.opFunctorCompOpFunctorIso.hom.app X) :=
  rfl

/-- No other isomorphism is natural in the simplicial set. -/
theorem unique (e : SSet.opFunctor.{u} ⋙ SSet.edgewiseSubdivision ≅ SSet.edgewiseSubdivision) :
    e = opIso := by
  ext X ⟨n⟩ (x : X.obj (op (edgewise.obj n)))
  let k := edgewise.obj n
  let ι : (SSet.stdSimplex.{u}.obj k).obj (op k) := SSet.stdSimplex.objEquiv.symm (𝟙 k)
  let φ : (SSet.stdSimplex.{u}.obj k).obj (op k) :=
    (e.hom.app (SSet.stdSimplex.obj k)).app (op n) ι
  let ψ : (SSet.stdSimplex.{u}.obj k).obj (op k) :=
    (e.inv.app (SSet.stdSimplex.obj k)).app (op n) ι
  have hφ (Y : SSet.{u}) (y : Y.obj (op k)) :
      (e.hom.app Y).app (op n) y = Y.map (SSet.stdSimplex.objEquiv φ).op y := by
    have h : (e.hom.app Y).app (op n) (Y.map (𝟙 k).op y) =
        Y.map (SSet.stdSimplex.objEquiv φ).op y :=
      congrArg (fun g => g.app (op n) ι) (e.hom.naturality (SSet.yonedaEquiv.symm y))
    simpa using h
  have hψ (Y : SSet.{u}) (y : Y.obj (op k)) :
      (e.inv.app Y).app (op n) y = Y.map (SSet.stdSimplex.objEquiv ψ).op y := by
    have h : (e.inv.app Y).app (op n) (Y.map (𝟙 k).op y) =
        Y.map (SSet.stdSimplex.objEquiv ψ).op y :=
      congrArg (fun g => g.app (op n) ι) (e.inv.naturality (SSet.yonedaEquiv.symm y))
    simpa using h
  have h : SSet.stdSimplex.objEquiv φ = 𝟙 k := by
    have h₁ : (e.inv.app (SSet.stdSimplex.obj k)).app (op n) φ = ι :=
      congrArg (fun g => (g.app (SSet.stdSimplex.obj k)).app (op n) ι) e.hom_inv_id
    have h₂ : SSet.stdSimplex.objEquiv ψ ≫ SSet.stdSimplex.objEquiv φ = 𝟙 k :=
      congrArg SSet.stdSimplex.objEquiv ((hψ _ φ).symm.trans h₁)
    have : Epi (SSet.stdSimplex.objEquiv φ) := epi_of_epi_fac h₂
    exact eq_id_of_epi _
  refine (hφ X x).trans ?_
  rw [h, op_id, X.map_id]
  rfl

end Published2.TwistedArrow.OpIsoTests
