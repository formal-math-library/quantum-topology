import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.SpacesAndSchemes
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.EnsembleSquares
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.EnsembleMapPin


noncomputable section

/-!
# The projection of a cluster ensemble

The projections `p_t` of the seeds of a class glue to a morphism of positive spaces
`ensembleMap s h : A_{|s|} → X_{|s|}`.
-/

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

theorem aPositiveSpace_G_eq_xPositiveSpace_G (s : LatticeSeed I Λ) :
    (aPositiveSpace s).G = (xPositiveSpace s).G :=
  rfl

def ensembleNatTrans (s : LatticeSeed I Λ) (h : IntegralAll s) :
    (aPositiveSpace s).ψ ⋙ PositiveTorus.Birational.toPos ⟶
      𝟭 _ ⋙ (xPositiveSpace s).ψ ⋙ PositiveTorus.Birational.toPos where
  app t := pHom t.obj.as
  naturality t _ f := (integralAll_pSquare_onG f.hom (integralAll_seedAt h t)).2

/-- The projection `p : A_{|s|} → X_{|s|}` of a seed with integer exchange numbers: the
morphism of positive spaces over the identity of the coordinate groupoid whose chart at each seed
`t` of the class is `p_t^* X_a = ∏_b A_b^(ε_ab)`. -/
def ensembleMap (s : LatticeSeed I Λ) (h : IntegralAll s) :
    (aPositiveSpace s).Hom (xPositiveSpace s) :=
  ⟨𝟭 _, ensembleNatTrans s h⟩

end ClusterEnsemble.LatticeSeed
