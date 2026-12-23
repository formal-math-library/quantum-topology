import Canon.Bordism.Higher.TangentialType
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.PicardFactor
import Canon.StandardForms.AnySize.TorusValues

/-!
# Invertible theories have invertible torus values, for targets of any size

For `d = 1 + k ≥ 2`, an invertible once-extended field theory of dimension `d` with a tangential
structure has invertible values at the `k`-dimensional tori (Schommer-Pries).  The target may lie in
any universe, to which the structured bordisms, which are small, are lifted.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **Invertible once-extended field theories have invertible torus values, for targets of any
size** (Schommer-Pries, the easy direction of torus detection).  Let `d = 1 + k ≥ 2`, let `ξ` be a
type of tangential structure of rank `d`, let `C` be a symmetric monoidal higher category of
category number two, of whatever universe, and let `Z` be a once-extended field theory: a symmetric
monoidal functor to `C` from the lifted bordisms of dimension `d` with `ξ`-structures, cut along two
directions.  If `Z` factors, up to equivalence, through the maximal Picard subgroupoid of `C`, then
at every 1-morphism that is the torus of dimension `k` with some structure its value is an
invertible 1-morphism.

Catalogue: qt-thm-w-std-anysize-torus-values-of-invertible

See more: schommer-pries-tori-detect-invertibility p.28
Convention: C is a symmetric monoidal complete 2-fold Segal space, the source's (∞,2)-category, in any universe, to which the small bordisms are lifted; a symmetric monoidal bicategory is the case of discrete 2-morphism spaces; the uncompleted bordisms have the same functors to C as their completion. -/
theorem torus_values_of_invertible {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E
      (1 + k) (1 + 1))) C).Obj)
    (hZ : symmMonoidalFun.FactorsThroughPicard Z) :
    HasInvertibleTorusValues hC Z :=
  sorry

end StandardForms.AnySize
