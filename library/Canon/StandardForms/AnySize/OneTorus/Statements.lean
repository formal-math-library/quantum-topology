import Canon.Bordism.Higher.TangentialType
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.PicardFactor
import Canon.StandardForms.AnySize.OneTorus

/-!
# One torus for each component detects invertibility, for targets of any size

A once-extended field theory of dimension at least 3, with a target in any universe, is invertible
if for each component of the space of the tangential structure its value at one framed torus is
invertible.
-/

universe w

open CategoryTheory HigherBord HigherCat CobordismLurie

namespace StandardForms.AnySize

/-- **One torus for each component detects invertibility** (Schommer-Pries), **for targets of any
size**.  Let `d = 1 + (k + 1) ≥ 3`, let `ξ` be any type of tangential structure of rank `d`, and let
`C` be a symmetric monoidal higher category of category number two, of whatever universe.  Let `Z`
be a once-extended field theory with values in `C`: a symmetric monoidal functor to `C` from the
bordisms of dimension `d` with `ξ`-structures, cut along two directions and lifted to the universe
of `C`.  Suppose that for each component `[x]` of the space of `ξ` the value of `Z` at the torus
`(T^(d-1), x_*(θ₊₁ × θ_Lie))` is invertible.  Then `Z` is invertible: it factors, up to equivalence,
through the maximal Picard subgroupoid of `C`.

Catalogue: qt-thm-w-std-anysize-one-torus-detects

See more: schommer-pries-tori-detect-invertibility p.28
See more: schommer-pries-tori-detect-invertibility p.3
Convention: C is a symmetric monoidal complete 2-fold Segal space, as in the source's strongest form, a symmetric monoidal bicategory being the case of discrete 2-morphism spaces; the uncompleted bordisms have the same functors to C as their completion; small bordisms lifted to the universe of C. -/
theorem one_torus_detects {k : ℕ} (hk : 1 ≤ k) (ξ : TangentialType (1 + (k + 1)))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + (k + 1))))
      ξ.bundle.E (1 + (k + 1)) (1 + 1))) C).Obj)
    (hZ : HasInvertibleFramedTorusValues Z) :
    symmMonoidalFun.IsInvertibleTheory Z ∧ symmMonoidalFun.FactorsThroughPicard Z :=
  sorry

end StandardForms.AnySize
