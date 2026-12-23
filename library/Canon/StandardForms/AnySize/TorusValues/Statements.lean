import Canon.Bordism.Higher.Spherophilic
import Canon.Bordism.Higher.TangentialType
import Canon.HigherCat.GammaComplete
import Canon.StandardForms.AnySize.TorusValues

/-!
# Invertible torus values imply invertibility, for targets of any size

For `d = 1 + k ≥ 3`, and for `d = 2` with a spherophilic tangential structure, a once-extended
field theory of dimension `d` with a tangential structure whose values at the `k`-dimensional tori
are invertible is invertible (Schommer-Pries).  The target may lie in any universe, to which the
structured bordisms, which are small, are lifted.
-/

universe w

open CategoryTheory Bundle HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **An invertible torus value implies invertibility, for targets of any size** (Schommer-Pries).
Let `d = 1 + k ≥ 2`, let `ξ` be a type of tangential structure of rank `d`, spherophilic if
`d = 2`, and `Z` a once-extended field theory on the lifted bordisms with `ξ`-structures with values
in a symmetric monoidal higher category `C` of category number two, of whatever universe.  If the
value of `Z` at every 1-morphism that is the torus of dimension `k` with some structure is
invertible, then `Z` is invertible: its values at all objects are invertible objects and its values
at all 1- and 2-morphisms are invertible morphisms.

Catalogue: qt-thm-w-std-anysize-invertible-of-torus-values

See more: schommer-pries-invertible-tft p.8
Convention: at d = 2, X is spherophilic, as the author's paper on tori assumes; the wider claim, without that condition, fails as we read it. For d ≥ 3, X is arbitrary. C is a symmetric monoidal complete 2-fold Segal space in any universe, to which the small bordisms are lifted, not completed (same functors into C). -/
theorem invertible_of_torus_values {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    (hd : 2 ≤ k ∨ IsSpherophilic (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E
      (1 + k) (1 + 1))) C).Obj)
    (hZ : HasInvertibleTorusValues hC Z) :
    symmMonoidalFun.IsInvertibleTheory Z :=
  sorry

end StandardForms.AnySize
