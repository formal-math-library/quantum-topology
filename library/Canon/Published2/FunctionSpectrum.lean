import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence

/-!
# Function spectra

Let `F` be a spectrum of pointed simplicial sets and `L` a simplicial set.  The maps from `L` to the
levels of `F` form again a spectrum, the function spectrum `F^L`.  Its evaluation at a vertex of `L`
and the map from `F` to it are in `Canon.Published2.FunctionSpectrum.Evaluation`.

## Main definitions

* `Published2.functionSpectrum F L`: the function spectrum `F^L`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace Published2

/-- The *function spectrum* `F^L` of a spectrum `F` of pointed simplicial sets and a simplicial set
`L`, the cotensor of `F` by `L`.  Its level `n` is the simplicial set `(F_n)^L` of the maps from `L`
to `F_n`, based at the constant map to the base point.  Its structure map applies the structure map
of `F` pointwise: it sends a map `g` and a coordinate `t` of the circle to the map `l ↦ σ (g l, t)`.

See more: standard textbooks
Convention: `L` has no base point; `F^L` is the spectrum of the pointed maps from `L` with a base point added. -/
noncomputable def functionSpectrum (F : SSet.Spectrum.{u}) (L : SSet.{u}) : SSet.Spectrum.{u} where
  X n := (ihom L).obj (F.X n)
  base n := MonoidalClosed.curry (toUnit _ ≫ F.base n)
  σ n := MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app (F.X n) ▷ Δ[1]) ≫ F.σ n)
  σ_base n := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, comp_whiskerRight_assoc, F.σ_base,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ F.base (n + 1)) (toUnit_unique _ _)
  σ_boundary n := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    refine (congrArg ((α_ _ _ _).inv ≫ (ihom.ev L).app (F.X n) ▷ _ ≫ ·) (F.σ_boundary n)).trans ?_
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ F.base (n + 1)) (toUnit_unique _ _)

end Published2
