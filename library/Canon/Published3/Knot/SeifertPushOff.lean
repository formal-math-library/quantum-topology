import Canon.Knot.SeifertMatrix

/-!
# The push-off homomorphisms of a Seifert surface

Let `F` be a Seifert surface of an oriented link in `ℝ³`, with positive unit normal field `ν`.
Moving every point of `F` a little along `ν`, or against it, carries `F` into its complement.  The
two maps `F → ℝ³ ∖ F` induce two homomorphisms `H₁(F) → H₁(ℝ³ ∖ F)` of first homology groups.  The
Seifert form of `F` pairs a class `a` with a class `b` by linking `a` with the image of `b`.

## Main definitions

* `Published3.IsPushOffLength F ν ε`: the points of `F` leave `F` when they move along `ν` by `ε`.
* `Published3.seifertPushOff`: the map `x ↦ x + ε ν(x)` from `F` to its complement.
* `Published3.seifertPushOffHom`: the homomorphism that it induces on the first homology.

The first homology of a path connected space is its abelianised fundamental group, as in
`Knot.IsSeifertMatrix`.
-/

namespace Published3

open scoped Manifold

/-- The number `ε` is a **push-off length** for the set `F` in `ℝ³` and the vector field `ν`: when a
point `x` of `F` moves straight from `x` to `x + ε ν(x)`, it does not meet `F` after it has
started.  The number may be negative; then the points move against the field. -/
def IsPushOffLength (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : Prop :=
  ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ F, x + (s * ε) • ν x ∉ F

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {ε : ℝ}

/-- The **push-off** of a Seifert surface `F` of the link `L`: the map from `F` to its complement
that moves every point by `ε` along the positive unit normal field `ν` of `F`. -/
noncomputable def seifertPushOff (hF : Knot.IsSeifertMatrix.IsOrientedSurface L F ν)
    (hε : IsPushOffLength F ν ε) : C(F, ↥Fᶜ) where
  toFun x := ⟨x + ε • ν x, by simpa using hε 1 ⟨one_pos, le_rfl⟩ x x.2⟩
  continuous_toFun := by
    have hν : Continuous ν := hF.2.2.2.1.continuous
    fun_prop

/-- The **push-off homomorphism** `H₁(F) → H₁(ℝ³ ∖ F)` of a Seifert surface `F` of the link `L`: the
homomorphism of first homology groups induced by the map that moves every point of `F` by `ε` along
the positive unit normal field `ν` of `F`.  The number `ε` is so small that the surface does not
return to itself on the way.  For positive `ε` it is the homomorphism `i₊` of the positive side of
the surface, for negative `ε` the homomorphism `i₋` of its negative side.

See more: cimasoni-studying-multivariable-alexander p.5, friedl-powell-calculation-blanchfield-pairings p.13
Convention: the link lies in `ℝ³`; first homology groups are abelianised fundamental groups, that of the complement at the pushed base point, so for a closed surface it is the homology of one side. -/
noncomputable def seifertPushOffHom (hF : Knot.IsSeifertMatrix.IsOrientedSurface L F ν)
    (hε : IsPushOffLength F ν ε) (x : F) :
    Additive (Abelianization (FundamentalGroup F x)) →+
      Additive (Abelianization (FundamentalGroup ↥Fᶜ (seifertPushOff hF hε x))) :=
  (Abelianization.map (FundamentalGroup.map (seifertPushOff hF hε) x)).toAdditive

end Published3
