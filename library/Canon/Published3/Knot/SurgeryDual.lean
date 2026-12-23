/-
Knots that are dual to each other under surgery with a coefficient 1/n.
-/
import Canon.Lemmas.Links3.Knot.SurgeryDual
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The dual knot of a surgery

Surgery on a knot `K` removes a tubular neighbourhood of `K` and glues in a solid torus.  The core
`K'` of the new solid torus is the dual knot.  The two knots have the same exterior, and surgery on
`K'` gives the old manifold back.

For the coefficient `1/n` the two knots have the same longitude `λ`, and the meridian of `K'` is
`μ + n λ`, with `μ` the meridian of `K`.

## Main definitions

* `Published3.SurgeryDual oY oY' n T T'`: the knot of the tube `T'` is the dual of the knot of the
  tube `T` under the surgery with coefficient `1/n`.
* `Published3.SurgeryDual.symm`: the inverse surgery, with coefficient `-1/n`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']

/-- The knot `K'` of the oriented 3-manifold `Y'` is the **surgery dual** of the knot `K` of the
oriented 3-manifold `Y`, for the surgery with coefficient `1/n`: an orientation-preserving
diffeomorphism identifies the complements of the two knots, so that the longitudes coincide and the
meridian of `K'` runs once along the meridian and `n` times along the longitude of `K`.

See more: gainullin-knots-complements p.15
Convention: meridian and longitude are the coordinate curves of the orientation-preserving tubes `T`, `T'`; the longitude is the preferred one if `T` is zero-framed; the identification respects all coordinates of the tubes, not only these curves; a surgery on `S³` that gives `S³` is the case `Y = Y' = S³`. -/
structure SurgeryDual (oY : Manifold.Orientation (𝓡 3) Y) (oY' : Manifold.Orientation (𝓡 3) Y')
    (n : ℤ) {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K) {K' : Knot.Link (𝓡 3) Y' 1}
    (T' : Knot.Tube K') where
  /-- The identification of the two complements. -/
  toDiffeomorph : K.complement ≃ₘ⟮𝓡 3, 𝓡 3⟯ K'.complement
  preserves : (oY.restrictOpens K.complement).Preserves (oY'.restrictOpens K'.complement)
    toDiffeomorph
  /-- The tube of `K` preserves orientation, which fixes the sign of the coefficient. -/
  tube_preserves : T.PreservesOrientation oY
  /-- On the torus of radius `exp u` about the knots, the point of `K'` with the angles `t` and `θ`
  is the point of `K` with the angles `t + n θ` and `θ`. -/
  apply_tube (x : K.complement) (t u θ : ℝ) :
    (x : Y) = T 0 (t + n * θ, Complex.exp (u + θ * Complex.I)) →
      (toDiffeomorph x : Y') = T' 0 (t, Complex.exp (u + θ * Complex.I))

namespace SurgeryDual

variable {oY : Manifold.Orientation (𝓡 3) Y} {oY' : Manifold.Orientation (𝓡 3) Y'} {n : ℤ}
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {K' : Knot.Link (𝓡 3) Y' 1} {T' : Knot.Tube K'}

/-- The **inverse surgery**: the knot `K` is the surgery dual of `K'` for the coefficient `-1/n`.

See more: gainullin-knots-complements p.15
Convention: the source's equation `μ = m + k l` for the meridian of `K'` is solved for the meridian `m` of `K`; its `k` is the number `n`. -/
noncomputable def symm (D : SurgeryDual oY oY' n T T') : SurgeryDual oY' oY (-n) T' T where
  toDiffeomorph := D.toDiffeomorph.symm
  preserves := D.preserves.diffeomorph_symm
  tube_preserves := preservesOrientation_of_diffeomorph D.toDiffeomorph D.preserves D.apply_tube
    D.tube_preserves
  apply_tube x t u θ h := by
    let y : K.complement :=
      ⟨_, T.mem_complement 0 t (Complex.exp_ne_zero (u + θ * Complex.I))⟩
    have h1 : D.toDiffeomorph y = x :=
      Subtype.ext ((D.apply_tube y _ u θ (by simp [y])).trans h.symm)
    rw [← h1, D.toDiffeomorph.symm_apply_apply]

end SurgeryDual

end Published3
