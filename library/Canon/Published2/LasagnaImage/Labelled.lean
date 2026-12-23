import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Links2.LasagnaImage.Inverse

/-!
# Images of labelled lasagna fillings under diffeomorphisms

The balls of a lasagna filling are parametrised, so that a diffeomorphism moves the balls and the
surface and leaves the labels as they are.

## Main definitions

* `Published2.LasagnaImage.labelledFilling Φ hΦ hbd F`: the image of the labelled filling `F` under
  the diffeomorphism `Φ`.
* `Published2.LasagnaImage.labelledFillingEquiv`: the bijection between the labelled fillings of two
  diffeomorphic manifolds.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.LasagnaImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}
  {bd : Lasagna.OrientedFramedLink I W} {bd' : Lasagna.OrientedFramedLink I' W'}
  {R : Type*} [CommRing R] {N : ℕ} {A : Lasagna.Theory R N}

/-- A lasagna filling without labels as a skein. -/
private def toSkein {ι : Type} [Finite ι] {L : ι → Lasagna.SphereLink}
    (F : Lasagna.Filling o bd L) : Skein o bd L :=
  ⟨F.ball, F.surface, F.disjoint', F.inter_image', F.crosses', F.inter_boundary',
    F.crosses_boundary', F.framing_boundary', F.boundary_eq'⟩

/-- A skein as a lasagna filling without labels. -/
private def ofSkein {ι : Type} [Finite ι] {L : ι → Lasagna.SphereLink}
    (F : Skein o bd L) : Lasagna.Filling o bd L :=
  ⟨F.ball, F.surface, F.disjoint', F.inter_image', F.crosses', F.inter_boundary',
    F.crosses_boundary', F.framing_boundary', F.boundary_eq', ()⟩

/-- The image of a labelled lasagna filling of `W` under an orientation-preserving diffeomorphism
`Φ` from `W` to `W'` that carries the link `bd` in the boundary of `W` to the link `bd'`: the image
of the filling, with the same links on the input spheres and the same labels.

See more: mww-invariants-4-manifolds p.30
Convention: the balls are parametrised and the parametrisations move with them, so nothing is applied to the labels. -/
def labelledFilling (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (hΦ : o.Preserves o' Φ) (hbd : bd.IsMappedTo Φ bd')
    (F : Lasagna.LabelledFilling A o bd) : Lasagna.LabelledFilling A o' bd' where
  numBalls := F.numBalls
  link := F.link
  filling := ofSkein (filling Φ hΦ hbd (toSkein F.filling))
  labelDegree := F.labelDegree
  label := F.label

/-- The bijection between the labelled lasagna fillings of `W` with the link `bd` in the boundary
and those of `W'` with the link `bd'` given by an orientation-preserving diffeomorphism `Φ` from `W`
to `W'` that carries `bd` to `bd'`: every filling goes to its image, and the inverse is given by the
inverse of `Φ`.

See more: mww-invariants-4-manifolds p.30 -/
def labelledFillingEquiv (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (hΦ : o.Preserves o' Φ) (hbd : bd.IsMappedTo Φ bd') :
    Lasagna.LabelledFilling A o bd ≃ Lasagna.LabelledFilling A o' bd' where
  toFun := labelledFilling Φ hΦ hbd
  invFun := labelledFilling Φ.symm (preserves_symm hΦ) (isMappedTo_symm hbd)
  left_inv F := congrArg (fun G : Skein o bd F.link =>
    (⟨F.numBalls, F.link, ofSkein G, F.labelDegree, F.label⟩ :
    Lasagna.LabelledFilling A o bd)) (filling_symm_filling hΦ hbd (toSkein F.filling))
  right_inv F := congrArg (fun G : Skein o' bd' F.link =>
    (⟨F.numBalls, F.link, ofSkein G, F.labelDegree, F.label⟩ :
    Lasagna.LabelledFilling A o' bd')) (filling_symm_filling (preserves_symm hΦ) (isMappedTo_symm hbd)
      (toSkein F.filling))

end Published2.LasagnaImage
