/-
The skein algebra of the lens space `L(2, 1)`: proof.
-/
import Canon.Skein.LensSpaceKBSM.Statements
import Canon.Lemmas.Skein.ProjectiveSpace.Assembly
import Canon.Lemmas.Skein.ProjectiveSpace.Cover
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The skein algebra of the lens space `L(2, 1)`: proof

The lens space `L(2, 1)` is real projective three-space, the quotient `Skein.RP3.Space` of the
unit sphere of `ℝ⁴ = ℂ²` by the antipodal map.  It is the union of the solid tori `|w| ≤ |z|` and
`|z| ≤ |w|`, glued along a torus.

* Spanning.  Every framed link can be moved off the two core circles, so the skein algebra of
  the torus maps onto the skein module.  The meridians of the two solid tori bound discs, and the
  curves which cross them once are longitudes with a twist of the framing; these relations
  reduce the skein algebra of the torus to the algebraic model of Frohman and Gelca, in which the
  module is spanned by `1` and the core `α` and `α² = A³ (A + A⁻¹) (A² + A⁻²)`.
* Independence.  Projective space without a point is a line bundle over the projective plane,
  with the plane `x₃ = 0` as a section; by the basis theorem for such fibred maps the empty link
  and the core are linearly independent, and removing a point does not change the skein module.

The algebra is the quotient `R[α] / (α² - A³ (A + A⁻¹) (A² + A⁻²))`, with its product carried to
the skein module along the resulting linear isomorphism.
-/

open scoped Manifold ContDiff

universe u

namespace Skein

/-- **The skein algebra of the lens space `L(2, 1)`** (Theorem IX.9.3 of Przytycki's *Skein
modules*): the Kauffman bracket skein module of real projective three-space is an algebra
isomorphic to `R[α] / (α² - A³ (A + A⁻¹) (A² + A⁻²))`, the class of the empty link being the unit
and `α` the class of a framed core of a solid torus of a Heegaard splitting of genus one.

Route: the source states the theorem without proof and cites no result for it, so the whole
argument is a departure.  The manifold is carried to the quotient `Skein.RP3.Space` of the sphere
by the antipodal map by a diffeomorphism (`Skein.RP3.exists_diffeomorph_of_cover`), which
transports the computation (`Skein.RP3.conclusion_of_diffeomorph`); the second orientation is
reached by a reflection (`Skein.RP3.exists_reflection`, `Skein.RP3.conclusion_space`).
Spanning and the relation: framed links are moved off the cores of the two solid tori
(`Skein.RP3.surjective_map_torusChart`), the meridian of each solid torus bounds a disc
(`Skein.RP3.map_torusChart_mul_meridian`, `Skein.RP3.map_torusChart_meridian_mul`) and the curve
crossing it once is a longitude with one twist of the framing
(`Skein.RP3.map_torusChart_mul_diagonal`, from `Skein.RP3.mk_link_helix_one`, and
`Skein.RP3.map_torusChart_diagonal_mul`), so the algebraic model of Frohman and Gelca for a
lens space surjects onto the skein module (`Skein.RP3.exists_lensSkein_surjection`); in the
model the module is spanned by `1` and the core (`Skein.projective_span_corePow`) and the
square of the core is `A³ (A + A⁻¹) (A² + A⁻²)` (`Skein.projective_corePow_two`), the powers of
the core being its parallel cables (`Skein.RP3.map_torusChart_longitude_pow`).  Independence:
the space without a point is fibred over the projective plane with a section
(`Skein.RP3.isFibred_proj`, `Skein.RP3.isSectioned_proj_sect`), so the basis theorem for fibred
maps (`Skein.Fibred.exists_basis_mk_of_isSectioned`) separates the empty link from the core
(`Skein.RP3.linearIndependent_mk_empty_coreLink_of`), and removing a point does not change the
skein module (`Skein.RP3.bijective_map_val_punctured`).  The algebra structure is that of the
quotient of the polynomial ring, carried along the linear isomorphism
(`Skein.RP3.exists_algEquiv_of_conclusion`). -/
theorem skeinModule_lensSpace_two_one_algebra_proved
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (hM : Manifold3.IsRealProjectiveSpace I M) (R : Type u) [CommRing R] (A : Rˣ) :
    ∃ (V : Type u) (_ : Ring V) (_ : Algebra R V) (e : SkeinModule o R A ≃ₗ[R] V),
      e (SkeinModule.mk o R A ∅) = 1 ∧
      ∃ φ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C
            ((A : R) ^ 3 * ((A : R) + ((A⁻¹ : Rˣ) : R)) *
              ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))) ≃ₐ[R] V,
        ∃ (V₁ V₂ c : Set M) (K K₂ : FramedLink I M),
          Manifold3.IsHeegaardSplitting 1 V₁ V₂ ∧ Manifold3.IsSolidTorusCore V₁ c ∧
          K.IsFramingOf c ∧ K₂.IsCableOf 2 K ∧
          φ (AdjoinRoot.root _) = e (SkeinModule.mk o R A K) ∧
          φ (AdjoinRoot.root _ ^ 2) = e (SkeinModule.mk o R A K₂) := by
  obtain ⟨π, hπ, hsurj, hfib⟩ := hM
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  have : ConnectedSpace M := hsurj.connectedSpace hπ.contMDiff.continuous
  obtain ⟨Ψ, -⟩ := RP3.exists_diffeomorph_of_cover π hπ hfib
  obtain ⟨hH, hc, hcon⟩ := RP3.conclusion_of_diffeomorph o Ψ R A
    RP3.isHeegaardSplitting_solidA_solidB RP3.isSolidTorusCore_coreA
    (fun o' => RP3.conclusion_space R A o')
  exact RP3.exists_algEquiv_of_conclusion o hH hc R A hcon

end Skein
