/-
Tests for compressible surfaces.
-/
import Canon.Published2.ThreeManifold.Compressible
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Models.StandardSurfaces
import Canon.Manifold3.WeakReducibility
import Canon.Lemmas.Manifold3.AnnulusCollar
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.TopManifold.ProdCircle

/-!
# Tests for `Published2.ThreeManifold.IsCompressible`

Examples.  The torus `{|z| = 1}` of the open solid torus `ℂ × S¹` is compressed by the meridian
disc; the annulus `{|z| = 1}` of the slab `ℂ × [0, 1]`, a properly embedded surface with boundary,
is compressed by a disc that lies in the boundary of the slab.

Non-examples.  A plane in space, a sphere slice of `S¹ × S²`, a torus slice of the 3-torus and a
meridian disc of the solid torus are not compressible.  The unit circle of `ℂ × S¹` bounds a disc
that meets it nowhere else, and bounds no disc in itself, but it is no surface; and two concentric
tori are not connected.

Properties.  For a connected properly embedded surface, compressible is the failure of the loop
condition in `Manifold3.IsIncompressible`; if the surface is no sphere, projective plane or disc,
it is incompressible exactly when it is not compressible, as in the source.  A smooth compressing
disc in the sense of `Manifold3.IsCompressingDisc` makes a surface compressible.  The notion is
invariant under homeomorphisms.
-/

namespace Published2.ThreeManifold

namespace CompressibleSanity

open Set Topology unitInterval

section Properties

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- For a connected properly embedded surface of a 3-manifold, compressible is the failure of the
loop condition in the official notion of an incompressible surface. -/
theorem isCompressible_iff_not_isLoopIncompressible {F : Set M}
    (hM : TopManifold.IsTopologicalManifold 3 M) (hF : TopManifold.IsProperSubmanifold 3 2 F)
    (hc : IsConnected F) : IsCompressible F ↔ ¬ Manifold3.IsLoopIncompressible F := by
  have key : ∀ d : Metric.closedBall (0 : ℂ) 1 → M,
      d ⁻¹' F = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} →
      (Subtype.val ⁻¹' range d : Set F) =
        Subtype.val ⁻¹' (d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by
    intro d hd
    ext x
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [← hd, mem_preimage, hz]; exact x.2, hz⟩
    · rintro ⟨z, -, hz⟩
      exact ⟨z, hz⟩
  constructor
  · rintro ⟨-, -, -, d, hd, hdF, hb⟩ h
    exact hb (key d hdF ▸ h d hd hdF)
  · intro h
    simp only [Manifold3.IsLoopIncompressible, not_forall] at h
    obtain ⟨d, hd, hdF, hb⟩ := h
    exact ⟨hM, hF, hc, d, hd, hdF, fun h => hb (key d hdF ▸ h)⟩

/-- The companion definition of the source: let `F` be a connected properly embedded surface of a
3-manifold that is neither a 2-sphere, nor a projective plane, nor a disc.  Then `F` is
incompressible exactly when it is not compressible. -/
theorem isIncompressible_iff_not_isCompressible {F : Set M}
    (hM : TopManifold.IsTopologicalManifold 3 M) (hF : TopManifold.IsProperSubmanifold 3 2 F)
    (hc : IsConnected F) (hs : IsEmpty (F ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hp : ¬ Surface.IsProjectivePlane F) (hd : IsEmpty (F ≃ₜ Metric.closedBall (0 : ℂ) 1)) :
    Manifold3.IsIncompressible F ↔ ¬ IsCompressible F := by
  rw [isCompressible_iff_not_isLoopIncompressible hM hF hc, not_not,
    Manifold3.isIncompressible_iff_of_isConnected hc]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨Manifold3.IsSurfaceIn.of_isProperSubmanifold hM hF,
    fun ⟨e⟩ => hs.false e, hp, fun ⟨⟨e⟩, _⟩ => hd.false e, h⟩⟩

/-- A homeomorphism carries compressible surfaces to compressible surfaces. -/
theorem isCompressible_image_homeomorph (e : M ≃ₜ N) {F : Set M} (hF : IsCompressible F) :
    IsCompressible (e '' F) := by
  have hN : TopManifold.IsTopologicalManifold 3 N := hF.1.of_homeomorph e
  have hF' := hF.2.1.image_homeomorph e
  have hc := hF.2.2.1.image e e.continuous.continuousOn
  refine (isCompressible_iff_not_isLoopIncompressible hN hF' hc).2 fun h => ?_
  have h' := Manifold3.Transport.isLoopIncompressible_image e.symm h
  rw [← image_comp, e.symm_comp_self, image_id] at h'
  exact (isCompressible_iff_not_isLoopIncompressible hF.1 hF.2.1 hF.2.2.1).1 hF h'

/-- A smooth compressing disc, in the sense of `Manifold3.IsCompressingDisc`, of a closed connected
smooth surface in a smooth 3-manifold makes the surface compressible. -/
theorem isCompressible_of_isCompressingDisc [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    [SecondCountableTopology M] {S D : Set M} (hS : Manifold3.IsSmoothSurface S)
    (hcl : IsClosed S) (hc : IsConnected S) (hD : Manifold3.IsCompressingDisc S D) :
    IsCompressible S := by
  obtain ⟨⟨f, ⟨U, -, hU, hf⟩, hinj, -, rfl, hDS⟩, hb⟩ := hD
  refine ⟨TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart fun x =>
    ⟨chartAt _ x, mem_chart_source _ x⟩, ⟨by norm_num, hcl, fun x hx => Or.inl ?_⟩, hc,
    fun z => f z, ?_, ?_, ?_⟩
  · obtain ⟨Φ, hxΦ, hΦ⟩ := hS x hx
    exact ⟨Φ.toOpenPartialHomeomorph, hxΦ, hΦ⟩
  · have hcont : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => f z :=
      continuousOn_iff_continuous_domRestrict.1 (hf.continuousOn.mono hU)
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact (hcont.isClosedEmbedding fun z w h => Subtype.ext (hinj z.2 w.2 h)).isEmbedding
  · ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ : f z ∈ f '' Metric.sphere (0 : ℂ) 1 :=
        hDS ▸ ⟨mem_image_of_mem f z.2, hz⟩
      rw [mem_ofPred_eq, ← hinj (Metric.sphere_subset_closedBall hw) z.2 hwz]
      exact mem_sphere_zero_iff_norm.1 hw
    · intro hz
      have : f z ∈ f '' Metric.closedBall (0 : ℂ) 1 ∩ S :=
        hDS ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hz)
      exact this.2
  · have : range (fun z : Metric.closedBall (0 : ℂ) 1 => f z) = f '' Metric.closedBall (0 : ℂ) 1 := by
      rw [image_eq_range]
    rwa [this]

/-- An incompressible surface is not compressible. -/
theorem not_isCompressible_of_isIncompressible {F : Set M} (h : Manifold3.IsIncompressible F) :
    ¬ IsCompressible F := fun hF =>
  (isCompressible_iff_not_isLoopIncompressible hF.1 hF.2.1 hF.2.2.1).1 hF h.isLoopIncompressible

end Properties

section Examples

/-- Example: in the open solid torus `ℂ × S¹` the torus `{|z| = 1}` is compressible. -/
theorem isCompressible_standardTorus : IsCompressible {p : ℂ × Circle | ‖p.1‖ = 1} :=
  (isCompressible_iff_not_isLoopIncompressible TopManifold.isTopologicalManifold_complex_prod_circle
    Manifold3.StandardTorus.isProperSubmanifold Manifold3.StandardTorus.isConnected).2 fun h =>
      Manifold3.StandardTorus.not_isLoopContractible h.isLoopContractible

/-- The annulus `{|z| = 1}` of the slab `ℂ × [0, 1]`. -/
def slabAnnulus : Set (ℂ × I) := {p | ‖p.1‖ = 1}

/-- The annulus `{|z| = 1}` is a connected surface, properly embedded in the slab `ℂ × [0, 1]`. -/
theorem slabAnnulus_isProperSubmanifold :
    TopManifold.IsProperSubmanifold 3 2 slabAnnulus ∧ IsConnected slabAnnulus := by
  let e : (Circle × I) × ℝ ≃ₜ (Circle × ℝ) × I :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c : (Circle × I) × ℝ → ℂ × I :=
    Prod.map (fun p : Circle × ℝ => (Real.exp p.2 : ℂ) * (p.1 : ℂ)) id ∘ e
  have hc : IsOpenEmbedding c :=
    (Manifold3.StandardTorus.isOpenEmbedding_coe_polar.prodMap IsOpenEmbedding.id).comp
      e.isOpenEmbedding
  have hrange : (range fun y : Circle × I => c (y, 0)) = slabAnnulus := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      change ‖(Real.exp 0 : ℂ) * (y.1 : ℂ)‖ = 1
      simp [Circle.norm_coe]
    · intro hp
      refine ⟨(Circle.ofNormOne p.1 hp, p.2), Prod.ext ?_ rfl⟩
      change (Real.exp 0 : ℂ) * p.1 = p.1
      simp
  have hcl : IsClosed slabAnnulus := isClosed_eq (by fun_prop) continuous_const
  refine ⟨?_, ?_⟩
  · rw [← hrange]
    exact Manifold3.isProperSubmanifold_range_annulus hc (hrange ▸ hcl)
  · rw [← hrange]
    exact isConnected_range (hc.continuous.comp (by fun_prop))

/-- Example: the annulus `{|z| = 1}` of the slab `ℂ × [0, 1]` is compressible.  The compression
disc `{|z| ≤ 1} × {0}` lies in the boundary of the slab. -/
theorem isCompressible_slabAnnulus : IsCompressible slabAnnulus := by
  obtain ⟨hF, hc⟩ := slabAnnulus_isProperSubmanifold
  refine ⟨?_, hF, hc, fun z => (z, 0), ?_, rfl, fun hb => ?_⟩
  · exact (TopManifold.isTopologicalManifold_euclideanSpace.of_homeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).prod_one
      TopManifold.isTopologicalManifold_unitInterval
  · exact (isEmbedding_prodMkLeft (0 : I)).comp IsEmbedding.subtypeVal
  · let γ : C(Circle, slabAnnulus) := ⟨fun u => ⟨((u : ℂ), 0), Circle.norm_coe u⟩, by fun_prop⟩
    let angle : C(slabAnnulus, Circle) :=
      ⟨fun p => Circle.ofNormOne p.1.1 p.2, by
        exact Continuous.subtype_mk (by fun_prop) _⟩
    have hγ : IsEmbedding γ := IsEmbedding.of_comp γ.continuous angle.continuous IsEmbedding.id
    obtain ⟨γ', hγ', hr, hn⟩ := hb.isContractibleCurve
    refine Circle.not_nullhomotopic_of_comp_eq_id γ angle (fun _ => rfl)
      (Circle.nullhomotopic_of_range_eq hγ' hγ (hr.trans ?_) hn)
    ext p
    constructor
    · rintro ⟨z, hz⟩
      have h0 : (0 : I) = p.1.2 := congrArg Prod.snd hz
      exact ⟨angle p, Subtype.ext (Prod.ext rfl h0)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨Circle.toClosedBall u, rfl⟩

/-- Non-example: a coordinate plane of `ℝ³` is not compressible. -/
theorem not_isCompressible_coordPlane :
    ¬ IsCompressible (TopManifold.coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) :=
  not_isCompressible_of_isIncompressible Manifold3.CoordPlane.isIncompressible

/-- Non-example: a torus slice of the 3-torus is not compressible. -/
theorem not_isCompressible_threeTorus_slice : ¬ IsCompressible Manifold3.ThreeTorus.slice :=
  not_isCompressible_of_isIncompressible Manifold3.ThreeTorus.isIncompressible_slice

/-- Non-example: a meridian disc of the solid torus is not compressible. -/
theorem not_isCompressible_meridianDisc :
    ¬ IsCompressible (range Manifold3.SolidTorus.meridianDisc) :=
  not_isCompressible_of_isIncompressible Manifold3.SolidTorus.isIncompressible_range_meridianDisc

/-- Non-example: a sphere slice of `S¹ × S²` is not compressible, although it is not
incompressible either. -/
theorem not_isCompressible_circleSphere_slice :
    ¬ IsCompressible Manifold3.CircleSphere.slice ∧
      ¬ Manifold3.IsIncompressible Manifold3.CircleSphere.slice :=
  ⟨fun hF => (isCompressible_iff_not_isLoopIncompressible hF.1 hF.2.1 hF.2.2.1).1 hF
    Manifold3.CircleSphere.isLoopIncompressible_slice,
    Manifold3.CircleSphere.not_isIncompressible_slice⟩

/-- Non-example: the circle `{|z| = 1} × {1}` of the open solid torus `ℂ × S¹`.  The disc
`{|z| ≤ 1} × {1}` meets it exactly in its boundary circle, which bounds no disc in the circle, but
the circle is not a surface. -/
theorem not_isCompressible_circle : ¬ IsCompressible {p : ℂ × Circle | ‖p.1‖ = 1 ∧ p.2 = 1} := by
  intro h
  let e : {p : ℂ × Circle | ‖p.1‖ = 1 ∧ p.2 = 1} ≃ₜ Circle :=
    { toFun := fun p => Circle.ofNormOne p.1.1 p.2.1
      invFun := fun u => ⟨(u, 1), Circle.norm_coe u, rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.symm)
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  exact TopManifold.not_isTopologicalManifold_two_circle
    ((h.2.1.isTopologicalManifold h.1).of_homeomorph e)

/-- Non-example: two concentric tori, each of which is compressible, are not a compressible
surface, since they are not connected. -/
theorem not_isCompressible_concentricTori :
    ¬ IsCompressible {p : ℂ × Circle | ‖p.1‖ = 1 ∨ ‖p.1‖ = 2} := by
  intro h
  have hc := h.2.2.1.isPreconnected.image (fun p : ℂ × Circle => ‖p.1‖) (by fun_prop)
  have h1 : (1 : ℝ) ∈ (fun p : ℂ × Circle => ‖p.1‖) '' {p | ‖p.1‖ = 1 ∨ ‖p.1‖ = 2} :=
    ⟨(1, 1), Or.inl (by simp), by simp⟩
  have h2 : (2 : ℝ) ∈ (fun p : ℂ × Circle => ‖p.1‖) '' {p | ‖p.1‖ = 1 ∨ ‖p.1‖ = 2} :=
    ⟨(2, 1), Or.inr (by simp), by simp⟩
  obtain ⟨p, hp, hp'⟩ := hc.ordConnected.out h1 h2 (⟨by norm_num, by norm_num⟩ :
    (3 / 2 : ℝ) ∈ Icc (1 : ℝ) 2)
  have hp'' : ‖p.1‖ = 3 / 2 := hp'
  rcases hp with hp | hp <;> rw [hp] at hp'' <;> norm_num at hp''

end Examples

end CompressibleSanity

end Published2.ThreeManifold
