/-
Conjugation of mapping classes by a homeomorphism of surfaces.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Surface.DiffeoTransport
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Conjugation of mapping classes by a homeomorphism

An orientation-preserving homeomorphism of closed oriented surfaces conjugates the mapping
classes of the one to those of the other, and closed oriented surfaces of one genus are
diffeomorphic by such a map.

## Main definitions

* `Surface.homeoModEquiv`: conjugation of mapping classes by a homeomorphism.

## Main results

* `Surface.ClosedOriented.exists_diffeomorph_preserves`: closed oriented surfaces of one genus
  are diffeomorphic, preserving orientation.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S']
  {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {g : ℕ}

omit [T2Space S] [T2Space S'] in
/-- Conjugates by a homeomorphism preserving orientation preserve orientation. -/
theorem conjHomeo_mem_homeoGroup {h : S ≃ₜ S'} (hh : o.HomeomorphPreserves o' h) {f : S' ≃ₜ S'}
    (hf : f ∈ homeoGroup o' (∅ : Set S')) : conjHomeo h f ∈ homeoGroup o (∅ : Set S) :=
  mem_homeoGroup_empty
    ((hh.trans_of_isInteriorPoint hf.1 fun _ _ => BoundarylessManifold.isInteriorPoint)
      |>.trans_of_isInteriorPoint
        (hh.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
        fun _ _ => BoundarylessManifold.isInteriorPoint)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] in
/-- Conjugating by `h` undoes conjugating by its inverse. -/
theorem conjHomeo_conjHomeo_symm (h : S ≃ₜ S') (f : S ≃ₜ S) :
    conjHomeo h (conjHomeo h.symm f) = f :=
  Homeomorph.ext fun z => by simp [conjHomeo_apply]

/-- Conjugation by a homeomorphism preserving orientation, between the groups of
homeomorphisms. -/
def homeoGroupEquiv {h : S ≃ₜ S'} (hh : o.HomeomorphPreserves o' h) :
    homeoGroup o (∅ : Set S) ≃* homeoGroup o' (∅ : Set S') where
  toFun f := ⟨conjHomeo h.symm f, conjHomeo_mem_homeoGroup
    (hh.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint) f.2⟩
  invFun f := ⟨conjHomeo h f, conjHomeo_mem_homeoGroup hh f.2⟩
  left_inv f := Subtype.ext (conjHomeo_conjHomeo_symm h f)
  right_inv f := Subtype.ext (conjHomeo_conjHomeo_symm h.symm f)
  map_mul' f f' := Subtype.ext (map_mul (conjHomeo h.symm) f.1 f'.1)

omit [T2Space S] [T2Space S'] in
/-- The value of a conjugate. -/
theorem homeoGroupEquiv_apply {h : S ≃ₜ S'} (hh : o.HomeomorphPreserves o' h)
    (f : homeoGroup o (∅ : Set S)) (z : S') :
    (homeoGroupEquiv hh f : S' ≃ₜ S') z = h ((f : S ≃ₜ S) (h.symm z)) :=
  rfl

omit [T2Space S] [T2Space S'] in
/-- An isotopy to the identity stays one after conjugation. -/
theorem conjHomeo_isotopicThrough {h : S ≃ₜ S'} (hh : o.HomeomorphPreserves o' h) {f : S' ≃ₜ S'}
    (hf : Homeomorph.IsotopicThrough (homeoGroup o' (∅ : Set S')) f 1) :
    Homeomorph.IsotopicThrough (homeoGroup o (∅ : Set S)) (conjHomeo h f) 1 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => h.symm (F (p.1, h p.2)), by fun_prop⟩,
    fun z => ?_, fun z => ?_, fun t => ?_⟩
  · exact congrArg h.symm (h0 (h z))
  · exact (congrArg h.symm (h1 (h z))).trans (h.symm_apply_apply z)
  · obtain ⟨k, hk, hkF⟩ := hF t
    exact ⟨conjHomeo h k, conjHomeo_mem_homeoGroup hh hk, fun z => congrArg h.symm (hkF (h z))⟩

/-- Conjugation of mapping classes by a homeomorphism preserving orientation. -/
def homeoModEquiv {h : S ≃ₜ S'} (hh : o.HomeomorphPreserves o' h) :
    HomeoMod o (∅ : Set S) ≃* HomeoMod o' (∅ : Set S') :=
  QuotientGroup.congr _ _ (homeoGroupEquiv hh) (by
    have hs := hh.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint
    ext f
    refine Subgroup.mem_map_equiv.trans ?_
    rw [Homeomorph.mem_isotopicToOne, Homeomorph.mem_isotopicToOne]
    refine ⟨fun hf => ?_, fun hf => conjHomeo_isotopicThrough hh hf⟩
    have h' := conjHomeo_isotopicThrough hs hf
    rwa [show conjHomeo h.symm ((homeoGroupEquiv hh).symm f : S ≃ₜ S) = (f : S' ≃ₜ S') from
      conjHomeo_conjHomeo_symm h.symm f] at h')

omit [T2Space S] [T2Space S'] in
/-- Conjugation of a class is the class of the conjugate. -/
theorem homeoModEquiv_mk {h : S ≃ₜ S'} (hh : o.HomeomorphPreserves o' h)
    (f : homeoGroup o (∅ : Set S)) :
    homeoModEquiv hh (QuotientGroup.mk f) = QuotientGroup.mk (homeoGroupEquiv hh f) :=
  rfl

/-- Closed oriented surfaces of one genus are diffeomorphic, preserving orientation. -/
theorem ClosedOriented.exists_diffeomorph_preserves (Sg : ClosedOriented S g)
    (Sg' : ClosedOriented S' g) :
    ∃ D : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S', Sg.orientation.Preserves Sg'.orientation D := by
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  obtain ⟨T', Φ', hΦ', hT'⟩ := Sg'.exists_model_other
  obtain ⟨e, he⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
  obtain ⟨e', he'⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType T' hT'
  let m := Manifold.Orientation.ofOther (Canon.StandardCollar.orientation g)
  have hT1 : (Manifold.Orientation.ofOther T.orientation).Preserves m e := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rwa [Manifold.Orientation.toOther_ofOther, Manifold.Orientation.toOther_ofOther]
  have hT2 : (Manifold.Orientation.ofOther T'.orientation).Preserves m e' := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rwa [Manifold.Orientation.toOther_ofOther, Manifold.Orientation.toOther_ofOther]
  refine ⟨((Φ.trans e).trans e'.symm).trans Φ'.symm, fun x => ?_⟩
  have d1 : MDifferentiableAt (𝓡 2) (𝓡 2) Φ x := Φ.mdifferentiable (by simp) x
  have d2 := e.mdifferentiable (by simp) (Φ x)
  have d3 := e'.symm.mdifferentiable (by simp) (e (Φ x))
  have d4 := Φ'.symm.mdifferentiable (by simp) (e'.symm (e (Φ x)))
  exact Manifold.Orientation.PreservesAt.comp
    (f := fun y => e'.symm (e (Φ y))) (g := Φ'.symm)
    (preserves_diffeomorph_symm Φ' hΦ' _)
    (Manifold.Orientation.PreservesAt.comp (f := fun y => e (Φ y)) (g := e'.symm)
      (preserves_diffeomorph_symm e' hT2 _)
      (Manifold.Orientation.PreservesAt.comp (f := Φ) (g := e) (hT1 _) (hΦ x) d2 d1)
      d3 (d2.comp x d1))
    d4 (d3.comp x (d2.comp x d1))

end Surface
