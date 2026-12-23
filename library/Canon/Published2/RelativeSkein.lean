/-
Homomorphisms of relative Kauffman bracket skein modules induced by inclusions.
-/
import Canon.Lemmas.Skein.Relative.SlideMap

/-!
# Inclusions and relative skein modules

Let `N ⊆ N'` be regions of an oriented 3-manifold with the same framed points on their boundaries.
A relative framed link in `N` is one in `N'`, and this induces a homomorphism of relative Kauffman
bracket skein modules.  If `N'` is obtained from `N` by attaching a 2-handle, sliding an arc over
the handle does not change the image, so the homomorphism factors through the quotient by the
arc-slide ideal.

## Main definitions

* `Published2.RelativeSkein.inclusionMap hN hξ o R A`: the homomorphism induced by an inclusion.
* `Published2.RelativeSkein.handleMap hξ o γ R A`: the homomorphism of the quotient by the
  arc-slide ideal of a 2-handle.
-/

open scoped Manifold ContDiff

open Skein

noncomputable section

namespace Published2.RelativeSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N N' h : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- The homomorphism of relative Kauffman bracket skein modules **induced by the inclusion** of a
region `N` of the oriented manifold `W` in a larger region `N'`, with the same framed points `ξ` on
the boundaries of both.  It sends the class of a relative framed link in `N` to the class of the
same link in `N'`.

See more: przytycki-fundamentals-kbsm p.14
Convention: the source has an orientation-preserving embedding of one 3-manifold with framed points in another, which is the inclusion of its image; here both are regions of one oriented manifold `W` of any dimension, skein triples existing in dimension three only. The skein modules are those of directed bands, `Skein.Directed.RelSkeinModule`. -/
def inclusionMap (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) (o : Manifold.Orientation I W)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Directed.RelSkeinModule o N ξ R A →ₗ[R] Directed.RelSkeinModule o N' ξ R A :=
  Directed.RelSkeinModule.lift (Directed.RelSkeinModule.mk o N' ξ R A)
    (fun _ _ hL =>
      Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N' ξ R A (hL.of_subset hN hξ))
    (fun _ _ _ hL =>
      Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o N' ξ R A (hL.of_subset hN hξ))
    (fun _ _ hL =>
      Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o N' ξ R A (hL.of_subset hN hξ))

/-- The homomorphism that the inclusion of a region `N` in the region `N ∪ h` with a 2-handle `h`
attached along the curve `γ` induces on the quotient of the relative Kauffman bracket skein module
of `N` **by the arc-slide ideal** of the handle.  It sends the class of a relative framed link in
`N` to the class of the same link in `N ∪ h`.  The framed points `ξ` lie on the boundary of
`N ∪ h`.

See more: przytycki-fundamentals-kbsm p.14
Convention: the source has a surface with one disc removed, times an interval, as `N`, and the handle lies over the disc; here `N` is any region of an oriented manifold `W`. If `h` is not a 2-handle attached to `N` along `γ`, the arc-slide ideal is zero. The skein modules are those of directed bands, `Skein.Directed.RelSkeinModule`. -/
def handleMap (hξ : IsFramedPoints I (N ∪ h) ξ) (o : Manifold.Orientation I W) (γ : Set W)
    (R : Type*) [CommRing R] (A : Rˣ) :
    (Directed.RelSkeinModule o N ξ R A ⧸ Directed.arcSlideIdeal o N h γ ξ R A) →ₗ[R]
      Directed.RelSkeinModule o (N ∪ h) ξ R A :=
  (Directed.arcSlideIdeal o N h γ ξ R A).liftQ (inclusionMap Set.subset_union_left hξ o R A) <|
    Submodule.span_le.2 <| by
      rintro _ ⟨L, L', hs, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, inclusionMap,
        Directed.RelSkeinModule.lift_mk _ _ _ _ hs.2.1,
        Directed.RelSkeinModule.lift_mk _ _ _ _ hs.2.2.1,
        hs.mk_eq_mk R A, sub_self]

end Published2.RelativeSkein
