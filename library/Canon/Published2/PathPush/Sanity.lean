/-
Tests for pushing a point along a path.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Surface.PointPush.Exists
import Canon.Published2.PathPush
import Canon.Surface.PointPush.Map

/-!
# Tests for pushing a point along a path

* A push ends at the end of the path, and a point outside the support is pushed only along a
  null-homotopic loop.
* On a closed oriented manifold there is a push along every path.
* For a loop the end of the isotopy is a point-pushing diffeomorphism of the library.
-/

namespace Published2.PathPush.Sanity

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {W : Set M}
  {x y : M}

/-- The isotopy takes the start of the path to its end. -/
theorem stage_one {γ : Path x y} (P : PathPush I W γ) : P.isotopy.stage 1 x = y := by
  obtain ⟨q, hq, -⟩ := P.exists_trace
  exact (hq 1).symm.trans q.target

/-- A push along a path is, without any change, a push along every homotopic path. -/
theorem congr_isotopy {γ γ' : Path x y} (P : PathPush I W γ) (h : γ.Homotopic γ') :
    (P.congr h).isotopy = P.isotopy ∧ (P.congr h).congr h.symm = P :=
  ⟨rfl, rfl⟩

/-- The constant push moves no point, and it is a push along every null-homotopic loop. -/
theorem refl_stage {γ : Path x x} (h : γ.Homotopic (Path.refl x)) (t : ℝ) (z : M) :
    ((PathPush.refl I W x).congr h.symm).isotopy.stage t z = z :=
  rfl

/-- Only null-homotopic loops are pushed along by an isotopy that does not move the point. -/
theorem homotopic_refl_of_fixed {γ : Path x x} (P : PathPush I W γ)
    (hP : ∀ t, P.isotopy.stage t x = x) : γ.Homotopic (Path.refl x) := by
  obtain ⟨q, hq, h⟩ := P.exists_trace
  have : q = Path.refl x := Path.ext (funext fun t => (hq t).trans (hP t))
  exact this ▸ h.symm

/-- A point outside the support is pushed only along a null-homotopic loop. -/
theorem homotopic_refl {γ : Path x x} (P : PathPush I W γ) (hx : x ∉ W) :
    γ.Homotopic (Path.refl x) := by
  obtain ⟨K, hK, -, hF⟩ := P.isCompactlySupportedIn
  exact homotopic_refl_of_fixed P fun t => hF t x fun h => hx (hK h)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- On a closed oriented manifold there is a push along every path. -/
theorem nonempty_pathPush [T2Space M] [CompactSpace M] (o : Manifold.Orientation I M) (γ : Path x y) :
    Nonempty (PathPush I univ γ) := by
  obtain ⟨F, p, hF, hFs, hF0, hp, hpγ⟩ := Surface.exists_isotopy_tracking o γ fun t =>
    BoundarylessManifold.isInteriorPoint
  obtain ⟨G, hG⟩ := AmbientIsotopy.exists_stage_eq
    (fun t => ⟨(F t).toEquiv, Surface.contMDiff_of_mem_diffeoGroup (hF t),
      Surface.contMDiff_symm_of_mem_diffeoGroup (hF t)⟩) hFs fun x => DFunLike.congr_fun hF0 x
  exact ⟨⟨G, ⟨univ, Subset.rfl, isCompact_univ, fun _ x hx => (hx trivial).elim⟩, p,
    fun t => (hp t).trans (by rw [hG]; rfl), hpγ⟩⟩

/-- The end of a push along a loop is a point-pushing diffeomorphism. -/
theorem isPushAlong (o : Manifold.Orientation I M) {γ : Path x x} (P : PathPush I W γ) :
    ∃ f : Surface.diffeoGroup o {x}, (∀ z, (f : M ≃ₜ M) z = P.isotopy.stage 1 z) ∧
      Surface.IsPushAlong o x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) f := by
  have h (t) : (P.isotopy.stage t).toHomeomorph ∈ Surface.diffeoGroup o ∅ := by
    refine ⟨⟨⟨(P.isotopy.stage t).contMDiff, (P.isotopy.stage t).symm.contMDiff,
      o.preserves_of_diffeomorph_family _ P.isotopy.contMDiff_stage P.isotopy.stage_zero t⟩, ?_⟩,
      image_empty _⟩
    rintro z hz
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint z).1 BoundarylessManifold.isInteriorPoint hz
      |>.elim
  obtain ⟨q, hq, hqγ⟩ := P.exists_trace
  refine ⟨⟨(P.isotopy.stage 1).toHomeomorph,
      Surface.mem_diffeoGroup_singleton_iff.2 ⟨h 1, stage_one P⟩⟩, fun _ => rfl,
    fun t => (P.isotopy.stage t).toHomeomorph, h, P.isotopy.contMDiff_stage, ?_, rfl, q, hq, ?_⟩
  · exact Homeomorph.ext fun z => DFunLike.congr_fun P.isotopy.stage_zero z
  · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hqγ)

end Published2.PathPush.Sanity
