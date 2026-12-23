import Canon.Skein.Module.HandleSlide
import Canon.Models.HandleSlideSlab
import Canon.Models.HandleSlideThick

noncomputable section

namespace HandleSlideSanity

open Set unitInterval Kauffman HandleSlideSlab
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]
  (o : ManifoldOrientation 𝓜 M) (R : Type*) [CommRing R] (A : Rˣ)

/-- From the printed definition (pdf p. 22): for `L ∈ L_{fr}^{gen}` and a slide `sl_γ(L)` of
`L` along `γ`, the expression `L − sl_γ(L)` lies in `J`. -/
theorem sub_mem_handleSlideSubmodule (γ : C(Circle, M)) (Lgen : Set (FramedLink M))
    (hgen : Submodule.span R ((fun L : FramedLink M =>
      (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L : FramedLinkClass M) (1 : R)) :
        skeinModule M o R A)) '' Lgen) = ⊤)
    {L L' : FramedLink M} (hL : L ∈ Lgen) (h : IsBoundaryHandleSlide o γ L L') :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L : FramedLinkClass M) (1 : R)) -
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L' : FramedLinkClass M) (1 : R)) :
        skeinModule M o R A) ∈ handleSlideSubmodule M o R A γ Lgen hgen :=
  Submodule.subset_span ⟨L, hL, L, L', rfl, h, rfl⟩

/-- The slide may start from any link isotopic to the generator: for `L ∈ L_{fr}^{gen}`, a link
`L₀` in the class of `L` and a slide `L'` of `L₀` along `γ`, the expression `L − L'` lies in `J`,
though `L` itself need not show the cap that the slide asks (pdf p. 22: the slide is a move on
`L` up to isotopy). -/
theorem sub_mem_handleSlideSubmodule_of_isotopic (γ : C(Circle, M)) (Lgen : Set (FramedLink M))
    (hgen : Submodule.span R ((fun L : FramedLink M =>
      (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L : FramedLinkClass M) (1 : R)) :
        skeinModule M o R A)) '' Lgen) = ⊤)
    {L L₀ L' : FramedLink M} (hL : L ∈ Lgen)
    (hL₀ : (Quot.mk _ L₀ : FramedLinkClass M) = Quot.mk _ L)
    (h : IsBoundaryHandleSlide o γ L₀ L') :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L : FramedLinkClass M) (1 : R)) -
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L' : FramedLinkClass M) (1 : R)) :
        skeinModule M o R A) ∈ handleSlideSubmodule M o R A γ Lgen hgen :=
  Submodule.subset_span ⟨L, hL, L₀, L', hL₀, h, rfl⟩

/-- A slide moves the link: no framed link is a slide of itself, along any curve. Inside the
chart the slid link shows the B-smoothing bands, the link before the slide the left cap, and the
point `(-½, 0, 0)` lies on the cap and off the bands. (A looser reading of the slide relation
would hold for `L' = L`.) -/
theorem not_isBoundaryHandleSlide_self (γ : C(Circle, M)) (L : FramedLink M) :
    ¬ IsBoundaryHandleSlide o γ L L := by
  rintro ⟨K, Φ, -, -, β, -, -, hL, -, hL', -⟩
  let p : SkeinCube :=
    ⟨(-1 / 2, 0, 0), ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num,
      by norm_num⟩⟩⟩
  have hp : p ∈ leftCap := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [p] <;> norm_num [abs_of_neg]
  rw [← hL, hL'] at hp
  rcases hp with ⟨-, h | h⟩ <;> simp only [p] at h <;> norm_num at h

end General

section Slab

/-- At a concrete input: the circle `γ(θ) = (3/2) θ` in the bottom face of the slab has the
parallel copy `HandleSlideSlab.knot` at height `½`, through the collar
`Φ(θ, s, u) = ((1 + s) θ, u/2)`, off the empty link. -/
theorem isPushOffCollar_slab :
    IsPushOffCollar (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) curve (FramedLink.empty Slab) knot collar := by
  refine ⟨?_, fun θ => ?_, fun θ s => ?_, fun θ s u hu => ?_, ?_, ?_⟩
  · rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
    simp only [collar, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hr, rfl⟩ :=
      CollarRotation.smul_circle_inj (by linarith [s.2.1]) (by linarith [s'.2.1]) h1
    have h2' := congrArg Subtype.val h2
    have hs : s = s' := Subtype.ext (by linarith)
    have hu : u = u' := Subtype.ext (by simp only at h2'; linarith)
    rw [hs, hu]
  · simp only [collar, curve, ContinuousMap.coe_mk, Prod.mk.injEq]
    refine ⟨by norm_num, Subtype.ext ?_⟩
    simp
  · rw [mem_boundary_slab_iff]
    left
    simp [collar]
  · rw [mem_boundary_slab_iff]
    simp only [collar, ContinuousMap.coe_mk, not_or]
    have hu' : (u : ℝ) ≤ 1 := u.2.2
    have hu0 : (0 : ℝ) < u := hu
    constructor <;> intro h <;> linarith
  · simp [FramedLink.ribbon, FramedLink.empty]
  · ext x
    simp only [FramedLink.ribbon, knot, collar, FramedLink.band, ContinuousMap.coe_mk,
      mem_ofPred_eq, mem_range, Prod.exists]
    constructor
    · rintro ⟨-, θ, s, rfl⟩
      refine ⟨θ, ⟨((1 + 2 * (s : ℝ)) / 4) * 2 - 1 / 2, by linarith [s.2.1], by linarith [s.2.2]⟩,
        ?_⟩
      refine Prod.ext ?_ (Subtype.ext ?_)
      · simp only
        congr 1
        ring
      · simp only
        norm_num
    · rintro ⟨θ, s, rfl⟩
      refine ⟨(), θ, s, ?_⟩
      refine Prod.ext ?_ (Subtype.ext ?_)
      · simp only
        congr 1
        ring
      · simp only
        norm_num

/-- At the same input, as a parallel copy: `HandleSlideSlab.knot` is a push-off of the circle
`γ(θ) = (3/2) θ` of the bottom face, off the empty link. -/
theorem isParallelPushOff_slab :
    IsParallelPushOff (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) curve (FramedLink.empty Slab) knot :=
  ⟨collar, isPushOffCollar_slab⟩

/-- At a concrete input, a curve off the boundary: the circle `θ ↦ (θ, ½)` at mid height of the
slab has no parallel copy, whatever the link: the collar's bottom would lie in `∂M`. -/
theorem not_isParallelPushOff_innerCurve (L K : FramedLink Slab) :
    ¬ IsParallelPushOff (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) innerCurve L K := by
  rintro ⟨Φ, -, hγ, h0, -⟩
  have h := h0 1 ⟨1 / 2, by norm_num, by norm_num⟩
  rw [hγ] at h
  rw [innerCurve, ContinuousMap.coe_mk, mem_boundary_slab_iff] at h
  norm_num at h

end Slab

section Euclidean

/-- Where `∂M = ∅` (`ℝ³`), no loop has a parallel copy pushed off the boundary. -/
theorem not_isParallelPushOff_euclidean (γ : C(Circle, ℝ × ℝ × ℝ))
    (L K : FramedLink (ℝ × ℝ × ℝ)) : ¬ IsParallelPushOff 𝓘(ℝ, ℝ × ℝ × ℝ) γ L K := by
  rintro ⟨Φ, -, -, h0, -⟩
  have h := h0 1 0
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

/-- Where `∂M = ∅` (`ℝ³`), no framed link has a slide along any loop: sliding is over a
2-handle added along a curve of `∂M`, not a band sum with an arbitrary knot. -/
theorem not_isBoundaryHandleSlide_euclidean (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (γ : C(Circle, ℝ × ℝ × ℝ)) (L L' : FramedLink (ℝ × ℝ × ℝ)) :
    ¬ IsBoundaryHandleSlide o γ L L' := by
  rintro ⟨K, Φ, hK, -⟩
  exact not_isParallelPushOff_euclidean γ L K ⟨Φ, hK⟩

/-- Where `∂M = ∅` (`ℝ³`), `J = 0` for the generating set of all framed links. -/
theorem handleSlideSubmodule_euclidean_eq_bot
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    (γ : C(Circle, ℝ × ℝ × ℝ)) :
    handleSlideSubmodule (ℝ × ℝ × ℝ) o R A γ univ (span_classes_univ o R A) = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro x ⟨L, -, L₀, L', -, h, -⟩
  exact absurd h (not_isBoundaryHandleSlide_euclidean o γ L₀ L')

end Euclidean

section Thick

open HandleSlideThick

attribute [local instance] ThickHalfPlane.secondCountableTopology_halfPlane
  ThickHalfPlane.fact_finrank_thick

/-- At a concrete input, the collar of a parallel copy: in `H² × [-1,1]` the square frame
`HandleSlideThick.linkK` around `(1, 0)` at height `0` is lowered from the square
`HandleSlideThick.curve` of the top face by the vertical collar `HandleSlideThick.collar`, which
misses the frame `HandleSlideThick.linkL` around `(-1, 0)`. -/
theorem isPushOffCollar_thick :
    IsPushOffCollar ((𝓡∂ 2).prod (𝓡∂ 1)) HandleSlideThick.curve linkL linkK
      HandleSlideThick.collar :=
  ⟨collar_injective, fun _ => rfl, collar_bottom_mem_boundary, collar_not_mem_boundary,
    disjoint_collar_linkL, ribbon_linkK_eq_range⟩

/-- A SLIDE AT A CONCRETE INPUT: in `H² × [-1,1]`, oriented by `ThickHalfPlane.orientation`, the
long frame `HandleSlideThick.linkS` is a slide of the square frame `HandleSlideThick.linkL` along
the square `HandleSlideThick.curve` of the top face: the push-off is `HandleSlideThick.linkK`
through `HandleSlideThick.collar`, the new strands miss the collar, and in the cube chart
`HandleSlideThick.beta` the frames show the left cap, the right cap and the two bands of the
B-smoothing, with their band and fibre clauses. So the slide relation is inhabited. -/
theorem isBoundaryHandleSlide_thick :
    IsBoundaryHandleSlide ThickHalfPlane.orientation HandleSlideThick.curve linkL linkS :=
  ⟨linkK, HandleSlideThick.collar, isPushOffCollar_thick, disjoint_collar_linkS_diff, beta,
    beta_mem_orientedCharts, linkS_diff_range_beta, preimage_beta_linkL, preimage_beta_linkK,
    preimage_beta_linkS, band_linkL, band_linkK, fibreClause_linkS⟩

/-- At the same input, the slide's parallel copy is a push-off in the sense of the helper: `linkK`
is a parallel copy of the square `curve` off `linkL`. -/
theorem isParallelPushOff_thick :
    IsParallelPushOff ((𝓡∂ 2).prod (𝓡∂ 1)) HandleSlideThick.curve linkL linkK :=
  ⟨HandleSlideThick.collar, isPushOffCollar_thick⟩

/-- At the same input, the expression `[linkL] − [linkS]` lies in `J` for the generating set of
all framed links. This expression is zero (not proved here); `J ≠ 0` is not tested. -/
theorem sub_mem_handleSlideSubmodule_thick (R : Type*) [CommRing R] (A : Rˣ) :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ linkL : FramedLinkClass ThickHalfPlane.Thick)
        (1 : R)) -
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ linkS : FramedLinkClass ThickHalfPlane.Thick)
        (1 : R)) : skeinModule ThickHalfPlane.Thick ThickHalfPlane.orientation R A) ∈
      handleSlideSubmodule ThickHalfPlane.Thick ThickHalfPlane.orientation R A
        HandleSlideThick.curve univ
        (span_classes_univ ThickHalfPlane.orientation R A) :=
  Submodule.subset_span ⟨linkL, mem_univ _, linkL, linkS, rfl, isBoundaryHandleSlide_thick, rfl⟩

end Thick

end HandleSlideSanity
