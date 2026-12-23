/-
Automorphisms of surfaces with marked boundary circles, and their action on markings.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Surface.Marking

/-!
# Automorphisms of extended surfaces and markings

An extended surface is a compact oriented surface with a marked point on each boundary circle.  Its
automorphisms are the orientation-preserving homeomorphisms that carry marked points to marked
points; up to isotopy they form its mapping class group.  They carry decompositions of the surface
into pairs of pants with seams, the markings, to such decompositions, and isotopic ones to isotopic
ones.

## Main definitions

* `Published2.ESurface.automorphismGroup X`: the automorphisms of `X`.
* `Published2.ESurface.MappingClassGroup X`: the automorphisms up to isotopy.
* `Published2.ESurface.mapMarking`: the image of a marking under an automorphism.
* `Published2.ESurface.MarkingClass X`: the markings up to isotopy.
* `Published2.ESurface.markingAction X`: the action of the mapping class group on them.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2.ESurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

variable (X : Surface.ESurface I S)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A homeomorphism that keeps the boundary keeps the interior. -/
private theorem isInteriorPoint_apply {h : S ≃ₜ S} (hh : h ∈ Homeomorph.preserving (I.boundary S))
    {x : S} (hx : I.IsInteriorPoint x) : I.IsInteriorPoint (h x) := by
  by_contra hb
  have h1 : h x ∈ I.boundary S := (I.isBoundaryPoint_iff_not_isInteriorPoint _).2 hb
  have h2 : h '' I.boundary S = I.boundary S := hh
  rw [← h2] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 (h.injective hyx ▸ hy) hx

/-- The **automorphisms** of an extended surface: the orientation-preserving homeomorphisms that
map the marked points to the marked points.

See more: bakalov-kirillov-lego-teichmuller-game p.4
Convention: that the boundary goes to the boundary, as it does under every homeomorphism, is part of the condition; boundary circles may be permuted. -/
def automorphismGroup : Subgroup (S ≃ₜ S) where
  carrier := {h | X.orientation.HomeomorphPreserves X.orientation h ∧
    h ∈ Homeomorph.preserving (I.boundary S) ∧ h ∈ Homeomorph.preserving X.markedPoints}
  one_mem' := ⟨X.orientation.homeomorphPreserves_id, one_mem _, one_mem _⟩
  mul_mem' := fun hf hg =>
    ⟨hg.1.trans_of_isInteriorPoint hf.1 fun _ => isInteriorPoint_apply hg.2.1,
      mul_mem hf.2.1 hg.2.1, mul_mem hf.2.2 hg.2.2⟩
  inv_mem' := fun hf => ⟨hf.1.symm_of_isInteriorPoint fun _ =>
    isInteriorPoint_apply (inv_mem hf.2.1), inv_mem hf.2.1, inv_mem hf.2.2⟩

variable {X}

/-- The part of the surface off the boundary and some curves goes to the part off the boundary and
the images of the curves. -/
private theorem image_compl (h : automorphismGroup X) (D : Set (Set S)) :
    (h : S ≃ₜ S) '' (I.boundary S ∪ ⋃₀ D)ᶜ =
      (I.boundary S ∪ ⋃₀ ((fun c => (h : S ≃ₜ S) '' c) '' D))ᶜ := by
  have hb : (h : S ≃ₜ S) '' I.boundary S = I.boundary S := h.2.2.1
  rw [(h : S ≃ₜ S).image_compl, image_union, hb, image_sUnion]

/-- An automorphism carries charts of pieces to charts of the image pieces. -/
private theorem isPieceChart (h : automorphismGroup X) {D : Set (Set S)} {V : Set S} {R : ℝ}
    {a : Finset ℂ} {φ : ℂ → S} (hφ : Surface.IsPieceChart X D V R a φ) :
    Surface.IsPieceChart X ((fun c => (h : S ≃ₜ S) '' c) '' D) ((h : S ≃ₜ S) '' V) R a
      ((h : S ≃ₜ S) ∘ φ) := by
  have hb : (h : S ≃ₜ S) '' I.boundary S = I.boundary S := h.2.2.1
  obtain ⟨hc, hi, ⟨x, hx, hU⟩, ho, hcirc, hv⟩ := hφ
  refine ⟨(h : S ≃ₜ S).continuous.comp_continuousOn hc, (h : S ≃ₜ S).injective.comp_injOn hi,
    ⟨(h : S ≃ₜ S) x, image_compl h D ▸ mem_image_of_mem _ hx, ?_⟩, fun z hz => ?_, fun C hC => ?_,
    fun z hz => mem_image_of_mem _ (hv hz)⟩
  · rw [image_comp, hU, (h : S ≃ₜ S).image_connectedComponentIn hx, image_compl h D]
  · refine BordismPresentation.PreservesOrientationAt.comp_homeomorph_interior (ho z hz)
      (hc.continuousAt (Filter.mem_of_superset
        ((BordismPresentation.isOpen_openHoledDisc R a).mem_nhds hz)
        (BordismPresentation.openHoledDisc_subset R a))) ?_ h.2.1
    exact BordismPresentation.isInteriorPoint_of_isCutComponent ⟨x, hx, hU⟩ (mem_image_of_mem φ hz)
  · refine ⟨(h : S ≃ₜ S).injective.comp_injOn (hcirc C hC).1, (hcirc C hC).2.imp (fun hD => ?_)
      fun ⟨y, hy, hyC⟩ => ?_⟩
    · exact ⟨_, hD, (image_comp _ _ _).symm⟩
    · refine ⟨(h : S ≃ₜ S) y, hb ▸ mem_image_of_mem _ hy, ?_⟩
      rw [image_comp, hyC, (h : S ≃ₜ S).image_connectedComponentIn hy, hb]

/-- The **image of a marking** under an automorphism of the extended surface: its curves, points and
seams are the images of those of the marking.

See more: bakalov-kirillov-lego-teichmuller-game p.6
Convention: markings are taken in the seam form of `Surface.Marking`. -/
def mapMarking (h : automorphismGroup X) (M : Surface.Marking X) : Surface.Marking X where
  curves := (fun c => (h : S ≃ₜ S) '' c) '' M.curves
  points := (h : S ≃ₜ S) '' M.points
  seams := (fun A => (h : S ≃ₜ S) '' A) '' M.seams
  finite_curves := M.finite_curves.image _
  isSimpleClosedCurve := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := M.isSimpleClosedCurve c hc
    exact ⟨(h : S ≃ₜ S) ∘ γ, (h : S ≃ₜ S).isEmbedding.comp hγ, range_comp _ _⟩
  pairwise_disjoint := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    exact (disjoint_image_iff (h : S ≃ₜ S).injective).2
      (M.pairwise_disjoint hc hd fun e => hne (e ▸ rfl))
  disjoint_boundary := by
    rintro _ ⟨c, hc, rfl⟩
    have hb : (h : S ≃ₜ S) '' I.boundary S = I.boundary S := h.2.2.1
    rw [← hb]
    exact (disjoint_image_iff (h : S ≃ₜ S).injective).2 (M.disjoint_boundary c hc)
  points_subset := by
    rw [← image_sUnion]
    exact image_mono M.points_subset
  existsUnique_point := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := M.existsUnique_point c hc
    refine ⟨(h : S ≃ₜ S) p, ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hpc⟩, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, hqc⟩
    rw [hu q ⟨hq, (h : S ≃ₜ S).injective.mem_set_image.1 hqc⟩]
  exists_pants := by
    intro x hx
    rw [← image_compl h] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨φ, T, hφ, hyφ, hT, hseams⟩ := M.exists_pants y hy
    have hp : (h : S ≃ₜ S) '' X.markedPoints = X.markedPoints := h.2.2.2
    refine ⟨(h : S ≃ₜ S) ∘ φ, T, ?_, ?_, hT, ?_⟩
    · have h1 := isPieceChart h hφ
      rwa [image_union, hp] at h1
    · rw [image_comp]
      exact mem_image_of_mem _ hyφ
    · rw [image_comp, BordismPresentation.seamsIn_image, hseams, image_image]
      exact image_congr fun s _ => (image_comp _ _ _).symm
  seam_meets := by
    rintro _ ⟨A, hA, rfl⟩
    rw [← image_compl h, ← image_inter (h : S ≃ₜ S).injective]
    exact (M.seam_meets A hA).image _

/-- The image of a marking is its image in the sense of `Surface.Marking.IsImage`. -/
theorem isImage_mapMarking (h : automorphismGroup X) (M : Surface.Marking X) :
    Surface.Marking.IsImage (h : S ≃ₜ S) M (mapMarking h M) :=
  ⟨rfl, rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A marking has only one image under a homeomorphism. -/
theorem eq_of_isImage {f : S ≃ₜ S} {M M' M'' : Surface.Marking X}
    (h' : Surface.Marking.IsImage f M M') (h'' : Surface.Marking.IsImage f M M'') : M' = M'' :=
  Surface.Marking.ext (h'.1.trans h''.1.symm) (h'.2.1.trans h''.2.1.symm)
    (h'.2.2.trans h''.2.2.symm)

/-- The identity keeps every marking. -/
theorem mapMarking_one (M : Surface.Marking X) : mapMarking 1 M = M :=
  eq_of_isImage (isImage_mapMarking 1 M) M.isImage_one

/-- The image under a product is the image of the image. -/
theorem mapMarking_mul (h k : automorphismGroup X) (M : Surface.Marking X) :
    mapMarking (h * k) M = mapMarking h (mapMarking k M) :=
  eq_of_isImage (isImage_mapMarking (h * k) M)
    ((isImage_mapMarking k M).trans (isImage_mapMarking h _))

variable (X) in
/-- The **mapping class group** `Γ(Σ)` of an extended surface: the group of its automorphisms, two
being identified when they are isotopic through automorphisms.

See more: bakalov-kirillov-lego-teichmuller-game p.4
Convention: the homotopies are isotopies: every stage is an automorphism of the extended surface. -/
abbrev MappingClassGroup : Type _ :=
  automorphismGroup X ⧸ Homeomorph.isotopicToOne (automorphismGroup X)

variable (X) in
/-- Isotopy of markings: an automorphism isotopic to the identity carries one to the other. -/
def isotopySetoid : Setoid (Surface.Marking X) where
  r M M' := ∃ h ∈ Homeomorph.isotopicToOne (automorphismGroup X), mapMarking h M = M'
  iseqv :=
    { refl := fun M => ⟨1, one_mem _, mapMarking_one M⟩
      symm := fun {M _} ⟨h, hh, e⟩ => ⟨h⁻¹, inv_mem hh, by
        rw [← e, ← mapMarking_mul, inv_mul_cancel, mapMarking_one]⟩
      trans := fun ⟨h, hh, e⟩ ⟨k, hk, e'⟩ => ⟨k * h, mul_mem hk hh, by
        rw [mapMarking_mul, e, e']⟩ }

variable (X) in
/-- The set `M(Σ)` of **markings modulo isotopy** of an extended surface: two markings are
identified when an automorphism that is isotopic to the identity through automorphisms carries one
to the other.

See more: bakalov-kirillov-lego-teichmuller-game p.6
Convention: markings are taken in the seam form of `Surface.Marking`; the isotopies keep the marked points but may move the other points of the boundary, which those of `Surface.MarkingClass` fix. -/
def MarkingClass : Type _ :=
  Quotient (isotopySetoid X)

/-- The class of a marking modulo isotopy. -/
def toClass (M : Surface.Marking X) : MarkingClass X :=
  Quotient.mk (isotopySetoid X) M

/-- Isotopic markings have isotopic images. -/
private theorem isotopic_mapMarking (h : automorphismGroup X) {M M' : Surface.Marking X}
    (e : isotopySetoid X M M') : isotopySetoid X (mapMarking h M) (mapMarking h M') := by
  obtain ⟨k, hk, rfl⟩ := e
  refine ⟨h * k * h⁻¹, Homeomorph.isotopicToOne_normal.conj_mem k hk h, ?_⟩
  rw [← mapMarking_mul, ← mapMarking_mul, inv_mul_cancel_right]

variable (X) in
/-- The **action of the mapping class group on markings**: the class of an automorphism takes the
class of a marking to the class of its image.

See more: bakalov-kirillov-lego-teichmuller-game p.6
Convention: the action from the left, written as a homomorphism to the group of permutations. -/
def markingAction : MappingClassGroup X →* Equiv.Perm (MarkingClass X) :=
  QuotientGroup.lift _
    (MonoidHom.toHomPerm
      { toFun := fun h => Quotient.map (mapMarking h) fun _ _ => isotopic_mapMarking h
        map_one' := funext fun a => Quotient.inductionOn a fun M =>
          congrArg toClass (mapMarking_one M)
        map_mul' := fun h k => funext fun a => Quotient.inductionOn a fun M =>
          congrArg toClass (mapMarking_mul h k M) })
    fun h hh => Equiv.ext fun a => Quotient.inductionOn a fun M =>
      (Quotient.sound ⟨h, hh, rfl⟩ : toClass M = toClass (mapMarking h M)).symm

/-- The action of the class of an automorphism on the class of a marking. -/
theorem markingAction_toClass (h : automorphismGroup X) (M : Surface.Marking X) :
    markingAction X (QuotientGroup.mk h) (toClass M) = toClass (mapMarking h M) :=
  rfl

end Published2.ESurface
