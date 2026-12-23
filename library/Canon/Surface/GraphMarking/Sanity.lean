/-
Tests for markings by cuts and graphs.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.BordismPresentation.GenusZero.TwistShift
import Canon.Lemmas.BordismPresentation.Markings.InteriorTurn
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart
import Canon.Lemmas.FurtherTheory.GraphMarking.Image
import Canon.Lemmas.FurtherTheory.GraphMarking.OfCharts
import Canon.Lemmas.Surface.AnnulusModel
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.PantsMarkingClasses
import Canon.Lemmas.Surface.PantsType
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.PlanarLocalDegree
import Canon.Models.TwoHoleDisc
import Canon.Surface.GraphMarking
import Canon.Surface.GraphMarking.Witnesses.WithoutCuts

/-!
# Tests for markings by cuts and graphs

* Examples: a row of holes has a standard graph; every connected surface of genus zero has a
  marking without cuts, and the one-holed torus one with one cut; on a pair of pants each boundary
  circle can be the distinguished one.
* Non-examples: no surface of positive genus has a marking without cuts; infinitely many circles,
  or a set which is no circle, are no cuts.
* Properties: in each piece there are as many edges as boundary circles, and one is distinguished;
  the class of a marking remembers which, also when the edges are the same; edges end at the marked
  points, one on each cut and on each boundary circle; isotopies fix the boundary pointwise.
* Links: the cuts form a cut system; the markings without cuts are the images of the standard ones
  under homeomorphisms; markings by triangles are pants decompositions with seams.
-/

namespace FurtherTheory.GraphMarkingSanity

open scoped Manifold ContDiff Topology
open Metric Set Surface Surface.Planar

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {𝒢 : GraphFamily} {g n : ℕ}

/-! ### The standard graphs -/

/-- Example. A disc with a row of `k` holes has a standard graph. -/
theorem exists_isStandardGraph (k : ℕ) :
    ∃ G D, IsStandardGraph (k + 1) (BordismPresentation.GenusZero.holeCentres k) G D :=
  Marking.exists_isStandardGraph k

/-- Property. The edges of a standard graph lie in the disc with holes and go inside. -/
theorem edge_subset {R : ℝ} {a : Finset ℂ} {G D : Set (Set ℂ)} (h : IsStandardGraph R a G D) :
    ∀ A ∈ G, A ⊆ holedDisc R a ∧ (A ∩ openHoledDisc R a).Nonempty :=
  fun _ => h.edge

/-- Property. The boundary circles of the disc are disjoint, and each has one edge; one of the edges
is distinguished. -/
theorem ncard_edges {R : ℝ} {a : Finset ℂ} {G D : Set (Set ℂ)} (h : IsStandardGraph R a G D) :
    (circles R a).PairwiseDisjoint id ∧ G.ncard = a.card + 1 ∧ D.ncard = 1 ∧ D ⊆ G :=
  ⟨Marking.pairwiseDisjoint_circles (fun z hz => (h.1 z hz).2) h.2.1, h.ncard_eq⟩

/-! ### Markings -/

/-- Link. The cuts of a marking form a cut system: they leave pieces of genus zero. -/
theorem isCutSystem (hS : IsOfType S g n 0) (M : Marking X 𝒢) : X.IsCutSystem M.curves :=
  M.isCutSystem hS

/-- Property. A connected surface has a marking without cuts exactly when its genus is zero. -/
theorem exists_curves_eq_empty_iff (hS : IsOfType S g n 0) :
    (∃ M : Marking X, M.curves = ∅) ↔ g = 0 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  refine ⟨fun ⟨M, hM⟩ => M.genus_eq_zero hS hM, ?_⟩
  rintro rfl
  obtain ⟨M, hM, -⟩ := Marking.exists_curves_eq_empty X hS
  exact ⟨M, hM⟩

/-- Link. On a surface with boundary the markings without cuts are the images of the standard ones
under the homeomorphisms from the standard spheres with holes which preserve the orientation and
the marked points. -/
theorem curves_eq_empty_iff (hS : IsOfType S g n 0) (hn : n ≠ 0) {m d : Set (Set S)} :
    (∃ M : Marking X, M.curves = ∅ ∧ M.edges = m ∧ M.distinguished = d) ↔
      ∃ (R : ℝ) (a : Finset ℂ) (G D : Set (Set ℂ)) (ψ : ℂ → S), IsStandardGraph R a G D ∧
        ContinuousOn ψ (holedDisc R a) ∧ BijOn ψ (holedDisc R a) univ ∧
        (∀ z ∈ openHoledDisc R a, PreservesOrientationAt X.orientation ψ z) ∧
        MapsTo ψ (vertices R a) X.markedPoints ∧
        m = (fun A => ψ '' A) '' G ∧ d = (fun A => ψ '' A) '' D := by
  constructor
  · rintro ⟨M, hM, rfl, rfl⟩
    exact M.exists_homeomorph hS hn hM
  · rintro ⟨R, a, G, D, ψ, hG, hc, hb, ho, hv, rfl, rfl⟩
    exact Marking.exists_of_homeomorph hG hc hb ho hv

/-- Property. The free ends of the edges are marked points: each edge meets the boundary and the
cuts in one marked point. -/
theorem exists_inter_eq_singleton (M : Marking X) {A : Set S} (hA : A ∈ M.edges) :
    ∃ p ∈ M.points ∪ X.markedPoints, A ∩ (I.boundary S ∪ ⋃₀ M.curves) = {p} :=
  M.exists_inter_eq_singleton hA

/-- Property. There are as many marked points on the cuts as cuts. -/
theorem ncard_points (M : Marking X 𝒢) : M.points.ncard = M.curves.ncard := by
  choose f hf hf' using M.existsUnique_point
  refine (ncard_congr f (fun c hc => (hf c hc).1) (fun c d hc hd e => ?_) fun p hp => ?_).symm
  · by_contra hne
    exact disjoint_left.1 (M.pairwise_disjoint hc hd hne) (hf c hc).2 (e ▸ (hf d hd).2)
  · obtain ⟨c, hc, hpc⟩ := M.points_subset hp
    exact ⟨c, hc, (hf' c hc p ⟨hp, hpc⟩).symm⟩

/-- Property. An edge meets the boundary of the surface in no other points than the marked ones. -/
theorem inter_boundary_subset (M : Marking X) {A : Set S} (hA : A ∈ M.edges) :
    A ∩ I.boundary S ⊆ X.markedPoints := by
  obtain ⟨p, hp, h⟩ := M.exists_inter_eq_singleton hA
  intro q hq
  obtain rfl : q = p := h.subset ⟨hq.1, .inl hq.2⟩
  refine hp.resolve_left fun hp => ?_
  obtain ⟨c, hc, hqc⟩ := M.points_subset hp
  exact disjoint_left.1 (M.disjoint_boundary c hc) hqc hq.2

/-- Property. The edges on the two sides of a cut end at the same point of it. -/
theorem eq_of_mem_cut (M : Marking X) {A B c : Set S} (hA : A ∈ M.edges) (hB : B ∈ M.edges)
    (hc : c ∈ M.curves) {p q : S} (hp : p ∈ A ∩ c) (hq : q ∈ B ∩ c) : p = q := by
  have key : ∀ {A : Set S} {p : S}, A ∈ M.edges → p ∈ A ∩ c → p ∈ M.points := by
    intro A p hA hp
    obtain ⟨q, hq, h⟩ := M.exists_inter_eq_singleton hA
    obtain rfl : p = q := h.subset ⟨hp.1, .inr ⟨c, hc, hp.2⟩⟩
    exact hq.resolve_right fun hq =>
      disjoint_left.1 (M.disjoint_boundary c hc) hp.2 (X.markedPoints_subset hq)
  exact (M.existsUnique_point c hc).unique ⟨key hA hp, hp.2⟩ ⟨key hB hq, hq.2⟩

/-- Property. A marking without cuts has an edge for each boundary circle, and one of them is
distinguished, unless the surface is a closed sphere. -/
theorem ncard_of_curves_eq_empty (hS : IsOfType S g n 0) (M : Marking X) (hM : M.curves = ∅) :
    M.edges.ncard = n ∧ M.distinguished.ncard = min n 1 :=
  M.ncard_of_curves_eq_empty hS hM

/-- Property. In each piece the number of edges is the number of boundary circles of the piece, and
one edge is distinguished, unless the piece is a closed sphere. -/
theorem ncard_seamsIn (M : Marking X) {x : S} (hx : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ) {k : ℕ}
    (hk : IsOfType (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x) 0 0 k) :
    (seamsIn M.edges (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x)).ncard = k ∧
      (seamsIn M.distinguished (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x)).ncard =
        min k 1 :=
  M.ncard_seamsIn hx hk

/-- Example. The curves of every standard pants decomposition are the cuts of a marking, so the
one-holed torus has a marking with one cut. -/
theorem exists_oneHoledTorus :
    ∃ M : Marking BordismPresentation.OneHoledTorus.eSurface,
      M.curves = {BordismPresentation.OneHoledTorus.curve} := by
  obtain ⟨M, hM, -⟩ := Marking.exists_of_isStandard BordismPresentation.OneHoledTorus.marking
    BordismPresentation.OneHoledTorus.isStandard_marking
  exact ⟨M, hM⟩

/-- Link. On a connected surface of genus `g` with `n` boundary circles, `2 g + n > 2`, the markings
by triangles are the pants decompositions with seams, and so are their classes. -/
theorem exists_seamEquiv (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    ∃ e : Surface.Marking X ≃ Marking X IsPantsTriangle,
      (∀ M, (e M).curves = M.curves ∧ (e M).points = M.points ∧ (e M).edges = M.seams) ∧
        ∀ M M', e M ≈ e M' ↔ M ≈ M' :=
  ⟨Marking.seamEquiv hS hgn, fun _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ => Marking.seamEquiv_equiv_iff hS hgn⟩

/-- Link. The markings by straight triangles are the standard ones among them. -/
theorem exists_seamTriangleEquiv (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    ∃ e : {M : Surface.Marking X // M.IsStandard} ≃ Marking X IsStraightTriangle,
      (∀ M, (e M).curves = M.1.curves ∧ (e M).points = M.1.points ∧ (e M).edges = M.1.seams) ∧
        ∀ M M', e M ≈ e M' ↔ M.1 ≈ M'.1 :=
  ⟨Marking.seamTriangleEquiv hS hgn, fun _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ => Marking.seamTriangleEquiv_equiv_iff hS hgn⟩

/-- Non-example. No marking of the annulus has all the circles between the boundary circles as its
cuts: there are finitely many cuts. -/
theorem annulus_circles_ne (M : Marking AnnulusModel.eSurface) :
    M.curves ≠ AnnulusModel.circle '' Ioo 1 2 := by
  intro h
  refine ((Ioo_infinite (by norm_num : (1 : ℝ) < 2)).image fun r hr r' _ e => ?_)
    (h ▸ M.finite_curves)
  have hm : ((r : ℝ) : ℂ) ∈ AnnulusModel.annulus.carrier :=
    AnnulusModel.mem_carrier.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
      exact ⟨hr.1.le, hr.2.le⟩)
  have h1 : (⟨(r : ℂ), hm⟩ : AnnulusModel.Annulus) ∈ AnnulusModel.circle r := by
    rw [AnnulusModel.mem_circle, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
  have h2 := AnnulusModel.mem_circle.1 (e ▸ h1)
  rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])] at h2

section Pants

open PantsModel

/-- Non-example. The inside of the pair of pants is no cut of a marking: cuts are simple closed
curves. -/
theorem interior_notMem_curves (M : Marking eSurface) : lift '' pants.inner ∉ M.curves := by
  intro hmem
  have hcpt := (M.isSimpleClosedCurve _ hmem).isCompact.image continuous_subtype_val
  rw [image_image, (image_congr fun z hz => val_lift (pants.inner_subset_carrier hz)).trans
    (image_id' _)] at hcpt
  have h1 : (1 : ℂ) ∉ pants.inner := by
    rw [inner_eq]
    exact fun h => h.2 (mem_iUnion₂.2 ⟨1, by simp [pantsHoles], by simp⟩)
  rcases isClopen_iff.1 ⟨hcpt.isClosed, pants.isOpen_inner⟩ with h | h
  · obtain ⟨γ, -, hr⟩ := M.isSimpleClosedCurve _ hmem
    exact (range_nonempty γ).ne_empty (by rw [hr, h, image_empty])
  · exact h1 (h ▸ mem_univ _)

/-- A map of the standard pair of pants onto itself which preserves the orientation and permutes the
marked points. -/
def IsSymmetry (σ : ℂ → ℂ) : Prop :=
  ContinuousOn σ (holedDisc 2 pantsHoles) ∧
    BijOn σ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
    BijOn σ (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles) ∧
    (∀ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt σ z) ∧
    MapsTo σ (vertices 2 pantsHoles) (vertices 2 pantsHoles)

/-- Symmetries can be composed. -/
theorem IsSymmetry.comp {σ τ : ℂ → ℂ} (hσ : IsSymmetry σ) (hτ : IsSymmetry τ) :
    IsSymmetry (σ ∘ τ) :=
  ⟨hσ.1.comp hτ.1 hτ.2.1.mapsTo, hσ.2.1.comp hτ.2.1, hσ.2.2.1.comp hτ.2.2.1,
    fun z hz => (hσ.2.2.2.1 _ (hτ.2.2.1.mapsTo hz)).comp (hτ.2.2.2.1 z hz),
    hσ.2.2.2.2.comp hτ.2.2.2.2⟩

/-- Example. Each boundary circle of a pair of pants can be distinguished: there is a marking
without cuts whose distinguished edge ends at the marked point of this circle, and at no other. -/
theorem exists_distinguished {p : ℂ} (hp : p ∈ vertices 2 pantsHoles) :
    ∃ M : Marking eSurface, M.curves = ∅ ∧
      ∀ q ∈ (𝓡∂ 2).boundary Pants, (∃ A ∈ M.distinguished, q ∈ A) ↔ q = lift p := by
  obtain ⟨ρ, hρ, h0, h1⟩ : ∃ ρ : ℂ → ℂ, IsSymmetry ρ ∧ ρ outerPoint = rightPoint ∧
      ρ rightPoint = leftPoint := by
    obtain ⟨ρ, hc, hb, hbo, ho, -, -, -, h0, h1, h2, -⟩ :=
      BordismPresentation.GenusZero.exists_pantsRotation
    refine ⟨ρ, ⟨hc, hb, hbo, ho, ?_⟩, h0, h1⟩
    rw [vertices_eq]
    rintro z (rfl | rfl | rfl) <;> simp [h0, h1, h2]
  obtain ⟨σ, ⟨hc, hb, hbo, ho, hv⟩, rfl⟩ : ∃ σ : ℂ → ℂ, IsSymmetry σ ∧ σ outerPoint = p := by
    rw [vertices_eq] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨id, ⟨continuousOn_id, bijOn_id _, bijOn_id _,
        fun z _ => isOrientationPreservingAt_id z, mapsTo_id _⟩, rfl⟩
    · exact ⟨ρ ∘ ρ, hρ.comp hρ, by simp [h0, h1]⟩
    · exact ⟨ρ, hρ, h0⟩
  obtain ⟨G, D, hG⟩ := Marking.exists_isStandardGraph_pants
  have hsub := BordismPresentation.openHoledDisc_subset 2 pantsHoles
  have hK : ∀ {z}, z ∈ holedDisc 2 pantsHoles → z ∈ pants.carrier := fun h => carrier_eq ▸ h
  have hlift : BijOn lift (holedDisc 2 pantsHoles) univ := by
    rw [← carrier_eq]
    exact ⟨mapsTo_univ _ _, injOn_lift, fun x _ => ⟨x, x.2, lift_val x⟩⟩
  obtain ⟨M, hM, -, hD⟩ := Marking.exists_of_homeomorph (X := eSurface) (φ := lift ∘ σ) hG
    ((continuousOn_lift.mono fun _ => hK).comp hc hb.mapsTo) (hlift.comp hb)
    (fun z hz => (preservesOrientationAt_lift (by
      rw [inner_eq]
      exact hbo.mapsTo hz)).comp_right (ho z hz))
    (fun z hz => by
      show (lift (σ z) : ℂ) ∈ vertices 2 pantsHoles
      rw [val_lift (vertices_subset (hv hz)).1]
      exact hv hz)
  obtain ⟨ha, -, v, hv₁, hv₂, -, rfl⟩ := hG
  have hout : -(2 : ℝ) * Complex.I = outerPoint := by simp [outerPoint]
  have hmem : outerPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  refine ⟨M, hM, fun q hq => ?_⟩
  rw [hD]
  simp only [image_singleton, mem_singleton_iff, exists_eq_left]
  rw [hout]
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases h : z = outerPoint
    · exact h ▸ rfl
    · have hzo := hbo.mapsTo (segment_sdiff_subset ha hv₁ hv₂ hmem ⟨hz, h⟩)
      rw [boundary_eq, mem_preimage, Function.comp_apply, val_lift (hK (hsub hzo))] at hq
      exact absurd (inner_eq ▸ hzo) hq.2
  · rintro rfl
    exact mem_image_of_mem (lift ∘ σ) (right_mem_segment ℝ v outerPoint)

/-! ### Classes of markings -/

/-- Property. The class of a marking without cuts remembers the distinguished boundary circle: a
pair of pants has markings without cuts of different classes. -/
theorem exists_mk_ne : ∃ M M' : Marking eSurface, M.curves = ∅ ∧ M'.curves = ∅ ∧
    (Quotient.mk _ M : MarkingClass eSurface) ≠ Quotient.mk _ M' := by
  have ho : outerPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  have hl : leftPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  obtain ⟨M, hM, hMd⟩ := exists_distinguished ho
  obtain ⟨M', hM', hMd'⟩ := exists_distinguished hl
  refine ⟨M, M', hM, hM', fun e => ?_⟩
  obtain ⟨h, -, -, -, -, hd⟩ := Quotient.exact e
  have hb : lift outerPoint ∈ (𝓡∂ 2).boundary Pants := by
    rw [boundary_eq, mem_preimage, val_lift (vertices_subset ho).1]
    exact vertices_subset ho
  obtain ⟨A, hA, hoA⟩ := (hMd _ hb).2 rfl
  have h1 := (hMd' _ hb).1 ⟨(h : Pants ≃ₜ Pants) '' A, hd ▸ mem_image_of_mem _ hA,
    lift outerPoint, hoA, h.2 _ hb⟩
  have h2 := congrArg Complex.re (injOn_lift (vertices_subset ho).1 (vertices_subset hl).1 h1)
  simp [outerPoint, leftPoint] at h2

/-- A marking of the pair of pants by the standard seams. -/
theorem exists_seams : ∃ M : Marking eSurface IsPantsTriangle,
    M.edges = (fun s => lift '' s) '' standardSeams := by
  have hG : IsPantsTriangle 2 pantsHoles standardSeams ∅ :=
    ⟨rfl, rfl, rfl, isPantsSeams_standardSeams⟩
  obtain ⟨M, -, hM, -⟩ := Marking.exists_of_isPieceChart (X := eSurface) (ψ := lift) hG
    (by simpa only [empty_union] using isPieceChart_lift)
    (Marking.image_openHoledDisc_eq isOfType_pantsSurface isPieceChart_lift) (empty_subset _)
    fun A hA => by
      rw [← inner_eq]
      exact (seams_subset isPantsSeams_standardSeams hA).2
  exact ⟨M, hM⟩

/-- Example. Two different markings may have one class: a turn of a small disc inside the pair of
pants moves a seam, and an isotopy undoes it. -/
theorem exists_mk_eq_ne : ∃ M M' : Marking eSurface IsPantsTriangle,
    (Quotient.mk _ M : MarkingClass eSurface IsPantsTriangle) = Quotient.mk _ M' ∧
      M.edges ≠ M'.edges := by
  obtain ⟨M, hM⟩ := exists_seams
  let e := Marking.seamEquiv (X := eSurface) isOfType_pantsSurface (by norm_num)
  obtain ⟨N, hN, hne⟩ := BordismPresentation.InteriorTurn.exists_isotopic_ne (M := e.symm M) hM
  exact ⟨e N, e (e.symm M),
    Quotient.sound ((Marking.seamEquiv_equiv_iff _ _).2 (Quotient.exact hN)), hne⟩

open BordismPresentation.TwistShift in
/-- Property. An isotopy fixes the boundary pointwise: the full turn of the inside of a circle
parallel to the outer circle, which is isotopic to the identity if that circle may turn, changes
the class of a marking with the standard seams. -/
theorem mk_ne_of_turn : ∀ (M M' : Marking eSurface IsPantsTriangle) (g : Pants ≃ₜ Pants),
    M.edges = (fun s => lift '' s) '' standardSeams → Marking.IsImage g M M' →
      (∀ x : Pants, (g x : ℂ) = Circle.exp (-(2 * Real.pi *
        AnnulusTwist.profile (19 - 10 * ‖(x : ℂ)‖))) * (x : ℂ)) →
      (Quotient.mk _ M : MarkingClass eSurface IsPantsTriangle) ≠ Quotient.mk _ M' := by
  intro M M' g hM hg hform e
  obtain ⟨k, hk, hkM⟩ := Quotient.exact e
  obtain ⟨hgf, hgv⟩ := isShift_of_turn hform
  have hk0 : IsShift (k : Pants ≃ₜ Pants) 0 :=
    isShift_one.of_isotopic le_rfl (Homeomorph.mem_isotopicToOne.1 hk).symm
  have e0 := shift_eq_of_images hgf k.2 (by rw [← hM, ← hg.2.2.1, hkM.2.2.1]) hgv hk0
  linarith [Real.pi_pos]

end Pants

section Annulus

open AnnulusModel
open scoped ComplexConjugate

/-- The disc of radius `1` with a hole about `0` is the annulus `1/2 ≤ |z| ≤ 1`. -/
theorem mem_holedDisc_one {z : ℂ} : z ∈ holedDisc 1 {0} ↔ 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  simp [holedDisc, and_comm]

theorem mem_openHoledDisc_one {z : ℂ} : z ∈ openHoledDisc 1 {0} ↔ 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 := by
  simp [openHoledDisc, and_comm]

/-- The standard annulus is mapped to the annulus `1 ≤ |z| ≤ 2` so that the orientation is preserved
and the ray with the marked points is stretched. -/
theorem exists_annulusChart : ∃ φ : ℂ → Annulus, ContinuousOn φ (holedDisc 1 {0}) ∧
    BijOn φ (holedDisc 1 {0}) univ ∧
    (∀ z ∈ openHoledDisc 1 {0}, PreservesOrientationAt eSurface.orientation φ z) ∧
    ∀ t ∈ Icc (1 / 2 : ℝ) 1, (φ (-(t * Complex.I)) : ℂ) = -(2 * t * Complex.I) := by
  classical
  have h1 : (1 : ℂ) ∈ annulus.carrier := mem_carrier.2 (by simp)
  let φ : ℂ → Annulus := fun z => if h : 2 * z ∈ annulus.carrier then ⟨2 * z, h⟩ else ⟨1, h1⟩
  have hφ : ∀ {z}, z ∈ holedDisc 1 {0} → (φ z : ℂ) = 2 * z := fun {z} hz => by
    have : 2 * z ∈ annulus.carrier := by
      rw [mem_carrier, norm_mul, RCLike.norm_ofNat]
      have := mem_holedDisc_one.1 hz
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    simp [φ, this]
  have hc : ContinuousOn φ (holedDisc 1 {0}) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((continuousOn_const.mul continuousOn_id).congr fun z hz => hφ hz)
  have hb : BijOn φ (holedDisc 1 {0}) univ := by
    refine ⟨mapsTo_univ _ _, fun z hz w hw h => ?_, fun p _ => ⟨p / 2, ?_, ?_⟩⟩
    · have := congrArg Subtype.val h
      rw [hφ hz, hφ hw] at this
      simpa using this
    · have := mem_carrier.1 p.2
      rw [mem_holedDisc_one, norm_div, RCLike.norm_ofNat]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := mem_carrier.1 p.2
      refine Subtype.ext ((hφ ?_).trans (by ring))
      rw [mem_holedDisc_one, norm_div, RCLike.norm_ofNat]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsub := BordismPresentation.openHoledDisc_subset 1 {0}
  have hU : IsOpen (openHoledDisc 1 {0}) := by
    rw [show openHoledDisc 1 {0} = {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} from
      Set.ext fun _ => mem_openHoledDisc_one]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hK : IsPreconnected (openHoledDisc 1 {0}) := by
    rw [show openHoledDisc 1 {0} = {z | 1 / 2 < ‖z - 0‖ ∧ ‖z - 0‖ < 1} from
      Set.ext fun _ => by simp [mem_openHoledDisc_one]]
    exact TwoHoleDisc.isPreconnected_annulusAround 0 (by norm_num)
  have hneg : ∀ {z : ℂ}, z ∈ openHoledDisc 1 {0} → -z ∈ openHoledDisc 1 {0} := fun h => by
    rwa [mem_openHoledDisc_one, norm_neg, ← mem_openHoledDisc_one]
  have hray : ∀ t ∈ Icc (1 / 2 : ℝ) 1, -(t * Complex.I) ∈ holedDisc 1 {0} := fun t ht => by
    rw [mem_holedDisc_one, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.1])]
    exact ht
  have h34 : (3 / 4 : ℂ) ∈ openHoledDisc 1 {0} := by
    rw [mem_openHoledDisc_one]
    norm_num
  rcases BordismPresentation.preservesOrientationAt_or_conj finrank_euclideanSpace_fin
    eSurface.orientation hU (hc.mono hsub) (hb.injOn.mono hsub) h34 with h | h
  · exact ⟨φ, hc, hb, fun z hz => BordismPresentation.preservesOrientationAt_of_isPreconnected
      finrank_euclideanSpace_fin hU (hc.mono hsub) (hb.injOn.mono hsub) hK subset_rfl h34 h hz,
      fun t ht => by rw [hφ (hray t ht)]; ring⟩
  · have hconj' : ∀ {z : ℂ}, z ∈ openHoledDisc 1 {0} → conj z ∈ openHoledDisc 1 {0} := fun h => by
      rwa [mem_openHoledDisc_one, Complex.norm_conj, ← mem_openHoledDisc_one]
    have hm : MapsTo (fun z => -conj z) (holedDisc 1 {0}) (holedDisc 1 {0}) := fun z hz => by
      rwa [mem_holedDisc_one, norm_neg, Complex.norm_conj, ← mem_holedDisc_one]
    refine ⟨fun z => φ (-conj z), hc.comp (by fun_prop) hm,
      hb.comp ⟨hm, fun z _ w _ e => (starRingEnd ℂ).injective (neg_injective e),
        fun z hz => ⟨_, hm hz, by simp⟩⟩,
      fun z hz => ?_, fun t ht => ?_⟩
    · have h' := BordismPresentation.preservesOrientationAt_of_isPreconnected
        finrank_euclideanSpace_fin hU
        ((hc.mono hsub).comp Complex.continuous_conj.continuousOn fun _ => hconj')
        ((hb.injOn.mono hsub).comp (starRingEnd ℂ).injective.injOn fun _ => hconj')
        hK subset_rfl (hconj' h34) h (hneg hz)
      exact (h'.comp_right (Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_neg z)
        (by norm_num) (.of_forall fun _ => continuousAt_neg))).congr
          (.of_forall fun w => by simp)
    · beta_reduce
      rw [show -conj (-(t * Complex.I)) = -(t * Complex.I) by simp, hφ (hray t ht)]
      ring

/-- Property. The class of a marking remembers the distinguished edge, and not only the edges: an
annulus has two markings with the same edges and different classes. -/
theorem exists_edges_eq_mk_ne : ∃ M M' : Marking AnnulusModel.eSurface,
    M.curves = ∅ ∧ M'.curves = ∅ ∧ M.edges = M'.edges ∧
      (Quotient.mk _ M : MarkingClass AnnulusModel.eSurface) ≠ Quotient.mk _ M' := by
  obtain ⟨φ, hc, hb, ho, hray⟩ := exists_annulusChart
  -- The vertex at height `r` is fixed by the map `σ`, which exchanges the two circles.
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr : r * r = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hr0 : 0 < r := by positivity
  have hr1 : 1 / 2 < r := by nlinarith
  have hr2 : r < 1 := by nlinarith
  let L : ℝ →ₗ[ℝ] ℂ := LinearMap.toSpanSingleton ℝ ℂ (-Complex.I)
  have hL : ∀ t, L t = -(t * Complex.I) := fun t => by simp [L]
  let σ : ℂ → ℂ := fun z => -(2 * z)⁻¹
  have hσσ : ∀ z, σ (σ z) = z := fun z => by
    simp [σ]
    ring
  have hσL : ∀ t, σ (L t) = L (2 * t)⁻¹ := fun t => by
    rw [hL, hL]
    simp [σ]
    ring
  have hn : ∀ {z : ℂ}, 0 < ‖z‖ → ‖z‖ * ‖σ z‖ = 1 / 2 := fun {z} hz => by
    simp only [σ, norm_neg, norm_inv, norm_mul, RCLike.norm_ofNat]
    field_simp
  have h0 : ∀ {z : ℂ}, z ∈ holedDisc 1 {0} → 0 < ‖z‖ := fun hz => by
    linarith [(mem_holedDisc_one.1 hz).1]
  have hm : MapsTo σ (holedDisc 1 {0}) (holedDisc 1 {0}) := fun z hz => by
    have h1 := mem_holedDisc_one.1 hz
    have h2 := hn (h0 hz)
    exact mem_holedDisc_one.2 ⟨by nlinarith [norm_nonneg (σ z)], by nlinarith [norm_nonneg (σ z)]⟩
  have hsub := BordismPresentation.openHoledDisc_subset 1 {0}
  have hmo : MapsTo σ (openHoledDisc 1 {0}) (openHoledDisc 1 {0}) := fun z hz => by
    have h1 := mem_openHoledDisc_one.1 hz
    have h2 := hn (h0 (hsub hz))
    exact mem_openHoledDisc_one.2
      ⟨by nlinarith [norm_nonneg (σ z)], by nlinarith [norm_nonneg (σ z)]⟩
  -- The two edges of the standard graph lie on one ray and are exchanged by `σ`.
  set A : Set ℂ := segment ℝ (L r) (-((1 : ℝ) : ℂ) * Complex.I) with hA
  set B : Set ℂ := segment ℝ (L r) (0 - Complex.I / 2) with hB
  have hseg : ∀ a b, L '' segment ℝ a b = segment ℝ (L a) (L b) :=
    image_segment ℝ L.toAffineMap
  have hA' : A = L '' Icc r 1 := by
    rw [← segment_eq_Icc hr2.le, hseg, hA, hL 1]
    simp
  have hB' : B = L '' Icc (1 / 2) r := by
    rw [← segment_eq_Icc hr1.le, hseg, segment_symm, hB, hL (1 / 2)]
    congr 1
    push_cast
    ring
  have hAB : σ '' A = B := by
    refine subset_antisymm ?_ fun z hz => ⟨σ z, ?_, hσσ z⟩
    · rw [hA', hB']
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have h0 : 0 < t := hr0.trans_le ht.1
      have h2 : t * (2 * t)⁻¹ = 1 / 2 := by field_simp
      exact hσL t ▸ mem_image_of_mem L ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    · rw [hB'] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have h0 : 0 < t := by linarith [ht.1]
      have h2 : t * (2 * t)⁻¹ = 1 / 2 := by field_simp
      rw [hA']
      exact hσL t ▸ mem_image_of_mem L ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hBA : σ '' B = A := by rw [← hAB, image_image]; simp [hσσ]
  have hG : IsStandardGraph 1 {0} {A, B} {A} := by
    refine ⟨by norm_num, by simp, L r, ?_, ?_, ?_, rfl⟩
    · rw [hL]
      simpa [abs_of_pos hr0] using hr2
    · rw [hL]
      simp
      linarith
    · simp [vertices, image_insert_eq, hA, hB]
  have hφL : ∀ t ∈ Icc (1 / 2 : ℝ) 1, (φ (L t) : ℂ) = -(2 * t * Complex.I) := fun t ht => by
    rw [hL, hray t ht]
  have hmark : ∀ t, t = 1 ∨ t = 1 / 2 → φ (L t) ∈ eSurface.markedPoints := by
    rintro _ (rfl | rfl)
    · exact Or.inr (by rw [hφL 1 (by norm_num)]; simp)
    · exact Or.inl (by rw [hφL (1 / 2) (by norm_num)]; simp)
  have hvert : ∀ z ∈ vertices 1 {0}, ∃ t, (t = 1 ∨ t = 1 / 2) ∧ z = L t := by
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · exact ⟨1, .inl rfl, by simp [hL]⟩
    · obtain rfl : w = 0 := by simpa using hw
      exact ⟨1 / 2, .inr rfl, by simp [hL]; ring⟩
  have hσ : ∀ {z : ℂ}, z ≠ 0 → HasDerivAt σ (-(-(2 * 1) / (2 * z) ^ 2)) z := fun {z} hz =>
    (((hasDerivAt_id z).const_mul 2).inv (mul_ne_zero two_ne_zero hz)).neg
  obtain ⟨M, hM, hMe, hMd⟩ := Marking.exists_of_homeomorph (X := eSurface) hG hc hb ho
    fun z hz => by
      obtain ⟨t, ht, rfl⟩ := hvert z hz
      exact hmark t ht
  obtain ⟨M', hM', hMe', hMd'⟩ := Marking.exists_of_homeomorph (X := eSurface) (φ := φ ∘ σ) hG
    (hc.comp (fun z hz => (hσ (norm_pos_iff.1 (h0 hz))).continuousAt.continuousWithinAt) hm)
    (hb.comp ⟨hm, fun z _ w _ e => by rw [← hσσ z, e, hσσ], fun z hz => ⟨_, hm hz, hσσ z⟩⟩)
    (fun z hz => by
      have hz0 := norm_pos_iff.1 (h0 (hsub hz))
      refine (ho _ (hmo hz)).comp_right (Complex.isOrientationPreservingAt_of_hasDerivAt (hσ hz0)
        (by simpa using hz0) ?_)
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using (hσ hw).continuousAt)
    fun z hz => by
      obtain ⟨t, ht, rfl⟩ := hvert z hz
      rw [Function.comp_apply, hσL]
      exact hmark _ (by rcases ht with rfl | rfl <;> norm_num)
  refine ⟨M, M', hM, hM', ?_, fun e => ?_⟩
  · rw [hMe, hMe', image_pair, image_pair, image_comp φ σ, image_comp φ σ, hAB, hBA, pair_comm]
  · obtain ⟨h, -, -, -, -, hd⟩ := Quotient.exact e
    rw [hMd, hMd', image_singleton, image_singleton, image_singleton, image_comp φ σ, hAB,
      singleton_eq_singleton_iff] at hd
    have h1 : φ (L 1) ∈ (𝓡∂ 2).boundary Annulus := eSurface.markedPoints_subset (hmark 1 (.inl rfl))
    obtain ⟨_, hz, hp⟩ : φ (L 1) ∈ φ '' B := by
      rw [hd, hA']
      exact ⟨_, mem_image_of_mem φ (mem_image_of_mem L (right_mem_Icc.2 hr2.le)), h.2 _ h1⟩
    rw [hB'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have := congrArg Complex.im (congrArg Subtype.val hp)
    rw [hφL t ⟨ht.1, ht.2.trans hr2.le⟩, hφL 1 (by norm_num)] at this
    simp at this
    linarith [ht.2]

end Annulus

/-- Property. The homeomorphisms which preserve the orientation and fix the boundary act on the
markings. -/
theorem exists_isImage [FiniteDimensional ℝ E] (h : homeoGroup X.orientation (∅ : Set S))
    (M : Marking X 𝒢) : ∃ M' : Marking X 𝒢, Marking.IsImage (h : S ≃ₜ S) M M' :=
  M.exists_isImage h

/-- Link. Forgetting the graph is a map from the classes of markings to the cut systems up to
isotopy. -/
theorem exists_forget (hS : IsOfType S g n 0) :
    ∃ π : MarkingClass X 𝒢 → X.CutSystem, ∀ M : Marking X 𝒢,
      π (Quotient.mk _ M) = .mk M.curves (M.isCutSystem hS) := by
  refine ⟨Quotient.lift (fun M : Marking X 𝒢 => .mk M.curves (M.isCutSystem hS))
    fun M M' ⟨h, hh, hM⟩ => Quotient.sound ?_, fun M => rfl⟩
  have := X.compactSpace
  obtain ⟨F, h0, h1, hF⟩ :=
    Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hh).symm
  choose k hk hkF using hF
  refine ⟨k, by simpa only [hkF] using F.continuous, Homeomorph.ext fun x => (hkF 0 x).trans (h0 x),
    ⟨univ, isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩, ?_⟩
  rw [show k 1 = (h : S ≃ₜ S) from Homeomorph.ext fun x => (hkF 1 x).trans (h1 x)]
  exact image_sUnion.trans (congrArg sUnion hM.1.symm)

end

end FurtherTheory.GraphMarkingSanity
