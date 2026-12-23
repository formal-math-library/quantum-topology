/-
Tests for cut systems of extended surfaces.
-/
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.FurtherProofs.SurfaceCuts.SmallCircles
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.PantsSurface
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.WajnrybExamples
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Sum
import Canon.Surface.ESurfaceCutSystem
import Canon.Surface.Torus

/-!
# Tests for cut systems of extended surfaces

* The torus without cuts is no cut system.  A meridian is one, and it is minimal; two parallel
  meridians are another, in which either may be removed, so it is not minimal.
* The pair of pants, a surface with boundary, has a minimal cut system without cuts and the
  non-minimal one of a circle round its two holes.
* Disjoint curves on the sphere are always a cut system, and the minimal one has no cuts.
* Cuts may be added to a cut system; removability and minimality do not change under isotopy
  or under mapping classes.
* The mapping class of a shear of the torus carries the meridian to another cut system.
* Genus zero is asked of each piece: two spheres without cuts are a cut system.
* An isotopy moves all cuts at once: isotopic cuts one by one do not make isotopic cut systems.
-/

namespace Surface.ESurfaceCutSystemSanity

open scoped Manifold ContDiff
open Set Function Topology ESurface

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- Property. Further disjoint cuts in the interior may be added to a cut system: removable
cuts are allowed. -/
theorem isCutSystem_of_subset {C D : Set (Set S)} (hC : X.IsCutSystem C) (hCD : C ⊆ D)
    (hD : D.Finite) (hs : ∀ c ∈ D, IsSimpleClosedCurve c)
    (hb : ∀ c ∈ D, Disjoint c (I.boundary S)) (hd : D.Pairwise Disjoint) : X.IsCutSystem D :=
  ⟨hD, hs, hb, hd, fun x hx => by
    have hsub : (⋃₀ D)ᶜ ⊆ (⋃₀ C)ᶜ := compl_subset_compl.2 (sUnion_mono hCD)
    exact exists_isEmbedding_sphere_mono (connectedComponentIn_mono x hsub)
      (hC.planar x (hsub hx))⟩

/-- The cuts of a family are the components of its union. -/
theorem eq_of_sUnion_eq {C D : Set (Set S)} (hC : X.IsCutSystem C) (hD : X.IsCutSystem D)
    (h : ⋃₀ C = ⋃₀ D) : C = D := by
  suffices ∀ {C D : Set (Set S)}, X.IsCutSystem C → X.IsCutSystem D → ⋃₀ C = ⋃₀ D → C ⊆ D from
    (this hC hD h).antisymm (this hD hC h.symm)
  intro C D hC hD h c hc
  have := X.t2Space
  obtain ⟨η, hη, hr⟩ := hC.isSimpleClosedCurve c hc
  have hcl : ∀ d ∈ D, IsClosed d := fun d hd => by
    obtain ⟨θ, hθ, e⟩ := hD.isSimpleClosedCurve d hd
    exact e ▸ (isCompact_range hθ.continuous).isClosed
  obtain ⟨x, hx⟩ : c.Nonempty := hr ▸ range_nonempty η
  obtain ⟨d, hd, hxd⟩ : x ∈ ⋃₀ D := h ▸ mem_sUnion_of_mem hx hc
  have hsub : c ⊆ d := by
    refine fun y hy => by_contra fun hyd => ?_
    have hrest : IsClosed (⋃₀ (D \ {d})) := by
      rw [sUnion_eq_biUnion]
      exact (hD.finite.subset sdiff_subset).isClosed_biUnion fun e he => hcl e he.1
    obtain ⟨z, -, hzd, e, he, hze⟩ := isPreconnected_closed_iff.1
      (hr ▸ (isConnected_range hη.continuous).isPreconnected) d _ (hcl d hd) hrest
      (fun z hz => by
        obtain ⟨e, he, hze⟩ : z ∈ ⋃₀ D := h ▸ mem_sUnion_of_mem hz hc
        rcases eq_or_ne e d with rfl | hed
        exacts [Or.inl hze, Or.inr ⟨e, ⟨he, hed⟩, hze⟩])
      ⟨x, hx, hxd⟩ ⟨y, hy, by
        obtain ⟨e, he, hye⟩ : y ∈ ⋃₀ D := h ▸ mem_sUnion_of_mem hy hc
        exact ⟨e, ⟨he, fun e' => hyd (e' ▸ hye)⟩, hye⟩⟩
    exact disjoint_left.1 (hD.pairwise_disjoint hd he.1 fun e' => he.2 e'.symm) hzd hze
  exact Annulus.eq_of_subset (hD.isSimpleClosedCurve d hd) (hC.isSimpleClosedCurve c hc) hsub ▸ hd

/-- A homeomorphism of an e-surface maps the boundary onto itself. -/
theorem image_boundary (X : ESurface I S) (h : S ≃ₜ S) : h '' I.boundary S = I.boundary S := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  simp [isPlanarAt_homeomorph_iff]

/-- Property. Minimality is one property of the isotopy class: isotopies carry removable cuts to
removable cuts, so every representing family has none as soon as one has none. -/
theorem isMinimal_mk_iff {C : Set (Set S)} (hC : X.IsCutSystem C) :
    (ESurface.CutSystem.mk C hC).IsMinimal ↔ ∀ c, ¬ X.IsRemovableCut C c := by
  refine ⟨fun ⟨D, hD, he, hmin⟩ c hc => ?_, fun h => ⟨C, hC, rfl, h⟩⟩
  obtain ⟨h, -, -, -, h1⟩ := Quotient.exact he.symm
  have hb := image_boundary X (h 1)
  have himg : (fun c => h 1 '' c) '' C = D :=
    eq_of_sUnion_eq (hC.image _ hb) hD (image_sUnion.symm.trans h1)
  refine hmin (h 1 '' c) ⟨himg ▸ mem_image_of_mem _ hc.1, ?_⟩
  have := hc.2.image _ hb
  rwa [image_sdiff fun a b e => (h 1).injective.image_injective e, image_singleton, himg] at this

/-- Property. Mapping classes carry minimal cut systems to minimal cut systems. -/
theorem isMinimal_smul [FiniteDimensional ℝ E] {P : Set S} (φ : HomeoMod X.orientation P)
    {s : X.CutSystem} (h : s.IsMinimal) : (φ • s).IsMinimal := by
  obtain ⟨C, hC, rfl, hmin⟩ := h
  induction φ using QuotientGroup.induction_on with
  | H f =>
    rw [ESurface.CutSystem.mk_smul_mk]
    have hi : Injective fun c : Set S => (f : S ≃ₜ S) '' c := fun a b e =>
      (f : S ≃ₜ S).injective.image_injective e
    refine (isMinimal_mk_iff _).2 fun d hd => ?_
    obtain ⟨c, hc, rfl⟩ := hd.1
    refine hmin c ⟨hc, ?_⟩
    have := hd.2.image (f : S ≃ₜ S).symm (image_boundary X _)
    rwa [← image_singleton (f := fun c : Set S => (f : S ≃ₜ S) '' c), ← image_sdiff hi, image_image,
      show (fun c : Set S => (f : S ≃ₜ S).symm '' ((f : S ≃ₜ S) '' c)) = id by
        funext c; simp [image_image], image_id] at this

end General

/-! ### The torus -/

section Torus

/-- The torus as an e-surface, without marked points. -/
def torus : ESurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  orientation := torusOrientation
  finrank_eq_two := by simp
  t2Space := inferInstance
  compactSpace := inferInstance
  markedPoints := ∅
  markedPoints_subset := empty_subset _
  existsUnique_markedPoint x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- The meridian at height `a`. -/
def meridian (a : Circle) : Set (Circle × Circle) := {p | p.2 = a}

theorem isSimpleClosedCurve_meridian (a : Circle) : IsSimpleClosedCurve (meridian a) :=
  ⟨fun z => (z, a), isEmbedding_prodMkLeft a, by ext ⟨z, w⟩; simp [meridian, eq_comm]⟩

theorem disjoint_meridian {a b : Circle} (h : a ≠ b) : Disjoint (meridian a) (meridian b) :=
  disjoint_left.2 fun _ ha hb => h ((Eq.symm ha).trans hb)

/-- Example. One meridian is a cut system of the torus. -/
theorem torus_isCutSystem_meridian : torus.IsCutSystem {meridian 1} :=
  ⟨finite_singleton _, by simpa using isSimpleClosedCurve_meridian 1,
    by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], pairwise_singleton _ _,
    fun x hx => by
      refine exists_isEmbedding_sphere_mono (connectedComponentIn_subset _ _) ?_
      rw [sUnion_singleton]
      exact exists_isEmbedding_compl_meridian⟩

/-- Non-example. The torus without cuts is no cut system, its genus being one. -/
theorem torus_not_isCutSystem_empty : ¬ torus.IsCutSystem ∅ := by
  intro h
  obtain ⟨f, hf⟩ := h.planar (1, 1) (by simp)
  have hu : connectedComponentIn (⋃₀ (∅ : Set (Set (Circle × Circle))))ᶜ (1, 1) = univ := by
    rw [sUnion_empty, compl_empty, connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  refine not_isEmbedding_sphere_of_isPreconnected_diff isPlanarAt_circle_prod_circle isOpen_univ
    (isSimpleClosedCurve_meridian 1) (subset_univ _) ?_ _
    (hf.comp (Homeomorph.setCongr hu.symm).isEmbedding)
  rw [← compl_eq_univ_sdiff]
  exact isConnected_compl_torus_meridian.isPreconnected

/-- Example. The cut system of one meridian is minimal. -/
theorem torus_isMinimal_meridian :
    (ESurface.CutSystem.mk {meridian 1} torus_isCutSystem_meridian).IsMinimal :=
  (isMinimal_mk_iff _).2 fun c ⟨hc, hrest⟩ =>
    torus_not_isCutSystem_empty (by rwa [mem_singleton_iff.1 hc, sdiff_self] at hrest)

theorem neg_one_ne_one : (-1 : Circle) ≠ 1 := Circle.neg_ne_self 1

/-- Example. Two parallel meridians are a cut system, though they are isotopic to each other. -/
theorem torus_isCutSystem_parallel : torus.IsCutSystem {meridian 1, meridian (-1)} :=
  isCutSystem_of_subset torus_isCutSystem_meridian (by simp) (toFinite _)
    (by simp [isSimpleClosedCurve_meridian])
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
    (pairwise_pair.2 fun _ => ⟨disjoint_meridian neg_one_ne_one.symm,
      disjoint_meridian neg_one_ne_one⟩)

theorem meridian_ne : meridian (-1) ≠ meridian 1 := fun h =>
  neg_one_ne_one (show ((1 : Circle), (-1 : Circle)) ∈ meridian 1 from h ▸ rfl)

/-- Example. Either of two parallel meridians is removable. -/
theorem torus_isRemovableCut_parallel :
    torus.IsRemovableCut {meridian 1, meridian (-1)} (meridian (-1)) := by
  refine ⟨Or.inr rfl, ?_⟩
  rw [pair_comm, insert_sdiff_of_mem _ (mem_singleton _),
    sdiff_singleton_eq_self (by simpa using meridian_ne)]
  exact torus_isCutSystem_meridian

/-- Non-example. The only cut of a single meridian is not removable. -/
theorem torus_not_isRemovableCut : ¬ torus.IsRemovableCut {meridian 1} (meridian 1) :=
  fun h => torus_not_isCutSystem_empty (by simpa using h.2)

/-- Non-example. Two parallel meridians are not minimal. -/
theorem torus_not_isMinimal_parallel :
    ¬ (ESurface.CutSystem.mk _ torus_isCutSystem_parallel).IsMinimal := fun h =>
  (isMinimal_mk_iff _).1 h _ torus_isRemovableCut_parallel

/-- Property. Cut systems of one and of two parallel meridians are different elements of
`C(Σ)`. -/
theorem torus_meridian_ne_parallel :
    ESurface.CutSystem.mk _ torus_isCutSystem_meridian ≠
      ESurface.CutSystem.mk _ torus_isCutSystem_parallel :=
  fun h => torus_not_isMinimal_parallel (h ▸ torus_isMinimal_meridian)

/-- The rotations of the second factor. -/
def rotate (u : Circle) : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft u)

/-- Property. The meridians at two heights are one cut system up to isotopy: a rotation carries the
one onto the other. -/
theorem torus_meridian_isotopic :
    ∃ h : torus.IsCutSystem {meridian (-1)},
      ESurface.CutSystem.mk _ torus_isCutSystem_meridian = ESurface.CutSystem.mk _ h := by
  have himg : rotate (-1) '' meridian 1 = meridian (-1) := by
    ext ⟨a, b⟩
    simp [rotate, meridian, eq_comm]
  have hC := torus_isCutSystem_meridian.image (rotate (-1)) (image_boundary torus _)
  rw [image_singleton, himg] at hC
  refine ⟨hC, Quotient.sound (show IsotopicWithCompactSupport _ _ from ?_)⟩
  simp only [sUnion_singleton]
  have h := IsotopicWithCompactSupport.of_family
    (fun t : unitInterval => rotate (Circle.exp ((t : ℝ) * Real.pi))) ?_ ?_ isCompact_univ
    (fun _ x hx => absurd trivial hx) (meridian 1)
  · simpa [show Circle.exp Real.pi = -1 from Circle.ext (by simp [Complex.exp_pi_mul_I]),
      himg] using h
  · exact (continuous_fst.comp continuous_snd).prodMk
      ((Circle.exp.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
        (continuous_snd.comp continuous_snd))
  · ext p <;> simp [rotate]

/-- Non-example. A meridian and a longitude meet and are no cut system. -/
theorem torus_not_isCutSystem_crossing :
    ¬ torus.IsCutSystem {meridian 1, {p : Circle × Circle | p.1 = 1}} := fun h => by
  have hne : meridian 1 ≠ {p : Circle × Circle | p.1 = 1} := fun e =>
    neg_one_ne_one (show ((-1 : Circle), (1 : Circle)) ∈ {p : Circle × Circle | p.1 = 1} from
      e ▸ rfl)
  exact disjoint_left.1 (h.pairwise_disjoint (Or.inl rfl) (Or.inr rfl) hne)
    (show ((1 : Circle), (1 : Circle)) ∈ meridian 1 from rfl) rfl

/-- The meridian at height `1` is the horizontal circle of the shear. -/
theorem meridian_eq_horizontal : meridian 1 = WajnrybExamples.horizontal := rfl

/-- Example. The mapping class of the shear moves the cut system of a meridian. -/
theorem torus_shear_smul_ne :
    (QuotientGroup.mk WajnrybExamples.shear : HomeoMod torus.orientation ∅) •
      ESurface.CutSystem.mk _ torus_isCutSystem_meridian ≠
        ESurface.CutSystem.mk _ torus_isCutSystem_meridian := by
  erw [ESurface.CutSystem.mk_smul_mk]
  intro h
  have h' : IsotopicWithCompactSupport _ _ := Quotient.exact h
  simp only [image_singleton, sUnion_singleton] at h'
  have h0 : meridian 1 = range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)) := by
    ext ⟨a, b⟩
    simp [meridian, eq_comm]
  have hs : (WajnrybExamples.shear : Circle × Circle ≃ₜ Circle × Circle) '' meridian 1 =
      range fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ)) := by
    rw [meridian_eq_horizontal, WajnrybExamples.shear_image.1]
  have e := geometricIntersection_congr_left h' (meridian 1)
  rw [hs, h0, geometricIntersection_torus_slope isCoprime_one_left isCoprime_one_left,
    geometricIntersection_torus_slope isCoprime_one_left isCoprime_one_left] at e
  simp at e

/-- Property. An isotopy moves all cuts of a system at once: two parallel meridians with two small
circles on the same side of them, and with one small circle on each side, are different cut
systems, though each cut of the one is isotopic to a cut of the other. -/
theorem torus_mk_together_ne_mk_apart :
    ∃ (h : torus.IsCutSystem FurtherProofs.SurfaceCuts.together)
      (h' : torus.IsCutSystem FurtherProofs.SurfaceCuts.apart),
      ESurface.CutSystem.mk _ h ≠ ESurface.CutSystem.mk _ h' := by
  have key : ∀ {s t : Set (Circle × Circle)}, IsSimpleClosedCurve s → IsSimpleClosedCurve t →
      ({meridian 1, meridian (-1), s, t} : Set (Set (Circle × Circle))).Pairwise Disjoint →
      torus.IsCutSystem {meridian 1, meridian (-1), s, t} := fun hs ht h =>
    isCutSystem_of_subset torus_isCutSystem_meridian (by simp) (toFinite _)
      (by simp [isSimpleClosedCurve_meridian, hs, ht])
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) h
  have hC := key (FurtherProofs.SurfaceCuts.isSimpleClosedCurve_smallCircle _ _)
    (FurtherProofs.SurfaceCuts.isSimpleClosedCurve_smallCircle _ _)
    FurtherProofs.SurfaceCuts.pairwise_disjoint_together
  have hD := key (FurtherProofs.SurfaceCuts.isSimpleClosedCurve_smallCircle _ _)
    (FurtherProofs.SurfaceCuts.isSimpleClosedCurve_smallCircle _ _)
    FurtherProofs.SurfaceCuts.pairwise_disjoint_apart
  refine ⟨hC, hD, fun h => ?_⟩
  obtain ⟨g, -, -, -, h1⟩ := Quotient.exact h
  exact FurtherProofs.SurfaceCuts.image_together_ne_apart (g 1)
    (eq_of_sUnion_eq (hC.image _ (image_boundary torus _)) hD (image_sUnion.symm.trans h1))

end Torus

/-! ### The pair of pants -/

section Pants

open PantsModel Metric

/-- Example. A pair of pants, each circle marked at its lowest point. -/
def markedPants : ESurface (𝓡∂ 2) Pants where
  orientation := pants.orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := pants.compactSpace (by simp [pants])
  markedPoints := Subtype.val ⁻¹' Planar.vertices 2 Planar.pantsHoles
  markedPoints_subset p hp := by
    rw [PantsModel.boundary_eq]
    exact vertices_subset hp
  existsUnique_markedPoint := existsUnique_vertex

/-- The circle of radius `7 / 4`, round both holes. -/
def roundBoth : Set Pants := Subtype.val ⁻¹' sphere (0 : ℂ) (7 / 4)

theorem sphere_subset_inner : sphere (0 : ℂ) (7 / 4) ⊆ pants.inner := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  rw [inner_eq]
  refine ⟨by simp [hz]; norm_num, ?_⟩
  simp only [Planar.pantsHoles, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop,
    mem_closedBall, dist_eq_norm, not_exists, not_and, not_le]
  have h1 := norm_add_le (z - 1) 1
  have h2 := norm_add_le (z + 1) (-1)
  rintro _ (rfl | rfl) <;> simp at h1 h2 ⊢ <;> linarith

theorem isSimpleClosedCurve_roundBoth : IsSimpleClosedCurve roundBoth := by
  obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_sphere (0 : ℂ) (by norm_num : (0 : ℝ) < 7 / 4)
  have hin : ∀ t, γ t ∈ pants.carrier := fun t =>
    pants.inner_subset_carrier (sphere_subset_inner (hr ▸ mem_range_self t))
  refine ⟨codRestrict γ _ hin, hγ.codRestrict _ _, ?_⟩
  ext p
  simp only [roundBoth, mem_preimage, ← hr, mem_range]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩

/-- Example. A pair of pants is planar, so no cuts are a cut system of it. -/
theorem pants_isCutSystem_empty : markedPants.IsCutSystem ∅ :=
  ⟨finite_empty, by simp, by simp, pairwise_empty _, fun x _ => by
    obtain ⟨f, hf⟩ := exists_isEmbedding_complex_sphere
    exact ⟨fun p => f p.1.1, hf.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)⟩⟩

/-- Example. A circle round both holes of a pair of pants is a cut system, of one cut parallel
to the boundary. -/
theorem pants_isCutSystem_roundBoth : markedPants.IsCutSystem {roundBoth} :=
  isCutSystem_of_subset pants_isCutSystem_empty (empty_subset _) (finite_singleton _)
    (by simpa using isSimpleClosedCurve_roundBoth)
    (by
      simp only [mem_singleton_iff, forall_eq, PantsModel.boundary_eq]
      exact disjoint_left.2 fun p hp hb => hb.2 (sphere_subset_inner hp))
    (pairwise_singleton _ _)

/-- Example. No cuts are the minimal cut system, and the circle round both holes is removable. -/
theorem pants_isMinimal_iff :
    (ESurface.CutSystem.mk _ pants_isCutSystem_empty).IsMinimal ∧
      ¬ (ESurface.CutSystem.mk _ pants_isCutSystem_roundBoth).IsMinimal :=
  ⟨(isMinimal_mk_iff _).2 fun c h => h.1.elim, fun h => (isMinimal_mk_iff _).1 h roundBoth
    ⟨rfl, by simpa using pants_isCutSystem_empty⟩⟩

/-- Non-example. A boundary circle is no cut. -/
theorem pants_not_isCutSystem_boundary (C : Set (Set Pants)) {c : Set Pants} (hc : c ∈ C)
    {p : Pants} (hp : p ∈ c) (hb : p ∈ (𝓡∂ 2).boundary Pants) :
    ¬ markedPants.IsCutSystem C :=
  fun h => disjoint_left.1 (h.disjoint_boundary c hc) hp hb

end Pants

/-! ### The sphere -/

section Sphere

open Metric

/-- The two-sphere as an e-surface, without marked points. -/
def twoSphere : ESurface (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := Manifold.sphereOrientation 2
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := inferInstance
  markedPoints := ∅
  markedPoints_subset := empty_subset _
  existsUnique_markedPoint x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- Example. The sphere has genus zero, so finitely many disjoint simple closed curves on it are
always a cut system, also if there are none. -/
theorem twoSphere_isCutSystem_iff {C : Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))} :
    twoSphere.IsCutSystem C ↔
      C.Finite ∧ (∀ c ∈ C, IsSimpleClosedCurve c) ∧ C.Pairwise Disjoint :=
  ⟨fun h => ⟨h.finite, h.isSimpleClosedCurve, h.pairwise_disjoint⟩, fun h => ⟨h.1, h.2.1, by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty], h.2.2, fun _ _ =>
      ⟨Subtype.val, IsEmbedding.subtypeVal⟩⟩⟩

/-- Example. The only minimal cut system of the sphere has no cuts. -/
theorem twoSphere_isMinimal_iff {C : Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hC : twoSphere.IsCutSystem C) : (ESurface.CutSystem.mk C hC).IsMinimal ↔ C = ∅ := by
  obtain ⟨h1, h2, h3⟩ := twoSphere_isCutSystem_iff.1 hC
  refine (isMinimal_mk_iff hC).trans ⟨fun h => eq_empty_of_forall_notMem fun c hc => h c ⟨hc, ?_⟩,
    fun h c hc => (h ▸ hc.1 : c ∈ (∅ : Set _)).elim⟩
  exact twoSphere_isCutSystem_iff.2
    ⟨h1.subset sdiff_subset, fun c hc => h2 c hc.1, h3.mono sdiff_subset⟩

/-- Two spheres as one e-surface, without marked points. -/
def twoSpheres : ESurface (𝓡 2)
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := (Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := inferInstance
  markedPoints := ∅
  markedPoints_subset := empty_subset _
  existsUnique_markedPoint x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- Example. Each of two spheres has genus zero, so no cuts are a cut system of the two together,
which do not embed in one sphere. -/
theorem twoSpheres_isCutSystem_empty : twoSpheres.IsCutSystem ∅ := by
  refine ⟨finite_empty, by simp, by simp, pairwise_empty _, ?_⟩
  rintro (x | x) -
  · exact exists_isEmbedding_sphere_mono
      (isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inl
        ⟨_, mem_connectedComponentIn (by simp), mem_range_self x⟩)
      ⟨_, IsEmbedding.inl.toHomeomorph.symm.isEmbedding⟩
  · exact exists_isEmbedding_sphere_mono
      (isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inr
        ⟨_, mem_connectedComponentIn (by simp), mem_range_self x⟩)
      ⟨_, IsEmbedding.inr.toHomeomorph.symm.isEmbedding⟩

end Sphere

end

end Surface.ESurfaceCutSystemSanity
