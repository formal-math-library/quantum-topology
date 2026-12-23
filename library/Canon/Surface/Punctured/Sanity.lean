/-
Tests for punctured surfaces.
-/
import Canon.Surface.Punctured
import Canon.Surface.ClosedOriented
import Canon.Surface.PuncturedTorus
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.Basic.Witnesses.Invariants
import Canon.Surface.Basic.Witnesses.Genus
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Surface.Basic.Witnesses.ProjectivePlane
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeOrientable
import Canon.Lemmas.Surface.EulerType
import Mathlib.Topology.Separation.Connected

/-!
# Tests for punctured surfaces

* Examples: a closed surface with a finite set of points removed, with the inclusion; the sphere
  with any finite set of points removed; the plane in the sphere, whose puncture is the pole
  `(0, 0, 1)`; the once-punctured torus in the torus, whose puncture is the point `(1, 1)`; the
  closed torus itself, with no puncture.
* The link with `Surface.IsOfType`: a punctured surface of genus `g` with `p` punctures has type
  `(g, 0, p)`, and a space has that type exactly when it is presented as the standard closed
  surface of genus `g` with `p` points removed.
* The closed surface: it is compact, connected and Hausdorff, the punctured surface is dense in
  it, and it is uniquely recovered from the punctured surface: two presentations of one space
  have the same genus and the same number of punctures, and exactly one homeomorphism between
  their closed surfaces carries one to the other; two punctured surfaces are homeomorphic
  exactly when they have the same genus and the same number of punctures.
* The oriented surfaces of the sources: removing finitely many points from a closed oriented
  surface gives a punctured surface, every punctured surface arises in this way from a closed
  oriented surface with its smooth structure, and a punctured surface and its closed surface are
  orientable for whatever smooth structures they carry.  A space is presented as a punctured
  surface exactly when it is a closed oriented surface without finitely many points, and every
  orientation of a punctured surface is the restriction of exactly one of its closed surface.
* What fails: another number of punctures, another genus, a map that is not an embedding, an
  open subset with infinite complement, the empty space, a space with an isolated point added,
  a closed surface that is not orientable.
* The four-punctured sphere, and the value `2 - 2 g - p` of the Euler characteristic.
* First properties: the number of punctures is determined; the map is onto, and the surface
  compact, exactly when there is no puncture; homeomorphic spaces are presented alike; removing
  further points adds punctures.
-/

namespace Surface

namespace PuncturedSanity

open Set Topology

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-! ### Examples -/

/-- Removing a finite set `V` of points from a closed surface `Sbar` of genus `g` gives, with
the inclusion, a punctured surface of genus `g` with as many punctures as `V` has points. -/
theorem isPuncturedSurface_subtype_val {g : ℕ} (h : IsOfType Sbar g 0 0) (V : Finset Sbar) :
    IsPuncturedSurface (fun x : {x : Sbar // x ∉ V} => (x : Sbar)) g V.card := by
  have : T2Space Sbar := h.t2Space
  have hr : (Set.range fun x : {x : Sbar // x ∉ V} => (x : Sbar))ᶜ = (V : Set Sbar) := by
    ext x
    simp
  refine ⟨h, ?_, ?_, ?_⟩
  · exact (V.finite_toSet.isClosed.isOpen_compl).isOpenEmbedding_subtypeVal
  · rw [hr]
    exact V.finite_toSet
  · rw [hr, Set.ncard_coe_finset]

/-- The once-punctured torus, with its inclusion into the torus, is a punctured surface of genus
one with one puncture, and its puncture is the point `(1, 1)` of the torus. -/
theorem isPuncturedSurface_puncturedTorus :
    IsPuncturedSurface (fun x : puncturedTorus => (x : Circle × Circle)) 1 1 ∧
      (Set.range fun x : puncturedTorus => (x : Circle × Circle))ᶜ =
        {((1 : Circle), (1 : Circle))} := by
  have hr : (Set.range fun x : puncturedTorus => (x : Circle × Circle))ᶜ =
      {((1 : Circle), (1 : Circle))} := by
    ext x
    simp only [mem_compl_iff, mem_range, Subtype.exists, exists_prop, exists_eq_right,
      mem_singleton_iff]
    exact not_not
  refine ⟨⟨isOfType_torus, puncturedTorus.isOpen.isOpenEmbedding_subtypeVal, ?_, ?_⟩, hr⟩
  · rw [hr]
    exact Set.finite_singleton _
  · rw [hr, Set.ncard_singleton]

/-- The closed torus, with the identity map, is a punctured surface of genus one without
punctures. -/
theorem isPuncturedSurface_id_torus :
    IsPuncturedSurface (fun x : Circle × Circle => x) 1 0 := by
  refine ⟨isOfType_torus, IsOpenEmbedding.id, ?_, ?_⟩ <;> simp

/-- The unit sphere of `ℝ³` with a finite set `V` of points removed is, with the inclusion, a
punctured surface of genus zero with as many punctures as `V` has points. -/
theorem isPuncturedSurface_sphere_compl
    (V : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsPuncturedSurface
      (fun x : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ∉ V} =>
        (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 0 V.card :=
  isPuncturedSurface_subtype_val
    (isOfType_of_homeomorph_standard (Homeomorph.setCongr standard_zero.symm)) V

/-- The plane is a punctured surface of genus zero with one puncture: some map presents it as
the standard closed surface of genus zero, the unit sphere of `ℝ³`, with the single point of
height one, the pole `(0, 0, 1)`, removed. -/
theorem exists_isPuncturedSurface_plane :
    ∃ ι : EuclideanSpace ℝ (Fin 2) → standard 0, IsPuncturedSurface ι 0 1 ∧
      ∀ q : standard 0, q ∉ Set.range ι ↔
        (q : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1] := by
  have hN : point₃ 0 0 1 ∈ standard 0 := point₃_mem_standard_zero (by norm_num)
  have hmem : ∀ q : standard 0, q ∉ Set.range stereoPlane ↔
      (q : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1] := by
    intro q
    constructor
    · intro hq
      have h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
        by_contra h2
        obtain ⟨x, hx, -⟩ := exists_stereo_eq (fun _ => mem_standard_zero) (q := q) h2
        exact hq ⟨x, hx⟩
      have h3 := mem_standard_zero.1 q.2
      rw [h2] at h3
      have hsq0 := sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 0)
      have hsq1 := sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 1)
      have h0 : (q : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
      have h1 : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
      rw [← point₃_eta (q : EuclideanSpace ℝ (Fin 3)), h0, h1, h2]
      rfl
    · rintro hq ⟨x, rfl⟩
      apply stereo_two_ne_one (fun _ => mem_standard_zero) x
      show (stereoPlane x : EuclideanSpace ℝ (Fin 3)) 2 = 1
      rw [hq]
      rfl
  have hr : (Set.range stereoPlane)ᶜ = {(⟨point₃ 0 0 1, hN⟩ : standard 0)} := by
    ext q
    rw [Set.mem_compl_iff, hmem q, Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  refine ⟨stereoPlane, ⟨isOfType_of_homeomorph_standard (Homeomorph.refl _),
    isOpenEmbedding_stereoPlane, ?_, ?_⟩, hmem⟩
  · rw [hr]
    exact Set.finite_singleton _
  · rw [hr, Set.ncard_singleton]

/-! ### The link with surfaces of type `(g, 0, p)` -/

/-- A punctured surface of genus `g` with `p` punctures has type `(g, 0, p)`: it is homeomorphic
to the standard closed surface of genus `g` with `p` points removed. -/
theorem IsPuncturedSurface.isOfType {ι : S → Sbar} {g p : ℕ} (h : IsPuncturedSurface ι g p) :
    IsOfType S g 0 p := by
  classical
  obtain ⟨hbar, hι, hfin, hcard⟩ := h
  have h1 := hbar.compl_finset_of_closed hfin.toFinset
  rw [← Set.ncard_eq_toFinset_card _ hfin, hcard] at h1
  refine h1.of_homeomorph ?_
  have hset : {x : Sbar | x ∉ hfin.toFinset} = Set.range ι := by
    ext x
    simp
  exact (Homeomorph.setCongr hset).trans hι.toHomeomorph.symm

/-- A space is a surface of genus `g` with `p` punctures and no boundary exactly when some map
presents it as the standard closed surface of genus `g` with `p` points removed. -/
theorem isOfType_iff_exists_isPuncturedSurface {g p : ℕ} :
    IsOfType S g 0 p ↔ ∃ ι : S → standard g, IsPuncturedSurface ι g p := by
  constructor
  · rintro ⟨D, P, -, -, -, hP, ⟨e⟩⟩
    have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ =
        (P : Set (standard g))ᶜ := by
      simp
    have hopen : IsOpen ((P : Set (standard g))ᶜ) := P.finite_toSet.isClosed.isOpen_compl
    refine ⟨fun x => ((Homeomorph.setCongr hset) (e x) : standard g),
      isOfType_of_homeomorph_standard (Homeomorph.refl _), ?_, ?_, ?_⟩
    · exact hopen.isOpenEmbedding_subtypeVal.comp
        ((Homeomorph.setCongr hset).isOpenEmbedding.comp e.isOpenEmbedding)
    all_goals
      have hr : Set.range (fun x => ((Homeomorph.setCongr hset) (e x) : standard g)) =
          (P : Set (standard g))ᶜ := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ((Homeomorph.setCongr hset) (e x)).2
        · intro hy
          refine ⟨e.symm ((Homeomorph.setCongr hset).symm ⟨y, hy⟩), ?_⟩
          simp
      rw [hr, compl_compl]
    · exact P.finite_toSet
    · rw [Set.ncard_coe_finset, hP]
  · rintro ⟨ι, h⟩
    exact IsPuncturedSurface.isOfType h

/-! ### The oriented surfaces of the sources -/

open scoped Manifold ContDiff in
/-- Removing a finite set `V` of points from a closed oriented surface of genus `g` gives a
punctured surface of genus `g` with as many punctures as `V` has points. -/
theorem isPuncturedSurface_of_closedOriented {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {g : ℕ}
    (c : ClosedOriented X g) (V : Finset X) :
    IsPuncturedSurface (fun x : {x : X // x ∉ V} => (x : X)) g V.card :=
  isPuncturedSurface_subtype_val c.isOfType V

/-- The surface of genus three with one puncture: the standard closed surface of genus three
with any one of its points removed. -/
theorem isPuncturedSurface_genusThree (x : standard 3) :
    IsPuncturedSurface
      (fun y : {y : standard 3 // y ∉ ({x} : Finset (standard 3))} => (y : standard 3)) 3 1 := by
  simpa only [Finset.card_singleton] using
    isPuncturedSurface_subtype_val (isOfType_of_homeomorph_standard (Homeomorph.refl (standard 3)))
      ({x} : Finset (standard 3))

open scoped Manifold ContDiff in
/-- Every punctured surface is a closed oriented surface with finitely many points removed: some
homeomorphism carries its closed surface to a smooth surface with an orientation, and it is then
that surface minus the images of its punctures. -/
theorem IsPuncturedSurface.exists_closedOriented {ι : S → Sbar} {g p : ℕ}
    (h : IsPuncturedSurface ι g p) :
    ∃ e : Sbar ≃ₜ standard g, Nonempty (ClosedOriented (standard g) g) ∧
      IsPuncturedSurface (fun x : S => e (ι x)) g p ∧
        (Set.range fun x : S => e (ι x))ᶜ = e '' (Set.range ι)ᶜ := by
  obtain ⟨e⟩ := h.1.nonempty_homeomorph_standard
  have h1 : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  refine ⟨e, ⟨⟨standardOrientation g, h1⟩⟩, ⟨h1, e.isOpenEmbedding.comp h.2.1, ?_, ?_⟩, ?_⟩
  all_goals
    have hr : (Set.range fun x : S => e (ι x))ᶜ = e '' (Set.range ι)ᶜ := by
      rw [Set.image_compl_eq e.bijective, ← Set.range_comp]
      rfl
  · rw [hr]
    exact h.2.2.1.image e
  · rw [hr, Set.ncard_image_of_injective _ e.injective, h.2.2.2]
  · exact hr

open scoped Manifold ContDiff in
/-- A punctured surface is orientable, and so is its closed surface, for every smooth structure
of a surface that they carry: the orientation can always be chosen. -/
theorem IsPuncturedSurface.isOrientable {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    [ChartedSpace (EuclideanHalfSpace 2) Sbar] [IsManifold (𝓡∂ 2) 1 Sbar] {ι : S → Sbar}
    {g p : ℕ} (h : IsPuncturedSurface ι g p) :
    Manifold.IsOrientableB (𝓡∂ 2) S ∧ Manifold.IsOrientableB (𝓡∂ 2) Sbar :=
  ⟨(IsPuncturedSurface.isOfType h).isOrientable, h.1.isOrientable⟩

/-! ### The closed surface -/

/-- The closed surface of a punctured surface is compact, connected and Hausdorff, and the
punctured surface is dense in it: every puncture is a limit of points of the surface. -/
theorem IsPuncturedSurface.closed_surface {ι : S → Sbar} {g p : ℕ}
    (h : IsPuncturedSurface ι g p) :
    CompactSpace Sbar ∧ ConnectedSpace Sbar ∧ T2Space Sbar ∧ DenseRange ι := by
  obtain ⟨hbar, -, hfin, -⟩ := h
  have hT2 : T2Space Sbar := hbar.t2Space
  refine ⟨hbar.compactSpace, hbar.connectedSpace, hT2, fun x => ?_⟩
  rw [mem_closure_iff_nhds]
  intro t ht
  by_cases hx : x ∈ Set.range ι
  · exact ⟨x, mem_of_mem_nhds ht, hx⟩
  · have hO : t ∩ ((Set.range ι)ᶜ \ {x})ᶜ ∈ 𝓝 x :=
      Filter.inter_mem ht
        ((hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hx' => hx'.2 rfl)
    obtain ⟨y, ⟨hyt, hy⟩, hyx⟩ := (hbar.forall_isPlanarAt_iff.2 rfl x).exists_mem_ne hO
    refine ⟨y, hyt, ?_⟩
    by_contra hyr
    exact hy ⟨hyr, hyx⟩

/-- The genus and the number of punctures are determined by the punctured surface: two
presentations of one space have the same genus and the same number of punctures. -/
theorem IsPuncturedSurface.unique {Sbar' : Type*} [TopologicalSpace Sbar'] {ι : S → Sbar}
    {ι' : S → Sbar'} {g p g' p' : ℕ} (h : IsPuncturedSurface ι g p)
    (h' : IsPuncturedSurface ι' g' p') : g = g' ∧ p = p' := by
  obtain ⟨hg, -, hp⟩ := (IsPuncturedSurface.isOfType h).type_unique
    (IsPuncturedSurface.isOfType h')
  exact ⟨hg, hp⟩

/-- The surface `S_{g, p}` is well defined up to homeomorphism: two punctured surfaces are
homeomorphic exactly when they have the same genus and the same number of punctures, whatever
closed surfaces and whatever punctures present them. -/
theorem IsPuncturedSurface.nonempty_homeomorph_iff {S' Sbar' : Type*} [TopologicalSpace S']
    [TopologicalSpace Sbar'] {ι : S → Sbar} {ι' : S' → Sbar'} {g p g' p' : ℕ}
    (h : IsPuncturedSurface ι g p) (h' : IsPuncturedSurface ι' g' p') :
    Nonempty (S ≃ₜ S') ↔ g = g' ∧ p = p' := by
  rw [IsOfType.nonempty_homeomorph_iff (IsPuncturedSurface.isOfType h)
    (IsPuncturedSurface.isOfType h')]
  simp

/-- In a Hausdorff space whose points have neighbourhoods homeomorphic to open subsets of the
plane, a point of a finite set `Q` has arbitrarily small neighbourhoods that stay connected when
the points of `Q` are removed. -/
theorem exists_nhds_isPreconnected_diff {X : Type*} [TopologicalSpace X] [T2Space X] {Q : Set X}
    (hQ : Q.Finite) (hX : ∀ x : X, IsPlanarAt x) :
    ∀ b ∈ Q, ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝 b, U ⊆ V ∧ IsPreconnected (U \ Q) := by
  intro b hb V hV
  have hO : V ∩ (Q \ {b})ᶜ ∈ 𝓝 b :=
    Filter.inter_mem hV
      ((hQ.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hb' => hb'.2 rfl)
  obtain ⟨N, hN, hbN, hNO, hconn⟩ := (hX b).exists_isOpen_isConnected_diff hO
  refine ⟨N, hN.mem_nhds hbN, fun y hy => (hNO hy).1, ?_⟩
  have hNQ : N \ Q = N \ {b} := by
    ext y
    constructor
    · rintro ⟨hy, hyQ⟩
      exact ⟨hy, fun hyb => hyQ (hyb ▸ hb)⟩
    · rintro ⟨hy, hyb⟩
      exact ⟨hy, fun hyQ => (hNO hy).2 ⟨hyQ, hyb⟩⟩
  rw [hNQ]
  exact hconn.isPreconnected

/-- The closed surface is uniquely recovered from the punctured surface: for two presentations
`ι : S → Sbar` and `ι' : S → Sbar'` of one space there is exactly one homeomorphism of `Sbar`
onto `Sbar'` that carries `ι` to `ι'`; it extends the identity of `S` over the punctures, and so
carries the punctures of the first presentation onto those of the second. -/
theorem IsPuncturedSurface.existsUnique_homeomorph {Sbar' : Type*} [TopologicalSpace Sbar']
    {ι : S → Sbar} {ι' : S → Sbar'} {g p g' p' : ℕ} (h : IsPuncturedSurface ι g p)
    (h' : IsPuncturedSurface ι' g' p') :
    ∃! e : Sbar ≃ₜ Sbar', ∀ x : S, e (ι x) = ι' x := by
  obtain ⟨hc, -, hT2, hd⟩ := IsPuncturedSurface.closed_surface h
  obtain ⟨hc', -, hT2', hd'⟩ := IsPuncturedSurface.closed_surface h'
  -- the homeomorphism between the two images of `S`
  let e₀ : ↥((Set.range ι)ᶜ)ᶜ ≃ₜ ↥((Set.range ι')ᶜ)ᶜ :=
    ((Homeomorph.setCongr (compl_compl (Set.range ι))).trans
      h.2.1.isEmbedding.toHomeomorph.symm).trans
      (h'.2.1.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (compl_compl (Set.range ι')).symm))
  have he₀ : ∀ x : S, (e₀ ⟨ι x, by simp⟩ : Sbar') = ι' x := by
    intro x
    have h1 : h.2.1.isEmbedding.toHomeomorph.symm
        ((Homeomorph.setCongr (compl_compl (Set.range ι))) ⟨ι x, by simp⟩) = x := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    show ((Homeomorph.setCongr (compl_compl (Set.range ι')).symm)
      (h'.2.1.isEmbedding.toHomeomorph (h.2.1.isEmbedding.toHomeomorph.symm
        ((Homeomorph.setCongr (compl_compl (Set.range ι))) ⟨ι x, by simp⟩))) : Sbar') = ι' x
    rw [h1]
    rfl
  obtain ⟨H, hH, -⟩ := PunctureExtension.exists_homeomorph_extending h.2.2.1 h'.2.2.1
    (by rw [compl_compl]; exact hd) (by rw [compl_compl]; exact hd')
    (exists_nhds_isPreconnected_diff h.2.2.1 (h.1.forall_isPlanarAt_iff.2 rfl))
    (exists_nhds_isPreconnected_diff h'.2.2.1 (h'.1.forall_isPlanarAt_iff.2 rfl)) e₀
  refine ⟨H, fun x => ?_, fun H' hH' => ?_⟩
  · rw [← he₀ x]
    exact hH ⟨ι x, by simp⟩
  · apply Homeomorph.ext
    have := Continuous.ext_on hd H'.continuous H.continuous (by
      rintro _ ⟨x, rfl⟩
      rw [hH' x, ← he₀ x]
      exact (hH ⟨ι x, by simp⟩).symm)
    exact fun y => congrFun this y

/-! ### Orientations -/

open scoped Manifold ContDiff in
/-- **A punctured surface and its closed surface have the same orientations**: where both are
smooth and the inclusion is a local diffeomorphism, every orientation of the punctured surface is
the restriction of exactly one orientation of the closed surface. -/
theorem IsPuncturedSurface.existsUnique_orientation {S Sbar : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) 1 Sbar] {ι : S → Sbar}
    {g p : ℕ} (h : IsPuncturedSurface ι g p) (hι : ContMDiff (𝓡 2) (𝓡 2) 1 ι)
    (hι' : ∀ x, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) ι x))
    (o : Manifold.Orientation (𝓡 2) S) :
    ∃! o' : Manifold.Orientation (𝓡 2) Sbar, o.Preserves o' ι := by
  obtain ⟨-, hc, -, -⟩ := IsPuncturedSurface.closed_surface h
  have hS := (IsPuncturedSurface.isOfType h).connectedSpace
  have : IsManifold (𝓡 2) 1 (standard g) := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨e⟩ := h.1.nonempty_homeomorph_standard
  obtain ⟨o₀⟩ : Manifold.IsOrientableB (𝓡 2) Sbar :=
    .of_continuous_injective (I' := 𝓡 2) e.continuous e.injective ⟨standardOrientation g⟩
  simp only [Manifold.Orientation.preserves_iff_eq_comap hι hι']
  have hn : o ≠ -o := fun h => by
    obtain ⟨x⟩ := hS.toNonempty
    exact Module.Ray.ne_neg_self _ (congrArg (fun o : Manifold.Orientation (𝓡 2) S => o.toFun x) h)
  have key : ∀ o₁ o₂ : Manifold.Orientation (𝓡 2) Sbar, o = o₁.comap ι hι hι' →
      o = o₂.comap ι hι hι' → o₂ = o₁ := fun o₁ o₂ h₁ h₂ =>
    (Manifold.Orientation.eq_or_eq_neg o₂ o₁).resolve_right fun h => hn <| by
      rw [h, Manifold.Orientation.comap_neg, ← h₁] at h₂
      exact h₂
  rcases Manifold.Orientation.eq_or_eq_neg o (o₀.comap ι hι hι') with h₀ | h₀
  · exact ⟨o₀, h₀, fun o' ho' => key _ _ h₀ ho'⟩
  · rw [← Manifold.Orientation.comap_neg] at h₀
    exact ⟨-o₀, h₀, fun o' ho' => key _ _ h₀ ho'⟩

/-! ### Values -/

/-- The four-punctured sphere: the unit sphere of `ℝ³` without its four points `(±1, 0, 0)` and
`(0, ±1, 0)` is, with the inclusion, a punctured surface of genus zero with four punctures, and
the sphere is its completion. -/
theorem isPuncturedSurface_fourPuncturedSphere :
    ∃ V : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), V.card = 4 ∧
      (∀ q, q ∈ V ↔ (q : EuclideanSpace ℝ (Fin 3)) ∈
        ({!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0]} :
          Set (EuclideanSpace ℝ (Fin 3)))) ∧
      IsPuncturedSurface
        (fun x : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ∉ V} =>
          (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 0 4 := by
  classical
  have hunit : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      (!₂[a, b, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro a b h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, h]
  let q : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ![⟨_, hunit 1 0 (by norm_num)⟩, ⟨_, hunit (-1) 0 (by norm_num)⟩,
      ⟨_, hunit 0 1 (by norm_num)⟩, ⟨_, hunit 0 (-1) (by norm_num)⟩]
  have hq : Function.Injective q := by
    intro i j h
    have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (v : EuclideanSpace ℝ (Fin 3)) 0) h
    have h1 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (v : EuclideanSpace ℝ (Fin 3)) 1) h
    fin_cases i <;> fin_cases j <;> simp [q] at h0 h1 ⊢ <;> linarith
  have hcard : (Finset.univ.image q).card = 4 := by
    rw [Finset.card_image_of_injective _ hq]
    simp
  refine ⟨Finset.univ.image q, hcard, fun v => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, q]
    simp [eq_comm]
  · have h := isPuncturedSurface_sphere_compl (Finset.univ.image q)
    rwa [hcard] at h

open AlgebraicTopology in
/-- The Euler characteristic of a surface of genus `g` with `p` punctures is `2 - 2 g - p`. -/
theorem IsPuncturedSurface.eulerCharacteristic_eq {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g p : ℕ} (h : IsPuncturedSurface ι g p) :
    eulerCharacteristic S = 2 - 2 * g - p :=
  (IsPuncturedSurface.isOfType h).eulerCharacteristic_eq_of_punctured

/-! ### First properties -/

/-- The number of punctures is determined by the map. -/
theorem IsPuncturedSurface.eq_of {ι : S → Sbar} {g p p' : ℕ} (h : IsPuncturedSurface ι g p)
    (h' : IsPuncturedSurface ι g p') : p = p' :=
  h.2.2.2.symm.trans h'.2.2.2

/-- The map of a punctured surface is onto exactly when there is no puncture. -/
theorem IsPuncturedSurface.surjective_iff {ι : S → Sbar} {g p : ℕ}
    (h : IsPuncturedSurface ι g p) : Function.Surjective ι ↔ p = 0 := by
  rw [← h.2.2.2, Set.ncard_eq_zero h.2.2.1, Set.compl_empty_iff, Set.range_eq_univ]

/-- A nonempty punctured surface is compact exactly when it has no puncture. -/
theorem IsPuncturedSurface.compactSpace_iff [Nonempty S] {ι : S → Sbar} {g p : ℕ}
    (h : IsPuncturedSurface ι g p) : CompactSpace S ↔ p = 0 := by
  have hT2 : T2Space Sbar := h.1.t2Space
  have hconn : ConnectedSpace Sbar := h.1.connectedSpace
  have hcomp : CompactSpace Sbar := h.1.compactSpace
  constructor
  · intro hS
    have hclosed : IsClosed (Set.range ι) := (isCompact_range h.2.1.continuous).isClosed
    have hclopen : IsClopen (Set.range ι) := ⟨hclosed, h.2.1.isOpen_range⟩
    rcases isClopen_iff.1 hclopen with h0 | h1
    · exact absurd h0 (Set.range_nonempty ι).ne_empty
    · exact (IsPuncturedSurface.surjective_iff h).1 (Set.range_eq_univ.1 h1)
  · intro hp
    have hsurj := (IsPuncturedSurface.surjective_iff h).2 hp
    exact (h.2.1.toHomeomorphOfSurjective hsurj).symm.compactSpace

/-- Being a punctured surface does not depend on the space `S` up to homeomorphism: the map
`ι` may be composed with any homeomorphism onto `S`. -/
theorem isPuncturedSurface_comp_homeomorph_iff {T : Type*} [TopologicalSpace T] (e : T ≃ₜ S)
    (ι : S → Sbar) (g p : ℕ) :
    IsPuncturedSurface (ι ∘ e) g p ↔ IsPuncturedSurface ι g p := by
  have hr : Set.range (ι ∘ e) = Set.range ι := e.surjective.range_comp ι
  unfold IsPuncturedSurface
  rw [hr]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    have : ι = (ι ∘ e) ∘ e.symm := by
      ext x
      simp
    rw [this]
    exact h2.comp e.symm.isOpenEmbedding
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2.comp e.isOpenEmbedding, h3, h4⟩

open scoped Manifold ContDiff in
/-- **The surfaces of finite type of the sources**: a space is presented as a surface of genus `g`
with `p` punctures exactly when it is a closed oriented surface of genus `g` without `p` points. -/
theorem exists_isPuncturedSurface_iff_closedOriented {g p : ℕ} {S : Type*} [TopologicalSpace S] :
    (∃ (Sbar : Type) (_ : TopologicalSpace Sbar) (ι : S → Sbar), IsPuncturedSurface ι g p) ↔
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
        (_ : IsManifold (𝓡 2) ∞ X) (_ : ClosedOriented X g) (V : Finset X),
        V.card = p ∧ Nonempty (S ≃ₜ {x : X // x ∉ V}) := by
  constructor
  · rintro ⟨Sbar, _, ι, h⟩
    obtain ⟨e, ⟨c⟩, ⟨-, he, hf, hp⟩, -⟩ := IsPuncturedSurface.exists_closedOriented h
    have hr : Set.range (fun x => e (ι x)) = {x | x ∉ hf.toFinset} := by
      ext x
      simp
    exact ⟨standard g, inferInstance, inferInstance, inferInstance, c, hf.toFinset,
      by rw [← hp, Set.ncard_eq_toFinset_card _ hf],
      ⟨he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩⟩
  · rintro ⟨X, _, _, _, c, V, rfl, ⟨f⟩⟩
    exact ⟨X, inferInstance, _,
      (isPuncturedSurface_comp_homeomorph_iff f _ g _).2 (isPuncturedSurface_of_closedOriented c V)⟩

/-- A homeomorphism of the closed surface carries a presentation of a punctured surface to a
presentation of the same type. -/
theorem IsPuncturedSurface.homeomorph_comp {Sbar' : Type*} [TopologicalSpace Sbar']
    {ι : S → Sbar} {g p : ℕ} (h : IsPuncturedSurface ι g p) (e : Sbar ≃ₜ Sbar') :
    IsPuncturedSurface (fun x : S => e (ι x)) g p := by
  have hr : (Set.range fun x : S => e (ι x))ᶜ = e '' (Set.range ι)ᶜ := by
    have h1 : (Set.range fun x : S => e (ι x)) = e '' Set.range ι := by
      rw [← Set.range_comp]
      rfl
    rw [h1, Set.image_compl_eq e.bijective]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.of_homeomorph e, e.isOpenEmbedding.comp h2, ?_, ?_⟩
  · rw [hr]
    exact h3.image e
  · rw [hr, Set.ncard_image_of_injective _ e.injective, h4]

/-- Being a punctured surface depends on the closed surface only up to homeomorphism: `ι`
presents `S` as a punctured surface in `Sbar` exactly when its composite with a homeomorphism
of `Sbar` onto `Sbar'` presents `S` as a punctured surface in `Sbar'`, with the same genus and
the same number of punctures. -/
theorem isPuncturedSurface_homeomorph_comp_iff {Sbar' : Type*} [TopologicalSpace Sbar']
    (ι : S → Sbar) (e : Sbar ≃ₜ Sbar') (g p : ℕ) :
    IsPuncturedSurface (fun x : S => e (ι x)) g p ↔ IsPuncturedSurface ι g p := by
  refine ⟨fun h => ?_, fun h => IsPuncturedSurface.homeomorph_comp h e⟩
  have h1 := IsPuncturedSurface.homeomorph_comp h e.symm
  simpa using h1

/-- Removing a finite set `V` of further points from a punctured surface adds as many
punctures as `V` has points. -/
theorem IsPuncturedSurface.compl_finset {ι : S → Sbar} {g p : ℕ}
    (h : IsPuncturedSurface ι g p) (V : Finset S) :
    IsPuncturedSurface (fun x : {x : S // x ∉ V} => ι x) g (p + V.card) := by
  classical
  obtain ⟨hbar, hι, hfin, hcard⟩ := h
  have hT2 : T2Space Sbar := hbar.t2Space
  have hT1 : T1Space S := by
    have := hι.isEmbedding
    exact this.t1Space
  have hr : (Set.range fun x : {x : S // x ∉ V} => ι x)ᶜ =
      (Set.range ι)ᶜ ∪ ι '' (V : Set S) := by
    ext y
    simp only [mem_compl_iff, mem_range, Subtype.exists, exists_prop, not_exists, not_and,
      mem_union, mem_image, Finset.mem_coe]
    constructor
    · intro hy
      by_cases hy' : ∃ x, ι x = y
      · obtain ⟨x, rfl⟩ := hy'
        right
        refine ⟨x, ?_, rfl⟩
        by_contra hx
        exact hy x hx rfl
      · left
        exact fun x hx => hy' ⟨x, hx⟩
    · rintro (hy | ⟨x, hx, rfl⟩) x' hx' hxx'
      · exact hy x' hxx'
      · exact hx' (hι.injective hxx' ▸ hx)
  have hdisj : Disjoint (Set.range ι)ᶜ (ι '' (V : Set S)) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨x, -, rfl⟩
    exact hy ⟨x, rfl⟩
  refine ⟨hbar, ?_, ?_, ?_⟩
  · exact hι.comp (V.finite_toSet.isClosed.isOpen_compl).isOpenEmbedding_subtypeVal
  · rw [hr]
    exact hfin.union (V.finite_toSet.image ι)
  · rw [hr, Set.ncard_union_eq hdisj hfin (V.finite_toSet.image ι), hcard,
      Set.ncard_image_of_injective _ hι.injective, Set.ncard_coe_finset]

/-! ### What fails -/

/-- The identity of the torus presents it with no puncture and with no other number of
punctures. -/
theorem isPuncturedSurface_id_torus_iff (p : ℕ) :
    IsPuncturedSurface (fun x : Circle × Circle => x) 1 p ↔ p = 0 := by
  constructor
  · intro h
    exact (IsPuncturedSurface.surjective_iff h).1 Function.surjective_id
  · rintro rfl
    exact isPuncturedSurface_id_torus

/-- The genus is that of the closed surface: the punctured torus in the torus is not a punctured
surface of genus zero, whatever the number of punctures. -/
theorem not_isPuncturedSurface_puncturedTorus_zero (p : ℕ) :
    ¬ IsPuncturedSurface (fun x : puncturedTorus => (x : Circle × Circle)) 0 p := fun h =>
  not_isOfType_torus_zero h.1

/-- More generally, a map into the torus presents a punctured surface of genus one only,
whatever the space and the number of punctures. -/
theorem IsPuncturedSurface.genus_torus {ι : S → Circle × Circle} {g p : ℕ}
    (h : IsPuncturedSurface ι g p) : g = 1 :=
  h.1.genus_eq isOfType_torus

/-- A constant map of the torus to itself presents nothing: it is not an embedding. -/
theorem not_isPuncturedSurface_const (g p : ℕ) :
    ¬ IsPuncturedSurface (fun _ : Circle × Circle => (1 : Circle × Circle)) g p := by
  intro h
  have hinj := h.2.1.injective
  have h1 : ((-1, 1) : Circle × Circle) = 1 := hinj rfl
  have h2 := congrArg (fun x : Circle × Circle => ((x.1 : Circle) : ℂ)) h1
  norm_num at h2

/-- An open subset whose complement is infinite is not a punctured surface: the torus without
the circle `{1} × Circle`, an open annulus, is not presented by its inclusion as a punctured
surface of any genus with any number of punctures. -/
theorem not_isPuncturedSurface_compl_circle (g p : ℕ) :
    ¬ IsPuncturedSurface (fun x : {x : Circle × Circle // x.1 ≠ 1} => (x : Circle × Circle))
      g p := by
  intro h
  have hr : (Set.range fun x : {x : Circle × Circle // x.1 ≠ 1} => (x : Circle × Circle))ᶜ =
      {x | x.1 = 1} := by
    ext x
    simp
  have hfin := h.2.2.1
  rw [hr] at hfin
  have hinj : Function.Injective fun z : Circle => ((1, z) : Circle × Circle) :=
    fun a b hab => (Prod.mk.inj hab).2
  have hfin' : (Set.univ : Set Circle).Finite :=
    Set.Finite.of_finite_image (hfin.subset (by rintro _ ⟨z, -, rfl⟩; rfl)) hinj.injOn
  have hne : (Set.univ : Set Circle).Nontrivial :=
    ⟨1, Set.mem_univ _, -1, Set.mem_univ _, fun h1 => by
      have h2 := congrArg (fun x : Circle => (x : ℂ)) h1
      norm_num at h2⟩
  exact (IsPreconnected.infinite_of_nontrivial (isPreconnected_univ (α := Circle)) hne) hfin'

/-- The empty space is not a punctured surface. -/
theorem not_isPuncturedSurface_of_isEmpty [IsEmpty S] (ι : S → Sbar) (g p : ℕ) :
    ¬ IsPuncturedSurface ι g p := by
  intro h
  obtain ⟨-, hconn, -, hdense⟩ := IsPuncturedSurface.closed_surface h
  obtain ⟨x⟩ := hconn.toNonempty
  have hx := hdense x
  rw [Set.range_eq_empty ι, closure_empty] at hx
  exact hx

/-- A space with two nonempty open pieces, such as a surface with an isolated point added, is
not the closed surface of a punctured surface: the points that the map misses have to be limits
of points of the surface. -/
theorem not_isPuncturedSurface_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Nonempty A] [Nonempty B] (ι : S → A ⊕ B) (g p : ℕ) : ¬ IsPuncturedSurface ι g p := by
  intro h
  have hconn : ConnectedSpace (A ⊕ B) := (IsPuncturedSurface.closed_surface h).2.1
  rcases isClopen_iff.1 (isClopen_range_inl (X := A) (Y := B)) with h0 | h1
  · exact (Set.range_nonempty (Sum.inl : A → A ⊕ B)).ne_empty h0
  · obtain ⟨b⟩ := ‹Nonempty B›
    have hb : (Sum.inr b : A ⊕ B) ∈ Set.range (Sum.inl : A → A ⊕ B) := h1 ▸ Set.mem_univ _
    obtain ⟨a, ha⟩ := hb
    exact Sum.inl_ne_inr ha

/-- The closed surface is orientable: the real projective plane, the quotient `Y` of the unit
sphere of `ℝ³` by a map `q` whose fibres are the pairs of antipodal points, is not the closed
surface of a punctured surface of any genus. -/
theorem not_isPuncturedSurface_projectivePlane {Y : Type*} [TopologicalSpace Y]
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : Topology.IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) (ι : S → Y) (g p : ℕ) :
    ¬ IsPuncturedSurface ι g p := fun h =>
  not_isOfType_of_antipodal hq hfib g 0 0 h.1

end PuncturedSanity

end Surface
