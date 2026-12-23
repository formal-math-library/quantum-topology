/-
Tests for pants decompositions.
-/
import Canon.Surface.PantsDecomposition
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.GenusTwoCurves
import Canon.Lemmas.Surface.GenusTwoPants
import Canon.Lemmas.Surface.GenusTwoSheets
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Jordan.TorusCoordinates

/-!
# Tests for `Surface.IsPantsDecomposition`

* A reformulation: on a closed surface, a system of essential, pairwise disjoint, pairwise
  non-isotopic simple closed curves is a pants decomposition exactly when every further essential
  simple closed curve disjoint from all of its members is ambient isotopic to one of them.
* Existence: on a closed surface every such system extends to a pants decomposition (Zorn's
  lemma).
* The regime: only closed surfaces have pants decompositions.  The plane, the closed annulus
  (whose core circle is essential but parallel to the boundary) and the disjoint union of two
  tori have none.
* The sphere: the empty set is the only pants decomposition.
* The torus `Circle × Circle`: the empty set is not a pants decomposition; each circle
  `Circle × {s}` alone is a pants decomposition, and so is each circle `{s} × Circle` alone
  (through the Schoenflies theorem: an essential simple closed curve of the torus that misses a
  circle `Circle × {s}` is ambient isotopic to it); the complement of the circle `Circle × {1}`
  is an open annulus; a pants decomposition that contains a circle
  `Circle × {s}` has no other member; in particular it never contains two of the parallel circles
  `Circle × {s}`, nor a circle `Circle × {s}` together with a circle `{s'} × Circle`, and no
  pants decomposition contains a small (contractible) coordinate circle.  In general (through
  the change of coordinates on the torus: every essential simple closed curve is the image of
  `Circle × {1}` under a homeomorphism) the pants decompositions of the torus are exactly the
  single essential simple closed curves; in particular they have one curve.  On the torus
  "essential" may also be read as "does not bound a disc".
* Invariance under homeomorphisms.
* Genus two, on the standard surface `Surface.standard 2` in `ℝ³`, with the boundary circles of
  its two holes, its outer seam and its section by the plane `x = 0`: the outer seam and the two
  hole circles, three non-separating curves, form a pants decomposition (they cut the surface
  into two pairs of pants, in which every essential simple closed curve is isotopic to a
  boundary curve); the complement of their union consists of two disjoint connected open sets,
  each homeomorphic to the open unit disc without two closed round discs; a pants decomposition
  that contains these three curves has no other curve; some pants decomposition contains the
  section `x = 0`, a separating curve; neither a hole circle alone nor the two hole circles
  together form a pants decomposition, and a pants decomposition that contains both hole circles
  has at least three curves; the two hole circles are members of one pants decomposition
  although a homeomorphism of the surface (the reflection in the plane `x = 0`) carries one onto
  the other.
-/

namespace Surface.PantsDecompositionSanity

open Surface.CurveSystem Surface.GenusTwo

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Reformulation and existence -/

/-- A set of curves is a pants decomposition exactly when the space is a closed surface, its
members are essential simple closed curves, pairwise disjoint and pairwise not ambient isotopic,
and every essential simple closed curve disjoint from all members is ambient isotopic to a
member. -/
theorem isPantsDecomposition_iff_forall_curve (P : Set (Set X)) :
    IsPantsDecomposition P ↔
      (∃ g : ℕ, IsOfType X g 0 0) ∧
      (∀ c ∈ P, IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c) ∧
      (P.Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b) ∧
      ∀ c, IsSimpleClosedCurve c → ¬ IsContractibleCurve c → (∀ a ∈ P, Disjoint c a) →
        ∃ a ∈ P, Knot.AmbientIsotopic c a := by
  constructor
  · rintro ⟨hX, ⟨hP1, hP2⟩, hmax⟩
    refine ⟨hX, hP1, hP2, fun c hc hc' hdisj => ?_⟩
    by_contra hcon
    push Not at hcon
    have hsub : insert c P ⊆ P := by
      refine hmax ⟨?_, ?_⟩ (Set.subset_insert c P)
      · intro d hd
        rcases Set.mem_insert_iff.1 hd with rfl | hd
        · exact ⟨hc, hc'⟩
        · exact hP1 d hd
      · refine (Set.pairwise_insert).2 ⟨hP2, fun b hb _ => ?_⟩
        exact ⟨⟨hdisj b hb, hcon b hb⟩, (hdisj b hb).symm,
          fun h => hcon b hb (ambientIsotopic_symm h)⟩
    have hcP : c ∈ P := hsub (Set.mem_insert c P)
    obtain ⟨γ, -, rfl⟩ := hc
    exact (hdisj _ hcP).ne_of_mem (Set.mem_range_self 1) (Set.mem_range_self 1) rfl
  · rintro ⟨hX, hP1, hP2, hmax⟩
    refine ⟨hX, ⟨hP1, hP2⟩, fun Q hQ hPQ c hcQ => ?_⟩
    by_contra hcP
    have hdisj : ∀ a ∈ P, Disjoint c a := fun a ha =>
      (hQ.2 hcQ (hPQ ha) (fun h => hcP (h ▸ ha))).1
    obtain ⟨a, ha, hiso⟩ := hmax c (hQ.1 c hcQ).1 (hQ.1 c hcQ).2 hdisj
    exact (hQ.2 hcQ (hPQ ha) (fun h => hcP (h ▸ ha))).2 hiso

/-- On a closed surface, every set of essential, pairwise disjoint, pairwise non-isotopic simple
closed curves is contained in a pants decomposition. -/
theorem exists_isPantsDecomposition_superset (hX : ∃ g : ℕ, IsOfType X g 0 0) {Q : Set (Set X)}
    (h1 : ∀ c ∈ Q, IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c)
    (h2 : Q.Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b) :
    ∃ P, Q ⊆ P ∧ IsPantsDecomposition P := by
  obtain ⟨P, hQP, hP⟩ := exists_maximal_pairwise_superset _ _ h1 h2
  exact ⟨P, hQP, hX, hP⟩

/-- Every closed surface has a pants decomposition. -/
theorem exists_isPantsDecomposition (hX : ∃ g : ℕ, IsOfType X g 0 0) :
    ∃ P : Set (Set X), IsPantsDecomposition P := by
  obtain ⟨P, -, hP⟩ := exists_isPantsDecomposition_superset hX (Q := ∅) (by simp) (by simp)
  exact ⟨P, hP⟩

/-- The members of a pants decomposition are simple closed curves. -/
theorem isSimpleClosedCurve_of_mem {P : Set (Set X)} (hP : IsPantsDecomposition P) {c : Set X}
    (hc : c ∈ P) : IsSimpleClosedCurve c :=
  (hP.2.1.1 c hc).1

/-! ### The regime: closed surfaces only -/

/-- A space with a pants decomposition is compact and connected. -/
theorem compactSpace_and_connectedSpace {P : Set (Set X)} (hP : IsPantsDecomposition P) :
    CompactSpace X ∧ ConnectedSpace X := by
  obtain ⟨g, hg⟩ := hP.1
  exact ⟨hg.compactSpace, hg.connectedSpace⟩

/-- Non-example: the plane, which is not compact, has no pants decomposition. -/
theorem not_isPantsDecomposition_plane (P : Set (Set ℂ)) : ¬ IsPantsDecomposition P := fun h => by
  obtain ⟨g, hg⟩ := h.1
  exact not_isOfType_complex_closed g hg

/-- Non-example: the closed annulus `Circle × [0, 1]`, a surface with boundary, has no pants
decomposition.  In particular its core circle alone is not one, although it is an essential
simple closed curve: it is parallel to the boundary. -/
theorem not_isPantsDecomposition_annulus (P : Set (Set (Circle × unitInterval))) :
    ¬ IsPantsDecomposition P := fun h => by
  obtain ⟨g, hg⟩ := h.1
  exact not_isOfType_annulus_closed g hg

/-- Non-example: the disjoint union of two tori, which is not connected, has no pants
decomposition. -/
theorem not_isPantsDecomposition_two_tori
    (P : Set (Set ((Circle × Circle) ⊕ (Circle × Circle)))) : ¬ IsPantsDecomposition P := by
  intro h
  have := (compactSpace_and_connectedSpace h).2
  rcases isClopen_iff.1 (isClopen_range_inl (X := Circle × Circle) (Y := Circle × Circle))
    with h' | h'
  · exact (Set.range_nonempty _).ne_empty h'
  · have hmem : (Sum.inr (1, 1) : (Circle × Circle) ⊕ (Circle × Circle)) ∈ Set.range Sum.inl :=
      h' ▸ Set.mem_univ _
    obtain ⟨x, hx⟩ := hmem
    exact Sum.inl_ne_inr hx

/-! ### The sphere -/

/-- On a simply connected closed surface the empty set is the only pants decomposition. -/
theorem isPantsDecomposition_iff_eq_empty [SimplyConnectedSpace X]
    (hX : ∃ g : ℕ, IsOfType X g 0 0) (P : Set (Set X)) :
    IsPantsDecomposition P ↔ P = ∅ := by
  constructor
  · intro hP
    refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
    exact (hP.2.1.1 c hc).2 (isContractibleCurve_of_simplyConnectedSpace (hP.2.1.1 c hc).1)
  · rintro rfl
    refine (isPantsDecomposition_iff_forall_curve _).2
      ⟨hX, by simp, by simp, fun c hc hc' _ => ?_⟩
    exact absurd (isContractibleCurve_of_simplyConnectedSpace hc) hc'

/-- **The sphere.**  The empty set is the only pants decomposition of the `2`-sphere. -/
theorem isPantsDecomposition_sphere_iff
    (P : Set (Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    IsPantsDecomposition P ↔ P = ∅ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact isPantsDecomposition_iff_eq_empty
    ⟨0, isOfType_of_homeomorph_standard (Homeomorph.setCongr standard_zero_eq_sphere.symm)⟩ P

/-- The empty set is a pants decomposition of the `2`-sphere. -/
theorem isPantsDecomposition_empty_sphere :
    IsPantsDecomposition (∅ : Set (Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  (isPantsDecomposition_sphere_iff _).2 rfl

/-- The torus is a closed surface. -/
theorem exists_isOfType_torus : ∃ g : ℕ, IsOfType (Circle × Circle) g 0 0 :=
  ⟨1, isOfType_torus⟩

/-! ### The torus -/

/-- Non-example: the empty set is not a pants decomposition of the torus, because the circle
`Circle × {1}` is essential. -/
theorem not_isPantsDecomposition_empty_torus :
    ¬ IsPantsDecomposition (∅ : Set (Set (Circle × Circle))) := by
  intro h
  obtain ⟨a, ha, -⟩ := ((isPantsDecomposition_iff_forall_curve _).1 h).2.2.2
    {p : Circle × Circle | p.2 = 1} (isSimpleClosedCurve_torus_snd_eq 1)
    (not_isContractibleCurve_torus_snd_eq 1) (by simp)
  exact ha

/-- Some pants decomposition of the torus contains the circle `Circle × {1}`. -/
theorem exists_isPantsDecomposition_torus_mem :
    ∃ P : Set (Set (Circle × Circle)),
      IsPantsDecomposition P ∧ {p : Circle × Circle | p.2 = 1} ∈ P := by
  obtain ⟨P, hQP, hP⟩ := exists_isPantsDecomposition_superset exists_isOfType_torus
    (Q := {{p : Circle × Circle | p.2 = 1}})
    (by
      rintro c rfl
      exact ⟨isSimpleClosedCurve_torus_snd_eq 1, not_isContractibleCurve_torus_snd_eq 1⟩)
    (Set.pairwise_singleton _ _)
  exact ⟨P, hP, hQP rfl⟩

/-- **The torus.** Each circle `Circle × {s}` alone is a pants decomposition of the torus: every
essential simple closed curve of the torus that misses it is ambient isotopic to it. -/
theorem isPantsDecomposition_torus_singleton_snd_eq (s : Circle) :
    IsPantsDecomposition ({{p : Circle × Circle | p.2 = s}} : Set (Set (Circle × Circle))) := by
  refine (isPantsDecomposition_iff_forall_curve _).2
    ⟨exists_isOfType_torus, ?_, Set.pairwise_singleton _ _, ?_⟩
  · rintro c rfl
    exact ⟨isSimpleClosedCurve_torus_snd_eq s, not_isContractibleCurve_torus_snd_eq s⟩
  · intro c hc hc' hdisj
    obtain ⟨γ, hγ, rfl⟩ := hc
    have hd := hdisj _ rfl
    have hdisj' : ∀ ζ, (γ ζ).2 ≠ s := fun ζ h => hd.le_bot ⟨Set.mem_range_self ζ, h⟩
    have hess : ¬ (⟨γ, hγ.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic := fun h =>
      hc' ⟨⟨γ, hγ.continuous⟩, hγ, rfl, h⟩
    obtain ⟨h, hcont, h0, h1⟩ := Jordan.exists_isotopy_of_disjoint_meridian
      hγ.continuous hγ.injective s hdisj' hess
    exact ⟨_, rfl, h, hcont, h0, h1⟩

/-- The circle `Circle × {1}` alone is a pants decomposition of the torus. -/
theorem isPantsDecomposition_torus_singleton :
    IsPantsDecomposition ({{p : Circle × Circle | p.2 = 1}} : Set (Set (Circle × Circle))) :=
  isPantsDecomposition_torus_singleton_snd_eq 1

/-- **Torus: the piece is an annulus.**  The circle `Circle × {1}` alone is a pants decomposition
of the torus, and its complement is homeomorphic to the product of the circle with the circle
without a point, an open annulus. -/
theorem isPantsDecomposition_torus_singleton_and_compl :
    IsPantsDecomposition ({{p : Circle × Circle | p.2 = 1}} : Set (Set (Circle × Circle))) ∧
      Nonempty (↥({p : Circle × Circle | p.2 = 1}ᶜ) ≃ₜ Circle × ↥({1}ᶜ : Set Circle)) := by
  refine ⟨isPantsDecomposition_torus_singleton, ⟨?_⟩⟩
  have h : ({p : Circle × Circle | p.2 = 1}ᶜ : Set (Circle × Circle)) =
      Set.univ ×ˢ ({1}ᶜ : Set Circle) := by
    ext p
    simp
  exact (Homeomorph.setCongr h).trans ((Homeomorph.Set.prod _ _).trans
    ((Homeomorph.Set.univ Circle).prodCongr (Homeomorph.refl _)))

/-- A pants decomposition of the torus that contains a circle `Circle × {s}` has no other
member: on the torus the system is a single curve. -/
theorem eq_singleton_of_mem_torus {P : Set (Set (Circle × Circle))} (hP : IsPantsDecomposition P)
    {s : Circle} (hs : {p : Circle × Circle | p.2 = s} ∈ P) :
    P = {{p : Circle × Circle | p.2 = s}} := by
  refine Set.Subset.antisymm (fun c hc => ?_) (Set.singleton_subset_iff.2 hs)
  by_contra hne
  obtain ⟨hd, hi⟩ := hP.2.1.2 hc hs hne
  obtain ⟨-, h1, -, h3⟩ := (isPantsDecomposition_iff_forall_curve _).1
    (isPantsDecomposition_torus_singleton_snd_eq s)
  obtain ⟨a, ha, hiso⟩ := h3 c (hP.2.1.1 c hc).1 (hP.2.1.1 c hc).2 (by rintro a rfl; exact hd)
  exact hi (ha ▸ hiso)

/-- On the torus the essential curves may equally be taken to be the simple closed curves that do
not bound a disc: a simple closed curve of the torus is null-homotopic exactly when it bounds a
disc, so the pants decompositions are the maximal systems of pairwise disjoint, pairwise
non-isotopic simple closed curves none of which bounds a disc. -/
theorem isPantsDecomposition_torus_iff_maximal_not_boundsDisk
    (P : Set (Set (Circle × Circle))) :
    IsPantsDecomposition P ↔ Maximal (fun Q : Set (Set (Circle × Circle)) =>
      (∀ c ∈ Q, IsSimpleClosedCurve c ∧ ¬ BoundsDisk c) ∧
        Q.Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b) P := by
  have hiff : ∀ C : Set (Circle × Circle), IsContractibleCurve C ↔ BoundsDisk C := by
    intro C
    constructor
    · rintro ⟨γ, hγ, rfl, hnull⟩
      obtain ⟨f, hf, himg⟩ :=
        Jordan.exists_isEmbedding_closedBall_torus γ.continuous hγ.injective hnull
      exact ⟨f, hf, himg⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨(⟨f, hf.continuous⟩ : C(_, Circle × Circle)).comp Circle.toClosedBall,
        hf.comp Circle.isEmbedding_toClosedBall, ?_, Circle.nullhomotopic_of_extends_closedBall _⟩
      rw [ContinuousMap.coe_comp, Set.range_comp, Circle.range_toClosedBall]
      rfl
  have h : (fun Q : Set (Set (Circle × Circle)) =>
      (∀ c ∈ Q, IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c) ∧
        Q.Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b) =
      fun Q : Set (Set (Circle × Circle)) =>
      (∀ c ∈ Q, IsSimpleClosedCurve c ∧ ¬ BoundsDisk c) ∧
        Q.Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b := by
    funext Q
    simp only [hiff]
  unfold IsPantsDecomposition
  rw [h, and_iff_right exists_isOfType_torus]

/-- Non-example: a small coordinate circle of the torus belongs to no pants decomposition.  It is
a simple closed curve, but it is contractible (it bounds a disc), hence not essential. -/
theorem small_circle_notMem_torus {P : Set (Set (Circle × Circle))}
    (hP : IsPantsDecomposition P) :
    (fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1 ∉ P :=
  fun h => (hP.2.1.1 _ h).2 isContractibleCurve_torus_small_circle

/-- A pants decomposition of the torus contains at most one of the parallel circles
`Circle × {s}`: any two of them are ambient isotopic. -/
theorem eq_of_mem_of_mem_torus {P : Set (Set (Circle × Circle))} (hP : IsPantsDecomposition P)
    {s s' : Circle} (hs : {p : Circle × Circle | p.2 = s} ∈ P)
    (hs' : {p : Circle × Circle | p.2 = s'} ∈ P) : s = s' := by
  by_contra hne
  have hne' : {p : Circle × Circle | p.2 = s} ≠ {p : Circle × Circle | p.2 = s'} := by
    intro h
    have : ((1 : Circle), s) ∈ {p : Circle × Circle | p.2 = s'} := by
      rw [← h]
      rfl
    exact hne this
  exact (hP.2.1.2 hs hs' hne').2 (ambientIsotopic_torus_snd_eq s s')

/-- A pants decomposition of the torus never contains both a circle `Circle × {s}` and a circle
`{s'} × Circle`: they meet in the point `(s', s)`. -/
theorem not_mem_of_mem_torus {P : Set (Set (Circle × Circle))} (hP : IsPantsDecomposition P)
    {s s' : Circle} (hs : {p : Circle × Circle | p.2 = s} ∈ P) :
    {p : Circle × Circle | p.1 = s'} ∉ P := by
  intro hs'
  have hne : {p : Circle × Circle | p.2 = s} ≠ {p : Circle × Circle | p.1 = s'} := by
    intro h
    exact not_ambientIsotopic_torus_snd_eq_fst_eq s s' (h ▸ ambientIsotopic_refl _)
  have hd := (hP.2.1.2 hs hs' hne).1
  exact hd.ne_of_mem (show (s', s) ∈ {p : Circle × Circle | p.2 = s} from rfl)
    (show (s', s) ∈ {p : Circle × Circle | p.1 = s'} from rfl) rfl

/-! ### Invariance under homeomorphisms -/

/-- A homeomorphism carries pants decompositions to pants decompositions. -/
theorem isPantsDecomposition_image_homeomorph (e : X ≃ₜ Y) {P : Set (Set X)}
    (hP : IsPantsDecomposition P) : IsPantsDecomposition ((fun c => e '' c) '' P) := by
  obtain ⟨⟨g, hg⟩, h1, h2, h3⟩ := (isPantsDecomposition_iff_forall_curve _).1 hP
  refine (isPantsDecomposition_iff_forall_curve _).2 ⟨⟨g, hg.of_homeomorph e⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨(isSimpleClosedCurve_image_homeomorph_iff e c).2 (h1 c hc).1,
      fun h => (h1 c hc).2 ((isContractibleCurve_image_homeomorph_iff e c).1 h)⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hab' : a ≠ b := fun h => hab (h ▸ rfl)
    obtain ⟨hd, hi⟩ := h2 ha hb hab'
    exact ⟨(Set.disjoint_image_iff e.injective).2 hd,
      fun h => hi ((ambientIsotopic_image_homeomorph_iff e a b).1 h)⟩
  · intro c hc hc' hdisj
    have hc1 : IsSimpleClosedCurve (e.symm '' c) :=
      (isSimpleClosedCurve_image_homeomorph_iff e.symm c).2 hc
    have hc2 : ¬ IsContractibleCurve (e.symm '' c) := fun h =>
      hc' ((isContractibleCurve_image_homeomorph_iff e.symm c).1 h)
    have hcc : e '' (e.symm '' c) = c := by
      rw [← Set.image_comp, e.self_comp_symm, Set.image_id]
    obtain ⟨a, ha, hiso⟩ := h3 (e.symm '' c) hc1 hc2 (fun a ha => by
      have := hdisj (e '' a) ⟨a, ha, rfl⟩
      rw [← hcc] at this
      exact (Set.disjoint_image_iff e.injective).1 this)
    refine ⟨e '' a, ⟨a, ha, rfl⟩, ?_⟩
    have := ambientIsotopic_image_homeomorph hiso e
    rwa [hcc] at this

/-- Each circle `{s} × Circle` alone is a pants decomposition of the torus as well; so pants
decompositions of the torus are not unique, even up to isotopy. -/
theorem isPantsDecomposition_torus_singleton_fst_eq (s : Circle) :
    IsPantsDecomposition ({{p : Circle × Circle | p.1 = s}} : Set (Set (Circle × Circle))) := by
  have h := isPantsDecomposition_image_homeomorph (Homeomorph.prodComm Circle Circle)
    (isPantsDecomposition_torus_singleton_snd_eq s)
  have himg : (Homeomorph.prodComm Circle Circle) '' {p : Circle × Circle | p.2 = s} =
      {p : Circle × Circle | p.1 = s} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨(p.2, p.1), hp, rfl⟩
  rwa [Set.image_singleton, himg] at h

/-! ### The torus: classification -/

/-- **The torus: every essential simple closed curve alone is a pants decomposition.**  By the
change of coordinates on the torus, such a curve is the image of the circle `Circle × {1}` under
a homeomorphism of the torus. -/
theorem isPantsDecomposition_torus_singleton_iff (C : Set (Circle × Circle)) :
    IsPantsDecomposition ({C} : Set (Set (Circle × Circle))) ↔
      IsSimpleClosedCurve C ∧ ¬ IsContractibleCurve C := by
  refine ⟨fun h => h.2.1.1 C rfl, ?_⟩
  rintro ⟨⟨γ, hγ, rfl⟩, hc'⟩
  have hess : ¬ (⟨γ, hγ.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic := fun h =>
    hc' ⟨⟨γ, hγ.continuous⟩, hγ, rfl, h⟩
  obtain ⟨h, hh⟩ := Jordan.exists_homeomorph_torus_image_meridian hγ.continuous hγ.injective hess
  have key := isPantsDecomposition_image_homeomorph h
    (isPantsDecomposition_torus_singleton_snd_eq 1)
  have hset : {p : Circle × Circle | p.2 = 1} = Set.univ ×ˢ {1} := by
    ext p
    simp
  rwa [Set.image_singleton, hset, hh] at key

/-- **The torus: a pants decomposition is exactly one essential simple closed curve.**  This is
the count `1` of curves in genus `1`. -/
theorem isPantsDecomposition_torus_iff (P : Set (Set (Circle × Circle))) :
    IsPantsDecomposition P ↔
      ∃ C, IsSimpleClosedCurve C ∧ ¬ IsContractibleCurve C ∧ P = {C} := by
  constructor
  · intro hP
    obtain ⟨C, hC⟩ : P.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      exact not_isPantsDecomposition_empty_torus hP
    have hC' := hP.2.1.1 C hC
    refine ⟨C, hC'.1, hC'.2, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 hC)⟩
    exact ((isPantsDecomposition_torus_singleton_iff C).2 hC').2.le_of_ge hP.2.1
      (Set.singleton_subset_iff.2 hC)
  · rintro ⟨C, h1, h2, rfl⟩
    exact (isPantsDecomposition_torus_singleton_iff C).2 ⟨h1, h2⟩

/-- A pants decomposition of the torus has exactly one curve. -/
theorem ncard_eq_one_of_torus {P : Set (Set (Circle × Circle))} (hP : IsPantsDecomposition P) :
    P.ncard = 1 := by
  obtain ⟨C, -, -, rfl⟩ := (isPantsDecomposition_torus_iff P).1 hP
  exact Set.ncard_singleton C

/-! ### Genus two -/

/-- The standard surface of genus two is a closed surface. -/
theorem exists_isOfType_standard_two : ∃ g : ℕ, IsOfType (standard 2) g 0 0 :=
  ⟨2, isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩

/-- Three curves, any two of which are disjoint and not ambient isotopic, are pairwise disjoint
and pairwise not ambient isotopic as a set. -/
theorem pairwise_triple {a b c : Set X} (hab : Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b)
    (hac : Disjoint a c ∧ ¬ Knot.AmbientIsotopic a c)
    (hbc : Disjoint b c ∧ ¬ Knot.AmbientIsotopic b c) :
    ({a, b, c} : Set (Set X)).Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b := by
  have hsymm : ∀ {a b : Set X}, Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b →
      Disjoint b a ∧ ¬ Knot.AmbientIsotopic b a :=
    fun h => ⟨h.1.symm, fun h' => h.2 (ambientIsotopic_symm h')⟩
  rw [Set.pairwise_insert, Set.pairwise_insert]
  refine ⟨⟨Set.pairwise_singleton _ _, ?_⟩, ?_⟩
  · rintro d rfl _
    exact ⟨hbc, hsymm hbc⟩
  · rintro d (rfl | rfl) _
    · exact ⟨hab, hsymm hab⟩
    · exact ⟨hac, hsymm hac⟩

/-- The boundary circles of the two holes of the standard surface of genus two are different
curves. -/
theorem range_holeLoop_zero_ne_one :
    Set.range (holeLoop 2 0) ≠ Set.range (holeLoop 2 1) :=
  (disjoint_range_holeLoop (by decide)).ne (Set.range_nonempty _).ne_empty

/-- The outer seam and the boundary circles of the two holes of the standard surface of genus two
are essential simple closed curves, pairwise disjoint and pairwise not ambient isotopic. -/
theorem isCurveSystem_genusTwo_seams :
    (∀ c ∈ ({Set.range outerLoop, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} :
        Set (Set (standard 2))), IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c) ∧
      ({Set.range outerLoop, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} :
        Set (Set (standard 2))).Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b := by
  refine ⟨?_, pairwise_triple
    ⟨disjoint_range_outerLoop_holeLoop 0, not_ambientIsotopic_range_outerLoop_holeLoop 0⟩
    ⟨disjoint_range_outerLoop_holeLoop 1, not_ambientIsotopic_range_outerLoop_holeLoop 1⟩
    ⟨disjoint_range_holeLoop (by decide), not_ambientIsotopic_range_holeLoop (by decide)⟩⟩
  rintro c (rfl | rfl | rfl)
  · exact ⟨isSimpleClosedCurve_range_outerLoop, not_isContractibleCurve_range_outerLoop⟩
  · exact ⟨isSimpleClosedCurve_range_holeLoop 0, not_isContractibleCurve_range_holeLoop 0⟩
  · exact ⟨isSimpleClosedCurve_range_holeLoop 1, not_isContractibleCurve_range_holeLoop 1⟩

/-- **Genus two: a pants decomposition.**  The outer seam and the boundary circles of the two
holes form a pants decomposition of the standard surface of genus two: they cut it into two
pairs of pants, and an essential simple closed curve in a pair of pants is isotopic to one of
its boundary curves. -/
theorem isPantsDecomposition_genusTwo_seams :
    IsPantsDecomposition ({Set.range outerLoop, Set.range (holeLoop 2 0),
      Set.range (holeLoop 2 1)} : Set (Set (standard 2))) := by
  refine (isPantsDecomposition_iff_forall_curve _).2 ⟨exists_isOfType_standard_two,
    isCurveSystem_genusTwo_seams.1, isCurveSystem_genusTwo_seams.2, fun c hc hc' hdisj => ?_⟩
  rcases ambientIsotopic_seam_of_disjoint hc hc' (hdisj _ (by simp)) (fun i => hdisj _ (by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> simp)) with h | ⟨i, h⟩
  · exact ⟨_, by simp, h⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩

/-- **The count `3 g - 3` in genus two.**  The pants decomposition of the standard surface of
genus two by its three seams has `3 = 3 · 2 - 3` curves. -/
theorem isPantsDecomposition_genusTwo_seams_and_ncard :
    IsPantsDecomposition ({Set.range outerLoop, Set.range (holeLoop 2 0),
      Set.range (holeLoop 2 1)} : Set (Set (standard 2))) ∧
    ({Set.range outerLoop, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} :
      Set (Set (standard 2))).ncard = 3 :=
  ⟨isPantsDecomposition_genusTwo_seams, Set.ncard_eq_three.2 ⟨_, _, _,
    (disjoint_range_outerLoop_holeLoop 0).ne (Set.range_nonempty _).ne_empty,
    (disjoint_range_outerLoop_holeLoop 1).ne (Set.range_nonempty _).ne_empty,
    range_holeLoop_zero_ne_one, rfl⟩⟩

/-- **Genus two: the pieces are pairs of pants.**  The three seams form a pants decomposition of
the standard surface of genus two, and the complement of their union consists of two disjoint
connected open sets, each homeomorphic to the open unit disc of the plane without two disjoint
closed round discs: two open pairs of pants. -/
theorem isPantsDecomposition_genusTwo_seams_and_compl :
    IsPantsDecomposition ({Set.range outerLoop, Set.range (holeLoop 2 0),
      Set.range (holeLoop 2 1)} : Set (Set (standard 2))) ∧
    ∃ U V : Set (standard 2), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      U ∪ V = (⋃₀ ({Set.range outerLoop, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} :
        Set (Set (standard 2))))ᶜ ∧
      IsConnected U ∧ IsConnected V ∧
      Nonempty (U ≃ₜ ↥(Metric.ball (0 : ℂ) 1 \
        (Metric.closedBall (-1 / 2 : ℂ) (1 / 6) ∪ Metric.closedBall (1 / 2 : ℂ) (1 / 6)))) ∧
      Nonempty (V ≃ₜ ↥(Metric.ball (0 : ℂ) 1 \
        (Metric.closedBall (-1 / 2 : ℂ) (1 / 6) ∪ Metric.closedBall (1 / 2 : ℂ) (1 / 6)))) :=
  ⟨isPantsDecomposition_genusTwo_seams, exists_sheets⟩

/-- A pants decomposition of the standard surface of genus two that contains the three seams has
no other curve. -/
theorem eq_seams_of_subset_genusTwo {P : Set (Set (standard 2))} (hP : IsPantsDecomposition P)
    (h : ({Set.range outerLoop, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} :
      Set (Set (standard 2))) ⊆ P) :
    P = {Set.range outerLoop, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} :=
  Set.Subset.antisymm (isPantsDecomposition_genusTwo_seams.2.le_of_ge hP.2.1 h) h

/-- **Separating curves are allowed.**  Some pants decomposition of the standard surface of genus
two contains a curve whose complement is not connected, namely the section by the plane `x = 0`,
together with the boundary circles of both holes. -/
theorem exists_isPantsDecomposition_genusTwo_separating :
    ∃ P : Set (Set (standard 2)), IsPantsDecomposition P ∧ Set.range (holeLoop 2 0) ∈ P ∧
      Set.range (holeLoop 2 1) ∈ P ∧ ∃ c ∈ P, ¬ IsPreconnected cᶜ := by
  obtain ⟨P, hQP, hP⟩ := exists_isPantsDecomposition_superset exists_isOfType_standard_two
    (Q := {Set.range sepLoop, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)})
    (by
      rintro c (rfl | rfl | rfl)
      · exact ⟨isSimpleClosedCurve_range_sepLoop, not_isContractibleCurve_range_sepLoop⟩
      · exact ⟨isSimpleClosedCurve_range_holeLoop 0, not_isContractibleCurve_range_holeLoop 0⟩
      · exact ⟨isSimpleClosedCurve_range_holeLoop 1, not_isContractibleCurve_range_holeLoop 1⟩)
    (pairwise_triple
      ⟨disjoint_range_sepLoop_holeLoop 0, fun h =>
        not_ambientIsotopic_range_holeLoop_sepLoop 0 (ambientIsotopic_symm h)⟩
      ⟨disjoint_range_sepLoop_holeLoop 1, fun h =>
        not_ambientIsotopic_range_holeLoop_sepLoop 1 (ambientIsotopic_symm h)⟩
      ⟨disjoint_range_holeLoop (by decide), not_ambientIsotopic_range_holeLoop (by decide)⟩)
  exact ⟨P, hP, hQP (by simp), hQP (by simp), _, hQP (by simp),
    not_isPreconnected_compl_range_sepLoop⟩

/-- Non-example: the boundary circle of one hole alone is not a pants decomposition of the
standard surface of genus two: the boundary circle of the other hole is disjoint from it and not
isotopic to it.  A pants decomposition in genus two is not a single curve, as it is on the
torus. -/
theorem not_isPantsDecomposition_genusTwo_singleton (i : Fin 2) :
    ¬ IsPantsDecomposition ({Set.range (holeLoop 2 i)} : Set (Set (standard 2))) := fun h => by
  obtain ⟨j, hji⟩ : ∃ j : Fin 2, j ≠ i := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨a, rfl, hiso⟩ := ((isPantsDecomposition_iff_forall_curve _).1 h).2.2.2
    (Set.range (holeLoop 2 j)) (isSimpleClosedCurve_range_holeLoop j)
    (not_isContractibleCurve_range_holeLoop j) (by
      rintro a rfl
      exact disjoint_range_holeLoop hji)
  exact not_ambientIsotopic_range_holeLoop hji hiso

/-- Every pants decomposition of the standard surface of genus two has a member other than the
boundary circles of the two holes: either the outer seam meets a member, which is then neither
of the two circles, or the outer seam is isotopic to a member, which is then neither of the two
circles. -/
theorem exists_mem_ne_of_genusTwo {P : Set (Set (standard 2))} (hP : IsPantsDecomposition P) :
    ∃ c ∈ P, c ≠ Set.range (holeLoop 2 0) ∧ c ≠ Set.range (holeLoop 2 1) := by
  by_cases hd : ∀ a ∈ P, Disjoint (Set.range outerLoop) a
  · obtain ⟨a, ha, hiso⟩ := ((isPantsDecomposition_iff_forall_curve _).1 hP).2.2.2
      (Set.range outerLoop) isSimpleClosedCurve_range_outerLoop
      not_isContractibleCurve_range_outerLoop hd
    refine ⟨a, ha, ?_, ?_⟩
    · rintro rfl
      exact not_ambientIsotopic_range_outerLoop_holeLoop 0 hiso
    · rintro rfl
      exact not_ambientIsotopic_range_outerLoop_holeLoop 1 hiso
  · push Not at hd
    obtain ⟨a, ha, hna⟩ := hd
    refine ⟨a, ha, ?_, ?_⟩
    · rintro rfl
      exact hna (disjoint_range_outerLoop_holeLoop 0)
    · rintro rfl
      exact hna (disjoint_range_outerLoop_holeLoop 1)

/-- **At least three curves in genus two.**  A pants decomposition of the standard surface of
genus two that contains the boundary circles of both holes has at least three curves. -/
theorem three_le_encard_of_mem_genusTwo {P : Set (Set (standard 2))}
    (hP : IsPantsDecomposition P) (h0 : Set.range (holeLoop 2 0) ∈ P)
    (h1 : Set.range (holeLoop 2 1) ∈ P) : 3 ≤ P.encard := by
  obtain ⟨c, hc, hc0, hc1⟩ := exists_mem_ne_of_genusTwo hP
  have hsub : ({c, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} :
      Set (Set (standard 2))) ⊆ P := by
    rintro d (rfl | rfl | rfl) <;> assumption
  have h3 : ({c, Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} :
      Set (Set (standard 2))).encard = 3 :=
    Set.encard_eq_three.2 ⟨_, _, _, hc0, hc1, range_holeLoop_zero_ne_one, rfl⟩
  exact h3 ▸ Set.encard_le_encard hsub

/-- Non-example: the boundary circles of the two holes together are not a pants decomposition of
the standard surface of genus two. -/
theorem not_isPantsDecomposition_genusTwo_pair :
    ¬ IsPantsDecomposition
      ({Set.range (holeLoop 2 0), Set.range (holeLoop 2 1)} : Set (Set (standard 2))) :=
  fun h => by
    obtain ⟨c, hc, hc0, hc1⟩ := exists_mem_ne_of_genusTwo h
    rcases hc with rfl | rfl
    · exact hc0 rfl
    · exact hc1 rfl

/-- **Isotopy, not homeomorphism.**  The boundary circles of the two holes of the standard
surface of genus two are different members of one pants decomposition, although a homeomorphism
of the surface, the reflection in the plane `x = 0`, carries one onto the other. -/
theorem exists_isPantsDecomposition_genusTwo_coarseEquivalent :
    ∃ P : Set (Set (standard 2)), IsPantsDecomposition P ∧
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ Knot.CoarseEquivalent a b := by
  exact ⟨_, isPantsDecomposition_genusTwo_seams, _, by simp, _, by simp,
    range_holeLoop_zero_ne_one, reflect, reflect_image_range_holeLoop⟩

end Surface.PantsDecompositionSanity
