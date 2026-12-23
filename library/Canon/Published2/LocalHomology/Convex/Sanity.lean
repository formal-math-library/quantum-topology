/-
Tests for the local homology of a normed space at compact convex sets.
-/
import Canon.Lemmas.Links2.SingularHomology.SimplexClass
import Canon.Lemmas.SingularHomology.LocalChart
import Canon.Lemmas.SingularHomology.RelativeUniv
import Canon.Published2.LocalHomology.Convex

/-!
# Tests for the local homology of a normed space at compact convex sets

* Restriction in stages; the case of a single point; the values `R` and `0`; for a set of two
  points restriction to one of them is no isomorphism.
* The isomorphism between two points may be read off any compact convex set that contains them; it
  is transitive, and it is the map induced by a translation.
* The homology of a convex body modulo its frontier, for two interior points; the values for a
  closed ball.
-/

namespace Published2.LocalHomologyConvexSanity

universe u

open CategoryTheory Limits TopCat Set LocalHomology Module

variable (R : Type u) [CommRing R] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction from a compact convex set to a smaller one, followed by restriction to a point of
the smaller one, is restriction to the point. -/
theorem restrict_comp {K L : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (hL : IsCompact L)
    (hLc : Convex ℝ L) (h : K ⊆ L) {x : E} (hx : x ∈ K) (n : ℤ) :
    localHomologyRestrict R (of E) h n ≫ (convexRestrictIso R hK hKc hx n).hom =
      (convexRestrictIso R hL hLc (h hx) n).hom :=
  ((relativeSingularHomologyFunctor R n).map_comp _ _).symm

/-- At a single point nothing happens. -/
theorem restrict_singleton (x : E) (n : ℤ) :
    convexRestrictIso R isCompact_singleton (convex_singleton x) (mem_singleton x) n =
      Iso.refl _ :=
  Iso.ext ((relativeSingularHomologyFunctor R n).map_id _)

/-- On singular simplices: the class modulo `E ∖ K` of a singular simplex with boundary off `K` goes
to its class modulo `E ∖ x`. -/
theorem restrict_simplex {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) {x : E} (hx : x ∈ K)
    {n : ℕ} (s : C(stdSimplex ℝ (Fin (n + 1)), E)) (hs : ∀ t, (∃ i, t i = 0) → s t ∉ K) :
    (convexRestrictIso R hK hKc hx n).hom.hom
        (PairHomotopy.simplexClass R (X := of E) Kᶜ s) =
      PairHomotopy.simplexClass R (X := of E) {x}ᶜ s :=
  PairHomotopy.map_simplexClass R (X := of E) (Y := of E) _ (𝟙 _) rfl hs fun _ => rfl

/-- In the dimension of the space the local homology at a nonempty compact convex set is the ring
of coefficients. -/
theorem value_finrank [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) :
    Nonempty ((relativeSingularHomologyFunctor R (finrank ℝ E)).obj (pair (of E) Kᶜ) ≅
      ModuleCat.of R R) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e⟩ := nonempty_iso_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl E) (mem_univ x) rfl
  exact ⟨convexRestrictIso R hK hKc hx _ ≪≫ e⟩

/-- In every other degree it vanishes. -/
theorem value_ne_finrank [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {i : ℕ} (hi : i ≠ finrank ℝ E) :
    IsZero ((relativeSingularHomologyFunctor R i).obj (pair (of E) Kᶜ)) := by
  obtain ⟨x, hx⟩ := hne
  exact (isZero_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl E) (mem_univ x) rfl hi).of_iso (convexRestrictIso R hK hKc hx _)

/-- Convexity matters: at a set of two points of a finite-dimensional space, restriction to one of
them is no isomorphism, because a class carried by a small ball about the other one is lost. -/
theorem not_isIso_restrict_pair [Nontrivial R] [FiniteDimensional ℝ E] {x y : E} (hxy : x ≠ y) :
    ¬ IsIso (localHomologyRestrict R (of E) (singleton_subset_iff.2 (mem_insert x {y}))
      (finrank ℝ E)) := by
  intro hiso
  have hr : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
  have hx : x ∉ Metric.closedBall y (dist x y / 2) := fun h => by
    rw [Metric.mem_closedBall] at h
    linarith
  have hy : y ∈ interior (Metric.closedBall y (dist x y / 2)) := by
    rw [interior_closedBall y hr.ne']
    exact Metric.mem_ball_self hr
  set D := Metric.closedBall y (dist x y / 2)
  have hD : IsCompact D := isCompact_closedBall y _
  have hx' : ∀ p : D, (p : E) ≠ x := fun p h => hx (h ▸ p.2)
  let j : pair (of D) (Subtype.val ⁻¹' frontier D) ⟶ pair (of E) {x, y}ᶜ :=
    Arrow.homMk (ofHom ⟨fun p => ⟨p.1, fun h => h.elim (hx' p.1)
      fun h => p.2.2 (mem_singleton_iff.1 h ▸ hy)⟩, by fun_prop⟩)
      (ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl
  let F := relativeSingularHomologyFunctor R (finrank ℝ E)
  have h1 : F.map j ≫ localHomologyRestrict R (of E)
      (singleton_subset_iff.2 (mem_insert x {y})) (finrank ℝ E) = 0 := by
    let a : pair (of D) (Subtype.val ⁻¹' frontier D) ⟶ pair (of ({x}ᶜ : Set E)) univ :=
      Arrow.homMk (ofHom ⟨fun p => ⟨⟨p.1, hx' p.1⟩, trivial⟩, by fun_prop⟩)
        (ofHom ⟨fun p => ⟨p, hx' p⟩, by fun_prop⟩) rfl
    let b : pair (of ({x}ᶜ : Set E)) univ ⟶ pair (of E) {x}ᶜ :=
      Arrow.homMk (ofHom ⟨fun p => p.1, by fun_prop⟩)
        (ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl
    have h : j ≫ pairRestrict (of E) (compl_subset_compl.2
        (singleton_subset_iff.2 (mem_insert x {y}))) = a ≫ b := PairHomotopy.hom_ext rfl
    refine (F.map_comp _ _).symm.trans ((congrArg F.map h).trans ((F.map_comp _ _).trans ?_))
    rw [(isZero_relativeSingularHomologyFunctor_obj_pair_of_forall_mem R univ
      (fun _ => trivial) _).eq_of_tgt (F.map a) 0, zero_comp]
  have h2 : F.map j = 0 := by
    rw [← cancel_mono (localHomologyRestrict R (of E)
      (singleton_subset_iff.2 (mem_insert x {y})) (finrank ℝ E)), h1, zero_comp]
  have h3 : (convexBodyIso R hD (convex_closedBall y _) hy (finrank ℝ E)).hom = 0 := by
    have h : (Arrow.homMk (ofHom ⟨fun p => ⟨p.1, fun h => p.2.2 (mem_singleton_iff.1 h ▸ hy)⟩,
          by fun_prop⟩) (ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl :
        pair (of D) (Subtype.val ⁻¹' frontier D) ⟶ pair (of E) {y}ᶜ) =
        j ≫ pairRestrict (of E) (compl_subset_compl.2 (singleton_subset_iff.2
          (mem_insert_of_mem x (mem_singleton y)))) := PairHomotopy.hom_ext rfl
    refine (congrArg F.map h).trans ((F.map_comp _ _).trans ?_)
    rw [h2, zero_comp]
  obtain ⟨e⟩ := nonempty_iso_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl E) (mem_univ y) rfl
  have h4 : IsZero (F.obj (pair (of E) {y}ᶜ)) := by
    rw [IsZero.iff_id_eq_zero, ← (convexBodyIso R hD (convex_closedBall y _) hy _).inv_hom_id, h3,
      comp_zero]
  have h5 := ModuleCat.subsingleton_of_isZero (h4.of_iso e.symm)
  exact not_subsingleton R h5

/-- The isomorphism between the local homologies at two points, read off any compact convex set
that contains them. -/
theorem restrict_pointIso {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (n : ℤ) :
    (convexRestrictIso R hK hKc hx n).hom ≫ (pointIso R x y n).hom =
      (convexRestrictIso R hK hKc hy n).hom := by
  have hs : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  rw [← restrict_comp R hs (convex_segment x y) hK hKc (hKc.segment_subset hx hy)
    (left_mem_segment ℝ x y) n, Category.assoc, pointIso, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc]
  exact restrict_comp R hs (convex_segment x y) hK hKc (hKc.segment_subset hx hy)
    (right_mem_segment ℝ x y) n

/-- The isomorphisms between the local homologies at three points are compatible. -/
theorem pointIso_trans (x y z : E) (n : ℤ) :
    pointIso R x y n ≪≫ pointIso R y z n = pointIso R x z n := by
  have hK : IsCompact (convexHull ℝ ({x, y, z} : Set E)) :=
    (Set.toFinite _).isCompact_convexHull ℝ
  have hKc : Convex ℝ (convexHull ℝ ({x, y, z} : Set E)) := convex_convexHull ℝ _
  have hx : x ∈ convexHull ℝ ({x, y, z} : Set E) := subset_convexHull ℝ _ (by simp)
  have hy : y ∈ convexHull ℝ ({x, y, z} : Set E) := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ convexHull ℝ ({x, y, z} : Set E) := subset_convexHull ℝ _ (by simp)
  ext1
  rw [← cancel_epi (convexRestrictIso R hK hKc hx n).hom, restrict_pointIso R hK hKc hx hz,
    Iso.trans_hom, ← Category.assoc, restrict_pointIso R hK hKc hx hy,
    restrict_pointIso R hK hKc hy hz]

/-- The isomorphism between the local homologies at two points is induced by the translation that
carries the first point to the second. -/
theorem pointIso_eq_translation (x y : E) (n : ℤ) (g : of ({x}ᶜ : Set E) ⟶ of ({y}ᶜ : Set E))
    (w : g ≫ (pair (of E) {y}ᶜ).hom = (pair (of E) {x}ᶜ).hom ≫
      ofHom ⟨fun p : E => p + (y - x), by fun_prop⟩) :
    (pointIso R x y n).hom = (relativeSingularHomologyFunctor R n).map
      (Arrow.homMk g (ofHom ⟨fun p : E => p + (y - x), by fun_prop⟩) w :
        pair (of E) {x}ᶜ ⟶ pair (of E) {y}ᶜ) := by
  have hs : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have hxs : ({x} : Set E) ⊆ segment ℝ x y := singleton_subset_iff.2 (left_mem_segment ℝ x y)
  have hys : ({y} : Set E) ⊆ segment ℝ x y := singleton_subset_iff.2 (right_mem_segment ℝ x y)
  have hmaps : ∀ p ∈ (segment ℝ x y)ᶜ, ∀ t : unitInterval,
      p + (t : ℝ) • (y - x) ∈ ({y}ᶜ : Set E) := by
    intro p hp t h
    refine hp ⟨t, 1 - t, t.2.1, sub_nonneg.2 t.2.2, by ring, ?_⟩
    rw [eq_sub_of_add_eq (mem_singleton_iff.1 h)]
    module
  let τ : of E ⟶ of E := ofHom ⟨fun p : E => p + (y - x), by fun_prop⟩
  let g' : of ((segment ℝ x y)ᶜ : Set E) ⟶ of ({y}ᶜ : Set E) :=
    ofHom ⟨fun p => ⟨p + (y - x), by simpa using hmaps p p.2 1⟩, by fun_prop⟩
  have h := PairHomotopy.map_eq_of_homotopy R (X := of E) (Y := of E)
    (A := (segment ℝ x y)ᶜ) (B := {y}ᶜ) (f₀ := 𝟙 _) (f₁ := τ)
    (g₀ := (pairRestrict (of E) (compl_subset_compl.2 hys)).left) (g₁ := g') rfl rfl
    ⟨fun z : E × unitInterval => z.1 + (z.2 : ℝ) • (y - x), by fun_prop⟩ (fun p => by simp)
    (fun p => by simp [τ]) hmaps n
  have h2 : (Arrow.homMk g' τ rfl : pair (of E) (segment ℝ x y)ᶜ ⟶ pair (of E) {y}ᶜ) =
      pairRestrict (of E) (compl_subset_compl.2 hxs) ≫
        (Arrow.homMk g τ w : pair (of E) {x}ᶜ ⟶ pair (of E) {y}ᶜ) :=
    PairHomotopy.hom_ext rfl
  rw [← cancel_epi (convexRestrictIso R hs (convex_segment x y) (left_mem_segment ℝ x y) n).hom,
    restrict_pointIso R hs _ _ (right_mem_segment ℝ x y)]
  rw [h2, Functor.map_comp] at h
  exact h

/-- The homology of a convex body modulo its frontier, compared at two interior points. -/
theorem body_pointIso {D : Set E} (hD : IsCompact D) (hDc : Convex ℝ D) {x y : E}
    (hx : x ∈ interior D) (hy : y ∈ interior D) (n : ℤ) :
    convexBodyIso R hD hDc hx n ≪≫ pointIso R x y n = convexBodyIso R hD hDc hy n := by
  have hs : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have hsub : segment ℝ x y ⊆ interior D := hDc.interior.segment_subset hx hy
  let j : pair (of D) (Subtype.val ⁻¹' frontier D) ⟶ pair (of E) (segment ℝ x y)ᶜ :=
    Arrow.homMk (ofHom ⟨fun p => ⟨p.1, fun h => p.2.2 (hsub h)⟩, by fun_prop⟩)
      (ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl
  have key : ∀ z (hz : z ∈ interior D) (hzs : z ∈ segment ℝ x y),
      (convexBodyIso R hD hDc hz n).hom = (relativeSingularHomologyFunctor R n).map j ≫
        (convexRestrictIso R hs (convex_segment x y) hzs n).hom := fun z hz hzs => by
    have h : (Arrow.homMk (ofHom ⟨fun p => ⟨p.1, fun h => p.2.2 (mem_singleton_iff.1 h ▸ hz)⟩,
          by fun_prop⟩) (ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl :
        pair (of D) (Subtype.val ⁻¹' frontier D) ⟶ pair (of E) {z}ᶜ) =
        j ≫ pairRestrict (of E) (compl_subset_compl.2 (singleton_subset_iff.2 hzs)) :=
      PairHomotopy.hom_ext rfl
    exact (congrArg (relativeSingularHomologyFunctor R n).map h).trans (Functor.map_comp _ _ _)
  ext1
  rw [Iso.trans_hom, key x hx (left_mem_segment ℝ x y), key y hy (right_mem_segment ℝ x y),
    Category.assoc, restrict_pointIso]

/-- On singular simplices: the class of a singular simplex of a convex body `D` with boundary in the
frontier of `D` goes to the class of the same simplex modulo `E ∖ x`. -/
theorem body_simplex {D : Set E} (hD : IsCompact D) (hDc : Convex ℝ D) {x : E}
    (hx : x ∈ interior D) {n : ℕ} (s : C(stdSimplex ℝ (Fin (n + 1)), D))
    (hs : ∀ t, (∃ i, t i = 0) → (s t : E) ∈ frontier D) :
    (convexBodyIso R hD hDc hx n).hom.hom
        (PairHomotopy.simplexClass R (X := of D) (Subtype.val ⁻¹' frontier D) s) =
      PairHomotopy.simplexClass R (X := of E) {x}ᶜ
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(D, E)).comp s) :=
  PairHomotopy.map_simplexClass R (X := of D) (Y := of E) _
    (ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl hs fun _ => rfl

/-- The homology of a closed ball of dimension `n` modulo its boundary sphere: the ring of
coefficients in degree `n`, and zero in all other degrees. -/
theorem ball_value [FiniteDimensional ℝ E] (x : E) {r : ℝ} (hr : 0 < r) :
    Nonempty ((relativeSingularHomologyFunctor R (finrank ℝ E)).obj
        (pair (of (Metric.closedBall x r)) (Subtype.val ⁻¹' frontier (Metric.closedBall x r))) ≅
          ModuleCat.of R R) ∧
      ∀ i : ℕ, i ≠ finrank ℝ E → IsZero ((relativeSingularHomologyFunctor R i).obj
        (pair (of (Metric.closedBall x r)) (Subtype.val ⁻¹' frontier (Metric.closedBall x r)))) := by
  have hx : x ∈ interior (Metric.closedBall x r) := by
    rw [interior_closedBall x hr.ne']
    exact Metric.mem_ball_self hr
  have e := convexBodyIso R (isCompact_closedBall x r) (convex_closedBall x r) hx
  obtain ⟨e'⟩ := nonempty_iso_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl E) (mem_univ x) rfl
  exact ⟨⟨e _ ≪≫ e'⟩, fun i hi => (isZero_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl E) (mem_univ x) rfl hi).of_iso (e i)⟩

end Published2.LocalHomologyConvexSanity
