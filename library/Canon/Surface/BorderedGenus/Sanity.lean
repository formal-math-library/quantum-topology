/-
Tests of the genus of a compact surface with boundary.
-/
import Canon.Surface.BorderedGenus
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Basic.Witnesses.AllTypes
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Surface.Basic.Witnesses.ProjectivePlane

/-!
# Tests of the genus of a surface with boundary

The genus is computed for the disc, the annulus, the pair of pants, the discs with holes, the
one-holed torus and the closed surfaces; it is shown to be the genus of the closed surface from
which the surface is cut by removing open discs, to take every value with every number of boundary
circles, to be invariant under homeomorphism and, together with the number of boundary circles,
to classify the compact surfaces with boundary.
-/

namespace Surface.BorderedGenusSanity

/-- Property.  The genus is well defined: a space that is a surface of genus `g` with `k`
boundary circles and no punctures has genus `g`, because a space has one type only. -/
theorem borderedGenus_eq_of_isOfType {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : IsOfType M g k 0) : borderedGenus M = g := by
  have hset : {g' | ∃ k', IsOfType M g' k' 0} = {g} := by
    ext g'
    constructor
    · rintro ⟨k', h'⟩
      exact (h'.type_unique h).1
    · rintro rfl
      exact ⟨k, h⟩
  rw [borderedGenus, hset, csInf_singleton]

/-- Property.  On a compact surface with boundary the default value is not reached, the value is
attained: a surface of some genus with `k` boundary circles is a surface of genus
`borderedGenus M` with `k` boundary circles. -/
theorem isOfType_borderedGenus {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : IsOfType M g k 0) : IsOfType M (borderedGenus M) k 0 := by
  rw [borderedGenus_eq_of_isOfType h]
  exact h

/-- Value.  The closed unit disc of the plane has genus zero: capping its boundary circle with a
second disc gives a sphere. -/
theorem borderedGenus_closedDisc :
    borderedGenus (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 :=
  borderedGenus_eq_of_isOfType isOfType_closedBall_euclidean

/-- Value.  The closed annulus `1/2 ≤ ‖x‖ ≤ 1` of the plane has genus zero, although it has two
boundary circles. -/
theorem borderedGenus_annulus :
    borderedGenus ↥{x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} = 0 := by
  have hset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 (1 / 2) =
      {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    ext x
    simp [and_comm]
  exact borderedGenus_eq_of_isOfType (isOfType_annulus.of_homeomorph (Homeomorph.setCongr hset))

/-- Value.  The pair of pants, the closed unit disc of the plane minus the open discs of radius
`1/4` about `(-1/2, 0)` and `(1/2, 0)`, has genus zero. -/
theorem borderedGenus_pants :
    borderedGenus ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      (Metric.ball !₂[-(1 / 2), 0] (1 / 4) ∪ Metric.ball !₂[1 / 2, 0] (1 / 4))) = 0 :=
  borderedGenus_eq_of_isOfType isOfType_pants

/-- Value.  Every disc with holes has genus zero: the closed unit disc of the plane minus `k`
open round discs, whose closures are pairwise disjoint and lie in the open unit disc. -/
theorem borderedGenus_disc_with_holes {k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin 2))
    (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (hsub : ∀ i, Metric.closedBall (c i) (r i) ⊆ Metric.ball 0 1)
    (hdisj : Pairwise fun i j =>
      Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))) :
    borderedGenus
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, Metric.ball (c i) (r i)) = 0 :=
  borderedGenus_eq_of_isOfType (isOfType_closedBall_diff_balls c r hr hsub hdisj)

/-- Value.  The one-holed torus, the torus `Circle × Circle` minus the open disc
`Re z + Re w + 3 Re z Re w > 1` around the point `(1, 1)`, has genus one. -/
theorem borderedGenus_oneHoledTorus :
    borderedGenus ↥{q : Circle × Circle |
      (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1} = 1 :=
  borderedGenus_eq_of_isOfType isOfType_oneHoledTorus

/-- Value.  Without boundary circles the genus is the genus of a closed surface: it is `g` for
the standard closed surface of genus `g`. -/
theorem borderedGenus_standard (g : ℕ) : borderedGenus (standard g) = g :=
  borderedGenus_eq_of_isOfType (isOfType_of_homeomorph_standard (Homeomorph.refl _))

/-- Value.  The unit sphere of `ℝ³` has genus zero. -/
theorem borderedGenus_sphere :
    borderedGenus (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 :=
  borderedGenus_eq_of_isOfType
    (isOfType_of_homeomorph_standard (Homeomorph.setCongr standard_zero_eq_sphere.symm))

/-- Value.  The torus `Circle × Circle` has genus one. -/
theorem borderedGenus_torus : borderedGenus (Circle × Circle) = 1 :=
  borderedGenus_eq_of_isOfType isOfType_torus

/-- Property.  The genus is that of the capped surface: if `M̂` is a closed surface of genus `g`
and `M` is what is left of it after removing `k` open discs with pairwise disjoint closures, so
that `M̂` is `M` with a disc glued onto each of its `k` boundary circles, then `M` has genus `g`.
Each disc is the image of the open unit disc under an open embedding of the plane. -/
theorem borderedGenus_compl_discs {M' : Type*} [TopologicalSpace M'] {g k : ℕ}
    (h : IsOfType M' g 0 0) (D : Fin k → EuclideanSpace ℝ (Fin 2) → M')
    (hD : ∀ j, Topology.IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1)) :
    borderedGenus ↥(⋃ j, D j '' Metric.ball 0 1)ᶜ = g := by
  have h1 := h.compl_discs D hD hdisj ∅ (fun _ => by simp)
  have hset : ((⋃ j, D j '' Metric.ball 0 1) ∪ ((∅ : Finset M') : Set M'))ᶜ =
      (⋃ j, D j '' Metric.ball 0 1)ᶜ := by
    simp
  exact borderedGenus_eq_of_isOfType (h1.of_homeomorph (Homeomorph.setCongr hset))

/-- Example.  Every genus occurs with every number of boundary circles: for all `g` and `k` some
subspace of the standard closed surface of genus `g` is a surface with `k` boundary circles and
has genus `g`. -/
theorem exists_borderedGenus_eq (g k : ℕ) :
    ∃ A : Set (standard g), IsOfType A g k 0 ∧ borderedGenus A = g := by
  obtain ⟨A, hA⟩ := exists_isOfType g k 0
  exact ⟨A, hA, borderedGenus_eq_of_isOfType hA⟩

/-- Example.  A surface of genus four with nine boundary circles, five of which may be taken as
incoming and four as outgoing. -/
theorem exists_genus_four_nine_circles :
    ∃ A : Set (standard 4), IsOfType A 4 (5 + 4) 0 ∧ borderedGenus A = 4 :=
  exists_borderedGenus_eq 4 (5 + 4)

/-- Property.  Homeomorphic spaces have the same genus. -/
theorem borderedGenus_congr {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) : borderedGenus M = borderedGenus N := by
  have hset : {g | ∃ k, IsOfType M g k 0} = {g | ∃ k, IsOfType N g k 0} := by
    ext g
    exact ⟨fun ⟨k, h⟩ => ⟨k, h.of_homeomorph e⟩, fun ⟨k, h⟩ => ⟨k, h.of_homeomorph e.symm⟩⟩
  rw [borderedGenus, borderedGenus, hset]

/-- Property.  Classification: two compact surfaces with boundary, with `k` and `k'` boundary
circles, are homeomorphic exactly when they have the same genus and `k = k'`. -/
theorem nonempty_homeomorph_iff_borderedGenus {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {g k g' k' : ℕ} (h : IsOfType M g k 0) (h' : IsOfType N g' k' 0) :
    Nonempty (M ≃ₜ N) ↔ borderedGenus M = borderedGenus N ∧ k = k' := by
  rw [borderedGenus_eq_of_isOfType h, borderedGenus_eq_of_isOfType h',
    h.nonempty_homeomorph_iff h']
  tauto

/-- Non-example.  The closed disc and the one-holed torus both have one boundary circle, and the
genus tells them apart: they are not homeomorphic. -/
theorem not_nonempty_homeomorph_closedDisc_oneHoledTorus :
    ¬ Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      ↥{q : Circle × Circle |
        (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1}) := by
  rintro ⟨e⟩
  have h := borderedGenus_congr e
  rw [borderedGenus_closedDisc, borderedGenus_oneHoledTorus] at h
  exact zero_ne_one h

/-- Non-example.  The plane is not compact, so it is no surface with boundary circles of any
genus, and its value is the default `0`. -/
theorem borderedGenus_plane :
    (∀ g k : ℕ, ¬ IsOfType (EuclideanSpace ℝ (Fin 2)) g k 0) ∧
      borderedGenus (EuclideanSpace ℝ (Fin 2)) = 0 := by
  have hno : ∀ g k : ℕ, ¬ IsOfType (EuclideanSpace ℝ (Fin 2)) g k 0 := by
    intro g k h
    have hc : CompactSpace (EuclideanSpace ℝ (Fin 2)) := h.compactSpace
    exact (NoncompactSpace.noncompact_univ (X := EuclideanSpace ℝ (Fin 2))) isCompact_univ
  refine ⟨hno, Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem ?_))⟩
  rintro g ⟨k, h⟩
  exact hno g k h

/-- Non-example.  The real projective plane is a closed surface that is not orientable: if `q`
is a quotient map from the unit sphere of `ℝ³` onto a space `Y` whose fibres are the pairs of
antipodal points, then `Y` is no orientable surface of any genus, and its value is the default
`0`. -/
theorem borderedGenus_projectivePlane {Y : Type*} [TopologicalSpace Y]
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : Topology.IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) :
    (∀ g k : ℕ, ¬ IsOfType Y g k 0) ∧ borderedGenus Y = 0 := by
  have hno : ∀ g k : ℕ, ¬ IsOfType Y g k 0 := fun g k => not_isOfType_of_antipodal hq hfib g k 0
  refine ⟨hno, Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem ?_))⟩
  rintro g ⟨k, h⟩
  exact hno g k h

end Surface.BorderedGenusSanity
