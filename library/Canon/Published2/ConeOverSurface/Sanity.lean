import Canon.Lemmas.Links2.Pseudomanifold.TetrahedronBoundary
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Published2.ConeOverSurface
import Mathlib.Analysis.Convex.Join

/-!
# Tests for cones over closed surfaces

The base of such a cone is the link of the apex, and the polyhedron consists of the segments from
the apex to the points of the base.  The boundary of a tetrahedron together with an apex outside its
space is such a cone; a tetrahedron with all its faces is none, as its base is a disc.
-/

namespace Published2.ConeOverSurfaceTests

open Geometry SimplicialDeletion

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  {v : E}

/-- The base is the link of the apex. -/
theorem link_eq_deletion (h : IsConeOverSurface K v) : K.link {v} = deletion K v := by
  refine SimplicialComplex.ext (Set.ext fun s => and_congr_right fun hs => ?_)
  rw [Finset.disjoint_singleton_left]
  exact ⟨fun h => h.1, fun hv => ⟨hv, h.insert_mem s ⟨hs, hv⟩⟩⟩

/-- The complex has finitely many simplices. -/
theorem finite_faces (h : IsConeOverSurface K v) : K.faces.Finite := by
  refine ((h.isCombinatorialManifold.1.insert ∅).image (insert v) |>.union
    h.isCombinatorialManifold.1).subset fun s hs => ?_
  by_cases hv : v ∈ s
  · refine Or.inl ⟨s.erase v, ?_, Finset.insert_erase hv⟩
    rcases (s.erase v).eq_empty_or_nonempty with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨K.down_closed hs (Finset.erase_subset v s) h0, Finset.notMem_erase v s⟩
  · exact Or.inr ⟨hs, hv⟩

/-- A single point is not a cone over a surface: the base is not empty. -/
theorem nonempty_deletion (h : IsConeOverSurface K v) : (deletion K v).faces.Nonempty :=
  let ⟨s⟩ := h.isStronglyConnected.nonempty
  ⟨s, s.2.1⟩

/-- The apex is a vertex of the complex. -/
theorem mem_vertices (h : IsConeOverSurface K v) : v ∈ K.vertices :=
  let ⟨s, hs⟩ := nonempty_deletion h
  K.down_closed (h.insert_mem s hs) (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v s))
    (Finset.singleton_nonempty v)

/-- The polyhedron consists of the segments from the apex to the points of the base. -/
theorem space_eq_iUnion_segment (h : IsConeOverSurface K v) :
    K.space = ⋃ b ∈ (deletion K v).space, segment ℝ v b := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    by_cases hv : v ∈ s
    · rcases (s.erase v).eq_empty_or_nonempty with h0 | h0
      · obtain ⟨t, ht⟩ := nonempty_deletion h
        obtain ⟨w, hw⟩ := (deletion K v).nonempty_of_mem_faces ht
        rw [(Finset.erase_eq_empty_iff s v).1 h0 |>.resolve_left (Finset.ne_empty_of_mem hv),
          Finset.coe_singleton, convexHull_singleton] at hx
        exact ⟨w, (deletion K v).subset_space ht hw, hx ▸ left_mem_segment ℝ v w⟩
      · rw [← Finset.insert_erase hv, Finset.coe_insert, convexHull_insert h0] at hx
        obtain ⟨_, rfl, b, hb, hx⟩ := mem_convexJoin.1 hx
        exact ⟨b, SimplicialComplex.mem_space_iff.2 ⟨_, ⟨K.down_closed hs (Finset.erase_subset _ s)
          h0, Finset.notMem_erase _ s⟩, hb⟩, hx⟩
    · exact ⟨x, SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, hv⟩, hx⟩, right_mem_segment ℝ v x⟩
  · rintro ⟨b, hb, hx⟩
    obtain ⟨s, hs, hb⟩ := SimplicialComplex.mem_space_iff.1 hb
    exact SimplicialComplex.mem_space_iff.2 ⟨insert v s, h.insert_mem s hs,
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_insert_self v s))
        (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert v s)) hb) hx⟩

/-- **Example.**  The boundary of the standard tetrahedron and the origin, which lies outside the
space spanned by it, form a cone over a sphere. -/
theorem exists_isConeOverSurface :
    ∃ K : SimplicialComplex ℝ (Fin 4 →₀ ℝ), IsConeOverSurface K 0 ∧
      deletion K 0 = SimplicialComplex.stdSimplexBoundary 3 := by
  classical
  have h0 : ∀ s ∈ (SimplicialComplex.stdSimplexBoundary 3).faces, (0 : Fin 4 →₀ ℝ) ∉ s := by
    rintro _ ⟨u, -, rfl⟩ h
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 h
    exact one_ne_zero (Finsupp.single_eq_zero.1 h)
  let A : PreAbstractSimplicialComplex (Fin 4 →₀ ℝ) :=
    { faces := {t | t.Nonempty ∧
        t.erase 0 ∈ insert ∅ (SimplicialComplex.stdSimplexBoundary 3).faces}
      isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t ht hn => ⟨hn, by
        rcases (t.erase 0).eq_empty_or_nonempty with h | h
        · exact Or.inl h
        · have hts := Finset.erase_subset_erase 0 ht
          exact Or.inr ((SimplicialComplex.stdSimplexBoundary 3).down_closed
            (hs.2.resolve_left (h.mono hts).ne_empty) hts h)⟩⟩ }
  have hA : AffineIndependent ℝ (Subtype.val : (⋃ s ∈ A.faces, (s : Set (Fin 4 →₀ ℝ))) → _) := by
    have hr : ∀ x ∈ Set.range fun i : Fin 4 => Finsupp.single i (1 : ℝ), x ≠ 0 := by
      rintro _ ⟨i, rfl⟩ h
      exact one_ne_zero (Finsupp.single_eq_zero.1 h)
    refine ((linearIndependent_set_iff_affineIndependent_vadd_union_singleton ℝ hr 0).1
      (LinearIndependent.linearIndepOn_id
        (Finsupp.linearIndependent_single_one ℝ (Fin 4)))).mono fun x hx => ?_
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · have hx' := Finset.mem_erase.2 ⟨hx0, hx⟩
      obtain ⟨u, -, hu⟩ := hs.2.resolve_left (Finset.ne_empty_of_mem hx')
      obtain ⟨i, -, h⟩ := Finset.mem_image.1 (hu ▸ hx')
      exact Or.inr ⟨x, ⟨i, h⟩, add_zero x⟩
  have hd : deletion (.ofAffineIndependent A hA) 0 = SimplicialComplex.stdSimplexBoundary 3 := by
    refine SimplicialComplex.ext <| Set.ext fun s =>
      ⟨fun ⟨hs, h⟩ => ?_, fun hs => ⟨⟨?_, ?_⟩, h0 s hs⟩⟩
    · rw [← Finset.erase_eq_of_notMem h]
      exact hs.2.resolve_left (by rw [Finset.erase_eq_of_notMem h]; exact hs.1.ne_empty)
    · exact SimplicialComplex.nonempty_of_mem_faces hs
    · rw [Finset.erase_eq_of_notMem (h0 s hs)]
      exact Or.inr hs
  refine ⟨_, ⟨fun s hs => ?_, ?_, ?_⟩, hd⟩
  · rw [hd] at hs
    exact ⟨Finset.insert_nonempty _ _, Or.inr (by rwa [Finset.erase_insert (h0 s hs)])⟩
  · rw [hd]
    exact SimplicialComplex.stdSimplexBoundary.isCombinatorialManifold 1
  · rw [hd]
    exact Pseudomanifold.isStronglyConnected_stdSimplexBoundary

/-- A tetrahedron with all its faces is a cone over a triangle, but not over a closed surface. -/
theorem not_isConeOverSurface_stdSimplex :
    ¬ IsConeOverSurface (SimplicialComplex.stdSimplex 3) (Finsupp.single 3 1) := by
  classical
  intro h
  have hinj : Function.Injective fun i : Fin 4 => Finsupp.single i (1 : ℝ) :=
    Finsupp.single_left_injective one_ne_zero
  have hv : (Finsupp.single 0 1 : Fin 4 →₀ ℝ) ∈
      (deletion (SimplicialComplex.stdSimplex 3) (Finsupp.single 3 1)).vertices :=
    ⟨⟨{0}, Finset.singleton_nonempty 0, Finset.image_singleton _ _⟩, fun h =>
      absurd (hinj (Finset.mem_singleton.1 h)) (by decide)⟩
  have key (x : Fin 4 →₀ ℝ) (hx : x ∈ ((deletion (SimplicialComplex.stdSimplex 3)
      (Finsupp.single 3 1)).link {Finsupp.single 0 1}).space) :
      x = Finsupp.single 1 (x 1) + Finsupp.single 2 (1 - x 1) := by
    obtain ⟨_, ⟨⟨⟨u, hu, rfl⟩, h3⟩, h0, -⟩, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    have hx' : x ∈ convexHull ℝ {Finsupp.single 1 1, Finsupp.single 2 1} := by
      refine convexHull_mono (fun y hy => ?_) hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      have hi0 : i ≠ 0 := fun h => Finset.disjoint_singleton_left.1 h0 (h ▸ hy)
      have hi3 : i ≠ 3 := fun h => h3 (h ▸ hy)
      rcases (by decide : ∀ i : Fin 4, i ≠ 0 → i ≠ 3 → i = 1 ∨ i = 2) i hi0 hi3 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [convexHull_pair, segment_eq_image] at hx'
    obtain ⟨t, -, rfl⟩ := hx'
    simp
  refine SimplicialComplex.not_isCombinatorialSphere_one_of_injOn _
    (Finsupp.lapply (R := ℝ) (M := ℝ) (1 : Fin 4)) (fun x hx y hy hxy => ?_)
    (h.isCombinatorialManifold.2 _ hv)
  rw [key x hx, key y hy, show x 1 = y 1 from hxy]

end Published2.ConeOverSurfaceTests
