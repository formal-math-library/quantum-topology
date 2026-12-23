import Canon.Models.DoubledTetrahedronLink
import Canon.Published3.NormalSurface.VertexLinkCoordinates

/-!
# Tests for the coordinates of a vertex link

A surface has these coordinates exactly when it is the link of the vertex.  In the double of a
tetrahedron the link of a vertex has one triangle in each of the two tetrahedra.  In a folded
tetrahedron with two vertices each link consists of two triangles of one tetrahedron.
-/

namespace Published3.NormalSurface

open _root_.NormalSurface

variable {τ : Type*} {g : TetrahedralGluing τ} {v : g.space}

open Classical in
/-- The number of triangles at a corner is one or zero. -/
theorem vertexLinkCoordinates_triangle (t : τ) (a : Fin 4) :
    vertexLinkCoordinates g v (t, Fin.castAdd 6 a) = if g.vertex t a = v then 1 else 0 :=
  (Fin.append_left _ _ a).trans (Set.indicator_apply _ _ _)

/-- There are no squares and no octagons. -/
theorem vertexLinkCoordinates_natAdd (t : τ) (k : Fin 6) :
    vertexLinkCoordinates g v (t, Fin.natAdd 4 k) = 0 :=
  Fin.append_right _ _ k

/-- The surfaces with these coordinates are the links of the vertex. -/
theorem isVertexLink_iff_hasPieceCoordinates {S : Set g.space} :
    g.IsVertexLink v S ↔
      (∃ t a, g.vertex t a = v) ∧ g.HasPieceCoordinates S (vertexLinkCoordinates g v) := by
  classical
  have hone : ∀ t a, g.vertex t a = v → vertexLinkCoordinates g v (t, Fin.castAdd 6 a) = 1 :=
    fun t a h => (vertexLinkCoordinates_triangle t a).trans (if_pos h)
  have htype : ∀ a, IsPieceOfType (Fin.castAdd 6 a) = IsDiscSeparating {a} := by
    intro a
    fin_cases a <;> rfl
  -- a piece lies at a corner at the vertex, and there is only one at each corner
  have hcorner : ∀ t (p : Σ k : Fin 10, Fin (vertexLinkCoordinates g v (t, k))),
      ∃ a, p.1 = Fin.castAdd 6 a ∧ g.vertex t a = v := by
    rintro t ⟨k, i⟩
    induction k using Fin.addCases (m := 4) (n := 6) with
    | left a =>
      refine ⟨a, rfl, by_contra fun h => ?_⟩
      have := i.pos
      rw [vertexLinkCoordinates_triangle, if_neg h] at this
      exact lt_irrefl 0 this
    | right k => exact absurd i.pos (by rw [vertexLinkCoordinates_natAdd]; exact lt_irrefl 0)
  have hunique : ∀ t (p q : Σ k : Fin 10, Fin (vertexLinkCoordinates g v (t, k))),
      p.1 = q.1 → p = q := by
    rintro t ⟨k, i⟩ ⟨k', i'⟩ (rfl : k = k')
    obtain ⟨a, (rfl : k = _), ha⟩ := hcorner t ⟨k, i⟩
    have : Subsingleton (Fin (vertexLinkCoordinates g v (t, Fin.castAdd 6 a))) := by
      rw [hone t a ha]; infer_instance
    rw [Subsingleton.elim i i']
  refine and_congr_right fun _ => forall_congr' fun t => ⟨?_, ?_⟩
  · rintro ⟨D, hD, hD0, hdisj, hU⟩
    refine ⟨fun p => D (hcorner t p).choose, fun p => ?_, fun p q hpq => ?_, ?_⟩
    · have h := (hcorner t p).choose_spec
      rw [h.1, htype]
      exact hD _ h.2
    · refine hdisj fun h => hpq (hunique t p q ?_)
      rw [(hcorner t p).choose_spec.1, (hcorner t q).choose_spec.1, h]
    · rw [hU]
      refine Set.Subset.antisymm (Set.iUnion_subset fun a x hx => ?_)
        (Set.iUnion_subset fun p => Set.subset_iUnion D _)
      have ha : g.vertex t a = v := by
        by_contra h
        rw [hD0 a h] at hx
        exact hx
      let p : Σ k : Fin 10, Fin (vertexLinkCoordinates g v (t, k)) :=
        ⟨Fin.castAdd 6 a, ⟨0, (hone t a ha).symm ▸ one_pos⟩⟩
      refine Set.mem_iUnion.mpr ⟨p, ?_⟩
      rwa [← Fin.castAdd_injective 4 6 (hcorner t p).choose_spec.1]
  · rintro ⟨D, hD, hdisj, hU⟩
    refine ⟨fun a => ⋃ i, D ⟨Fin.castAdd 6 a, i⟩, fun a ha => ?_, fun a ha => ?_, fun a b hab => ?_,
      ?_⟩
    · let p : Σ k : Fin 10, Fin (vertexLinkCoordinates g v (t, k)) :=
        ⟨Fin.castAdd 6 a, ⟨0, (hone t a ha).symm ▸ one_pos⟩⟩
      have : (⋃ i, D ⟨Fin.castAdd 6 a, i⟩) = D p :=
        Set.Subset.antisymm (Set.iUnion_subset fun i => by rw [hunique t ⟨_, i⟩ p rfl])
          (Set.subset_iUnion (fun i => D ⟨Fin.castAdd 6 a, i⟩) _)
      beta_reduce
      rw [this, ← htype]
      exact hD p
    · refine Set.iUnion_eq_empty.mpr fun i => absurd i.pos ?_
      rw [vertexLinkCoordinates_triangle, if_neg ha]
      exact lt_irrefl 0
    · simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      exact fun i j => hdisj fun h => hab (Fin.castAdd_injective 4 6 (congrArg Sigma.fst h))
    · rw [hU]
      refine Set.Subset.antisymm (Set.iUnion_subset fun p => ?_)
        (Set.iUnion_subset fun a => Set.iUnion_subset fun i => Set.subset_iUnion D _)
      obtain ⟨k, i⟩ := p
      obtain ⟨a, (rfl : k = _), -⟩ := hcorner t ⟨k, i⟩
      exact Set.subset_iUnion_of_subset a (Set.subset_iUnion (fun i => D ⟨Fin.castAdd 6 a, i⟩) i)

open Canon.Models.DoubledTetrahedron in
/-- In the double of a tetrahedron the link of a corner has one triangle in each tetrahedron. -/
theorem vertexLinkCoordinates_doubleGluing (t : Fin 2) :
    (fun k => vertexLinkCoordinates doubleGluing (doubleGluing.vertex 0 1) (t, k)) =
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by
  classical
  funext k
  induction k using Fin.addCases (m := 4) (n := 6) with
  | left a =>
    simp only [vertexLinkCoordinates_triangle, TetrahedralGluing.vertex_double_eq_iff]
    fin_cases a <;> rfl
  | right k =>
    rw [vertexLinkCoordinates_natAdd]
    fin_cases k <;> rfl

/-- In the folded tetrahedron the link of the common vertex of two corners has two triangles. -/
theorem vertexLinkCoordinates_foldGluing :
    (fun k => vertexLinkCoordinates TetrahedralGluing.foldGluing
      (TetrahedralGluing.foldGluing.vertex 0 0) (0, k)) = ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by
  classical
  have h1 : TetrahedralGluing.foldGluing.vertex 0 1 = TetrahedralGluing.foldGluing.vertex 0 0 :=
    Quot.sound ⟨0, by simp, rfl, fun c => by
      fin_cases c <;> simp [TetrahedralGluing.foldGluing, Equiv.swap_apply_def]⟩
  have hval : ∀ a, TetrahedralGluing.foldSaddle (TetrahedralGluing.foldGluing.vertex 0 a) =
      ![1, 1, -1, -1] a := by
    intro a
    change octagonValue 1 ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ = _
    fin_cases a <;> simp [octagonValue]
  have h : ∀ a, TetrahedralGluing.foldGluing.vertex 0 a = TetrahedralGluing.foldGluing.vertex 0 0 ↔
      a = 0 ∨ a = 1 := by
    refine fun a => ⟨fun h => ?_, ?_⟩
    · have h' := congrArg TetrahedralGluing.foldSaddle h
      rw [hval, hval] at h'
      fin_cases a
      exacts [.inl rfl, .inr rfl, by norm_num at h', by norm_num at h']
    · rintro (rfl | rfl)
      exacts [rfl, h1]
  funext k
  induction k using Fin.addCases (m := 4) (n := 6) with
  | left a =>
    simp only [vertexLinkCoordinates_triangle, h]
    fin_cases a <;> rfl
  | right k =>
    rw [vertexLinkCoordinates_natAdd]
    fin_cases k <;> rfl

end Published3.NormalSurface
