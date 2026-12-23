import Canon.Published3.PolyhedralGluing.CutPattern
import Canon.Published3.PolyhedralGluing.Isomorphism
import Canon.Lemmas.Links3.PolyhedralGluing.SimplePattern
import Canon.Lemmas.Links3.PolyhedralGluing.Theta
import Canon.Lemmas.Links3.PolyhedralGluing.Sphere

/-!
# Tests for cutting a manifold with a boundary pattern

A ball cut along a disc keeps a record of the boundary curve of the disc, a closed manifold cut
along a closed surface gets no boundary pattern, and cutting along the empty surface changes
nothing.
-/

namespace Published3.PatternedGluing.CutSanity

open PolyhedralGluing Surface CutSide

variable {D : Type*} [Finite D]

/-- **A ball cut along a disc.** The new boundary pattern is the boundary curve of the disc, seen on
both halves: it avoids the pieces of the old edges and holds every other side. -/
theorem mem_pattern_ball (u : Theta.disc.CutSide) :
    u ∈ ((ofGluing Theta.ball).cut Theta.disc).pattern ↔ ∀ x, u ≠ segment x := by
  constructor
  · rintro (⟨x, hx, -⟩ | ⟨p, -, rfl | rfl⟩) y
    · exact hx.elim
    all_goals simp
  · intro h
    obtain x | p | p := u
    · exact absurd rfl (h x)
    · exact Or.inr ⟨p, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨p, rfl, Or.inr rfl⟩

/-- **The three-sphere cut along a sphere** has no boundary pattern, as the sphere has no boundary.
-/
theorem pattern_sphere :
    ((ofGluing Sphere.lens).cut Sphere.equator).pattern = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ (⟨x, hx, -⟩ | ⟨p, hp, -⟩)
  · exact hx
  · exact absurd hp (Bool.not_ne_self p.1)

variable (G : PatternedGluing D) (S : G.Surface)

/-- **Old edges.** A piece of an old edge lies in the new pattern exactly when the old edge lies in
the old one. -/
theorem segment_mem_iff (x : Place S.count) :
    segment x ∈ (G.cut S).pattern ↔ x.1 ∈ G.pattern := by
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, h⟩ | ⟨p, -, h | h⟩)
  · exact Sum.inl.inj h ▸ hy
  · cases h
  · cases h

/-- **Old vertices** stay in the pattern, and they do not come into it. -/
theorem vertexOf_segment_mem_iff (d : D) :
    (G.cut S).vertexOf (segment ⟨d, 0⟩) ∈ (G.cut S).patternVertices ↔
      G.vertexOf d ∈ G.patternVertices := by
  -- the old vertex at which a new side starts, if any
  let f : S.CutSide → Option G.Vertex
    | segment x => if x.2.1 = 0 then some (G.vertexOf x.1) else none
    | arc _ => none
    | disc _ => none
  have hf (d : D) (i : Fin (S.count d + 1)) (v : G.Vertex)
      (h : i.1 = S.count d → G.vertexOf (G.next d) = v) :
      f (CutSide.next (segment ⟨d, i⟩)) = if i.1 = S.count d then some v else none := by
    have h1 := i.2
    by_cases h2 : i.1 = S.count d
    · rw [show CutSide.next (segment ⟨d, i⟩) = _ from dif_neg (by simp [h2]), if_pos h2, ← h h2]
      rfl
    · rw [show CutSide.next (segment ⟨d, i⟩) = _ from dif_pos (by simp; omega), if_neg h2]
  have key {u v : S.CutSide} (h : (G.cut S).vertexOf u = (G.cut S).vertexOf v) : f u = f v := by
    refine (G.cut S).eq_of_vertexOf_eq ?_ ?_ h
    · rintro (x | p | p)
      · refine (hf _ _ (G.vertexOf x.1) fun _ => G.vertexOf_next_flip _).trans (if_congr ?_ rfl rfl)
        have h1 := x.2.2
        simp only [Fin.val_cast, Fin.val_rev, S.count_flip]
        omega
      · rfl
      · exact if_neg (Nat.succ_ne_zero _)
    · rintro (x | p | p) h
      · have h1 : G.glue x.1 ≠ x.1 := fun h1 => h (if_pos h1)
        have h2 : (G.cut S).glue (segment x) = _ := if_neg h1
        rw [h2]
        refine (hf _ _ (G.vertexOf x.1) fun _ => G.vertexOf_next_glue h1).trans
          (if_congr ?_ rfl rfl)
        have h1 := x.2.2
        simp only [Fin.val_cast, Fin.val_rev, S.count_glue]
        omega
      · have h1 : (G.cut S).glue (arc p) = _ := if_neg fun h1 => h (if_pos h1)
        rw [h1]
        exact if_neg (Nat.succ_ne_zero _)
      · exact absurd rfl h
  refine ⟨?_, fun h => Or.inl ⟨d, h, rfl⟩⟩
  rintro (⟨e, he, h⟩ | ⟨_, ⟨x, hx, rfl⟩ | ⟨p, -, rfl | rfl⟩, h⟩)
  · exact Option.some_injective _ (key h) ▸ he
  · have h1 : (if x.2.1 = 0 then some (G.vertexOf x.1) else none) = some (G.vertexOf d) := key h
    split_ifs at h1
    exact Option.some_injective _ h1 ▸ G.vertexOf_mem hx
  · exact absurd (key h) (by simp [f])
  · exact absurd (key h) (by simp [f])

/-- **Cutting along the empty surface** changes neither the gluing nor the pattern. -/
theorem cut_emptySurface : ∃ e, G.IsIsomorphism (G.cut (emptySurface G.toPolyhedralGluing)) e := by
  refine ⟨.ofBijective (fun d => segment ⟨d, 0⟩) ⟨fun d e h => ?_, ?_⟩, fun d => rfl, fun d => rfl,
    fun d => ?_, fun d => segment_mem_iff G _ _, fun d => vertexOf_segment_mem_iff G _ _⟩
  · exact congrArg Sigma.fst (Sum.inl.inj h)
  · rintro (⟨d, i⟩ | p | p)
    · exact ⟨d, congrArg segment (Place.ext_val rfl (Nat.lt_one_iff.1 i.2).symm)⟩
    · exact p.2.elim0
    · exact p.2.elim0
  · change CutSide.glue (segment (S := emptySurface G.toPolyhedralGluing) ⟨d, 0⟩) = segment _
    by_cases h : G.glue d = d
    · rw [show CutSide.glue (segment ⟨d, 0⟩) = _ from if_pos h, h]
    · exact if_neg h

end Published3.PatternedGluing.CutSanity
