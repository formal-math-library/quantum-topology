import Canon.TangleGeneral.Excision.Proofs.SmallPieces

/-!
# Small pieces from neighbourhoods of points

When the times determine the points of the members, a time of a member has at most one point over
it, and boxes of times small enough see only a neighbourhood of that point.  So a thin member is
trimmable into the last stage over a subdiagram as soon as it contains the pieces lying close to
one point of the member and the pieces with no point.

## Main results

* `TangleGeneral.Excision.CutModel.exists_nhds_time_subset`: times see one point.
* `TangleGeneral.Excision.CutModel.isTrimmable_lastStage_of_points`: the trimming.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {Y : Local.Sub M.diagram}
  {d : (Fin N → SimplexCategory)ᵒᵖ} {v : (M.diagram.obj d) _⦋0⦌}

/-- **Times see one point.** Let each point of a member have a neighbourhood.  Then each time of
the half box has one such that the points of the member there with times in it lie in one of the
neighbourhoods, or are none. -/
theorem exists_nhds_time_subset
    (hinj : InjOn Prod.snd ((M.base (v.1 (stdSimplex.vertex 0))).part 0))
    (O : Canon.Bordism.Ambient N → Set (Canon.Bordism.Ambient N))
    (hO : ∀ e ∈ (M.base (v.1 (stdSimplex.vertex 0))).part 0, O e ∈ 𝓝 e) (t : Fin N → ℝ) :
    ∃ U ∈ 𝓝 t, (∀ y ∈ pointsOver (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v),
        y.2 ∉ U) ∨
      ∃ e ∈ (M.base (v.1 (stdSimplex.vertex 0))).part 0, ∀ y ∈ pointsOver (L := op ⦋0⦌) v
        (stdSimplex.vertex 0) (halfLo v) (halfHi v), y.2 ∈ U → y ∈ O e := by
  let W := pointsOver (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v)
  have hW : IsCompact W := isCompact_pointsOver_half v
  by_cases ht : ∃ e ∈ W, e.2 = t
  · obtain ⟨e, he, rfl⟩ := ht
    refine ⟨(Prod.snd '' (W \ interior (O e)))ᶜ,
      ((hW.diff isOpen_interior).image continuous_snd).isClosed.isOpen_compl.mem_nhds ?_,
      Or.inr ⟨e, he.1, fun y hy hyU ↦ ?_⟩⟩
    · rintro ⟨y, ⟨hy, hyO⟩, hye⟩
      obtain rfl := hinj hy.1 he.1 hye
      exact hyO (mem_interior_iff_mem_nhds.2 (hO y he.1))
    · exact interior_subset (by_contra fun h ↦ hyU ⟨y, ⟨hy, h⟩, rfl⟩)
  · exact ⟨(Prod.snd '' W)ᶜ, (hW.image continuous_snd).isClosed.isOpen_compl.mem_nhds
      fun ⟨y, hy, hyt⟩ ↦ ht ⟨y, hy, hyt⟩, Or.inl fun y hy hyU ↦ hyU ⟨y, hy, rfl⟩⟩

/-- **Trimmable members.** A thin member whose times determine its points is trimmable into the
last stage over a hereditary subdiagram which contains its pieces without points and, for each
point, the pieces whose members lie close to it. -/
theorem isTrimmable_lastStage_of_points (hY : IsHereditary Y 0)
    (hinj : InjOn Prod.snd ((M.base (v.1 (stdSimplex.vertex 0))).part 0))
    (hthin : IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v))
    (hnone : ∀ {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ}
      (w : (M.diagram.obj d').obj L') (c), IsPiece (L := op ⦋0⦌) 0 v w c →
        (∀ s, (M.base (w.1 s)).part 0 = ∅) → Y.Mem w)
    (hloc : ∀ e ∈ (M.base (v.1 (stdSimplex.vertex 0))).part 0, ∃ O ∈ 𝓝 e,
      ∀ {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ}
        (w : (M.diagram.obj d').obj L') (c), IsPiece (L := op ⦋0⦌) 0 v w c →
          (∀ s, (M.base (w.1 s)).part 0 ⊆ O) → Y.Mem w) :
    M.trimming.IsTrimmable (lastStage Y) v := by
  choose! O hO hY' using hloc
  refine isTrimmable_lastStage_of_nhds hY hthin fun t _ ↦ ?_
  obtain ⟨U, hU, hsee⟩ := exists_nhds_time_subset hinj O hO t
  refine ⟨U, hU, fun lo hi hUsub hlo hhi d' L' w c hw hbox ↦ ?_⟩
  have hin : ∀ s, ∀ y ∈ (M.base (w.1 s)).part 0,
      y ∈ pointsOver (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) ∧ y.2 ∈ U := by
    intro s y hy
    have hsub : Subsingleton (Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len) :=
      inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    rw [hw.part_eq s, show c s = stdSimplex.vertex 0 from Subsingleton.elim _ _] at hy
    have hyI : y.2 ∈ Icc lo hi := ⟨fun j ↦ (hbox j (Nat.zero_le _) s).1.trans (hy.2 j).1.le,
      fun j ↦ (hy.2 j).2.le.trans (hbox j (Nat.zero_le _) s).2⟩
    exact ⟨⟨hy.1, hlo.trans hyI.1, hyI.2.trans hhi⟩, hUsub hyI⟩
  rcases hsee with h | ⟨e, he, h⟩
  · exact hnone w c hw fun s ↦ eq_empty_iff_forall_notMem.2 fun y hy ↦
      h y (hin s y hy).1 (hin s y hy).2
  · exact hY' e he w c hw fun s y hy ↦ h y (hin s y hy).1 (hin s y hy).2

end TangleGeneral.Excision.CutModel
