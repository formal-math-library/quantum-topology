/-
Tests for coloured framed links as ribbon graphs.
-/
import Canon.Lemmas.Links3.Knot.RoundLink
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Published3.RibbonGraph.FramedLink
import Canon.Published3.RibbonGraph.Unknot

/-!
# Tests for coloured framed links as ribbon graphs

* The coloured unknot of space is the framed round circle with this colour, and with no other.
* The points of the ribbon graph of a framed link are those of the link, and the ribbon graph is
  determined by the link and the colours of its points.
-/

namespace Published3.RibbonGraph.FramedLinkSanity

open CategoryTheory RibbonGraphB Set Lasagna
open scoped Manifold ContDiff

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The unknot of space coloured by `X` is the framed round circle coloured by `X`. -/
theorem isFramedLink_unknot (X : C) :
    RibbonGraph.IsFramedLink (spaceGraph (unknot X)) roundLink fun _ => X := by
  refine ⟨eq_empty_of_forall_notMem ?_,
    Set.ext fun z => (mem_strands_spaceGraph_unknot X z).trans ?_⟩
  · rintro _ ⟨_, ⟨c, -⟩, -⟩
    exact c.elim0
  constructor
  · rintro ⟨s, a, ha, b, hb, c, rfl⟩
    refine ⟨⟨s, a, ha, rfl⟩, ⟨_, ⟨s, rfl⟩, b, hb, c / a, ?_⟩, rfl⟩
    have h : ∀ v w : ℝ × ℝ × ℝ, b • v + c • w = b • v + (c / a) • a • w := fun v w => by
      rw [smul_smul, div_mul_cancel₀ _ ha.ne']
    exact h _ _
  · obtain ⟨x, v, w, Y⟩ := z
    rintro ⟨⟨s, a, ha, h1⟩, ⟨ν, ⟨s', h2⟩, b, hb, c, h3⟩, h4⟩
    obtain ⟨rfl, h5⟩ := Bundle.TotalSpace.mk.inj h1
    obtain ⟨-, h6⟩ := Bundle.TotalSpace.mk.inj h2
    obtain rfl := eq_of_heq h5
    obtain rfl := eq_of_heq h6
    refine ⟨s, a, ha, b, hb, c * a,
      congrArg (Sigma.mk _) (Prod.ext rfl (Prod.ext (h3.trans ?_) h4))⟩
    exact congrArg (_ + ·) (smul_smul c a _)

/-- The unknot of space coloured by `X` is not the framed round circle with another colour. -/
theorem not_isFramedLink_unknot {X Y : C} (h : X ≠ Y) :
    ¬ RibbonGraph.IsFramedLink (spaceGraph (unknot X)) roundLink fun _ => Y := by
  intro h1
  have h2 := (mem_strands_spaceGraph_unknot X _).2 ⟨0, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [h1.2] at h2
  exact h h2.2.2

/-- The points of the ribbon graph are those of the link. -/
theorem support_eq_carrier {T : InManifold C o} {K : OrientedFramedLink I M} {c : M → C}
    (h : RibbonGraph.IsFramedLink T K c) : T.support = K.carrier := by
  rw [T.support_eq_figure, h.1, h.2]
  simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty]
  ext x
  constructor
  · rintro ⟨z, ⟨hz, -⟩, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨⟨x, v⟩, hv, rfl⟩
    obtain ⟨m, L, ν, -, -, hν, -, h1, h2⟩ := K.exists_parametrization'
    have hv' := hv
    rw [h1] at hv'
    obtain ⟨i, t, a, -, h3⟩ := hv'
    have h4 : (ν i t).proj = x := (hν i t).trans (congrArg Bundle.TotalSpace.proj h3).symm
    have h5 : ν i t ∈ K.framing := h2 ▸ ⟨i, t, rfl⟩
    rcases h6 : ν i t with ⟨y, w⟩
    rw [h6] at h4 h5
    obtain rfl : y = x := h4
    exact ⟨⟨y, v, w, c y⟩, ⟨hv, ⟨w, h5, 1, one_pos, 0, by simp⟩, rfl⟩, rfl⟩

/-- The ribbon graph is determined by the link and the colours of its points. -/
theorem eq_of_isFramedLink {T T' : InManifold C o} {K : OrientedFramedLink I M} {c c' : M → C}
    (h : RibbonGraph.IsFramedLink T K c) (h' : RibbonGraph.IsFramedLink T' K c')
    (hc : ∀ x ∈ K.carrier, c x = c' x) : T = T' := by
  refine InManifold.ext_figure (Prod.ext (h.2.trans (Eq.trans ?_ h'.2.symm))
    (h.1.trans h'.1.symm))
  ext z
  refine and_congr_right fun hz => and_congr_right fun _ => ?_
  rw [hc z.1 ⟨_, hz, rfl⟩]

end Published3.RibbonGraph.FramedLinkSanity
