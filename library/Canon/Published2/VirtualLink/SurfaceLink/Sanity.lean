/-
Tests for links in thickened surfaces.
-/
import Canon.Lemmas.Virtual.SurfaceMap
import Canon.Published2.VirtualLink.GaussDiagram.Sanity
import Canon.Published2.VirtualLink.SurfaceLink

/-!
# Tests for links in thickened surfaces

In the thickening of a connected surface every link with components is a link in a thickened surface
in the sense of virtual links.  Reversing the orientation of the surface is an involution which
changes the orientation at every point and the signs of all crossings.
-/

namespace Published2.VirtualLinkSanity

open Published2.VirtualLink GaussDiagramB Module Virtual
open scoped Manifold ContDiff

/-- Value. The surface keeps its orientation. -/
theorem orientation_ofConnected {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = 2) [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [CompactSpace S] [BoundarylessManifold I S]
    [PreconnectedSpace S] (o : Manifold.Orientation I S) {n : ℕ} [NeZero n]
    (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) :
    (ofConnected hE o L hL).orientation = o :=
  rfl

/-- Property. Every link in a thickened connected surface, unless it is empty, arises in this
way. -/
theorem ofConnected_link (P : SurfaceLink) [PreconnectedSpace P.S] [NeZero P.n] :
    ofConnected P.finrank_eq P.orientation P.link P.mem_interior = P :=
  rfl

/-- Property. A link in a thickened surface, with a point on the surface, has components, so the
empty link is no virtual link in the thickening of a surface with points. -/
theorem ne_zero_of_nonempty (P : SurfaceLink) (h : Nonempty P.S) : P.n ≠ 0 := by
  obtain ⟨x⟩ := h
  obtain ⟨i, -⟩ := P.meets (x, 0)
  exact fun h => (Fin.cast h i).elim0

/-- Property. Reversing the surface twice gives the link back. -/
theorem reverseSurface_reverseSurface (P : SurfaceLink) :
    reverseSurface (reverseSurface P) = P :=
  congrArg (fun o : Manifold.Orientation P.model P.S => ({ P with orientation := o } : SurfaceLink))
    (Manifold.Orientation.ext fun x => _root_.neg_neg (P.orientation.toFun x))

/-- Non-example. The reversed orientation differs from the given one at every point. -/
theorem orientation_reverseSurface_ne (P : SurfaceLink) (x : P.S) :
    (reverseSurface P).orientation.toFun x ≠ P.orientation.toFun x :=
  fun h => Module.Ray.ne_neg_self (P.orientation.toFun x) h.symm

/-- Value. On the surface with the reversed orientation the same diagram has the reflected Gauss
diagram: the signs of all crossings change. -/
theorem hasGaussDiagram_reverseSurface (P : SurfaceLink) (G : GaussDiagramB P.n) :
    (reverseSurface P).HasGaussDiagram (reflect G) ↔ P.HasGaussDiagram G := by
  refine and_congr_right fun hP => exists_congr fun ends => exists_congr fun θ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_left fun _ => forall_congr' fun a => forall_congr' fun i => forall_congr' fun j =>
        imp_congr_right fun _ => imp_congr_right fun _ => and_congr_right fun hc => ?_
  have hs : -G.sign a = 1 ↔ ¬ G.sign a = 1 := by
    rcases Int.units_eq_one_or (G.sign a) with h | h <;> rw [h] <;> decide
  have hli := hP.2.2 i j _ _ hc.1 hc.2.ne'
  have h1 := positivePair_neg_iff P.finrank_eq (P.orientation.toFun (P.proj i (θ (a, false))))
    (P.tangent i (θ (a, false))) (P.tangent j (θ (a, true)))
  have h2 := not_positivePair_swap P.finrank_eq (P.orientation.toFun (P.proj i (θ (a, false))))
    (P.tangent i (θ (a, false))) (P.tangent j (θ (a, true)))
  have h3 := positivePair_or_swap P.finrank_eq P.finrank_eq
    (P.orientation.toFun (P.proj i (θ (a, false)))) _ _ hli
  refine (iff_congr hs h1).trans ?_
  exact ⟨fun h => ⟨fun h' => h3.resolve_right fun h4 => h.2 h4 h', fun h' => by_contra fun h4 =>
    h2 h' (h.1 h4)⟩, fun h => ⟨fun h' => h3.resolve_left fun h4 => h' (h.2 h4),
      fun h' h4 => h2 (h.1 h4) h'⟩⟩

end Published2.VirtualLinkSanity
