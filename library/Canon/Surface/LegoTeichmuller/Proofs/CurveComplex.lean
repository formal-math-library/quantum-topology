/-
The curve complex of a surface is simply connected.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.AxisCurveGraph
import Canon.Bridge.Proofs.Surface.CurveGraph.ForgetPuncture
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.AxisComplex
import Canon.Lemmas.Surface.CurveGraph.Uniformization

/-!
# The curve complex

The flag complex of the curve graph of a surface of genus `g` with `n` punctures, `3 g + n ≥ 6`, is
simply connected.  With punctures its edges are pairs of axes which do not cross; on a closed
surface a loop of curves misses a point, so it lifts to the surface punctured there.

## Main results

* `Surface.IsPuncturedSurface.curveGraph_isSimplyConnectedWith`: simple connectivity.
-/

open scoped MatrixGroups UpperHalfPlane Manifold
open FareySet FareySet.Modular Set
open BordismPresentation BordismPresentation.FlagWalks

namespace Surface

/-- The curve complex of a punctured surface with `3 g + n ≥ 6` is simply connected. -/
theorem IsPuncturedSurface.curveGraph_isSimplyConnectedWith_of_pos {S Sbar : Type*}
    [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hn : 0 < n) (hgn : 6 ≤ 3 * g + n) :
    (curveGraph S).IsSimplyConnectedWith (triangleCells (curveGraph S)) := by
  obtain ⟨Γ, p, hp, hi, hc⟩ := exists_isModularUniformization hS hn (by omega)
  obtain ⟨e⟩ := hS.nonempty_axisGraph_iso_curveGraph hp
  exact isSimplyConnectedWith_of_iso
    (AxisComplex.isSimplyConnectedWith hp.isSurfaceGroup hi hn hgn hc) e

/-- The curve complex of the standard closed surface of genus at least two is simply connected. -/
theorem curveGraph_standard_isSimplyConnectedWith {g : ℕ} (hg : 2 ≤ g) :
    (curveGraph (standard g)).IsSimplyConnectedWith (triangleCells (curveGraph (standard g))) := by
  classical
  have : CompactSpace (standard g) := (isOfType_standard_iff.2 rfl).compactSpace
  have : ConnectedSpace (standard g) := (isOfType_standard_iff.2 rfl).connectedSpace
  have h := fun p : standard g =>
    (isPuncturedSurface_compl_singleton p).curveGraph_isSimplyConnectedWith_of_pos one_pos
      (by omega)
  refine ⟨?_, fun u w => ?_⟩
  · have : Nonempty (EssentialCurveClass (standard g)) :=
      (h (Classical.arbitrary _)).1.nonempty.map EssentialCurveClass.fill
    refine ⟨fun x y => ?_⟩
    obtain ⟨p, L, hfill, -⟩ := exists_puncture_lift (g := g) {x, y}
    obtain ⟨q⟩ := (h p).1 (L ⟨x, by simp⟩) (L ⟨y, by simp⟩)
    obtain ⟨q', -⟩ := exists_walk_fill q
    exact ⟨q'.copy (hfill _) (hfill _)⟩
  obtain ⟨p, L, hfill, hL⟩ := exists_puncture_lift w.support.toFinset
  refine nil_of_lift (h p).2 EssentialCurveClass.fill (fun a b hab => ?_) w
    (↑w.support.toFinset) (fun x hx => by simpa using hx) L hfill hL
  by_cases e : a.fill = b.fill
  · exact .inl e
  obtain ⟨-, C, D, hC, hD, hCD⟩ := hab
  exact .inr ⟨e, _, _, EssentialCurveClass.mem_fill hC, EssentialCurveClass.mem_fill hD,
    hCD.image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)⟩

/-- **The curve complex is simply connected** on a surface of genus `g` with `n` punctures,
`3 g + n ≥ 6`. -/
theorem IsPuncturedSurface.curveGraph_isSimplyConnectedWith {S Sbar : Type*}
    [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hgn : 6 ≤ 3 * g + n) :
    (curveGraph S).IsSimplyConnectedWith (triangleCells (curveGraph S)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hbar, hι, hfin, hcard⟩ := hS
    obtain ⟨e⟩ := hbar.nonempty_homeomorph_standard
    have hsurj : range ι = univ := compl_empty_iff.1 ((ncard_eq_zero hfin).1 hcard)
    let i : S ≃ₜ Sbar := hι.toHomeomorph.trans ((Homeomorph.setCongr hsurj).trans
      (Homeomorph.Set.univ Sbar))
    exact isSimplyConnectedWith_of_iso (curveGraph_standard_isSimplyConnectedWith (by omega))
      (curveGraphCongr (i.trans e)).symm
  · exact hS.curveGraph_isSimplyConnectedWith_of_pos hn hgn

end Surface
