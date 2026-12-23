/-
Cuts carried through glueings by double glueings.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingLift
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.LoopFrames.Repoint

/-!
# Cuts carried through glueings

When the cut surface glues to a sphere at the points over a pair of marked points, the glued
surface of the cut glues at the pair and the sphere glues along the cut to one surface, compatibly;
with a glueing of the given surface at the pair this carries the cut through the glueing.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.exists_square`: the two glueings.
* `FarTopology.ConformalBlocks.SkeinVacua.exists_cutLift_of_sphere`: the carried cut.
-/

open BordismB BordismB.MarkedSurface AlgebraicTopology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinVacua

variable {X : MarkedSurface} (Q : SurfaceCut X) {Z : MarkedSurface} {sl sr : Q.source.points}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (sl : Q.source.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (sr : Q.source.surface.carrier))}
  {S T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **The glued surface of the cut and the sphere glue to one surface**, compatibly, for the
rank of any glueing of a sphere at two points. -/
theorem exists_square (GS : Q.source.Glueing sl sr d Z) (hZ : IsSphere Z)
    (M : S.Glueing p q c T) (hS : IsSphere S) {left right : Q.target.points}
    (hl : Q.glueing.collapse left = sl) (hr : Q.glueing.collapse right = sr) {fst snd : Z.points}
    (hf : GS.collapse fst = Q.fst) (hs : GS.collapse snd = Q.snd) :
    ∃ (T' : MarkedSurface) (cT : _) (GT : Q.target.Glueing left right cT T') (cN : _)
      (GN : Z.Glueing fst snd cN T'),
      (∀ k, HasRankLE k T → HasRankLE k T') ∧
        ∀ y ∉ range GN.seam, GN.collapse y ∉ range GS.seam →
          GS.collapse (GN.collapse y) = Q.glueing.collapse (GT.collapse y) := by
  have hne : fst ≠ snd := fun e =>
    Q.glueing.isGlueingMap.1 (Subtype.ext (hf.symm.trans ((congrArg _ (congrArg _ e)).trans hs)))
  obtain ⟨T', c', G₀, hT'⟩ := exists_glueing_sphere_pair M hS hZ hne
  have hmt : ∀ x : Z.points, GS.collapse x ∈
      ({(sl : Q.source.surface.carrier), (sr : Q.source.surface.carrier)}ᶜ : Set _) := fun x =>
    GS.bijOn_collapse.mapsTo ((GS.mem_points_iff _).1 x.2).1
  have h₁ := hmt fst
  have h₂ := hmt snd
  rw [hf] at h₁
  rw [hs] at h₂
  have := hZ.subsingleton_cohomology
  obtain ⟨L, hL, cN, cT, GN, GT, h⟩ := exists_doubleGlueing_induced GS Q.glueing G₀
    ⟨fun e => h₁ (.inl (congrArg Subtype.val e).symm),
      fun e => h₂ (.inl (congrArg Subtype.val e).symm),
      fun e => h₁ (.inr (congrArg Subtype.val e).symm),
      fun e => h₂ (.inr (congrArg Subtype.val e).symm)⟩ hf hs hl hr
  exact ⟨_, cT, GT, cN, GN, hT', h⟩

variable {U : MarkedSurface} {u w : X.points}
  {a : Module.RaySpace (TangentSpace (𝓡 2) (u : X.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (w : X.surface.carrier))}

/-- **A cut carried through a glueing**, when its surface glues to a sphere at the points over the
glued ones. -/
theorem exists_cutLift_of_sphere (L : X.Glueing u w a U) (GS : Q.source.Glueing sl sr d Z)
    (hZ : IsSphere Z) (M : S.Glueing p q c T) (hS : IsSphere S)
    (hu : Q.glueing.collapse (Q.diffeo.1 u) = sl) (hw : Q.glueing.collapse (Q.diffeo.1 w) = sr)
    (hfl : Q.fst ≠ sl ∧ Q.fst ≠ sr) (hsl : Q.snd ≠ sl ∧ Q.snd ≠ sr) :
    ∃ N : CutLift Q L, ConnectedSpace N.source.surface.carrier := by
  obtain ⟨fst, hf, -⟩ := GS.existsUnique_collapse_eq Q.fst hfl.1 hfl.2
  obtain ⟨snd, hs, -⟩ := GS.existsUnique_collapse_eq Q.snd hsl.1 hsl.2
  let left : Q.target.points := ⟨Q.diffeo.1 u, (Q.diffeo.2.apply_mem_points_iff _).2 u.2⟩
  let right : Q.target.points := ⟨Q.diffeo.1 w, (Q.diffeo.2.apply_mem_points_iff _).2 w.2⟩
  obtain ⟨T', cT, GT, cN, GN, -, h⟩ :=
    exists_square Q GS hZ M hS (left := left) (right := right) hu hw hf hs
  obtain ⟨e, he⟩ := exists_isGluedMorphism L GT Q.diffeo rfl rfl
  exact ⟨{
    target := T'
    source := Z
    left := left
    right := right
    targetMap := cT
    glueTarget := GT
    sourceLeft := sl
    sourceRight := sr
    sourceMap := d
    glueSource := GS
    fst := fst
    snd := snd
    glueingMap := cN
    glueing := GN
    diffeo := e
    isGlued := he
    collapse_fst := hf
    collapse_snd := hs
    collapse_left := hu
    collapse_right := hw
    collapse_comm := h
    hasRankLE_source := hZ.2 }, hZ.1⟩

end FarTopology.ConformalBlocks.SkeinVacua

end
