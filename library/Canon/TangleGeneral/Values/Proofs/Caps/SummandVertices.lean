import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core
import Canon.TangleGeneral.Values.Proofs.Bridge.Summand
import Canon.TangleGeneral.Values.Proofs.Caps.Vertices
import Canon.TangleGeneral.Values.Proofs.Pointed.Caps

/-!
# Corners in chosen components from their left sides

A map out of the corner has all values in chosen components, kept and reflected by the maps, as
soon as its restriction to the left sides has, since these contain all the vertices.

## Main results

* `TangleGeneral.Values.mem_valuesClasses_pairCorner`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open Canon (mapSpace componentsSubcomplex componentsLift)
open CobordismLow.Local (pairIndex pairCorner cornerLeft cornerSides cornerBoundary)

noncomputable section

namespace TangleGeneral.Values

variable {W : Local.Diagram 2} {S : ∀ K, Set (SSet.π₀ (W.obj K))}

/-- A component of maps out of the corner has all values in chosen components, kept and
reflected by the maps, as soon as its restriction to the left sides has. -/
theorem mem_valuesClasses_pairCorner (hW : Canon.IsInjectivelyFibrant W)
    (hrefl : ∀ ⦃K K'⦄ (a : K ⟶ K') c, SSet.mapπ₀ (W.map a) c ∈ S K' → c ∈ S K)
    {c : SSet.π₀ (mapSpace (shape pairCorner).toDiagram W)}
    (hc : SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) W) c ∈
      valuesClasses S (shape cornerLeft).toDiagram) :
    c ∈ valuesClasses S (shape pairCorner).toDiagram := by
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk, mk_mem_valuesClasses_iff hW] at hc
  rw [mk_mem_valuesClasses_iff hW]
  rintro K ⟨⟨f, hf⟩, t⟩
  let a : K ⟶ op (zeroIndex 2) := Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0
  refine hrefl a _ ?_
  rw [SSet.mapπ₀_mk]
  have key := hc (op (zeroIndex 2))
    (⟨f ≫ a, labelledFace_vertex_mem_cornerLeft f a hf⟩, t)
  refine (congrArg (fun v => SSet.π₀.mk v ∈ S (op (zeroIndex 2))) ?_).mp key
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (y.naturality a) (op ⦋0⦌))
    ((⟨f, hf⟩, t) : ((shape pairCorner).toDiagram.obj K ⊗ Δ[0] : SSet.{0}) _⦋0⦌)

end TangleGeneral.Values
