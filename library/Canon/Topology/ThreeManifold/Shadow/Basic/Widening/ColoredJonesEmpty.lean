import Canon.Topology.ThreeManifold.Shadow.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open SimplePolyhedron Filter Real
open scoped Manifold

namespace ShadowColoredJonesWidening

/-- The empty shadow: the empty 4-manifold with the empty spine is a shadow of the empty link in
the empty 3-manifold; every field holds vacuously. It is degenerate: it shows that the fields can
be met together, and nothing more. -/
def emptyShadow : LinkShadow Empty ∅ where
  W := Empty
  charted := ChartedSpace.empty _ _
  boundaryEquiv := Homeomorph.empty
  P := ∅
  isSimplePolyhedron := ⟨inferInstance, Finite.compactSpace, fun x => x.1.elim⟩
  exists_flat_chart x := x.elim
  isSpine := ⟨Homeomorph.empty, fun x => x.1.elim⟩
  inter_boundary := Set.ext fun x => x.elim
  mem_boundary_iff x := x.1.elim
  boundaryEdge_eq_empty := Set.ext fun x => x.1.elim

/-- The state sums of the empty shadow are `1` at every order: the one state is the empty colouring,
and each product in its weight is empty. -/
theorem gleamedStateSum_emptyShadow (gl : Region emptyShadow.P → ℤ)
    (b : ConnectedComponents (∅ : Set Empty) → ℕ) (r : ℕ) :
    emptyShadow.gleamedStateSum gl b r = 1 := by
  have hP : IsEmpty emptyShadow.P := ⟨fun x => (x.1 : Empty).elim⟩
  have hR : IsEmpty (Region emptyShadow.P) :=
    ⟨fun R => hP.elim (ConnectedComponents.surjective_coe R).choose.1⟩
  have hE : IsEmpty (ConnectedComponents (pointsOf emptyShadow.P .edge)) :=
    ⟨fun E => hP.elim (ConnectedComponents.surjective_coe E).choose.1⟩
  have hset : {c | emptyShadow.IsAdmissibleState b r c} = {fun _ => 0} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun _ => funext fun R => hR.elim R,
      fun _ => ⟨fun R => hR.elim R, fun x => hP.elim x, fun x => hP.elim x⟩⟩
  rw [LinkShadow.gleamedStateSum, hset, finsum_mem_singleton]
  simp only [LinkShadow.stateWeight, finprod_of_isEmpty, one_mul]

/-- The 3-manifold of the empty shadow, the empty space, is homeomorphic to no nonempty space; so
it is not `S³`, nor any connected sum of copies of `S² × S¹`, each of which is nonempty. -/
theorem isEmpty_homeomorph_of_nonempty (Y : Type) [TopologicalSpace Y] [Nonempty Y] :
    IsEmpty (Empty ≃ₜ Y) :=
  ⟨fun h => (h.symm (Classical.arbitrary Y)).elim⟩

/-- The 3-manifold of the empty shadow, the empty space, is not homeomorphic to the 3-sphere, the
unit sphere of `ℝ⁴`. -/
theorem isEmpty_homeomorph_sphere :
    IsEmpty (Empty ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun h => (h.symm ⟨EuclideanSpace.single 0 1, by simp⟩).elim⟩

end ShadowColoredJonesWidening
