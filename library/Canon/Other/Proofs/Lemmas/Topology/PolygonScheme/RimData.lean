import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.MarkingTransport
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Marking

/-!
# The free rim of a polygon surface

A separated polygon gives a connected surface. With a glued side it is marked at every point of
its free rim. Without one it is a disc whose rim is one circle, the loop of which is null in the
disc. In both cases the free rim satisfies a boundary relation.

## Main results

* `Canon.PolygonScheme.IsSeparated.nonempty_boundaryRelation`
* `Canon.PolygonScheme.IsSeparated.nonempty_boundaryMarking_or`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)

namespace Canon.PolygonScheme

open AxisPunctures (tie)

variable {α : Type} {G : Type*} {P : PolygonScheme Unit α G}

/-- The surface of the polygon is path connected. -/
theorem pathConnectedSpace_unshift (P : PolygonScheme Unit α G) :
    PathConnectedSpace P.unshift.Realisation := by
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected (nonempty_closedBall.2 zero_le_one))
  refine Surjective.pathConnectedSpace (f := P.unshift.pt 1 ()) (fun x => ?_)
    (P.unshift.continuous_pt 1 ())
  obtain ⟨⟨⟩, ⟨⟩, z, rfl⟩ := P.unshift.exists_pt_eq x
  exact ⟨z, rfl⟩

namespace IsSeparated

variable (hP : P.IsSeparated)
include hP

/-- Without a glued side the surface is the disc. -/
theorem simplyConnectedSpace_unshift (hne : ∀ k, ¬ P.GluedAt k) :
    SimplyConnectedSpace P.unshift.Realisation := by
  have := hP.unshift.t2Space
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have hinj : Injective (P.unshift.pt 1 ()) := hP.unshift.injective_pt
    (fun a ha ha' => by
      obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
      exact absurd ⟨a, by rwa [Nat.mod_eq_of_lt (show k < (P.word ()).length from (List.getElem?_eq_some_iff.1 hk).1)], ha'⟩ (hne k))
    1
  have hsurj : Surjective (P.unshift.pt 1 ()) := fun x => by
    obtain ⟨⟨⟩, ⟨⟩, z, rfl⟩ := P.unshift.exists_pt_eq x
    exact ⟨z, rfl⟩
  have := ((P.unshift.continuous_pt 1 ()).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm.contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

/-- Without a glued side the free rim is one arc closed up. -/
theorem nonempty_rimCircle (hne : ∀ k, ¬ P.GluedAt k) :
    Nonempty (ArcCycles (1 : Equiv.Perm Unit) P.freeRim) := by
  set n := (P.word ()).length
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hP.length_pos
  have hmem : ∀ t : ℝ, 0 ≤ t → P.unshift.pt 1 () (polygonPoint n t) ∈ P.freeRim := fun t ht =>
    ⟨⌊t⌋₊, hne _, t, ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩, rfl⟩
  let c : P.freeRim := ⟨_, hmem 0 le_rfl⟩
  let p : Path c c :=
    { toFun := fun t => ⟨_, hmem ((t : ℝ) * n) (mul_nonneg t.2.1 hn.le)⟩
      continuous_toFun := Continuous.subtype_mk ((P.unshift.continuous_pt 1 ()).comp
        ((continuous_polygonPoint n).comp (by fun_prop))) _
      source' := by simp [c]
      target' :=
        Subtype.ext (by simpa [c] using congrArg (P.unshift.pt 1 ()) (polygonPoint_self n)) }
  refine ⟨{ point := fun _ => c, arc := fun _ => p, eq_of_eq := ?_, exists_eq := ?_ }⟩
  · intro _ _ s t hs ht h
    refine ⟨rfl, Subtype.ext ?_⟩
    rcases hP.unshift.pt_eq_pt_iff.1 (congrArg Subtype.val h) with
      ⟨-, e⟩ | ⟨g, ⟨⟩, ⟨⟩, k, l, a, u, hk, hl, -⟩
    · obtain ⟨m, hm⟩ := (polygonPoint_eq_polygonPoint_iff hP.length_pos.ne').1 e
      obtain rfl : m = 0 := by
        have h1 : ((m : ℝ)) < 1 := by nlinarith [t.2.1, hs]
        have h2 : (-1 : ℝ) < m := by nlinarith [s.2.1, ht]
        have h1' : m < 1 := by exact_mod_cast h1
        have h2' : -1 < m := by exact_mod_cast h2
        omega
      simp only [Int.cast_zero, zero_mul, add_zero] at hm
      exact mul_right_cancel₀ hn.ne' hm
    · exact absurd ⟨a, by rwa [Nat.mod_eq_of_lt (show k < (P.word ()).length from IsSide.lt_length hk)], hl.mem⟩ (hne k)
  · rintro ⟨_, k, -, x, hx, rfl⟩
    refine ⟨(), ⟨Int.fract (x / n), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Subtype.ext (congrArg (P.unshift.pt 1 ())
        ((polygonPoint_eq_polygonPoint_iff hP.length_pos.ne').2 ⟨-⌊x / n⌋, ?_⟩))⟩
    push_cast
    rw [Int.fract]
    field_simp
    ring

/-- Without a glued side the free rim is connected. -/
theorem joined_freeRim (hne : ∀ k, ¬ P.GluedAt k) (y z : P.freeRim) : Joined y z := by
  obtain ⟨D⟩ := hP.nonempty_rimCircle hne
  obtain ⟨_, hy⟩ := D.exists_joined y
  obtain ⟨_, hz⟩ := D.exists_joined z
  exact (hy () (.refl _ _)).trans (hz () (.refl _ _)).symm

/-- A polygon surface is marked at each point of its free rim, or it is a disc. -/
theorem nonempty_boundaryMarking_or (y : P.freeRim) :
    Nonempty (BoundaryMarking P.rimIncl y) ∨
      Subsingleton (FundamentalGroup P.unshift.Realisation (P.rimIncl y)) ∧
        ∀ z, Joined (P.rimIncl y) (P.rimIncl z) → Joined y z := by
  by_cases h : ∃ k, P.GluedAt k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨l, -⟩ := P.exists_letter hk
    have := P.pathConnectedSpace_unshift
    obtain ⟨M⟩ := hP.nonempty_boundaryMarking l
    exact Or.inl (M.nonempty_of_joined (PathConnectedSpace.joined _ _))
  · push Not at h
    have := hP.simplyConnectedSpace_unshift h
    exact Or.inr ⟨inferInstance, fun z _ => hP.joined_freeRim h y z⟩

/-- The free rim of a polygon surface satisfies a boundary relation. -/
theorem nonempty_boundaryRelation (y : P.freeRim) :
    Nonempty (BoundaryRelation P.rimIncl y) := by
  by_cases h : ∃ k, P.GluedAt k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨l, -⟩ := P.exists_letter hk
    have := P.pathConnectedSpace_unshift
    obtain ⟨M⟩ := hP.nonempty_boundaryMarking l
    obtain ⟨M'⟩ := M.nonempty_of_joined (a' := y) (PathConnectedSpace.joined _ _)
    exact ⟨M'.boundaryRelation⟩
  · push Not at h
    have := hP.unshift.t2Space
    have := hP.simplyConnectedSpace_unshift h
    obtain ⟨D⟩ := hP.nonempty_rimCircle h
    refine ⟨{
      circles := Unit
      point := fun _ => D.point ()
      loop := fun _ => D.loop ()
      path := fun _ => .mk (PathConnectedSpace.somePath _ _)
      coeff := fun _ => 1
      coeff_ne_zero := fun _ => one_ne_zero
      loop_ne_one := fun _ => D.loop_ne_one ()
      not_joined := fun a b hab => (hab (Subsingleton.elim a b)).elim
      sum_eq_zero := ?_ }⟩
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [Subsingleton.elim (tie _ _) (1 : FundamentalGroup P.unshift.Realisation (P.rimIncl y)),
      map_one, ofMul_one, smul_zero]

end IsSeparated

end Canon.PolygonScheme
