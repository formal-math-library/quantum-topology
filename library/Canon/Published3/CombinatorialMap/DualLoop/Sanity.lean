import Canon.Published3.CombinatorialMap.DualLoop
import Canon.CombinatorialMap.Basic.Sanity
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.FurtherTheory.BoundaryLattice.Bridge

/-!
# Tests for combinatorial maps without dual loops

The loop, the theta graph and the tetrahedron on the sphere have no dual loop, a single edge on the
sphere has one, and so has every map with one face. An edge whose removal disconnects the graph is
a dual loop, and on the sphere every dual loop is such an edge.
-/

namespace Published3

namespace CombinatorialMap

namespace DualLoopTest

open CombinatorialMapB CombinatorialMapB.BasicTest

/-! ### Small maps -/

/-- Example: a loop on the sphere lies between two faces, so the map has no dual loop, although its
edge is a loop. -/
theorem loop_hasNoDualLoop : HasNoDualLoop loopSphere := by
  show ∀ d, _
  decide

/-- Example: the figure eight on the sphere has no dual loop, although its outer face meets the
vertex in two corners. -/
theorem figureEight_hasNoDualLoop : HasNoDualLoop figureEightSphere := by
  show ∀ d, _
  decide

/-- Example: the theta graph on the sphere has no dual loop. -/
theorem theta_hasNoDualLoop : HasNoDualLoop thetaSphere := by
  show ∀ d, _
  decide

/-- Example: the tetrahedron has no dual loop. -/
theorem tetrahedron_hasNoDualLoop : HasNoDualLoop tetrahedron := by
  show ∀ d, _
  decide

/-- Non-example: a single edge on the sphere has the only face on both sides. -/
theorem segment_not_hasNoDualLoop : ¬ HasNoDualLoop segmentSphere := by
  show ¬ ∀ d, _
  decide

/-- Non-example: on the torus, the theta graph has dual loops, although no edge of it is a
bridge. -/
theorem thetaTorus_not_hasNoDualLoop : ¬ HasNoDualLoop thetaTorus := by
  show ¬ ∀ d, _
  decide

/-- Non-example: one dual loop is enough. On the torus, the theta graph with a vertex cut off has
three edges between different faces and three edges with one face on both sides. -/
theorem truncatedThetaTorus_not_hasNoDualLoop : ¬ HasNoDualLoop truncatedThetaTorus := by
  show ¬ ∀ d, _
  decide

/-! ### Properties -/

variable {D V E F : Type*} [Finite D]

/-- A map with one face and an edge has a dual loop. -/
theorem not_hasNoDualLoop_of_subsingleton [Subsingleton F] [Nonempty D]
    (M : CombinatorialMapB D V E F) : ¬ HasNoDualLoop M := fun h =>
  h (Classical.arbitrary D) (Subsingleton.elim _ _)

/-- A map has no dual loop exactly when, around every vertex, the face changes at every edge. -/
theorem hasNoDualLoop_iff_rot (M : CombinatorialMapB D V E F) :
    HasNoDualLoop M ↔ ∀ d, M.face (M.rot d) ≠ M.face d := by
  have h : ∀ d, M.face (M.flip (M.rot d)) = M.face d := fun d => by
    have := face_inv_rot_flip M (M.flip (M.rot d))
    rwa [M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_apply, eq_comm] at this
  refine ⟨fun hM d => ?_, fun hM d => ?_⟩
  · rw [← h d]
    exact (hM _).symm
  · have := hM (M.rot⁻¹ d)
    rw [← h (M.rot⁻¹ d), Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    exact this.symm

/-- The ends of the edge of `d` are joined by a path along other edges: the edge is no bridge. -/
def IsJoinedOtherwise (M : CombinatorialMapB D V E F) (d : D) : Prop :=
  ∃ γ, M.IsPath γ (M.vert d) (M.vert (M.flip d)) ∧ ∀ x ∈ γ, M.edge x ≠ M.edge d

/-- **A map without dual loops has no bridges**, on any surface. -/
theorem isJoinedOtherwise_of_hasNoDualLoop (M : CombinatorialMapB D V E F) (h : HasNoDualLoop M)
    (d : D) : IsJoinedOtherwise M d := by
  classical
  by_contra hd
  let r : Setoid D :=
    { r := fun x y => ∃ γ, M.IsPath γ (M.vert x) (M.vert y) ∧ ∀ z ∈ γ, M.edge z ≠ M.edge d
      iseqv :=
        { refl := fun x => ⟨[], rfl, by simp⟩
          symm := fun {x y} ⟨γ, hγ, hz⟩ => ⟨_, isPath_reverse M γ _ _ hγ, fun z hz' => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz'
            rw [edge_flip]
            exact hz w (List.mem_reverse.1 hw)⟩
          trans := fun {x y z} ⟨γ, hγ, h₁⟩ ⟨γ', hγ', h₂⟩ =>
            ⟨_, isPath_append M γ γ' _ _ _ hγ hγ', fun w hw =>
              (List.mem_append.1 hw).elim (h₁ w) (h₂ w)⟩ } }
  refine h d ((M.face_eq_iff _ _).2 (Equiv.Perm.SameCycle.symm
    (FurtherTheory.sameCycle_mul_of_bridge M.flip_flip r (fun x => ⟨[], ?_, by simp⟩)
      (fun x h₁ h₂ => ⟨[x], isPath_singleton M x, fun z hz => ?_⟩) hd)))
  · show M.vert x = M.vert (M.rot⁻¹ x)
    rw [← vert_rot M (M.rot⁻¹ x), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  · rw [List.mem_singleton.1 hz, ne_comm, Ne, M.edge_eq_iff]
    rintro (e | e)
    exacts [h₁ e, h₂ e]

omit [Finite D] in
/-- A permutation whose cycles are the fibres of a surjective map has one cycle for each value. -/
theorem numCycles_eq_card {W : Type*} (σ : Equiv.Perm D) {φ : D → W}
    (hφ : Function.Surjective φ) (h : ∀ d d', φ d = φ d' ↔ σ.SameCycle d d') :
    σ.numCycles = Nat.card W :=
  Nat.card_congr ((Quotient.congrRight fun d d' => (h d d').symm).trans
    (Setoid.quotientKerEquivOfSurjective φ hφ))

/-- **On the sphere the maps without dual loops are the bridgeless ones**: there no edge has the
same face on both sides exactly when the ends of every edge are joined by other edges. -/
theorem hasNoDualLoop_iff_of_hasGenus_zero (M : CombinatorialMapB D V E F) (hM : M.HasGenus 0) :
    HasNoDualLoop M ↔ ∀ d, IsJoinedOtherwise M d := by
  classical
  refine ⟨isJoinedOtherwise_of_hasNoDualLoop M, fun h d hd => ?_⟩
  have hconn : ∀ r : Setoid D, (∀ x, r x (M.rot⁻¹ x)) → (∀ x, r x (M.flip x)) → ∀ x y, r x y := by
    intro r hr hf x y
    obtain ⟨s, hs, rfl⟩ := hM.2.1 x y
    induction hs using Subgroup.closure_induction generalizing x with
    | mem s hs =>
      obtain rfl | rfl := hs
      · simpa using r.symm (hr (M.rot x))
      · exact hf x
    | one => exact r.refl x
    | mul s t _ _ ihs iht => exact r.trans (iht x) (ihs (t x))
    | inv s _ ih => simpa using r.symm (ih (s⁻¹ x))
  obtain ⟨r, hr, hf, hne⟩ := FurtherTheory.exists_setoid_not_rel_of_sameCycle_mul M.flip_flip
    M.flip_ne hconn (by
      rw [numCycles_eq_card _ M.face_surjective M.face_eq_iff,
        numCycles_eq_card M.rot⁻¹ M.vert_surjective fun d d' => by
          rw [M.vert_eq_iff, Equiv.Perm.sameCycle_inv],
        card_darts_eq_two_mul_card_edges M]
      have := euler_of_hasGenus M hM
      omega) ((M.face_eq_iff _ _).1 hd.symm)
  obtain ⟨γ, hγ, hz⟩ := h d
  have hv : ∀ x y, M.vert x = M.vert y → r x y := fun x y hxy =>
    Equiv.Perm.sameCycle_setoid_le hr (Equiv.Perm.sameCycle_inv.2 ((M.vert_eq_iff x y).1 hxy))
  have key : ∀ (γ : List D) (x y : D), M.IsPath γ (M.vert x) (M.vert y) →
      (∀ z ∈ γ, M.edge z ≠ M.edge d) → r x y := by
    intro γ
    induction γ with
    | nil => exact fun x y hxy _ => hv x y hxy
    | cons a γ ih =>
      rintro x y ⟨ha, hγ⟩ hz
      have hne := hz a (by simp)
      refine r.trans (hv x a ha.symm) (r.trans (hf a ?_ ?_)
        (ih _ y hγ fun z hz' => hz z (by simp [hz'])))
      · rintro rfl
        exact hne rfl
      · rintro rfl
        exact hne (edge_flip M d)
  exact hne (key γ d _ hγ hz)

end DualLoopTest

end CombinatorialMap

end Published3
