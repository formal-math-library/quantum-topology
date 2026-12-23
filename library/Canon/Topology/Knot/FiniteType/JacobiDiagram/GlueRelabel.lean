import Canon.Topology.Knot.FiniteType.JacobiDiagram.GlueWalk


noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

universe u₁ u₂ u₃

section Rename

variable {X : TangleSkeleton} {Y : Type u₂}

theorem swap_mem_iff {α : Type u₃} {inst : DecidableEq α} {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (e : α) : @Equiv.swap α inst a b e ∈ S ↔ e ∈ S := by
  rcases eq_or_ne e a with rfl | h1
  · rw [@Equiv.swap_apply_left α inst]
    exact ⟨fun _ => ha, fun _ => hb⟩
  rcases eq_or_ne e b with rfl | h2
  · rw [@Equiv.swap_apply_right α inst]
    exact ⟨fun _ => hb, fun _ => ha⟩
  rw [@Equiv.swap_apply_of_ne_of_ne α inst _ _ _ h1 h2]

theorem swap_inner_fix {inst : DecidableEq (HalfEdge X Y)} {v w u : ℕ} {k l : Fin 3} (m : Fin 3)
    (hv : v ≠ u) (hw : w ≠ u) :
    @Equiv.swap _ inst (.inner v k) (.inner w l) (.inner u m) = .inner u m :=
  @Equiv.swap_apply_of_ne_of_ne _ inst _ _ _ (fun e => hv (HalfEdge.inner.inj e).1.symm)
    (fun e => hw (HalfEdge.inner.inj e).1.symm)

theorem _root_.JacobiWheels.lt_bound_of_inner_mem {D : JacobiDiagram X Y} {v : ℕ} {k : Fin 3}
    (h : .inner v k ∈ D.ends) : v < D.indexBound := by
  unfold indexBound
  refine lt_of_lt_of_le ?_ (Finset.le_sup h)
  exact Nat.lt_succ_self v

theorem bound_eq_of_ends_eq {D D' : JacobiDiagram X Y} (he : D'.ends = D.ends) :
    D'.indexBound = D.indexBound := by
  unfold indexBound
  rw [he]

def renameWithin (σ : Equiv.Perm (HalfEdge X Y)) (F : JacobiDiagram X Y)
    (h : ∀ e, σ e ∈ F.ends ↔ e ∈ F.ends) : JacobiDiagram X Y where
  ends := F.ends
  pair e := σ (F.pair (σ.symm e))
  pair_pair e := by simp only [Equiv.symm_apply_apply, F.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self e := by
    rw [← Equiv.eq_symm_apply, F.pair_eq_self, ← h (σ.symm e), Equiv.apply_symm_apply]
  inner_mem := F.inner_mem

theorem isRelabel_renameWithin (σ : Equiv.Perm (HalfEdge X Y)) (F : JacobiDiagram X Y)
    (h : ∀ e, σ e ∈ F.ends ↔ e ∈ F.ends) : IsRelabel σ F (renameWithin σ F h) := fun e => by
  show σ (F.pair (σ.symm (σ e))) = _
  rw [Equiv.symm_apply_apply]

end Rename

end JacobiDiagram
