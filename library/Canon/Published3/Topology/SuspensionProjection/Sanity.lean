import Canon.Lemmas.Topology.CollapseSuspend
import Canon.Published3.Topology.SuspensionProjection

/-!
# Tests for the projection onto an iterated suspension

* The projection is a quotient map, and it identifies two different points exactly when each of them
  lies over the base point or on the boundary of the cube.
* Its restrictions to the intervals in the direction of the last coordinate are the loops that form
  the unit of the adjunction of suspensions and loop spaces.
-/

namespace Published3.SuspensionProjectionSanity

open CategoryTheory Topology unitInterval

variable (X : PointedTopCat.{0})

/-- Property. The points that are sent to the base point. -/
theorem suspensionProjection_eq_pt_iff (n : ℕ) (x : X.right) (t : Fin n → I) :
    suspensionProjection X n (x, t) = ((PointedTopCat.iteratedSuspension n).obj X).pt ↔
      x = X.pt ∨ ∃ i, t i = 0 ∨ t i = 1 := by
  induction n with
  | zero => exact (or_iff_left fun ⟨i, _⟩ => i.elim0).symm
  | succ n ih =>
    refine (PointedTopCat.suspension_mk_eq_pt_iff _ _).trans ?_
    refine (or_congr (ih fun i => t i.castSucc) Iff.rfl).trans ?_
    rw [or_assoc, Fin.exists_fin_succ']

/-- Property. Two points have the same image only if they are equal or both are collapsed. -/
theorem suspensionProjection_eq_iff (n : ℕ) (p q : X.right × (Fin n → I)) :
    suspensionProjection X n p = suspensionProjection X n q ↔
      p = q ∨ suspensionProjection X n p = ((PointedTopCat.iteratedSuspension n).obj X).pt ∧
        suspensionProjection X n q = ((PointedTopCat.iteratedSuspension n).obj X).pt := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h ▸ rfl) fun h => h.1.trans h.2.symm⟩
  induction n with
  | zero => exact Or.inl (Prod.ext h (Subsingleton.elim _ _))
  | succ n ih =>
    obtain h | h := (PointedTopCat.suspension_mk_eq_mk_iff _ _ _).1 h
    · obtain h' | h' := ih _ _ (congrArg Prod.fst h)
      · refine Or.inl (Prod.ext (Prod.ext_iff.1 h').1 (funext fun i => ?_))
        exact Fin.lastCases (Prod.ext_iff.1 h).2 (fun i => congrFun (Prod.ext_iff.1 h').2 i) i
      · exact Or.inr (h'.imp (fun h => (PointedTopCat.suspension_mk_eq_pt_iff _ _).2 (Or.inl h))
          fun h => (PointedTopCat.suspension_mk_eq_pt_iff _ _).2 (Or.inl h))
    · exact Or.inr (h.imp (PointedTopCat.suspension_mk_eq_pt_iff _ _).2
        (PointedTopCat.suspension_mk_eq_pt_iff _ _).2)

/-- Property. The projection is a quotient map. -/
theorem isQuotientMap_suspensionProjection (n : ℕ) :
    IsQuotientMap (suspensionProjection X n) := by
  induction n with
  | zero => exact (Homeomorph.prodUnique X.right (Fin 0 → I)).isQuotientMap
  | succ n ih =>
    let g (p : (X.right × (Fin n → I)) × I) : X.right × (Fin (n + 1) → I) :=
      (p.1.1, Fin.snoc (α := fun _ => I) p.1.2 p.2)
    have hg : Continuous g := by fun_prop
    refine .of_comp hg (suspensionProjection X (n + 1)).continuous ?_
    have h : suspensionProjection X (n + 1) ∘ g =
        Quot.mk _ ∘ Prod.map (suspensionProjection X n) id := by
      funext p
      show Quot.mk _ (suspensionProjection X n (p.1.1, fun i => (g p).2 i.castSucc),
        (g p).2 (Fin.last n)) = Quot.mk _ (suspensionProjection X n p.1, p.2)
      simp [g]
    rw [h]
    exact isQuotientMap_quot_mk.comp (isQuotientMap_prodMap_id ih I)

/-- Property. Over a point `(x, u)` of `X × [0, 1]^n` the next projection runs through the loop that
the unit of the adjunction between suspensions and loop spaces has at the image of `(x, u)`. -/
theorem unit_suspensionLoopAdjunction (n : ℕ) (x : X.right) (u : Fin n → I) (t : I) :
    (show Path _ _ from (PointedTopCat.suspensionLoopAdjunction.unit.app
      ((PointedTopCat.iteratedSuspension n).obj X)).right.hom (suspensionProjection X n (x, u))) t =
      suspensionProjection X (n + 1) (x, Fin.snoc (α := fun _ => I) u t) := by
  show Quot.mk _ (_, t) = Quot.mk _ (suspensionProjection X n (x, fun i => _), _)
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Published3.SuspensionProjectionSanity
