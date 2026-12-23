/-
Moves recognised from the vertices of the lifted tetrahedra.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.ThreeDIndex.Invariance.Proofs.Development
import Canon.ThreeDIndex.MoveSequence

/-!
# Moves recognised from developments

When the four lifted vertices of each tetrahedron are distinct, the gluing permutation across a
side is determined by the neighbour and the deck transformation.  So a 2–3 move or a 0–2 move
between two triangulations with developments in one space is recognised from the neighbours, the
deck transformations and the vertices alone.

## Main results

* `SpineCalculus.Development.gluingPerm_eq`: the gluing permutation from the lifted vertices.
* `SpineCalculus.Development.twoThreeMove`, `SpineCalculus.Development.zeroTwoMove`: the two
  recognitions.
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.Development

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {G P : Type*} [Group G] [MulAction G P]

/-- A bijection of vertices that takes a side to the neighbouring side and the lifted vertices of
one to those of the other is the gluing permutation. -/
theorem gluingPerm_eq (D : Development T G P) {t : T.Tet} {b : Fin 4} (ρ : Perm (Fin 4))
    (hb : ρ b = (T.neighbourSide t b).2)
    (hinj : Injective (D.vertex (T.neighbourSide t b).1))
    (h : ∀ v, v ≠ b → D.deck t b • D.vertex (T.neighbourSide t b).1 (ρ v) = D.vertex t v) :
    T.gluingPerm t b = ρ := by
  refine Equiv.ext fun v => ?_
  by_cases hv : v = b
  · rw [hv, hb, T.gluingPerm_apply_self]
  · exact hinj (smul_left_cancel _ ((D.vertex_neighbour t b v hv).trans (h v hv).symm))

/-- The gluing permutation takes the other vertices of a side to those of the neighbouring side. -/
theorem gluingPerm_apply_ne {t : T.Tet} {b v : Fin 4} (h : v ≠ b) :
    T.gluingPerm t b v ≠ (T.neighbourSide t b).2 := by
  rw [← T.gluingPerm_apply_self t b]
  exact (T.gluingPerm t b).injective.ne h

variable (D : Development T G P)

variable {T' : GluedTetrahedra M'} (D' : Development T' G P)

/-- The lifted vertices at corresponding sides of a 2–3 move agree. -/
theorem vertex_sidesCorrespond {oldTet : Fin 2 → T.Tet} {newTet : Fin 3 → T'.Tet}
    {keep : {t : T.Tet // t ∉ Set.range oldTet} ≃ {t : T'.Tet // t ∉ Set.range newTet}}
    {oldOrder : Fin 2 → Perm (Fin 4)} {newOrder : Fin 3 → Perm (Fin 4)} {p : Fin 5 → P}
    (hold : ∀ j a, D.vertex (oldTet j) a = p ((missedOld j).succAbove (oldOrder j a)))
    (hnew : ∀ k a, D'.vertex (newTet k) a = p ((missedNew k).succAbove (newOrder k a)))
    (hkeep : ∀ t, D'.vertex (keep t).1 = D.vertex t.1) {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4}
    {φ : Perm (Fin 4)} (h : SidesCorrespond oldTet newTet keep oldOrder newOrder x x' φ)
    {v : Fin 4} (hv : v ≠ x.2) :
    φ x.2 = x'.2 ∧ D'.vertex x'.1 (φ v) = D.vertex x.1 v := by
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, hx, -, hx', -, hφ, h'⟩ := h
  · exact ⟨rfl, congrFun (hkeep ⟨x.1, hx⟩) v⟩
  · exact ⟨hφ, by rw [hx, hx', hold, hnew, h' v hv]⟩

/-- A 2–3 move is recognised from five lifted vertices: the two old and the three new tetrahedra
have their lifted vertices among them, the others are kept, and corresponding sides have
corresponding neighbours and the same deck transformations. -/
def twoThreeMove (hT : ∀ t a, T.ideal t a) (hT' : ∀ t a, T'.ideal t a)
    (oldTet : Fin 2 → T.Tet) (oldTet_injective : Injective oldTet)
    (newTet : Fin 3 → T'.Tet) (newTet_injective : Injective newTet)
    (keep : {t : T.Tet // t ∉ Set.range oldTet} ≃ {t : T'.Tet // t ∉ Set.range newTet})
    (oldOrder : Fin 2 → Perm (Fin 4)) (sign_oldOrder : ∀ j, Perm.sign (oldOrder j) = 1)
    (newOrder : Fin 3 → Perm (Fin 4))
    (sign_newOrder : ∀ k, Perm.sign (newOrder k) = if k = 1 then -1 else 1)
    (p : Fin 5 → P) (hp : Injective p) (hinj : ∀ t, Injective (D'.vertex t))
    (hold : ∀ j a, D.vertex (oldTet j) a = p ((missedOld j).succAbove (oldOrder j a)))
    (hnew : ∀ k a, D'.vertex (newTet k) a = p ((missedNew k).succAbove (newOrder k a)))
    (hkeep : ∀ t, D'.vertex (keep t).1 = D.vertex t.1)
    (inner_old : ∀ a, (missedOld 0).succAbove (oldOrder 0 a) = 0 →
      (T.neighbourSide (oldTet 0) a).1 = oldTet 1 ∧ D.deck (oldTet 0) a = 1)
    (inner_new : ∀ k l, k ≠ l → ∀ a, (missedNew k).succAbove (newOrder k a) = missedNew l →
      (T'.neighbourSide (newTet k) a).1 = newTet l ∧ D'.deck (newTet k) a = 1)
    (outer : ∀ x x' φ, SidesCorrespond oldTet newTet keep oldOrder newOrder x x' φ → ∀ y' ψ,
      SidesCorrespond oldTet newTet keep oldOrder newOrder (T.neighbourSide x.1 x.2) y' ψ →
        T'.neighbourSide x'.1 x'.2 = y' ∧ D'.deck x'.1 x'.2 = D.deck x.1 x.2) :
    TwoThreeMove T T' where
  oldTet := oldTet
  oldTet_injective := oldTet_injective
  newTet := newTet
  newTet_injective := newTet_injective
  keep := keep
  oldOrder := oldOrder
  sign_oldOrder := sign_oldOrder
  newOrder := newOrder
  sign_newOrder := sign_newOrder
  glue_old a ha := by
    obtain ⟨h₁, h₂⟩ := inner_old a ha
    refine ⟨h₁, fun v hv => hp ?_⟩
    rw [← hold, ← hold, ← h₁, ← D.vertex_neighbour _ a v hv, h₂, one_smul]
  glue_new k l hkl a ha := by
    obtain ⟨h₁, h₂⟩ := inner_new k l hkl a ha
    refine ⟨h₁, fun v hv => hp ?_⟩
    rw [← hnew, ← hnew, ← h₁, ← D'.vertex_neighbour _ a v hv, h₂, one_smul]
  glue_outer x x' φ h y' ψ h' := by
    obtain ⟨hn, hd⟩ := outer x x' φ h y' ψ h'
    refine ⟨hn, D'.gluingPerm_eq _ ?_ (hinj _) fun w hw => ?_⟩
    · obtain ⟨v, hv⟩ : ∃ v : Fin 4, v ≠ x.2 := exists_ne _
      have hx := (vertex_sidesCorrespond D D' hold hnew hkeep h hv).1
      obtain ⟨u, hu⟩ : ∃ u : Fin 4, u ≠ (T.neighbourSide x.1 x.2).2 := exists_ne _
      rw [hn, Perm.mul_apply, Perm.mul_apply, ← hx, Perm.inv_def, Equiv.symm_apply_apply,
        T.gluingPerm_apply_self,
        (vertex_sidesCorrespond D D' hold hnew hkeep h' hu).1]
    · obtain ⟨v, rfl⟩ := φ.surjective w
      have hv : v ≠ x.2 := by
        rintro rfl
        obtain ⟨u, hu⟩ : ∃ u : Fin 4, u ≠ x.2 := exists_ne _
        exact hw (vertex_sidesCorrespond D D' hold hnew hkeep h hu).1
      rw [hd, hn, Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply,
        (vertex_sidesCorrespond D D' hold hnew hkeep h' (gluingPerm_apply_ne hv)).2,
        D.vertex_neighbour _ _ _ hv, (vertex_sidesCorrespond D D' hold hnew hkeep h hv).2]
  ideal_keep t a := iff_of_true (hT' _ _) (hT _ _)
  ideal_bipyramid j a k a' _ := iff_of_true (hT' _ _) (hT _ _)

/-- A 0–2 move is recognised from four lifted vertices: the two new tetrahedra have them as
vertices, the two faces cut open have lifts among them, moved by `g`, and the neighbours and deck
transformations correspond.  That the common edge is one edge before and two after is given. -/
def zeroTwoMove (hT : ∀ t a, T.ideal t a) (hT' : ∀ t a, T'.ideal t a)
    (pillow : Fin 2 → T'.Tet) (pillow_injective : Injective pillow)
    (keep : T.Tet ≃ {t : T'.Tet // t ∉ Set.range pillow}) (label : Fin 2 → Perm (Fin 4))
    (outerSide : Fin 2 → T.Tet × Fin 4) (outerMap : Fin 2 → Perm (Fin 4))
    (outerMap_apex : ∀ i, outerMap i (cavityApex i) = (outerSide i).2)
    (faces_ne : outerSide 1 ≠ outerSide 0 ∧
      outerSide 1 ≠ T.neighbourSide (outerSide 0).1 (outerSide 0).2)
    (common_ends : T.vertexAt ⟨((outerSide 0).1, outerMap 0 0, outerMap 0 1),
        (outerMap 0).injective.ne (by decide)⟩ =
      T.vertexAt ⟨((outerSide 1).1, outerMap 1 0, outerMap 1 1),
        (outerMap 1).injective.ne (by decide)⟩)
    (split : T'.edge (pillow 0) (leadingEdge (label 0)) ≠
      T'.edge (pillow 1) (leadingEdge (label 1)))
    (p : Fin 4 → P) (g : Fin 2 → G) (hinj : ∀ t, Injective (D'.vertex t))
    (hkeep : ∀ t, D'.vertex (keep t).1 = D.vertex t)
    (hpillow : ∀ i o, D'.vertex (pillow i) (label i o) = p o)
    (hface : ∀ i o, o ≠ cavityApex i → D.vertex (outerSide i).1 (outerMap i o) = g i • p o)
    (inner : ∀ o : Fin 4, o = 0 ∨ o = 1 →
      T'.neighbourSide (pillow 0) (label 0 o) = (pillow 1, label 1 o) ∧
        D'.deck (pillow 0) (label 0 o) = 1)
    (first : ∀ i, T'.neighbourSide (keep (outerSide i).1).1 (outerSide i).2 =
        (pillow 0, label 0 (cavityApex i)) ∧
      D'.deck (keep (outerSide i).1).1 (outerSide i).2 = g i)
    (second : ∀ i, T'.neighbourSide (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
          (T.neighbourSide (outerSide i).1 (outerSide i).2).2 =
        (pillow 1, label 1 (cavityApex i)) ∧
      D'.deck (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
          (T.neighbourSide (outerSide i).1 (outerSide i).2).2 =
        (D.deck (outerSide i).1 (outerSide i).2)⁻¹ * g i)
    (others : ∀ t a, (∀ i, (t, a) ≠ outerSide i ∧
        (t, a) ≠ T.neighbourSide (outerSide i).1 (outerSide i).2) →
      T'.neighbourSide (keep t).1 a =
          ((keep (T.neighbourSide t a).1).1, (T.neighbourSide t a).2) ∧
        D'.deck (keep t).1 a = D.deck t a) :
    ZeroTwoMove T T' where
  pillow := pillow
  pillow_injective := pillow_injective
  keep := keep
  label := label
  outerSide := outerSide
  outerMap := outerMap
  outerMap_apex := outerMap_apex
  faces_ne := faces_ne
  common_ends := common_ends
  split := split
  glue_inner o ho := by
    obtain ⟨hn, hd⟩ := inner o ho
    refine ⟨hn, D'.gluingPerm_eq _ ?_ (hinj _) fun w _ => ?_⟩
    · rw [hn, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    · obtain ⟨v, rfl⟩ := (label 0).surjective w
      rw [hd, one_smul, hn, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, hpillow, hpillow]
  glue_first i := by
    obtain ⟨hn, hd⟩ := first i
    refine ⟨hn, D'.gluingPerm_eq _ ?_ (hinj _) fun w hw => ?_⟩
    · rw [hn, Perm.mul_apply, ← outerMap_apex i, Perm.inv_def, Equiv.symm_apply_apply]
    · obtain ⟨o, rfl⟩ := (outerMap i).surjective w
      have ho : o ≠ cavityApex i := fun h => hw (h ▸ outerMap_apex i)
      rw [hd, hn, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, hpillow, congrFun (hkeep
        _), hface i o ho]
  glue_second i := by
    obtain ⟨hn, hd⟩ := second i
    refine ⟨hn, D'.gluingPerm_eq _ ?_ (hinj _) fun w hw => ?_⟩
    · rw [hn, ← T.gluingPerm_apply_self (outerSide i).1]
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
      rw [(Equiv.symm_apply_eq (outerMap i)).2 (outerMap_apex i).symm]
    · obtain ⟨v, rfl⟩ := (T.gluingPerm (outerSide i).1 (outerSide i).2).surjective w
      obtain ⟨o, rfl⟩ := (outerMap i).surjective v
      have ho : o ≠ cavityApex i := fun h =>
        hw (by rw [h, outerMap_apex, T.gluingPerm_apply_self])
      have hv : outerMap i o ≠ (outerSide i).2 := fun h =>
        ho ((outerMap i).injective (h.trans (outerMap_apex i).symm))
      rw [hd, hn, Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Perm.inv_def,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        hpillow, congrFun (hkeep _), mul_smul, ← hface i o ho,
        ← D.vertex_neighbour _ _ _ hv, inv_smul_smul]
  glue_keep t a ha := by
    obtain ⟨hn, hd⟩ := others t a ha
    refine ⟨hn, D'.gluingPerm_eq _ ?_ (hinj _) fun w hw => ?_⟩
    · rw [hn, T.gluingPerm_apply_self]
    · rw [hd, hn, congrFun (hkeep _), congrFun (hkeep _), D.vertex_neighbour t a w hw]
  ideal_keep t a := iff_of_true (hT' _ _) (hT _ _)

end SpineCalculus.Development
