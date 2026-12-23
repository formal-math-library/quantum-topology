import Canon.Other.Proofs.Lemmas.Knot.Tangle.HoleGluing
import Canon.Other.Proofs.LinkHomology.BarNatan.Cobordism

/-!
# Filling an arc diagram with smoothings

Smoothings placed in the holes of an arc diagram join along the hole boundaries to a smoothing of
the big disc. The pieces from which a cobordism between two such smoothings is glued are recorded:
those of cobordisms in the holes, the curtains and cylinders over the diagram, and a piece without
degree for each new loop.
-/

namespace Canon.ArcCode

open Sum BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) (S T : ∀ i, Smoothing (k i))

/-- The arcs of the smoothings, as pairings of the points on the holes. -/
def holePairing (i : Fin d) : Equiv.Perm (Fin 0 ⊕ Fin (k i)) :=
  (Equiv.refl (Fin 0)).sumCongr (S i).arc

theorem holePairing_apply_apply (i : Fin d) (x : Fin 0 ⊕ Fin (k i)) :
    holePairing S i (holePairing S i x) = x := by
  rcases x with x | x
  · exact x.elim0
  · simp [holePairing, Smoothing.arc_arc]

theorem holePairing_ne (i : Fin d) (x : Fin 0 ⊕ Fin (k i)) : holePairing S i x ≠ x := by
  rcases x with x | x
  · exact x.elim0
  · simp [holePairing, Smoothing.arc_ne]

/-- A smoothing has potentials: every cycle of arcs modulo two bounds a set of regions. -/
theorem smoothing_exists_faceFunction {n : ℕ} (U : Smoothing n) {g : Fin n → ZMod 2}
    (hg : ∀ x, g (U.arc x) = g x) (hsum : ∑ x, g x = 0) :
    ∃ F : Fin n → ZMod 2,
      (∀ j, F ((finRotate n).symm j) = F j + g j) ∧ ∀ j, F (U.arc j) = F j + g j := by
  refine ⟨fun j => ∑ i ∈ Finset.Ioi j, g i, fun j => ?_, fun j => ?_⟩ <;> beta_reduce
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · rw [show (finRotate (m + 1)).symm 0 = Fin.last m from
        (Equiv.symm_apply_eq _).2 finRotate_last.symm, Fin.Ioi_zero_eq_map,
        show Finset.Ioi (Fin.last m) = ∅ from Finset.Ioi_eq_empty.2 (fun a _ => Fin.le_last a),
        Finset.sum_empty, Finset.sum_map]
      rw [Fin.sum_univ_succ] at hsum
      simpa [add_comm] using hsum.symm
    · rw [show (finRotate (m + 1)).symm i.succ = i.castSucc from
        (Equiv.symm_apply_eq _).2 (by simp [finRotate_apply, Fin.coeSucc_eq_succ])]
      rw [show Finset.Ioi i.castSucc = insert i.succ (Finset.Ioi i.succ) by
        ext a; simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
          Fin.val_castSucc]; omega]
      rw [Finset.sum_insert (by simp), add_comm]
  · have main : ∀ j, j < U.arc j →
        ∑ i ∈ Finset.Ioi (U.arc j), g i = ∑ i ∈ Finset.Ioi j, g i + g j := by
      intro j h
      have hbetween : ∑ i ∈ Finset.Ioo j (U.arc j), g i = 0 :=
        Finset.sum_involution (fun i _ => U.arc i)
          (fun i _ => by rw [hg]; exact CharTwo.add_self_eq_zero _)
          (fun i _ _ => U.arc_ne i)
          (fun i hi => by
            rw [Finset.mem_Ioo] at hi ⊢
            exact U.arc_lt_of_between hi.1 hi.2)
          fun i _ => U.arc_arc i
      have hsplit : Finset.Ioi j =
          insert (U.arc j) (Finset.Ioo j (U.arc j) ∪ Finset.Ioi (U.arc j)) := by
        ext a
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
        constructor
        · intro ha
          rcases lt_trichotomy a (U.arc j) with h' | h' | h'
          exacts [.inr (.inl ⟨ha, h'⟩), .inl h', .inr (.inr h')]
        · rintro (rfl | ⟨ha, -⟩ | ha)
          exacts [h, ha, h.trans ha]
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_union, hbetween, zero_add, hg]
      · rw [add_comm (g j), add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · exact Finset.disjoint_left.2 fun a ha hb =>
          (Finset.mem_Ioo.1 ha).2.not_gt (Finset.mem_Ioi.1 hb)
    rcases lt_or_gt_of_ne (U.arc_ne j) with h | h
    · have := main (U.arc j) (by rwa [U.arc_arc])
      rw [U.arc_arc, hg] at this
      rw [this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · exact main j h

/-- The end of the path from a point of the rim, when the holes are filled with smoothings. -/
def rimEnd (o : Fin l) : Fin l :=
  Sum.elim (fun a => a.2.elim0) id
    (D.pathPartner (holePairing_apply_apply S) (holePairing_ne S) (inr o))

theorem inr_rimEnd (o : Fin l) :
    (inr (D.rimEnd S o) : Remaining l fun _ : Fin d => Fin 0) =
      D.pathPartner (holePairing_apply_apply S) (holePairing_ne S) (inr o) := by
  unfold rimEnd
  rcases D.pathPartner (holePairing_apply_apply S) (holePairing_ne S) (inr o) with a | a
  · exact a.2.elim0
  · rfl

theorem rimEnd_rimEnd (o : Fin l) : D.rimEnd S (D.rimEnd S o) = o :=
  inr_injective (α := Σ _ : Fin d, Fin 0) <| by rw [inr_rimEnd, inr_rimEnd, pathPartner_pathPartner]

theorem rimEnd_ne (o : Fin l) : D.rimEnd S o ≠ o := fun h =>
  D.pathPartner_ne (holePairing_apply_apply S) (holePairing_ne S) (inr o)
    ((D.inr_rimEnd S o).symm.trans (congrArg inr h))

/-- The paths of a filled arc diagram do not cross. -/
theorem rimEnd_noncrossing (i j : Fin l) (h₁ : i < j) (h₂ : j < D.rimEnd S i) :
    ¬ D.rimEnd S i < D.rimEnd S j := by
  intro h₃
  set i' := D.rimEnd S i with hi'
  set j' := D.rimEnd S j
  let g : Remaining l (fun _ : Fin d => Fin 0) → ZMod 2 :=
    Sum.elim (fun a => a.2.elim0) fun o => if o = i ∨ o = i' then 1 else 0
  obtain ⟨F, -, hrot, hend⟩ := D.exists_faceFunction_pathPartner
    (holePairing_apply_apply S) (holePairing_ne S) (fun _ a => a) (fun _ _ => True)
    (fun _ _ _ => Finset.sum_eq_zero fun a _ => a.elim0)
    (fun m g' hg' _ hsum => by
      obtain ⟨F, hF, hF'⟩ := smoothing_exists_faceFunction (S m) (g := fun x => g' (inr x))
        (fun x => hg' (inr x)) hsum
      exact ⟨Sum.elim (fun a => a.elim0) F, fun a => a.elim0, hF,
        fun x => by rcases x with x | x; exacts [x.elim0, hF' x]⟩)
    (g := g) (by
      rintro (⟨_, a⟩ | o)
      · exact a.elim0
      · rw [← D.inr_rimEnd S o]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro (h | h)
          · exact .inr (by rw [hi', ← h, D.rimEnd_rimEnd])
          · exact .inl (by rw [← D.rimEnd_rimEnd S o, h, hi', D.rimEnd_rimEnd])
        · rintro (rfl | rfl)
          exacts [.inr rfl, .inl (by rw [hi', D.rimEnd_rimEnd])])
    (fun _ => trivial) (by
      simp only [g, Sum.elim_inr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_one]
      rw [show (Finset.univ.filter fun o => o = i ∨ o = i') = {i, i'} by ext; simp,
        Finset.card_pair (D.rimEnd_ne S i).symm]
      decide)
  have hjj : F (inr j') = F (inr j) := by
    have h := hend (inr j)
    rw [← D.inr_rimEnd S j] at h
    rw [h, show g (inr j) = 0 from if_neg (not_or.2 ⟨h₁.ne', h₂.ne⟩), add_zero]
  have hround : ∀ m : ℕ, (hm : (j : ℕ) + m < l) →
      F (inr ⟨j + m, hm⟩) = F (inr j) + if (i' : ℕ) ≤ j + m then 1 else 0 := by
    intro m
    induction m with
    | zero => intro hm; simp [show ¬ (i' : ℕ) ≤ j from Nat.not_le.2 h₂]
    | succ m ih =>
      intro hm
      have ht : (finRotate l).symm ⟨j + (m + 1), hm⟩ = ⟨j + m, by omega⟩ := by
        have : NeZero l := ⟨j.pos.ne'⟩
        refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        exact (Nat.mod_eq_of_lt (show j + m + 1 < l by omega)).symm
      have h := hrot ⟨j + (m + 1), hm⟩
      rw [ht, ih (by omega)] at h
      simp only [g, Sum.elim_inr, Fin.ext_iff] at h
      generalize F (inr ⟨j + (m + 1), hm⟩) = u at h ⊢
      generalize F (inr j) = w at h ⊢
      split_ifs at h ⊢ <;> first | omega | (revert h u w; decide)
  have h := hround (j' - j) (by omega)
  rw [if_pos (by omega), show (⟨j + (j' - j), _⟩ : Fin l) = j' from Fin.ext (by simp; omega),
    hjj] at h
  exact one_ne_zero (left_eq_add.1 h)

/-- The loops that the smoothings in the holes form with the arcs of the diagram. -/
def HoleLoop : Type :=
  {C // C ∈ D.loops (holePairing S)}

instance : DecidableEq (D.HoleLoop S) :=
  Subtype.instDecidableEq

instance : Fintype (D.HoleLoop S) :=
  FinsetCoe.fintype _

/-- An arc diagram applied to smoothings in its holes: the paths formed with the arcs of the
diagram pair the points of the rim, and the circles are those in the holes, the new loops and the
closed arcs of the diagram.



-/
abbrev fillSmoothing : Smoothing l where
  Circle := (Σ i, (S i).Circle) ⊕ (D.HoleLoop S ⊕ Fin D.numFreeCircles)
  matching :=
    { partner := Sum.elim Fin.elim0 fun o => inr (D.rimEnd S o)
      partner_involutive := by
        rintro (o | o)
        · exact o.elim0
        · simp [D.rimEnd_rimEnd]
      partner_ne := by
        rintro (o | o)
        · exact o.elim0
        · simp [D.rimEnd_ne]
      noncrossing := by
        rintro (i | i) (j | j)
        iterate 2 exact i.elim0
        · exact j.elim0
        simp only [PlanarMatching.boundaryPosition_inr, Sum.elim_inr]
        rintro ⟨h₁, h₂, h₃⟩
        refine D.rimEnd_noncrossing S (D.rimEnd S j) (D.rimEnd S i) ?_ ?_ ?_
        all_goals simp only [D.rimEnd_rimEnd, Fin.lt_def]; omega }

theorem fillSmoothing_arc (o : Fin l) : (D.fillSmoothing S).arc o = D.rimEnd S o :=
  rfl

/-- The labels from which a cobordism between two filled diagrams is glued: those of its boundary
and the vertical segments over the points on the holes. -/
abbrev FillLabel : Type :=
  Atom (D.fillSmoothing S) (D.fillSmoothing T) ⊕ Σ i, Fin (k i)

set_option synthInstance.maxSize 1024 in
instance : DecidableEq (Atom (D.fillSmoothing S) (D.fillSmoothing T)) :=
  inferInstance

instance : DecidableEq (D.FillLabel S T) :=
  inferInstance

set_option synthInstance.maxSize 1024 in
instance : Fintype (Atom (D.fillSmoothing S) (D.fillSmoothing T)) :=
  inferInstance

/-- The vertical segment over a marked point. -/
def pointLabel : Point k l → D.FillLabel S T :=
  Sum.elim inr fun o => inl (inr (inr o))

/-- The labels of a cobordism in a hole among those of the big disc. -/
def holeLabel (i : Fin d) : Atom (S i) (T i) → D.FillLabel S T :=
  Sum.elim (fun c => inl (inl (inl ⟨i, c⟩)))
    (Sum.elim (fun c => inl (inr (inl (inl ⟨i, c⟩)))) fun x => inr ⟨i, x⟩)

/-- The pieces that the diagram adds: a curtain over each arc, a cylinder over each closed arc,
and for each loop of either level a piece without degree binding its label to its points. -/
def joiningPieces : Multiset (ComponentData (D.FillLabel S T)) :=
  (Finset.univ.image fun x => ({x, D.arc x} : Finset (Point k l))).val.map
      (fun e => ⟨e.image (D.pointLabel S T), 0, 0⟩) +
    (Finset.univ : Finset (Fin D.numFreeCircles)).val.map
      (fun c => ⟨{inl (inl (inr (inr c))), inl (inr (inl (inr (inr c))))}, 0, 0⟩) +
    (Finset.univ : Finset (D.HoleLoop S)).val.map
      (fun C => ⟨insert (inl (inl (inr (inl C))))
        (({x | inr x ∈ C.1} : Finset (Point k l)).image (D.pointLabel S T)), 0, 0⟩) +
    (Finset.univ : Finset (D.HoleLoop T)).val.map
      (fun C => ⟨insert (inl (inr (inl (inr (inl C)))))
        (({x | inr x ∈ C.1} : Finset (Point k l)).image (D.pointLabel S T)), 0, 0⟩)

/-- The components of cobordisms in the holes, on the labels of the big disc. -/
def holePieces (F : ∀ i, Multiset (ComponentData (Atom (S i) (T i)))) :
    Multiset (ComponentData (D.FillLabel S T)) :=
  (Finset.univ : Finset (Fin d)).val.bind fun i =>
    (F i).map (ComponentData.map (D.holeLabel S T i))

/-- The components obtained by gluing cobordisms in the holes to what the diagram adds. -/
def fillComponents (F : ∀ i, Multiset (ComponentData (Atom (S i) (T i)))) :
    Multiset (ComponentData (Atom (D.fillSmoothing S) (D.fillSmoothing T))) :=
  (amalgamate (D.holePieces S T F + D.joiningPieces S T)).map (ComponentData.comap inl)

end Canon.ArcCode
