/-
Tests for the parallels of virtual tangle diagrams.
-/
import Canon.Diagram.Cable.Sanity
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.PlanarSubst
import Canon.Lemmas.Links3.VirtualTangle.Cable
import Canon.Published3.VirtualTangle.Cable

/-!
# Tests for the parallels of virtual tangle diagrams

* The `N`-parallel of a link diagram in the plane is its blackboard cable `Diagram.PD.cable`.
* The `N`-parallel has `N * N` crossings for every crossing of the diagram and `N` circles for every
  circle without crossings, and it is planar if the diagram is.  The `1`-parallel of a diagram with
  two ends is the diagram itself.
* Example: the strands of the `2`-parallel of a long trefoil knot run side by side from one end to
  the other.
-/

namespace Published3.VirtualTangleDiagram.CableSanity

open BarNatan

/-! ### Closed diagrams in the plane -/

/-- The virtual tangle diagram of a link diagram in the plane. -/
def ofPD (k : ℕ) (hk : k = 0) (D : Diagram.PD) : VirtualTangleDiagram k where
  numCrossings := D.numCrossings
  arcs :=
    { pair := Sum.map id fun x => ⟨(D.edge (x.1, x.2)).1, (D.edge (x.1, x.2)).2⟩
      pair_pair := by
        rintro (q | ⟨c, p⟩)
        · rfl
        · exact congrArg (fun d : D.Dart => (Sum.inr ⟨d.1, d.2⟩ : ArcEnd D.Crossing (fun _ => 4) k))
            (D.edge_edge (c, p))
      pair_ne := by
        subst hk
        rintro (q | ⟨c, p⟩) h
        · exact q.elim0
        · obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr_injective h)
          exact D.edge_ne (c, p) (Prod.ext h1 (eq_of_heq h2))
      loops := D.loops }
  oddOver c := D.isOver (c, 1)

section Closed

variable (D : Diagram.PD) {N : ℕ}

/-- The outermost darts of the grids of the two cables correspond. -/
theorem cableEntry_eq (c : D.Crossing) (s : Fin 4) (p : Fin N) :
    D.cableEntry (fun _ => N) (c, s) p =
      ((c, ((sideCrossing s p).2 : ℕ), ((sideCrossing s p).1 : ℕ)), s) := by
  fin_cases s
  · rfl
  · rfl
  · refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    change N - 1 - p = N - (p + 1)
    omega
  · refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    change N - 1 - p = N - (p + 1)
    omega

/-- The arcs of the two cables correspond. -/
theorem exists_pair_gridDart (c : D.Crossing) (a b : Fin N) (d : Fin 4) :
    ∃ (c' : D.Crossing) (a' b' : Fin N) (d' : Fin 4),
      ((ofPD 0 rfl D).cable N).arcs.pair ((ofPD 0 rfl D).gridDart c a b d) =
        (ofPD 0 rfl D).gridDart c' a' b' d' ∧
      D.cableEdge (fun _ => N) ((c, (b : ℕ), (a : ℕ)), d) = ((c', (b' : ℕ), (a' : ℕ)), d') := by
  have hN := a.pos
  have hin (x : D.Dart) : D.InCable (fun _ => N) x.1 := ⟨hN, hN⟩
  have hnext (x : D.Dart) : D.nextInCable (fun _ => N) x = D.edge x := by
    obtain ⟨n, hn⟩ : ∃ n, 4 * D.numCrossings = n + 1 :=
      ⟨4 * D.numCrossings - 1, by have := x.1.pos; omega⟩
    rw [Diagram.PD.nextInCable, hn]
    exact if_pos (hin (D.edge x))
  have hside (s : Fin 4) (p : Fin N) (h : sideCrossing s p = (a, b)) (hd : d = s) :
      ∃ (c' : D.Crossing) (a' b' : Fin N) (d' : Fin 4),
      ((ofPD 0 rfl D).cable N).arcs.pair ((ofPD 0 rfl D).gridDart c a b d) =
        (ofPD 0 rfl D).gridDart c' a' b' d' ∧
      D.cableEdge (fun _ => N) ((c, (b : ℕ), (a : ℕ)), d) = ((c', (b' : ℕ), (a' : ℕ)), d') := by
    subst hd
    refine ⟨(D.edge (c, d)).1, (sideCrossing (D.edge (c, d)).2 p.rev).1,
      (sideCrossing (D.edge (c, d)).2 p.rev).2, (D.edge (c, d)).2, ?_, ?_⟩
    · have h1 := congrArg (fun x => (ofPD 0 rfl D).gridDart c x.1 x.2 d) h
      exact (congrArg ((ofPD 0 rfl D).cable N).arcs.pair h1.symm).trans
        ((ofPD 0 rfl D).cable_pair_bandEnd (Sum.inr ⟨c, d⟩) p)
    · have h1 := cableEntry_eq D c d p
      rw [h] at h1
      refine (congrArg (D.cableEdge fun _ => N) h1.symm).trans ?_
      rw [D.cableEdge_cableEntry _ _ _ (hin (c, d)) p.isLt, Diagram.PD.cableExit, hnext]
      refine Eq.trans ?_ (cableEntry_eq D (D.edge (c, d)).1 (D.edge (c, d)).2 p.rev)
      refine congrArg (D.cableEntry (fun _ => N) (D.edge (c, d))) ?_
      change N - 1 - p = N - (p + 1)
      omega
  have ha := a.isLt
  have hb := b.isLt
  have hinner {a' b' : Fin N} {d' : Fin 4} (h : gridPairHole a b d = gridHole a' b' d')
      (h' : D.cableEdge (fun _ => N) ((c, (b : ℕ), (a : ℕ)), d) = ((c, (b' : ℕ), (a' : ℕ)), d')) :
      ∃ (c' : D.Crossing) (a' b' : Fin N) (d' : Fin 4),
      ((ofPD 0 rfl D).cable N).arcs.pair ((ofPD 0 rfl D).gridDart c a b d) =
        (ofPD 0 rfl D).gridDart c' a' b' d' ∧
      D.cableEdge (fun _ => N) ((c, (b : ℕ), (a : ℕ)), d) = ((c', (b' : ℕ), (a' : ℕ)), d') :=
    ⟨c, a', b', d', (ofPD 0 rfl D).cable_pair_gridDart c h, h'⟩
  fin_cases d
  · by_cases h : 0 < (b : ℕ)
    · exact hinner (dif_pos h) (if_pos h)
    · exact hside 0 a (Prod.ext rfl (Fin.ext (by change 0 = (b : ℕ); omega))) rfl
  · by_cases h : (a : ℕ) + 1 < N
    · exact hinner (dif_pos h) (if_pos h)
    · exact hside 1 b (Prod.ext (Fin.ext (by change N - (0 + 1) = (a : ℕ); omega)) rfl) rfl
  · by_cases h : (b : ℕ) + 1 < N
    · exact hinner (dif_pos h) (if_pos h)
    · exact hside 2 a.rev (Prod.ext (Fin.rev_rev a)
        (Fin.ext (by change N - (0 + 1) = (b : ℕ); omega))) rfl
  · by_cases h : 0 < (a : ℕ)
    · exact hinner (dif_pos h) (if_pos h)
    · exact hside 3 b.rev (Prod.ext (Fin.ext (by change 0 = (a : ℕ); omega)) (Fin.rev_rev b)) rfl

/-- **The parallels of a closed diagram in the plane** are its blackboard cables. -/
theorem isIso_cable_ofPD (N : ℕ) : ((ofPD 0 rfl D).cable N).IsIso
    (ofPD (0 * N) (Nat.zero_mul N) (D.cable fun _ => N)) := by
  let κ (c : D.Crossing) (x : Fin N × Fin N) : Fin (∑ _ : D.Crossing, N * N) :=
    finSigmaFinEquiv (n := fun _ => N * N) ⟨c, finProdFinEquiv x⟩
  have hκ (c : D.Crossing) (x : Fin N × Fin N) :
      D.cableTriple (fun _ => N) (κ c x) = (c, (x.1 : ℕ), (x.2 : ℕ)) := by
    have h1 : D.cableCode (fun _ => N) (κ c x) = ⟨c, x⟩ :=
      (D.cableCode fun _ => N).apply_symm_apply ⟨c, x⟩
    exact congrArg (fun y : Σ _ : D.Crossing, Fin N × Fin N => (y.1, (y.2.1 : ℕ), (y.2.2 : ℕ))) h1
  have harc (c c' : D.Crossing) (a b a' b' : Fin N) (d d' : Fin 4) (h : D.cableEdge (fun _ => N)
      ((c, (b : ℕ), (a : ℕ)), d) = ((c', (b' : ℕ), (a' : ℕ)), d')) :
      D.cableArc (fun _ => N) (κ c (b, a), d) = (κ c' (b', a'), d') := by
    have h3 : D.cableEdge (fun _ => N) (D.cableTriple (fun _ => N) (κ c (b, a)), d) =
        (D.cableTriple (fun _ => N) (κ c' (b', a')), d') := by
      rw [hκ, hκ]
      exact h
    have h4 : D.cableLabel (fun _ => N) (κ c (b, a))
        (D.cableEdge (fun _ => N) (D.cableTriple (fun _ => N) (κ c (b, a)), d)).1 =
          κ c' (b', a') := by
      rw [h3]
      exact D.cableLabel_cableTriple _ _ _
    have h5 := congrArg Prod.snd h3
    exact Prod.ext h4 h5
  let e : Fin (∑ _ : D.Crossing, N * N) ≃ Fin (∑ _ : D.Crossing, N * N) :=
    finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight fun _ => finProdFinEquiv.symm.trans
      ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSigmaFinEquiv)
  have he (c : D.Crossing) (x : Fin N × Fin N) : e (κ c x) = κ c x.swap := by
    simp [e, κ]
  have hr (c : D.Crossing) (a b : Fin N) (d : Fin 4) :
      TangleDiagram.relabel e (fun _ => 0) ((ofPD 0 rfl D).gridDart c a b d) =
        Sum.inr ⟨κ c (b, a), d⟩ := by
    refine (congrArg (fun y => (Sum.inr ⟨y, d + 0⟩ : ArcEnd (Fin (∑ _ : D.Crossing, N * N))
      (fun _ => 4) (0 * N))) (he c (a, b))).trans ?_
    rw [add_zero]
    rfl
  have hall {P : ArcEnd (Fin (∑ _ : D.Crossing, N * N)) (fun _ => 4) (0 * N) → Prop}
      (h : ∀ (c : D.Crossing) a b d, P ((ofPD 0 rfl D).gridDart c a b d)) (x) : P x := by
    rcases x with q | ⟨y, d⟩
    · exact (Fin.cast (Nat.zero_mul N) q).elim0
    · obtain ⟨⟨c, z⟩, rfl⟩ := (finSigmaFinEquiv (n := fun _ : D.Crossing => N * N)).surjective y
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective z
      exact h c a b d
  refine ⟨?_, e, fun _ => 0, hall fun c a b d => ?_, fun y => ?_⟩
  · refine ((ofPD 0 rfl D).cable_loops N).trans ?_
    rcases N.eq_zero_or_pos with rfl | hN
    · exact (Nat.zero_mul _).trans (Diagram.PD.CableSanity.cable_zero D).2.symm
    · exact (Diagram.PD.CableSanity.loops_cable_const D hN).symm
  · obtain ⟨c', a', b', d', h1, h2⟩ := exists_pair_gridDart D c a b d
    exact ((congrArg (ofPD (0 * N) (Nat.zero_mul N) (D.cable fun _ => N)).arcs.pair
      (hr c a b d)).trans (congrArg (fun z : Fin (∑ _ : D.Crossing, N * N) × ZMod 4 =>
        (Sum.inr ⟨z.1, z.2⟩ : ArcEnd (Fin (∑ _ : D.Crossing, N * N)) (fun _ => 4) (0 * N)))
          (harc c c' a b a' b' d d' h2))).trans
      ((congrArg (TangleDiagram.relabel e fun _ => 0) h1).trans (hr c' a' b' d')).symm
  · obtain ⟨⟨c, z⟩, rfl⟩ := (finSigmaFinEquiv (n := fun _ : D.Crossing => N * N)).surjective y
    obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective z
    have h1 : D.isOver ((D.cableTriple (fun _ => N) (e (κ c x))).1, 1) = D.isOver (c, 1) := by
      rw [he, hκ]
    have h2 : ((ofPD 0 rfl D).cable N).oddOver (κ c x) = D.isOver (c, 1) :=
      congrArg (fun y : Σ _ : D.Crossing, Fin (N * N) => D.isOver (y.1, 1))
        (finSigmaFinEquiv.symm_apply_apply _)
    exact h1.trans (h2.symm.trans (Bool.bne_false _).symm)

end Closed

/-! ### Properties -/

/-- The `N`-parallel has `N * N` crossings for every crossing of the diagram. -/
theorem numCrossings_cable {k : ℕ} (D : VirtualTangleDiagram k) (N : ℕ) :
    (D.cable N).numCrossings = D.numCrossings * (N * N) := by
  change ∑ _ : Fin D.numCrossings, N * N = _
  simp

/-- A circle without crossings becomes `N` circles. -/
theorem loops_cable {k : ℕ} (D : VirtualTangleDiagram k) (N : ℕ) :
    (D.cable N).arcs.loops = N * D.arcs.loops := D.cable_loops N

/-- The parallels of a diagram that can be drawn without virtual crossings can be drawn so, too. -/
theorem isDrawable_cable {k : ℕ} (D : VirtualTangleDiagram k) (N : ℕ) (h : D.arcs.IsDrawable) :
    (D.cable N).arcs.IsDrawable :=
  ((ArcDiagram.isDrawable_cable (fun _ => rfl) h).subst fun _ =>
    (isDrawable_gridArcs N).reindex _).reindex _

/-- The `1`-parallel of a diagram with two ends is the diagram itself. -/
theorem isIso_cable_one (D : VirtualTangleDiagram 2) : (D.cable 1).IsIso D := by
  let e : Fin (∑ _ : Fin D.numCrossings, 1 * 1) ≃ Fin D.numCrossings :=
    finSigmaFinEquiv.symm.trans
      (@Equiv.sigmaUnique _ (fun _ => Fin (1 * 1)) fun _ => inferInstanceAs (Unique (Fin 1)))
  let r : ArcEnd (Fin (∑ _ : Fin D.numCrossings, 1 * 1)) (fun _ => 4) 2 →
    ArcEnd (Fin D.numCrossings) (fun _ => 4) 2 := TangleDiagram.relabel e fun _ => 0
  have hr (x : ArcEnd (Fin D.numCrossings) (fun _ => 4) 2) : r (D.bandEnd x (0 : Fin 1)) = x := by
    rcases x with q | ⟨c, s⟩
    · exact congrArg Sum.inl (Fin.ext (by simp [finProdFinEquiv]))
    · refine (congrArg (fun y : Σ _ : Fin D.numCrossings, Fin (1 * 1) =>
        (Sum.inr ⟨y.1, s + 0⟩ : ArcEnd (Fin D.numCrossings) (fun _ => 4) 2))
        (finSigmaFinEquiv.symm_apply_apply _)).trans ?_
      rw [add_zero]
  have hb (y : ArcEnd (Fin (∑ _ : Fin D.numCrossings, 1 * 1)) (fun _ => 4) 2) :
      D.bandEnd (r y) (0 : Fin 1) = y :=
    (TangleDiagram.relabelEquiv (k := 2) e fun _ => 0).injective (hr (r y))
  refine ⟨(D.cable_loops 1).trans (Nat.one_mul _), e, fun _ => 0, fun y => ?_, fun c => ?_⟩
  · have h := (congrArg (D.cable 1).arcs.pair (hb y)).symm.trans
      (D.cable_pair_bandEnd (r y) (0 : Fin 1))
    exact (hr _).symm.trans (congrArg r h).symm
  · exact (Bool.bne_false _).symm

/-- The strands of the `2`-parallel of the long trefoil knot run side by side: the ends `0` and `1`,
which replace one end of the knot, are joined to the ends `3` and `2`, which replace the other. -/
theorem skeleton_cable_trefoil : (VirtualTangleDiagram.cable ⟨3, TangleDiagram.tableArcs 2 3
      ![2, 9, 0, 8, 11, 10, 13, 12, 3, 1, 5, 4, 7, 6] (by decide) (by decide), fun _ => true⟩
      2).skeleton.outerPair = ![3, 2, 1, 0] := by
  decide +kernel

end Published3.VirtualTangleDiagram.CableSanity
