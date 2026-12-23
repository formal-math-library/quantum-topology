import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra

namespace ChordDiagramAlgebraPathGraph

def ofSix (l : List ℕ) (h1 : ∀ i < 6, l.getD (l.getD i i) (l.getD i i) = i)
    (h2 : ∀ i < 6, l.getD i i ≠ i) (hl : l.length = 6) : LinearChordDiagram where
  degree := 3
  pair i := l.getD i i
  pair_pair i := by
    by_cases hi : i < 6
    · exact h1 i hi
    · have h : l.getD i i = i := List.getD_eq_default _ _ (by omega)
      rw [h, h]
  pair_eq_self i := by
    by_cases hi : i < 6
    · exact ⟨fun h => absurd h (h2 i hi), fun h => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => List.getD_eq_default _ _ (by omega)⟩

def D₀ : LinearChordDiagram := ofSix [2, 4, 0, 5, 1, 3] (by decide) (by decide) rfl

def D₁ : LinearChordDiagram := ofSix [3, 5, 4, 0, 2, 1] (by decide) (by decide) rfl

def D₂ : LinearChordDiagram := ofSix [4, 3, 5, 1, 0, 2] (by decide) (by decide) rfl

theorem isRotation_D₀_D₁ : D₀.IsCutShift D₁ := ⟨rfl, by decide⟩

theorem isRotation_D₁_D₂ : D₁.IsCutShift D₂ := ⟨rfl, by decide⟩

theorem vert₀ (v : {i // i < D₀.pair i}) : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 3 := by
  obtain ⟨i, hi⟩ := v
  have h6 : i < 6 := by
    by_contra h
    have : D₀.pair i = i := (D₀.pair_eq_self i).2 (by show 2 * 3 ≤ i; omega)
    omega
  show i = 0 ∨ i = 1 ∨ i = 3
  interval_cases i <;> first | decide | exact absurd hi (by decide)

theorem vert₁ (v : {i // i < D₁.pair i}) : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by
  obtain ⟨i, hi⟩ := v
  have h6 : i < 6 := by
    by_contra h
    have : D₁.pair i = i := (D₁.pair_eq_self i).2 (by show 2 * 3 ≤ i; omega)
    omega
  show i = 0 ∨ i = 1 ∨ i = 2
  interval_cases i <;> first | decide | exact absurd hi (by decide)

theorem zero_lt_pair₀ : 0 < D₀.pair 0 := by decide

theorem one_lt_pair₀ : 1 < D₀.pair 1 := by decide

theorem three_lt_pair₀ : 3 < D₀.pair 3 := by decide

theorem adj₀₁ : D₀.intersectionGraph.Adj ⟨0, zero_lt_pair₀⟩ ⟨1, one_lt_pair₀⟩ :=
  Or.inl ⟨by decide, by decide, by decide⟩

theorem adj₁₃ : D₀.intersectionGraph.Adj ⟨1, one_lt_pair₀⟩ ⟨3, three_lt_pair₀⟩ :=
  Or.inl ⟨by decide, by decide, by decide⟩

theorem not_adj₀₃ : ¬ D₀.intersectionGraph.Adj ⟨0, zero_lt_pair₀⟩ ⟨3, three_lt_pair₀⟩ := by
  show ¬ (0 < 3 ∧ 3 < D₀.pair 0 ∧ D₀.pair 0 < D₀.pair 3 ∨
    3 < 0 ∧ 0 < D₀.pair 3 ∧ D₀.pair 3 < D₀.pair 0)
  decide

theorem D₀_ne_D₁_and_iso :
    D₀ ≠ D₁ ∧ Nonempty (D₀.intersectionGraph ≃g D₁.intersectionGraph) := by
  refine ⟨fun h => absurd (congrArg (fun D => D.pair 0) h) (by decide), ⟨?_⟩⟩
  exact
    { toFun := fun v => ⟨[1, 0, 0, 2].getD v.1 v.1, by
        rcases vert₀ v with h | h | h <;> rw [h] <;> decide⟩
      invFun := fun v => ⟨[1, 0, 3].getD v.1 v.1, by
        rcases vert₁ v with h | h | h <;> rw [h] <;> decide⟩
      left_inv := fun v => Subtype.ext (by
        dsimp only
        rcases vert₀ v with h | h | h <;> rw [h] <;> rfl)
      right_inv := fun v => Subtype.ext (by
        dsimp only
        rcases vert₁ v with h | h | h <;> rw [h] <;> rfl)
      map_rel_iff' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rcases vert₀ ⟨a, ha⟩ with h | h | h <;> rcases vert₀ ⟨b, hb⟩ with h' | h' | h' <;>
        · simp only at h h'
          subst h h'
          simp only [LinearChordDiagram.intersectionGraph, Equiv.coe_fn_mk]
          decide }

theorem mk_D₀_eq_mk_D₁ (R : Type*) [CommRing R] :
    ReducedChordDiagramAlgebra.mk R D₀ = ReducedChordDiagramAlgebra.mk R D₁ := by
  rw [ReducedChordDiagramAlgebra.mk, ReducedChordDiagramAlgebra.mk,
    RingQuot.mkAlgHom_rel R (LinearChordDiagram.reducedRel.rotate isRotation_D₀_D₁)]

theorem mk_D₀_eq_mk_D₂ (R : Type*) [CommRing R] :
    ReducedChordDiagramAlgebra.mk R D₀ = ReducedChordDiagramAlgebra.mk R D₂ := by
  rw [mk_D₀_eq_mk_D₁, ReducedChordDiagramAlgebra.mk, ReducedChordDiagramAlgebra.mk,
    RingQuot.mkAlgHom_rel R (LinearChordDiagram.reducedRel.rotate isRotation_D₁_D₂)]

theorem eq_of_chords (E F : LinearChordDiagram) (hE : E.degree = 3) (hF : F.degree = 3)
    (a b c : ℕ) (ha : E.pair a = F.pair a) (hb : E.pair b = F.pair b) (hc : E.pair c = F.pair c)
    (hcov : ∀ i < 6, i = a ∨ i = b ∨ i = c ∨ i = F.pair a ∨ i = F.pair b ∨ i = F.pair c) :
    E = F := by
  refine LinearChordDiagram.ext (hE.trans hF.symm) (funext fun i => ?_)
  by_cases hi : i < 6
  · rcases hcov i hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · rw [F.pair_pair, ← ha, E.pair_pair]
    · rw [F.pair_pair, ← hb, E.pair_pair]
    · rw [F.pair_pair, ← hc, E.pair_pair]
  · rw [(E.pair_eq_self i).2 (by omega), (F.pair_eq_self i).2 (by omega)]

theorem pathGraph_degree (n x y z x' y' z' : ℕ) (hx : x < x') (hy : y < y') (hz : z < z')
    (hb : x' < 2 * n ∧ y' < 2 * n ∧ z' < 2 * n)
    (h01 : x < y ∧ y < x' ∧ x' < y' ∨ y < x ∧ x < y' ∧ y' < x')
    (h13 : y < z ∧ z < y' ∧ y' < z' ∨ z < y ∧ y < z' ∧ z' < y')
    (hxz : x ≠ z) (hxz' : x' ≠ z')
    (hpt : ∀ i, i < 2 * n → i = x ∨ i = y ∨ i = z ∨ i = x' ∨ i = y' ∨ i = z') : n = 3 := by
  have p0 := hpt 0
  have p1 := hpt 1
  have p2 := hpt 2
  have p3 := hpt 3
  have p4 := hpt 4
  have p5 := hpt 5
  have p6 := hpt 6
  omega

theorem pathGraph_chords_ll (x y z x' y' z' : ℕ) (_hx : x < x') (hy : y < y') (hz : z < z')
    (hb : x' < 2 * 3 ∧ y' < 2 * 3 ∧ z' < 2 * 3)
    (h01 : x < y ∧ y < x' ∧ x' < y') (h13 : y < z ∧ z < y' ∧ y' < z')
    (h03 : ¬ (x < z ∧ z < x' ∧ x' < z' ∨ z < x ∧ x < z' ∧ z' < x'))
    (hxz : x ≠ z) (hxz' : x' ≠ z')
    (hpt : ∀ i, i < 2 * 3 → i = x ∨ i = y ∨ i = z ∨ i = x' ∨ i = y' ∨ i = z') :
    x = 0 ∧ y = 1 ∧ z = 3 ∧ x' = 2 ∧ y' = 4 ∧ z' = 5 := by
  have p0 := hpt 0 (by omega)
  have p1 := hpt 1 (by omega)
  have p2 := hpt 2 (by omega)
  have p3 := hpt 3 (by omega)
  have p4 := hpt 4 (by omega)
  have p5 := hpt 5 (by omega)
  have hc : x' < z := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem pathGraph_chords_lr (x y z x' y' z' : ℕ) (hx : x < x') (hy : y < y') (hz : z < z')
    (hb : x' < 2 * 3 ∧ y' < 2 * 3 ∧ z' < 2 * 3)
    (h01 : x < y ∧ y < x' ∧ x' < y') (h13 : z < y ∧ y < z' ∧ z' < y')
    (h03 : ¬ (x < z ∧ z < x' ∧ x' < z' ∨ z < x ∧ x < z' ∧ z' < x'))
    (hxz : x ≠ z) (hxz' : x' ≠ z')
    (hpt : ∀ i, i < 2 * 3 → i = x ∨ i = y ∨ i = z ∨ i = x' ∨ i = y' ∨ i = z') :
    (x = 0 ∧ y = 2 ∧ z = 1 ∧ x' = 4 ∧ y' = 5 ∧ z' = 3) ∨
    (x = 1 ∧ y = 2 ∧ z = 0 ∧ x' = 3 ∧ y' = 5 ∧ z' = 4) := by
  have p0 := hpt 0 (by omega)
  have p1 := hpt 1 (by omega)
  have p2 := hpt 2 (by omega)
  have p3 := hpt 3 (by omega)
  have p4 := hpt 4 (by omega)
  have p5 := hpt 5 (by omega)
  rcases Nat.lt_or_gt_of_ne hxz with hc | hc
  · have hc' : z' < x' := by omega
    exact Or.inl (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  · have hc' : x' < z' := by omega
    exact Or.inr (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

theorem pathGraph_chords_rl (x y z x' y' z' : ℕ) (hx : x < x') (_hy : y < y') (hz : z < z')
    (hb : x' < 2 * 3 ∧ y' < 2 * 3 ∧ z' < 2 * 3)
    (h01 : y < x ∧ x < y' ∧ y' < x') (h13 : y < z ∧ z < y' ∧ y' < z')
    (h03 : ¬ (x < z ∧ z < x' ∧ x' < z' ∨ z < x ∧ x < z' ∧ z' < x'))
    (hxz : x ≠ z) (hxz' : x' ≠ z')
    (hpt : ∀ i, i < 2 * 3 → i = x ∨ i = y ∨ i = z ∨ i = x' ∨ i = y' ∨ i = z') :
    (x = 1 ∧ y = 0 ∧ z = 2 ∧ x' = 5 ∧ y' = 3 ∧ z' = 4) ∨
    (x = 2 ∧ y = 0 ∧ z = 1 ∧ x' = 4 ∧ y' = 3 ∧ z' = 5) := by
  have p0 := hpt 0 (by omega)
  have p1 := hpt 1 (by omega)
  have p2 := hpt 2 (by omega)
  have p3 := hpt 3 (by omega)
  have p4 := hpt 4 (by omega)
  have p5 := hpt 5 (by omega)
  rcases Nat.lt_or_gt_of_ne hxz with hc | hc
  · have hc' : z' < x' := by omega
    exact Or.inl (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  · have hc' : x' < z' := by omega
    exact Or.inr (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

theorem pathGraph_chords_rr (x y z x' y' z' : ℕ) (hx : x < x') (hy : y < y') (hz : z < z')
    (hb : x' < 2 * 3 ∧ y' < 2 * 3 ∧ z' < 2 * 3)
    (h01 : y < x ∧ x < y' ∧ y' < x') (h13 : z < y ∧ y < z' ∧ z' < y')
    (h03 : ¬ (x < z ∧ z < x' ∧ x' < z' ∨ z < x ∧ x < z' ∧ z' < x'))
    (hxz : x ≠ z) (hxz' : x' ≠ z')
    (hpt : ∀ i, i < 2 * 3 → i = x ∨ i = y ∨ i = z ∨ i = x' ∨ i = y' ∨ i = z') :
    x = 3 ∧ y = 1 ∧ z = 0 ∧ x' = 5 ∧ y' = 4 ∧ z' = 2 := by
  have p0 := hpt 0 (by omega)
  have p1 := hpt 1 (by omega)
  have p2 := hpt 2 (by omega)
  have p3 := hpt 3 (by omega)
  have p4 := hpt 4 (by omega)
  have p5 := hpt 5 (by omega)
  have hc : z' < x := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem pathGraph_chords (x y z x' y' z' : ℕ) (hx : x < x') (hy : y < y') (hz : z < z')
    (hb : x' < 2 * 3 ∧ y' < 2 * 3 ∧ z' < 2 * 3)
    (h01 : x < y ∧ y < x' ∧ x' < y' ∨ y < x ∧ x < y' ∧ y' < x')
    (h13 : y < z ∧ z < y' ∧ y' < z' ∨ z < y ∧ y < z' ∧ z' < y')
    (h03 : ¬ (x < z ∧ z < x' ∧ x' < z' ∨ z < x ∧ x < z' ∧ z' < x'))
    (hxz : x ≠ z) (hxz' : x' ≠ z')
    (hpt : ∀ i, i < 2 * 3 → i = x ∨ i = y ∨ i = z ∨ i = x' ∨ i = y' ∨ i = z') :
    (x = 0 ∧ y = 1 ∧ z = 3 ∧ x' = 2 ∧ y' = 4 ∧ z' = 5) ∨
    (x = 3 ∧ y = 1 ∧ z = 0 ∧ x' = 5 ∧ y' = 4 ∧ z' = 2) ∨
    (x = 1 ∧ y = 0 ∧ z = 2 ∧ x' = 5 ∧ y' = 3 ∧ z' = 4) ∨
    (x = 2 ∧ y = 0 ∧ z = 1 ∧ x' = 4 ∧ y' = 3 ∧ z' = 5) ∨
    (x = 0 ∧ y = 2 ∧ z = 1 ∧ x' = 4 ∧ y' = 5 ∧ z' = 3) ∨
    (x = 1 ∧ y = 2 ∧ z = 0 ∧ x' = 3 ∧ y' = 5 ∧ z' = 4) := by
  rcases h01 with h01 | h01 <;> rcases h13 with h13 | h13
  · exact Or.inl (pathGraph_chords_ll x y z x' y' z' hx hy hz hb h01 h13 h03 hxz hxz' hpt)
  · rcases pathGraph_chords_lr x y z x' y' z' hx hy hz hb h01 h13 h03 hxz hxz' hpt with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rcases pathGraph_chords_rl x y z x' y' z' hx hy hz hb h01 h13 h03 hxz hxz' hpt with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl
      (pathGraph_chords_rr x y z x' y' z' hx hy hz hb h01 h13 h03 hxz hxz' hpt))

theorem mk_D₀_mem_intersectionDetermined (R : Type*) [CommRing R] :
    ReducedChordDiagramAlgebra.mk R D₀ ∈ ReducedChordDiagramAlgebra.intersectionDetermined R := by
  refine Submodule.subset_span ⟨_, rfl, fun E ⟨f⟩ => ?_⟩
  have h01 := f.map_adj_iff.2 adj₀₁
  have h13 := f.map_adj_iff.2 adj₁₃
  have h03 : ¬ E.intersectionGraph.Adj (f ⟨0, by decide⟩) (f ⟨3, by decide⟩) :=
    fun h => not_adj₀₃ (f.map_adj_iff.1 h)
  have hxz : (f ⟨0, by decide⟩).1 ≠ (f ⟨3, by decide⟩).1 := fun h =>
    absurd (congrArg Subtype.val (f.injective (Subtype.ext h))) (by decide)
  have hall : ∀ v, v = f ⟨0, by decide⟩ ∨ v = f ⟨1, by decide⟩ ∨ v = f ⟨3, by decide⟩ := by
    intro v
    rw [← f.apply_symm_apply v]
    rcases vert₀ (f.symm v) with h | h | h
    · exact Or.inl (congrArg f (Subtype.ext h))
    · exact Or.inr (Or.inl (congrArg f (Subtype.ext h)))
    · exact Or.inr (Or.inr (congrArg f (Subtype.ext h)))
  have v0 : 0 < D₀.pair 0 := by decide
  have v1 : 1 < D₀.pair 1 := by decide
  have v3 : 3 < D₀.pair 3 := by decide
  generalize f ⟨0, v0⟩ = a, f ⟨1, v1⟩ = b, f ⟨3, v3⟩ = c at h01 h13 h03 hxz hall
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  obtain ⟨z, hz⟩ := c
  simp only [LinearChordDiagram.intersectionGraph] at h01 h13 h03 hxz
  have hlt : ∀ i, E.pair i ≠ i → i < 2 * E.degree := fun i h => by
    by_contra h'; exact h ((E.pair_eq_self i).2 (by omega))
  have hpt : ∀ i, i < 2 * E.degree →
      i = x ∨ i = y ∨ i = z ∨ i = E.pair x ∨ i = E.pair y ∨ i = E.pair z := by
    intro i hi
    have hne : E.pair i ≠ i := fun h => by have := (E.pair_eq_self i).1 h; omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rcases hall ⟨E.pair i, by rw [E.pair_pair]; exact h⟩ with h' | h' | h' <;>
        have := congrArg (fun v => E.pair v.1) h' <;> simp only [E.pair_pair] at this <;> omega
    · rcases hall ⟨i, h⟩ with h' | h' | h' <;> have := congrArg Subtype.val h' <;>
        simp at this <;> omega
  have pxz : E.pair x ≠ E.pair z := fun h =>
    hxz (by rw [← E.pair_pair x, h, E.pair_pair])
  have hb : E.pair x < 2 * E.degree ∧ E.pair y < 2 * E.degree ∧ E.pair z < 2 * E.degree :=
    ⟨hlt _ (by rw [E.pair_pair]; omega), hlt _ (by rw [E.pair_pair]; omega),
      hlt _ (by rw [E.pair_pair]; omega)⟩
  have hd : E.degree = 3 := pathGraph_degree _ x y z _ _ _ hx hy hz hb h01 h13 hxz pxz hpt
  rw [hd] at hb hpt
  have key := pathGraph_chords x y z _ _ _ hx hy hz hb h01 h13 h03 hxz pxz hpt
  have hE : E = D₀ ∨ E = D₁ ∨ E = D₂ := by
    rcases key with ⟨rfl, rfl, rfl, ex, ey, ez⟩ | ⟨rfl, rfl, rfl, ex, ey, ez⟩ |
      ⟨rfl, rfl, rfl, ex, ey, ez⟩ | ⟨rfl, rfl, rfl, ex, ey, ez⟩ |
      ⟨rfl, rfl, rfl, ex, ey, ez⟩ | ⟨rfl, rfl, rfl, ex, ey, ez⟩
    · exact Or.inl (eq_of_chords _ _ hd rfl _ _ _ (by rw [ex]; rfl) (by rw [ey]; rfl)
        (by rw [ez]; rfl) (by decide))
    · exact Or.inl (eq_of_chords _ _ hd rfl _ _ _ (by rw [ex]; rfl) (by rw [ey]; rfl)
        (by rw [ez]; rfl) (by decide))
    · exact Or.inr (Or.inl (eq_of_chords _ _ hd rfl _ _ _ (by rw [ex]; rfl) (by rw [ey]; rfl)
        (by rw [ez]; rfl) (by decide)))
    · exact Or.inr (Or.inl (eq_of_chords _ _ hd rfl _ _ _ (by rw [ex]; rfl) (by rw [ey]; rfl)
        (by rw [ez]; rfl) (by decide)))
    · exact Or.inr (Or.inr (eq_of_chords _ _ hd rfl _ _ _ (by rw [ex]; rfl) (by rw [ey]; rfl)
        (by rw [ez]; rfl) (by decide)))
    · exact Or.inr (Or.inr (eq_of_chords _ _ hd rfl _ _ _ (by rw [ex]; rfl) (by rw [ey]; rfl)
        (by rw [ez]; rfl) (by decide)))
  rcases hE with rfl | rfl | rfl
  · rfl
  · exact (mk_D₀_eq_mk_D₁ R).symm
  · exact (mk_D₀_eq_mk_D₂ R).symm

theorem mutantQuotient_mk_D₀ (R : Type*) [CommRing R] :
    (Submodule.Quotient.mk (ReducedChordDiagramAlgebra.mk R D₀) :
      ReducedChordDiagramAlgebra.MutantQuotient R) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (mk_D₀_mem_intersectionDetermined R)

end ChordDiagramAlgebraPathGraph
