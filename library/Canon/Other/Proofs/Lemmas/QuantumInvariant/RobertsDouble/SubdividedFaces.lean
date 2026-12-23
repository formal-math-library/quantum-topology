import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.SubdividedCells

/-!
# A new vertex in each face

After the vertices in the tetrahedra each face lies in two tetrahedra, one at each side. A new
vertex in the face turns them into six, and the sum changes by the factor of the local identity.

## Main definitions

* `Canon.RobertsDouble.sumTwo`: the sum after the step;
* `Canon.RobertsDouble.FaceIdentity`: the local identity.

## Main results

* `Canon.RobertsDouble.sumTwo_eq`.
-/

noncomputable section

namespace Canon.RobertsDouble

open Finset TetrahedralGluing
open scoped Classical

variable (T : TetrahedralGluing) {r : ℕ} (q : ℂˣ)

variable (r) in
/-- The identity for a new vertex on the triangle between two tetrahedra. -/
def FaceIdentity : Prop :=
  ∀ (c : Fin 3 → Fin 3 → Colour r) (x : Bool → Fin 3 → Colour r), (∀ u v, c u v = c v u) →
    (∀ s u v, u < v → IsAdmissibleTriple r (c u v).1 (x s u).1 (x s v).1) →
    so3TuraevViroEta r q ^ 2 *
        faceSum r q (fun u v => (c u v).1) (fun s v => (x s v).1) =
      triangleInv r q (c 0 1).1 (c 0 2).1 (c 1 2).1 * ∏ s,
        tetrahedralCoefficient q (c 0 1).1 (c 0 2).1 (c 1 2).1 (x s 2).1 (x s 1).1 (x s 0).1

variable (r) in
/-- The new vertex's triangle over an edge of a face. -/
def faceEdgeInv (c : T.Edge → Colour r) (y : T.Cell {1, 3} → Colour r) : T.Cell {0, 3} → ℂ :=
  Cell.lift (fun f => triangleInv r q (c (T.flagEdge f)).1 (y (T.cell {1, 3} f)).1
      (y (T.cell {1, 3} (T.move 0 f))).1) <| by
    intro j hj f
    rw [T.flagEdge_move (by revert hj; revert j; decide)]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [move_move]
      exact triangleInv_perm q ![(c (T.flagEdge f)).1, (y (T.cell {1, 3} f)).1,
        (y (T.cell {1, 3} (T.move 0 f))).1] (Equiv.swap 1 2)
    · obtain rfl := Finset.mem_singleton.1 hj
      rw [move_zero_comm T (.inr rfl), cell_move T (by decide), cell_move T (by decide)]

variable (r) in
/-- The triangle on the centres of a tetrahedron and of one of its faces and a corner of it. -/
def cornerInv (x : T.Cell {1, 2} → Colour r) (y : T.Cell {1, 3} → Colour r)
    (z : T.Cell {0, 1} → Colour r) : T.Cell {1} → ℂ :=
  Cell.lift (fun f => triangleInv r q (x (T.cell {1, 2} f)).1 (y (T.cell {1, 3} f)).1
      (z (T.cell {0, 1} f)).1) <| by
    intro j hj f
    obtain rfl := Finset.mem_singleton.1 hj
    rw [cell_move T (by decide), cell_move T (by decide), cell_move T (by decide)]

variable (r) in
/-- The tetrahedron on an edge and the centres of a face and a tetrahedron. -/
def sideValue (c : T.Edge → Colour r) (x : T.Cell {1, 2} → Colour r)
    (y : T.Cell {1, 3} → Colour r) (z : T.Cell {0, 1} → Colour r) : T.Cell {0} → ℂ :=
  Cell.lift (fun f => tetrahedralCoefficient q (c (T.flagEdge f)).1 (y (T.cell {1, 3} f)).1
      (y (T.cell {1, 3} (T.move 0 f))).1 (z (T.cell {0, 1} f)).1
      (x (T.cell {1, 2} (T.move 0 f))).1 (x (T.cell {1, 2} f)).1) <| by
    intro j hj f
    obtain rfl := Finset.mem_singleton.1 hj
    rw [T.flagEdge_move (by decide), move_move, cell_move T (J := {0, 1}) (by decide)]
    exact tetrahedralCoefficient_swap q _ _ _ _ _ _

variable (r) in
/-- The sum after a new vertex in each face. -/
def sumTwo : ℂ :=
  ∑ c : T.Edge → Colour r, ∑ x : T.Cell {1, 2} → Colour r, ∑ y : T.Cell {1, 3} → Colour r,
    ∑ z : T.Cell {0, 1} → Colour r,
      colourProd q c * colourProd q x * colourProd q y * colourProd q z *
        (∏ a, edgeInv T r q c x a) * (∏ a, faceEdgeInv T r q c y a) *
        (∏ a, cornerInv T r q x y z a) * ∏ a, sideValue T r q c x y z a

/-- The colours of the edges of a face, by its corners. -/
def faceColour (c : T.Edge → Colour r) (F : T.Face) (u v : Fin 3) : Colour r :=
  edgeColour T c (T.sideFlag F false).1 ((T.sideFlag F false).2 u.castSucc)
    ((T.sideFlag F false).2 v.castSucc)

theorem cornerOrder_castSucc (g : Equiv.Perm (Fin 3)) (i : Fin 3) :
    cornerOrder g i.castSucc = (g i).castSucc := by
  revert g i
  decide +kernel

theorem colour_flagEdge_faceFlag (c : T.Edge → Colour r) (F : T.Face) (b : Bool)
    (g : Equiv.Perm (Fin 3)) :
    c (T.flagEdge (T.faceFlag (F, (b, g)))) = faceColour T c F (g 0) (g 1) := by
  have hb : T.flagEdge (T.faceFlag (F, (b, g))) = T.flagEdge (T.faceFlag (F, (false, g))) := by
    cases b
    · rfl
    · rw [← T.flagEdge_move (show (3 : Fin 4) ≠ 1 by decide) (T.faceFlag (F, (false, g))),
        T.move_faceFlag (by decide)]
      rfl
  rw [hb, faceColour, ← cornerOrder_castSucc g 0, ← cornerOrder_castSucc g 1, edgeColour,
    dif_neg fun e => absurd ((cornerOrder g).injective ((T.sideFlag F false).2.injective e))
      (by decide)]
  rfl

/-- The colours of the edges from the centre of the tetrahedron at a side of a face. -/
def apexColour (x : T.Cell {1, 2} → Colour r) (F : T.Face) (b : Bool) (v : Fin 3) : Colour r :=
  x (T.cornerEquiv.symm ((T.sideFlag F b).1, (T.sideFlag F b).2 v.castSucc))

theorem colour_corner_faceFlag (x : T.Cell {1, 2} → Colour r) (F : T.Face) (b : Bool)
    (g : Equiv.Perm (Fin 3)) :
    x (T.cell {1, 2} (T.faceFlag (F, (b, g)))) = apexColour T x F b (g 0) := by
  refine congrArg x (T.cornerEquiv.injective ?_)
  rw [Equiv.apply_symm_apply, ← cornerOrder_castSucc]
  rfl

theorem faceCornerEquiv_cell (p : T.Face × (Bool × Equiv.Perm (Fin 3))) :
    T.faceCornerEquiv (T.cell {1, 3} (T.faceFlag p)) = (p.1, p.2.2 0) := by
  show ((T.faceFlag.symm (T.faceFlag p)).1, _) = _
  rw [Equiv.symm_apply_apply]

theorem sideEquiv_cell (p : T.Face × (Bool × Equiv.Perm (Fin 3))) :
    T.sideEquiv (T.cell {0, 1} (T.faceFlag p)) = (p.1, p.2.1) := by
  show ((T.faceFlag.symm (T.faceFlag p)).1, _) = _
  rw [Equiv.symm_apply_apply]

/-- The colours of the edges from the new vertex of a face to its corners. -/
def footColour (y : T.Cell {1, 3} → Colour r) (F : T.Face) (v : Fin 3) : Colour r :=
  y (T.faceCornerEquiv.symm (F, v))

/-- The colours of the edges from the new vertex of a face to its two apices. -/
def riseColour (z : T.Cell {0, 1} → Colour r) (F : T.Face) (b : Bool) : Colour r :=
  z (T.sideEquiv.symm (F, b))

theorem colour_foot_faceFlag (y : T.Cell {1, 3} → Colour r) (F : T.Face) (b : Bool)
    (g : Equiv.Perm (Fin 3)) :
    y (T.cell {1, 3} (T.faceFlag (F, (b, g)))) = footColour T y F (g 0) := by
  rw [footColour, ← faceCornerEquiv_cell T (F, (b, g)), Equiv.symm_apply_apply]

theorem colour_rise_faceFlag (z : T.Cell {0, 1} → Colour r) (F : T.Face) (b : Bool)
    (g : Equiv.Perm (Fin 3)) :
    z (T.cell {0, 1} (T.faceFlag (F, (b, g)))) = riseColour T z F b := by
  rw [riseColour, ← sideEquiv_cell T (F, (b, g)), Equiv.symm_apply_apply]

theorem move_zero_faceFlag (F : T.Face) (b : Bool) (g : Equiv.Perm (Fin 3)) :
    T.move 0 (T.faceFlag (F, (b, g))) = T.faceFlag (F, (b, g * Equiv.swap 0 1)) := by
  rw [T.move_faceFlag (by decide)]
  rfl

theorem exists_order_pair {u v : Fin 3} (h : u ≠ v) :
    ∃ g : Equiv.Perm (Fin 3), g 0 = u ∧ g 1 = v := by
  revert u v
  decide +kernel

theorem prod_faceEdgeInv (c : T.Edge → Colour r) (y : T.Cell {1, 3} → Colour r) :
    ∏ a, faceEdgeInv T r q c y a = ∏ F, ∏ u, ∏ v ∈ univ.filter (u < ·),
      triangleInv r q (faceColour T c F u v).1 (footColour T y F u).1 (footColour T y F v).1 := by
  rw [← Fintype.prod_equiv T.faceSideEquiv.symm (fun p => faceEdgeInv T r q c y
    (T.faceSideEquiv.symm p)) _ fun _ => rfl, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun F _ => ?_
  have hval : ∀ w, faceEdgeInv T r q c y (T.faceSideEquiv.symm (F, w)) =
      triangleInv r q (faceColour T c F (lastCorner w 0) (lastCorner w 1)).1
        (footColour T y F (lastCorner w 0)).1 (footColour T y F (lastCorner w 1)).1 := fun w => by
    show triangleInv r q (c (T.flagEdge (T.faceFlag (F, (false, lastCorner w))))).1
      (y (T.cell {1, 3} (T.faceFlag (F, (false, lastCorner w))))).1
      (y (T.cell {1, 3} (T.move 0 (T.faceFlag (F, (false, lastCorner w)))))).1 = _
    rw [move_zero_faceFlag T, colour_flagEdge_faceFlag T c, colour_foot_faceFlag T y,
      colour_foot_faceFlag T y]
    simp
  have e := triangleInv_perm q (r := r) ![(faceColour T c F 1 2).1, (footColour T y F 1).1,
    (footColour T y F 2).1] (Equiv.swap 1 2)
  simp [Equiv.swap_apply_def] at e
  simp only [hval, Fin.prod_univ_three, Finset.prod_filter]
  simp [lastCorner, Equiv.swap_apply_def, show faceColour T c F 2 1 = faceColour T c F 1 2 from
    edgeColour_symm T c _ _ _, e]
  ring

theorem prod_cornerInv (x : T.Cell {1, 2} → Colour r) (y : T.Cell {1, 3} → Colour r)
    (z : T.Cell {0, 1} → Colour r) :
    ∏ a, cornerInv T r q x y z a = ∏ F, ∏ s, ∏ v,
      triangleInv r q (apexColour T x F s v).1 (footColour T y F v).1 (riseColour T z F s).1 := by
  rw [← Fintype.prod_equiv T.sideCornerEquiv.symm (fun p => cornerInv T r q x y z
    (T.sideCornerEquiv.symm p)) _ fun _ => rfl, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun F _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun v _ => ?_
  show triangleInv r q (x (T.cell {1, 2} (T.faceFlag (F, (s, Equiv.swap 0 v))))).1
    (y (T.cell {1, 3} (T.faceFlag (F, (s, Equiv.swap 0 v))))).1
    (z (T.cell {0, 1} (T.faceFlag (F, (s, Equiv.swap 0 v))))).1 = _
  rw [colour_corner_faceFlag T x, colour_foot_faceFlag T y, colour_rise_faceFlag T z,
    Equiv.swap_apply_left]

theorem prod_sideValue (c : T.Edge → Colour r) (x : T.Cell {1, 2} → Colour r)
    (y : T.Cell {1, 3} → Colour r) (z : T.Cell {0, 1} → Colour r) :
    ∏ a, sideValue T r q c x y z a = ∏ F, ∏ s, ∏ u, ∏ v ∈ univ.filter (u < ·),
      tetrahedralCoefficient q (faceColour T c F u v).1 (footColour T y F u).1
        (footColour T y F v).1 (riseColour T z F s).1
        (apexColour T x F s v).1 (apexColour T x F s u).1 := by
  rw [← Fintype.prod_equiv T.sideEdgeEquiv.symm (fun p => sideValue T r q c x y z
    (T.sideEdgeEquiv.symm p)) _ fun _ => rfl, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun F _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hval : ∀ w, sideValue T r q c x y z (T.sideEdgeEquiv.symm (F, (s, w))) =
      tetrahedralCoefficient q (faceColour T c F (lastCorner w 0) (lastCorner w 1)).1
        (footColour T y F (lastCorner w 0)).1 (footColour T y F (lastCorner w 1)).1
        (riseColour T z F s).1
        (apexColour T x F s (lastCorner w 1)).1 (apexColour T x F s (lastCorner w 0)).1 :=
    fun w => by
      show tetrahedralCoefficient q (c (T.flagEdge (T.faceFlag (F, (s, lastCorner w))))).1
        (y (T.cell {1, 3} (T.faceFlag (F, (s, lastCorner w))))).1
        (y (T.cell {1, 3} (T.move 0 (T.faceFlag (F, (s, lastCorner w)))))).1
        (z (T.cell {0, 1} (T.faceFlag (F, (s, lastCorner w))))).1
        (x (T.cell {1, 2} (T.move 0 (T.faceFlag (F, (s, lastCorner w)))))).1
        (x (T.cell {1, 2} (T.faceFlag (F, (s, lastCorner w))))).1 = _
      rw [move_zero_faceFlag T, colour_flagEdge_faceFlag T c, colour_foot_faceFlag T y,
        colour_foot_faceFlag T y, colour_rise_faceFlag T z, colour_corner_faceFlag T x,
        colour_corner_faceFlag T x]
      simp
  simp only [hval, Fin.prod_univ_three, Finset.prod_filter]
  simp [lastCorner, Equiv.swap_apply_def, show faceColour T c F 2 1 = faceColour T c F 1 2 from
    edgeColour_symm T c _ _ _, tetrahedralCoefficient_swap q
      (faceColour T c F 1 2).1 (footColour T y F 1).1 (footColour T y F 2).1]
  ring

/-- The weight of a face, by the colours at the corners. -/
theorem faceInv_eq (c : T.Edge → Colour r) (F : T.Face) :
    faceInv T r q c F = triangleInv r q (faceColour T c F 0 1).1 (faceColour T c F 0 2).1
      (faceColour T c F 1 2).1 := by
  conv_lhs => rw [← T.flagFace_sideFlag F false]
  unfold faceColour
  generalize T.sideFlag F false = f
  obtain ⟨t, π⟩ := f
  have key : ∀ π : Equiv.Perm (Fin 4), ∃ σ : Equiv.Perm (Fin 3), ∀ l : Fin 3,
      s((π 3).succAbove (l.succAbove 0), (π 3).succAbove (l.succAbove 1)) =
        s(π ((σ l).rev.succAbove 0).castSucc, π ((σ l).rev.succAbove 1).castSucc) := by
    decide +kernel
  obtain ⟨σ, hσ⟩ := key π
  let g : Fin 3 → ℕ := fun m => (edgeColour T c t (π (m.rev.succAbove 0).castSucc)
    (π (m.rev.succAbove 1).castSucc)).1
  have hl : ∀ l, (c (T.faceEdge (t, π 3) l)).1 = g (σ l) := fun l => by
    simp only [g, edgeColour]
    rw [dif_neg fun e => absurd (Fin.castSucc_injective _ (π.injective e))
      (Fin.succAbove_right_injective.ne (by decide))]
    exact congrArg (fun e => (c e).1)
      (congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext (hσ l))))
  show triangleInv r q (c (T.faceEdge (t, π 3) 0)).1 (c (T.faceEdge (t, π 3) 1)).1
    (c (T.faceEdge (t, π 3) 2)).1 = _
  rw [hl, hl, hl, triangleInv_perm q g σ]
  rfl

/-- The tetrahedron at a side of a face, by the colours at the corners. -/
theorem tetrahedronValue_side (c : T.Edge → Colour r) (x : T.Cell {1, 2} → Colour r) (F : T.Face)
    (b : Bool) :
    tetrahedronValue q (coneTable (fun a d => (edgeColour T c (T.sideFlag F b).1 a d).1)
        (centreColour T x (T.sideFlag F b).1) ((T.sideFlag F b).2 3)) =
      tetrahedralCoefficient q (faceColour T c F 0 1).1 (faceColour T c F 0 2).1
        (faceColour T c F 1 2).1 (apexColour T x F b 2).1 (apexColour T x F b 1).1
        (apexColour T x F b 0).1 := by
  have hc : ∀ u v : Fin 3, u ≠ v → edgeColour T c (T.sideFlag F b).1
      ((T.sideFlag F b).2 u.castSucc) ((T.sideFlag F b).2 v.castSucc) = faceColour T c F u v := by
    intro u v huv
    obtain ⟨g, rfl, rfl⟩ := exists_order_pair huv
    rw [← colour_flagEdge_faceFlag T c F b g, ← cornerOrder_castSucc, ← cornerOrder_castSucc,
      edgeColour, dif_neg fun e => absurd ((cornerOrder g).injective
        ((T.sideFlag F b).2.injective e)) (by decide)]
    rfl
  rw [tetrahedronValue, ← tetrahedralCoefficient_perm q (fun a d => ?_) (T.sideFlag F b).2]
  · simp only [coneTable, (T.sideFlag F b).2.injective.eq_iff]
    simp [← hc 0 1 (by decide), ← hc 0 2 (by decide), ← hc 1 2 (by decide), apexColour,
      centreColour]
  · simp only [coneTable]
    rw [edgeColour_symm T c _ a d]
    split_ifs <;> simp_all

/-- The face weights and the tetrahedra of the first step are products of the local sums. -/
theorem prod_sides (hface : FaceIdentity r q) (c : T.Edge → Colour r)
    (x : T.Cell {1, 2} → Colour r) (hedge : ∀ a, edgeInv T r q c x a ≠ 0) :
    (∏ F, faceInv T r q c F) * (∏ p : T.Tetrahedron × Fin 4, tetrahedronValue q
        (coneTable (fun a d => (edgeColour T c p.1 a d).1) (centreColour T x p.1) p.2)) =
      ∏ F, so3TuraevViroEta r q ^ 2 * faceSum r q (fun u v => (faceColour T c F u v).1)
        (fun s v => (apexColour T x F s v).1) := by
  set E := T.facetEquiv.symm.trans T.sideEquiv
  rw [Fintype.prod_equiv E _ (fun p : T.Face × Bool => tetrahedronValue q (coneTable
      (fun a d => (edgeColour T c (T.sideFlag p.1 p.2).1 a d).1)
      (centreColour T x (T.sideFlag p.1 p.2).1) ((T.sideFlag p.1 p.2).2 3))) fun p => ?_,
    Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun F _ => (?_ : _ = _).trans
      (hface (faceColour T c F) (apexColour T x F) (fun u v => edgeColour_symm T c _ _ _)
        fun s u v huv => ?_).symm
    · simp only [faceInv_eq, tetrahedronValue_side]
    · obtain ⟨g, rfl, rfl⟩ := exists_order_pair huv.ne
      have h : triangleInv r q (c (T.flagEdge (T.faceFlag (F, (s, g))))).1
          (x (T.cell {1, 2} (T.faceFlag (F, (s, g))))).1
          (x (T.cell {1, 2} (T.move 0 (T.faceFlag (F, (s, g)))))).1 ≠ 0 :=
        hedge (T.cell {0, 2} (T.faceFlag (F, (s, g))))
      rw [move_zero_faceFlag T, colour_flagEdge_faceFlag T c, colour_corner_faceFlag T x,
        colour_corner_faceFlag T x] at h
      simpa using isAdmissibleTriple_of_triangleInv_ne_zero h
  · obtain ⟨⟨F, b⟩, rfl⟩ := E.symm.surjective p
    have h : E.symm (F, b) = ((T.sideFlag F b).1, (T.sideFlag F b).2 3) := by
      show (((T.sideFlag F b).1, (T.sideFlag F b).2 * cornerOrder 1).1,
        ((T.sideFlag F b).2 * cornerOrder 1) 3) = _
      rw [show cornerOrder 1 = 1 by decide +kernel, mul_one]
    rw [Equiv.apply_symm_apply, h]

/-- **A new vertex in each face.** -/
theorem sumTwo_eq (hface : FaceIdentity r q) :
    so3TuraevViroEta r q ^ (2 * Fintype.card T.Face) * sumTwo T r q = sumOne T r q := by
  rw [sumTwo, sumOne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hedge : ∀ a, edgeInv T r q c x a ≠ 0
  swap
  · push Not at hedge
    obtain ⟨a, ha⟩ := hedge
    simp [Finset.prod_eq_zero (Finset.mem_univ a) ha]
  have hre : ∀ g : (T.Face → Fin 3 → Colour r) → (T.Face → Bool → Colour r) → ℂ,
      ∑ y, ∑ z, g (footColour T y) (riseColour T z) = ∑ y, ∑ z, g y z := fun g =>
    Fintype.sum_equiv ((T.faceCornerEquiv.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _))
      _ _ fun _ => Fintype.sum_equiv
        ((T.sideEquiv.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)) _ _ fun _ => rfl
  have hfoot : ∀ y : T.Cell {1, 3} → Colour r, colourProd q y =
      ∏ F, ∏ v, colorWeight q (footColour T y F v).1 := fun y => by
    rw [colourProd, ← Fintype.prod_prod_type']
    exact Fintype.prod_equiv T.faceCornerEquiv _ _ fun a => by simp [footColour]
  have hrise : ∀ z : T.Cell {0, 1} → Colour r, colourProd q z =
      ∏ F, ∏ s, colorWeight q (riseColour T z F s).1 := fun z => by
    rw [colourProd, ← Fintype.prod_prod_type']
    exact Fintype.prod_equiv T.sideEquiv _ _ fun a => by simp [riseColour]
  calc so3TuraevViroEta r q ^ (2 * Fintype.card T.Face) *
        ∑ y : T.Cell {1, 3} → Colour r, ∑ z : T.Cell {0, 1} → Colour r,
          colourProd q c * colourProd q x * colourProd q y * colourProd q z *
            (∏ a, edgeInv T r q c x a) * (∏ a, faceEdgeInv T r q c y a) *
            (∏ a, cornerInv T r q x y z a) * ∏ a, sideValue T r q c x y z a
      = colourProd q c * colourProd q x * (∏ a, edgeInv T r q c x a) *
          ∏ F, so3TuraevViroEta r q ^ 2 * faceSum r q (fun u v => (faceColour T c F u v).1)
            (fun s v => (apexColour T x F s v).1) := by
        simp only [faceSum]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul,
          Fintype.prod_sum, mul_left_comm _ (so3TuraevViroEta r q ^ _)]
        refine congrArg _ ?_
        simp only [Fintype.prod_sum, Finset.mul_sum]
        rw [← hre]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        simp only [Finset.prod_mul_distrib]
        rw [hfoot, hrise, prod_faceEdgeInv, prod_cornerInv, prod_sideValue]
        ring
    _ = _ := by rw [← prod_sides T q hface c x hedge]; ring

end Canon.RobertsDouble
