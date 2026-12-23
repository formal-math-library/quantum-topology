import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.EdgeRings
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.SubdividedFaces

/-!
# A new vertex on each edge

After the vertices in the tetrahedra and the faces the tetrahedra stand in rings round the edges
of the gluing. A new vertex on each edge gives the tetrahedra of the barycentric subdivision, and
the sum changes by the factor of the local identity.

## Main definitions

* `Canon.RobertsDouble.sumThree`: the sum after the step;
* `Canon.RobertsDouble.EdgeIdentity`: the local identity.

## Main results

* `Canon.RobertsDouble.sumThree_eq`.
-/

noncomputable section

namespace Canon.RobertsDouble

open Finset TetrahedralGluing
open scoped Classical

variable (T : TetrahedralGluing) {r : ℕ} (q : ℂˣ)

variable (r) in
/-- The identity for a new vertex on an edge with a ring of tetrahedra round it. -/
def EdgeIdentity : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ A B z : Fin N → Colour r,
    (∀ k, IsAdmissibleTriple r (A k).1 (A (k + 1)).1 (z k).1) →
    (∀ k, IsAdmissibleTriple r (B k).1 (B (k + 1)).1 (z k).1) →
    so3TuraevViroEta r q ^ 2 *
        edgeSum r q (fun k => (A k).1) (fun k => (B k).1) (fun k => (z k).1) =
      ringSum r q (fun k => (A k).1) (fun k => (B k).1) (fun k => (z k).1)

/-- The tetrahedral coefficient with the last two vertices exchanged. -/
theorem tetrahedralCoefficient_swap_last (i j k l m n : ℕ) :
    tetrahedralCoefficient q i n m l k j = tetrahedralCoefficient q i j k l m n := by
  have h := tetrahedralCoefficient_perm q
    (e := ![![0, i, j, n], ![i, 0, k, m], ![j, k, 0, l], ![n, m, l, 0]])
    (fun a b => by fin_cases a <;> fin_cases b <;> rfl) (Equiv.swap 2 3)
  simpa [Equiv.swap_apply_def] using h

variable (r) in
/-- The weight of a flag as a tetrahedron of the subdivision. -/
def flagValue (x : T.Cell {1, 2} → Colour r) (y : T.Cell {1, 3} → Colour r)
    (z : T.Cell {0, 1} → Colour r) (h : T.Cell {2, 3} → Colour r)
    (m : T.Cell {0, 2} → Colour r) (s : T.Cell {0, 3} → Colour r) (f : T.Flag) : ℂ :=
  tetrahedralCoefficient q (h (T.cell {2, 3} f)).1 (y (T.cell {1, 3} f)).1
    (s (T.cell {0, 3} f)).1 (z (T.cell {0, 1} f)).1 (m (T.cell {0, 2} f)).1
    (x (T.cell {1, 2} f)).1

variable (r) in
/-- The triangle without the last label. -/
def bottomInv (y : T.Cell {1, 3} → Colour r) (h : T.Cell {2, 3} → Colour r)
    (s : T.Cell {0, 3} → Colour r) : T.Cell {3} → ℂ :=
  Cell.lift (fun f => triangleInv r q (h (T.cell {2, 3} f)).1 (y (T.cell {1, 3} f)).1
      (s (T.cell {0, 3} f)).1) <| by
    intro j hj f
    obtain rfl := Finset.mem_singleton.1 hj
    rw [cell_move T (by decide), cell_move T (by decide), cell_move T (by decide)]

variable (r) in
/-- The triangle without the label `2`. -/
def sideInv (x : T.Cell {1, 2} → Colour r) (h : T.Cell {2, 3} → Colour r)
    (m : T.Cell {0, 2} → Colour r) : T.Cell {2} → ℂ :=
  Cell.lift (fun f => triangleInv r q (h (T.cell {2, 3} f)).1 (x (T.cell {1, 2} f)).1
      (m (T.cell {0, 2} f)).1) <| by
    intro j hj f
    obtain rfl := Finset.mem_singleton.1 hj
    rw [cell_move T (by decide), cell_move T (by decide), cell_move T (by decide)]

variable (r) in
/-- The triangle on the three centres. -/
def centreInv (z : T.Cell {0, 1} → Colour r) (m : T.Cell {0, 2} → Colour r)
    (s : T.Cell {0, 3} → Colour r) : T.Cell {0} → ℂ :=
  Cell.lift (fun f => triangleInv r q (s (T.cell {0, 3} f)).1 (m (T.cell {0, 2} f)).1
      (z (T.cell {0, 1} f)).1) <| by
    intro j hj f
    obtain rfl := Finset.mem_singleton.1 hj
    rw [cell_move T (by decide), cell_move T (by decide), cell_move T (by decide)]

variable (r) in
/-- The sum after a new vertex on each edge: over the colours of the edges of the subdivision. -/
def sumThree : ℂ :=
  ∑ x : T.Cell {1, 2} → Colour r, ∑ y : T.Cell {1, 3} → Colour r,
    ∑ z : T.Cell {0, 1} → Colour r, ∑ h : T.Cell {2, 3} → Colour r,
      ∑ m : T.Cell {0, 2} → Colour r, ∑ s : T.Cell {0, 3} → Colour r,
        colourProd q x * colourProd q y * colourProd q z * colourProd q h * colourProd q m *
          colourProd q s * (∏ a, centreInv T r q z m s a) * (∏ a, cornerInv T r q x y z a) *
          (∏ a, sideInv T r q x h m a) * (∏ a, bottomInv T r q y h s a) *
          ∏ f, flagValue T r q x y z h m s f

variable {σ : T.Tetrahedron → ℤˣ} (hσ : T.IsSigned σ)

/-- The colour of a spoke at an end of an edge. -/
def railColour (x : T.Cell {1, 2} → Colour r) (y : T.Cell {1, 3} → Colour r) (E : T.Edge)
    (b : Bool) (k : Fin (T.ringSize E)) : Colour r :=
  if Even (k : ℕ) then y (T.cell {1, 3} (T.ringPoint ⟨E, k, b⟩))
  else x (T.cell {1, 2} (T.ringPoint ⟨E, k, b⟩))

/-- The colour of the outer edge of a wedge. -/
def rimColour (z : T.Cell {0, 1} → Colour r) (E : T.Edge) (k : Fin (T.ringSize E)) : Colour r :=
  z (T.cell {0, 1} (T.ringFlag E k))

/-- The colour of the spoke at a place from the new vertex. -/
def spokeColour (m : T.Cell {0, 2} → Colour r) (s : T.Cell {0, 3} → Colour r) (E : T.Edge)
    (k : Fin (T.ringSize E)) : Colour r :=
  Sum.elim m s ((T.spokeEquiv hσ).symm ⟨E, k⟩)

/-- The colour of a half of an edge. -/
def endColour (h : T.Cell {2, 3} → Colour r) (E : T.Edge) (b : Bool) : Colour r :=
  h ((T.edgeEndEquiv hσ).symm (E, b))

theorem colour_rim (z : T.Cell {0, 1} → Colour r) (E : T.Edge) (k : Fin (T.ringSize E)) (b : Bool) :
    z (T.cell {0, 1} (T.ringPoint ⟨E, k, b⟩)) = rimColour T z E k := by
  cases b
  · rfl
  · exact congrArg z (cell_move T (show (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) by decide) _)

theorem colour_edge (c : T.Edge → Colour r) (E : T.Edge) (k : Fin (T.ringSize E)) (b : Bool) :
    c (T.flagEdge (T.ringPoint ⟨E, k, b⟩)) = c E := by
  cases b <;> simp [ringPoint, flagEdge_move, flagEdge_ringFlag]

theorem colour_end (h : T.Cell {2, 3} → Colour r) (E : T.Edge) (k : Fin (T.ringSize E))
    (b : Bool) : h (T.cell {2, 3} (T.ringPoint ⟨E, k, b⟩)) = endColour T hσ h E b := by
  refine congrArg h ((T.edgeEndEquiv hσ).injective ?_)
  rw [Equiv.apply_symm_apply]
  show (((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨E, k, b⟩)).1,
    ((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨E, k, b⟩)).2.2) = _
  rw [Equiv.symm_apply_apply]

theorem colour_spoke (m : T.Cell {0, 2} → Colour r) (s : T.Cell {0, 3} → Colour r) (E : T.Edge)
    (k : Fin (T.ringSize E)) (b : Bool) :
    m (T.cell {0, 2} (T.ringPoint ⟨E, k, b⟩)) =
        spokeColour T hσ m s E (if ringMove k = 2 then k + 1 else k) ∧
      s (T.cell {0, 3} (T.ringPoint ⟨E, k, b⟩)) =
        spokeColour T hσ m s E (if ringMove k = 3 then k + 1 else k) := by
  constructor
  · rw [spokeColour, show (⟨E, if ringMove k = 2 then k + 1 else k⟩ : Σ E, Fin (T.ringSize E)) =
      T.spokeEquiv hσ (.inl (T.cell {0, 2} (T.ringPoint ⟨E, k, b⟩))) by
        show _ = T.spokePlace 2 ((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨E, k, b⟩))
        rw [Equiv.symm_apply_apply]
        rfl, Equiv.symm_apply_apply]
    rfl
  · rw [spokeColour, show (⟨E, if ringMove k = 3 then k + 1 else k⟩ : Σ E, Fin (T.ringSize E)) =
      T.spokeEquiv hσ (.inr (T.cell {0, 3} (T.ringPoint ⟨E, k, b⟩))) by
        show _ = T.spokePlace 3 ((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨E, k, b⟩))
        rw [Equiv.symm_apply_apply]
        rfl, Equiv.symm_apply_apply]
    rfl

include hσ

/-- Both rails at a wedge. -/
theorem colour_rail (x : T.Cell {1, 2} → Colour r) (y : T.Cell {1, 3} → Colour r) (E : T.Edge)
    (k : Fin (T.ringSize E)) (b : Bool) :
    y (T.cell {1, 3} (T.ringPoint ⟨E, k, b⟩)) =
        railColour T x y E b (if ringMove k = 3 then k + 1 else k) ∧
      x (T.cell {1, 2} (T.ringPoint ⟨E, k, b⟩)) =
        railColour T x y E b (if ringMove k = 2 then k + 1 else k) := by
  have hs := T.move_ringEquiv hσ E k b
  simp only [ringEquiv_apply] at hs
  by_cases hk : Even (k : ℕ)
  · simp only [ringMove, if_pos hk] at hs ⊢
    simp [railColour, hk, even_fin_succ T, ← hs,
      cell_move T (show (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) by decide)]
  · simp only [ringMove, if_neg hk] at hs ⊢
    simp [railColour, hk, even_fin_succ T, ← hs,
      cell_move T (show (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) by decide)]

theorem prod_rings (c : T.Edge → Colour r) (x : T.Cell {1, 2} → Colour r)
    (y : T.Cell {1, 3} → Colour r) :
    (∏ a, edgeInv T r q c x a) * ∏ a, faceEdgeInv T r q c y a =
      ∏ E, ∏ k, triangleInv r q (c E).1 (railColour T x y E false k).1
        (railColour T x y E true k).1 := by
  rw [← Fintype.prod_sigma' (f := fun E k => triangleInv r q (c E).1
      (railColour T x y E false k).1 (railColour T x y E true k).1),
    show (∏ a, edgeInv T r q c x a) * ∏ a, faceEdgeInv T r q c y a =
      ∏ a, Sum.elim (edgeInv T r q c x) (faceEdgeInv T r q c y) a from
      (Fintype.prod_sum_type (Sum.elim (edgeInv T r q c x) (faceEdgeInv T r q c y))).symm]
  refine Fintype.prod_equiv (T.spokeEquiv hσ) _ _ fun a => ?_
  obtain ⟨⟨E, k⟩, rfl⟩ := (T.spokeEquiv hσ).symm.surjective a
  rw [Equiv.apply_symm_apply]
  show Sum.elim _ _ (if Even (k : ℕ) then Sum.inr (T.cell {0, 3} (T.ringFlag E k))
    else Sum.inl (T.cell {0, 2} (T.ringFlag E k))) = _
  by_cases hk : Even (k : ℕ)
  · rw [if_pos hk]
    show triangleInv r q (c (T.flagEdge (T.ringPoint ⟨E, k, false⟩))).1
      (y (T.cell {1, 3} (T.ringPoint ⟨E, k, false⟩))).1
      (y (T.cell {1, 3} (T.ringPoint ⟨E, k, true⟩))).1 = _
    simp [colour_edge T c, railColour, hk]
  · rw [if_neg hk]
    show triangleInv r q (c (T.flagEdge (T.ringPoint ⟨E, k, false⟩))).1
      (x (T.cell {1, 2} (T.ringPoint ⟨E, k, false⟩))).1
      (x (T.cell {1, 2} (T.ringPoint ⟨E, k, true⟩))).1 = _
    simp [colour_edge T c, railColour, hk]

theorem prod_sideValue_rings (c : T.Edge → Colour r) (x : T.Cell {1, 2} → Colour r)
    (y : T.Cell {1, 3} → Colour r) (z : T.Cell {0, 1} → Colour r) :
    ∏ a, sideValue T r q c x y z a = ∏ E, ∏ k, tetrahedralCoefficient q (c E).1
      (railColour T x y E false k).1 (railColour T x y E true k).1 (rimColour T z E k).1
      (railColour T x y E true (k + 1)).1 (railColour T x y E false (k + 1)).1 := by
  rw [← Fintype.prod_equiv (T.wedgeEquiv hσ).symm
    (fun p => sideValue T r q c x y z ((T.wedgeEquiv hσ).symm p)) _ fun _ => rfl,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun E _ => Finset.prod_congr rfl fun k _ => ?_
  show tetrahedralCoefficient q (c (T.flagEdge (T.ringPoint ⟨E, k, false⟩))).1
    (y (T.cell {1, 3} (T.ringPoint ⟨E, k, false⟩))).1
    (y (T.cell {1, 3} (T.ringPoint ⟨E, k, true⟩))).1
    (z (T.cell {0, 1} (T.ringPoint ⟨E, k, false⟩))).1
    (x (T.cell {1, 2} (T.ringPoint ⟨E, k, true⟩))).1
    (x (T.cell {1, 2} (T.ringPoint ⟨E, k, false⟩))).1 = _
  rw [colour_edge T c, (colour_rail T hσ x y E k false).1, (colour_rail T hσ x y E k true).1,
    colour_rim T z, (colour_rail T hσ x y E k true).2, (colour_rail T hσ x y E k false).2]
  by_cases hk : Even (k : ℕ)
  · simp [ringMove, hk]
  · simp [ringMove, hk, tetrahedralCoefficient_swap_last]

theorem prod_fans (x : T.Cell {1, 2} → Colour r) (y : T.Cell {1, 3} → Colour r)
    (h : T.Cell {2, 3} → Colour r) (m : T.Cell {0, 2} → Colour r) (s : T.Cell {0, 3} → Colour r) :
    (∏ a, sideInv T r q x h m a) * ∏ a, bottomInv T r q y h s a =
      ∏ E, ∏ k, triangleInv r q (endColour T hσ h E false).1 (railColour T x y E false k).1
          (spokeColour T hσ m s E k).1 *
        triangleInv r q (endColour T hσ h E true).1 (railColour T x y E true k).1
          (spokeColour T hσ m s E k).1 := by
  rw [← Fintype.prod_sigma' (f := fun E k => triangleInv r q (endColour T hσ h E false).1
      (railColour T x y E false k).1 (spokeColour T hσ m s E k).1 *
        triangleInv r q (endColour T hσ h E true).1 (railColour T x y E true k).1
          (spokeColour T hσ m s E k).1),
    show (∏ a, sideInv T r q x h m a) * ∏ a, bottomInv T r q y h s a =
      ∏ a, Sum.elim (sideInv T r q x h m) (bottomInv T r q y h s) a from
      (Fintype.prod_sum_type (Sum.elim (sideInv T r q x h m) (bottomInv T r q y h s))).symm,
    ← Fintype.prod_equiv (T.fanEquiv hσ).symm
      (fun p => Sum.elim (sideInv T r q x h m) (bottomInv T r q y h s) ((T.fanEquiv hσ).symm p))
      _ fun _ => rfl]
  simp only [Fintype.prod_sigma, Fintype.prod_prod_type, Fintype.prod_bool]
  refine Finset.prod_congr rfl fun E _ => Finset.prod_congr rfl fun k _ => ?_
  have key : ∀ b, Sum.elim (sideInv T r q x h m) (bottomInv T r q y h s)
      ((T.fanEquiv hσ).symm ⟨E, k, b⟩) = triangleInv r q (endColour T hσ h E b).1
        (railColour T x y E b k).1 (spokeColour T hσ m s E k).1 := by
    intro b
    by_cases hk : Even (k : ℕ)
    · rw [show (T.fanEquiv hσ).symm ⟨E, k, b⟩ = .inr (T.cell {3} (T.ringPoint ⟨E, k, b⟩)) from
        if_pos hk]
      show triangleInv r q (h (T.cell {2, 3} _)).1 (y (T.cell {1, 3} _)).1
        (s (T.cell {0, 3} _)).1 = _
      rw [colour_end T hσ h, (colour_rail T hσ x y E k b).1, (colour_spoke T hσ m s E k b).2]
      simp [ringMove, hk]
    · rw [show (T.fanEquiv hσ).symm ⟨E, k, b⟩ = .inl (T.cell {2} (T.ringPoint ⟨E, k, b⟩)) from
        if_neg hk]
      show triangleInv r q (h (T.cell {2, 3} _)).1 (x (T.cell {1, 2} _)).1
        (m (T.cell {0, 2} _)).1 = _
      rw [colour_end T hσ h, (colour_rail T hσ x y E k b).2, (colour_spoke T hσ m s E k b).1]
      simp [ringMove, hk]
  rw [key true, key false, mul_comm]

theorem prod_centreInv (z : T.Cell {0, 1} → Colour r) (m : T.Cell {0, 2} → Colour r)
    (s : T.Cell {0, 3} → Colour r) :
    ∏ a, centreInv T r q z m s a = ∏ E, ∏ k, triangleInv r q (spokeColour T hσ m s E k).1
      (spokeColour T hσ m s E (k + 1)).1 (rimColour T z E k).1 := by
  rw [← Fintype.prod_equiv (T.wedgeEquiv hσ).symm
    (fun p => centreInv T r q z m s ((T.wedgeEquiv hσ).symm p)) _ fun _ => rfl,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun E _ => Finset.prod_congr rfl fun k _ => ?_
  show triangleInv r q (s (T.cell {0, 3} (T.ringPoint ⟨E, k, false⟩))).1
    (m (T.cell {0, 2} (T.ringPoint ⟨E, k, false⟩))).1
    (z (T.cell {0, 1} (T.ringPoint ⟨E, k, false⟩))).1 = _
  rw [(colour_spoke T hσ m s E k false).1, (colour_spoke T hσ m s E k false).2, colour_rim T z]
  by_cases hk : Even (k : ℕ)
  · simp [ringMove, hk]
  · simp [ringMove, hk, triangleInv_swap]

theorem prod_flagValue (x : T.Cell {1, 2} → Colour r) (y : T.Cell {1, 3} → Colour r)
    (z : T.Cell {0, 1} → Colour r) (h : T.Cell {2, 3} → Colour r)
    (m : T.Cell {0, 2} → Colour r) (s : T.Cell {0, 3} → Colour r) :
    ∏ f, flagValue T r q x y z h m s f = ∏ E, ∏ k,
      tetrahedralCoefficient q (endColour T hσ h E false).1 (railColour T x y E false k).1
          (spokeColour T hσ m s E k).1 (rimColour T z E k).1
          (spokeColour T hσ m s E (k + 1)).1 (railColour T x y E false (k + 1)).1 *
        tetrahedralCoefficient q (endColour T hσ h E true).1 (railColour T x y E true k).1
          (spokeColour T hσ m s E k).1 (rimColour T z E k).1
          (spokeColour T hσ m s E (k + 1)).1 (railColour T x y E true (k + 1)).1 := by
  rw [← Fintype.prod_equiv (T.ringEquiv hσ)
    (fun p => flagValue T r q x y z h m s (T.ringEquiv hσ p)) _ fun _ => rfl]
  simp only [Fintype.prod_sigma, Fintype.prod_prod_type, Fintype.prod_bool]
  refine Finset.prod_congr rfl fun E _ => Finset.prod_congr rfl fun k _ => ?_
  rw [mul_comm]
  refine congrArg₂ _ ?_ ?_
  all_goals
    rw [ringEquiv_apply, flagValue, colour_end T hσ h, (colour_rail T hσ x y E k _).1,
      (colour_rail T hσ x y E k _).2, colour_rim T z, (colour_spoke T hσ m s E k _).1,
      (colour_spoke T hσ m s E k _).2]
    by_cases hk : Even (k : ℕ)
    · simp [ringMove, hk]
    · simp [ringMove, hk, tetrahedralCoefficient_swap_last]

/-- The rails and the rim of a wedge form an admissible triangle. -/
theorem isAdmissibleTriple_rail (x : T.Cell {1, 2} → Colour r) (y : T.Cell {1, 3} → Colour r)
    (z : T.Cell {0, 1} → Colour r) (hcorner : ∀ a, cornerInv T r q x y z a ≠ 0) (E : T.Edge)
    (b : Bool) (k : Fin (T.ringSize E)) :
    IsAdmissibleTriple r (railColour T x y E b k).1 (railColour T x y E b (k + 1)).1
      (rimColour T z E k).1 := by
  have h : triangleInv r q (x (T.cell {1, 2} (T.ringPoint ⟨E, k, b⟩))).1
      (y (T.cell {1, 3} (T.ringPoint ⟨E, k, b⟩))).1
      (z (T.cell {0, 1} (T.ringPoint ⟨E, k, b⟩))).1 ≠ 0 :=
    hcorner (T.cell {1} (T.ringPoint ⟨E, k, b⟩))
  rw [(colour_rail T hσ x y E k b).1, (colour_rail T hσ x y E k b).2, colour_rim T z] at h
  by_cases hk : Even (k : ℕ)
  · rw [← triangleInv_swap] at h
    simpa [ringMove, hk] using isAdmissibleTriple_of_triangleInv_ne_zero h
  · simpa [ringMove, hk] using isAdmissibleTriple_of_triangleInv_ne_zero h

/-- **A new vertex on each edge.** -/
theorem sumThree_eq (hedge : EdgeIdentity r q) :
    so3TuraevViroEta r q ^ (2 * Fintype.card T.Edge) * sumThree T r q = sumTwo T r q := by
  have hswap : sumTwo T r q = ∑ x : T.Cell {1, 2} → Colour r, ∑ y : T.Cell {1, 3} → Colour r,
      ∑ z : T.Cell {0, 1} → Colour r, ∑ c : T.Edge → Colour r,
        colourProd q c * colourProd q x * colourProd q y * colourProd q z *
          (∏ a, edgeInv T r q c x a) * (∏ a, faceEdgeInv T r q c y a) *
          (∏ a, cornerInv T r q x y z a) * ∏ a, sideValue T r q c x y z a := by
    rw [sumTwo, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  rw [hswap, sumThree, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hcorner : ∀ a, cornerInv T r q x y z a ≠ 0
  swap
  · push Not at hcorner
    obtain ⟨a, ha⟩ := hcorner
    simp [Finset.prod_eq_zero (Finset.mem_univ a) ha]
  have hre : ∀ g : (T.Edge → Colour r) → (T.Edge → Colour r) →
      ((E : T.Edge) → Fin (T.ringSize E) → Colour r) → ℂ,
      ∑ h, ∑ m, ∑ s, g (fun E => endColour T hσ h E false) (fun E => endColour T hσ h E true)
        (spokeColour T hσ m s) = ∑ u, ∑ v, ∑ w, g u v w := fun g => by
    conv_rhs => rw [← Fintype.sum_prod_type'
      (f := fun u v => ∑ w, g u v w)]
    let eh : (T.Cell {2, 3} → Colour r) ≃ (T.Edge → Colour r) × (T.Edge → Colour r) :=
      ((T.edgeEndEquiv hσ).arrowCongr (Equiv.refl _)).trans
        ⟨fun f => (fun E => f (E, false), fun E => f (E, true)),
          fun p a => if a.2 then p.2 a.1 else p.1 a.1,
          fun f => by funext ⟨E, b⟩; cases b <;> rfl, fun p => rfl⟩
    refine Fintype.sum_equiv eh _ _ fun h => ?_
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (((T.spokeEquiv hσ).arrowCongr (Equiv.refl _)).trans (Equiv.piCurry fun _ _ => Colour r))) _ _
      fun _ => rfl
  have hend : ∀ h : T.Cell {2, 3} → Colour r, colourProd q h =
      ∏ E, colorWeight q (endColour T hσ h E false).1 *
        colorWeight q (endColour T hσ h E true).1 := fun h => by
    rw [colourProd, ← Fintype.prod_equiv (T.edgeEndEquiv hσ).symm
      (fun p => colorWeight q (h ((T.edgeEndEquiv hσ).symm p)).1) _ fun _ => rfl,
      Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun E _ => (Fintype.prod_bool _).trans (mul_comm _ _)
  have hspoke : ∀ (m : T.Cell {0, 2} → Colour r) (s : T.Cell {0, 3} → Colour r),
      colourProd q m * colourProd q s =
        ∏ E, ∏ k, colorWeight q (spokeColour T hσ m s E k).1 := fun m s => by
    rw [← Fintype.prod_sigma' (f := fun E k => colorWeight q (spokeColour T hσ m s E k).1),
      Fintype.prod_equiv (T.spokeEquiv hσ).symm
        (fun p : Σ E, Fin (T.ringSize E) => colorWeight q (spokeColour T hσ m s p.1 p.2).1)
        (fun a => colorWeight q (Sum.elim m s a).1) fun _ => rfl, Fintype.prod_sum_type]
    rfl
  calc so3TuraevViroEta r q ^ (2 * Fintype.card T.Edge) *
        ∑ h : T.Cell {2, 3} → Colour r, ∑ m : T.Cell {0, 2} → Colour r,
          ∑ s : T.Cell {0, 3} → Colour r,
            colourProd q x * colourProd q y * colourProd q z * colourProd q h * colourProd q m *
              colourProd q s * (∏ a, centreInv T r q z m s a) *
              (∏ a, cornerInv T r q x y z a) * (∏ a, sideInv T r q x h m a) *
              (∏ a, bottomInv T r q y h s a) * ∏ f, flagValue T r q x y z h m s f
      = colourProd q x * colourProd q y * colourProd q z * (∏ a, cornerInv T r q x y z a) *
          ∏ E, so3TuraevViroEta r q ^ 2 *
            edgeSum r q (fun k => (railColour T x y E false k).1)
              (fun k => (railColour T x y E true k).1) (fun k => (rimColour T z E k).1) := by
        simp only [edgeSum]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul,
          mul_left_comm _ (so3TuraevViroEta r q ^ _)]
        refine congrArg _ ?_
        simp only [Fintype.prod_sum, Finset.mul_sum]
        rw [← hre]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun s _ => ?_
        have h₁ := hend h
        have h₂ := hspoke m s
        have h₃ := prod_fans T q hσ x y h m s
        have h₄ := prod_flagValue T q hσ x y z h m s
        have h₅ := prod_centreInv T q hσ z m s
        simp only [Finset.prod_mul_distrib] at h₁ h₂ h₃ h₄ h₅ ⊢
        linear_combination
          (colourProd q x * colourProd q y * colourProd q z * (∏ a, cornerInv T r q x y z a)) *
            congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h₁ h₂)
              (congrArg₂ (· * ·) h₃ h₅)) h₄
    _ = colourProd q x * colourProd q y * colourProd q z * (∏ a, cornerInv T r q x y z a) *
          ∏ E, ringSum r q (fun k => (railColour T x y E false k).1)
            (fun k => (railColour T x y E true k).1) (fun k => (rimColour T z E k).1) :=
        congrArg _ (Finset.prod_congr rfl fun E _ => hedge _ (T.two_le_ringSize E)
          (railColour T x y E false) (railColour T x y E true) (rimColour T z E)
          (isAdmissibleTriple_rail T q hσ x y z hcorner E false)
          (isAdmissibleTriple_rail T q hσ x y z hcorner E true))
    _ = _ := by
        simp only [ringSum, Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h₁ := prod_rings T q hσ c x y
        have h₂ := prod_sideValue_rings T q hσ c x y z
        simp only [Finset.prod_mul_distrib, colourProd] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]
        ring

end Canon.RobertsDouble
