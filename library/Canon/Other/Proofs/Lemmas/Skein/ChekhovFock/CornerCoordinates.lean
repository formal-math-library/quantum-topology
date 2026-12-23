import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.BalancedSimple
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Dart

/-!
# Corner coordinates of balanced exponents

A balanced exponent vector is given by integers at the corners of the faces, adding up along each
side to the exponent of its edge. On a gluing without boundary edges the corners turn about the
vertices by a permutation.

## Main results

* `Canon.TriangleGluing.corner_eq`: the corner coordinates are the only integers at the corners
  with the exponents as their sums along the sides.
* `Canon.TriangleGluing.dotProduct_mulVec_eq_sum_nextSide`: the skew-symmetric pairing of two
  exponent vectors as a sum over the sides.
-/

noncomputable section

open Matrix

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F}

/-- The previous side of the same face. -/
def prevSide (h : F × Fin 3) : F × Fin 3 := (h.1, h.2 + 2)

/-- The next and the previous side are inverse to each other. -/
@[simp] theorem nextSide_prevSide (h : F × Fin 3) : nextSide (prevSide h) = h := by
  simp only [nextSide, prevSide, add_assoc, show (2 : Fin 3) + 1 = 0 by decide, add_zero,
    Prod.mk.eta]

/-- The previous side of the next side is the side itself. -/
@[simp] theorem prevSide_nextSide (h : F × Fin 3) : prevSide (nextSide h) = h := by
  simp only [nextSide, prevSide, add_assoc, show (1 : Fin 3) + 2 = 0 by decide, add_zero,
    Prod.mk.eta]

variable (hint : ∀ e, G.IsInteriorEdge e)

/-- The other side glued to the same edge. -/
def flipSide (h : F × Fin 3) : F × Fin 3 :=
  (exists_glued (G := G) (fun e _ => hint e) (Set.mem_univ (G.side h.1 h.2))).choose

/-- The other side is glued to the side. -/
theorem glued_flipSide (h : F × Fin 3) : G.Glued Set.univ h (flipSide hint h) :=
  (exists_glued (G := G) (fun e _ => hint e) (Set.mem_univ (G.side h.1 h.2))).choose_spec

/-- The other side of the other side is the side itself. -/
@[simp] theorem flipSide_flipSide (h : F × Fin 3) : flipSide hint (flipSide hint h) = h :=
  ((glued_flipSide hint _).unique (glued_flipSide hint h).symm)

/-- The other side lies on the same edge. -/
@[simp] theorem side_flipSide (h : F × Fin 3) :
    G.side (flipSide hint h).1 (flipSide hint h).2 = G.side h.1 h.2 :=
  (glued_flipSide hint h).2.1.symm

/-- The corner following the side `h` goes to the next corner about the same vertex. -/
def vertexPerm : Equiv.Perm (F × Fin 3) where
  toFun h := prevSide (flipSide hint h)
  invFun h := flipSide hint (nextSide h)
  left_inv h := by simp
  right_inv h := by simp

/-- The vertices: the classes of corners under turning about their vertex. -/
def Vertex : Type _ := Quotient (Equiv.Perm.SameCycle.setoid (vertexPerm hint))

/-- The vertex of the corner that follows a side. -/
def vertex (h : F × Fin 3) : Vertex hint := Quotient.mk _ h

/-- Turning about a vertex keeps the vertex. -/
theorem vertex_vertexPerm (h : F × Fin 3) : vertex hint (vertexPerm hint h) = vertex hint h :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

instance [Finite F] : Finite (Vertex hint) := Quotient.finite _

/-- The coordinate at the corner that follows a side. -/
def corner (x : E → ℤ) (h : F × Fin 3) : ℤ :=
  (x (G.side h.1 h.2) + x (G.side (nextSide h).1 (nextSide h).2) -
    x (G.side (prevSide h).1 (prevSide h).2)) / 2

/-- The three exponents round a face have even sum. -/
theorem IsBalanced.even_around {x : E → ℤ} (hx : G.IsBalanced x) (h : F × Fin 3) :
    Even (x (G.side h.1 h.2) + x (G.side (nextSide h).1 (nextSide h).2) +
      x (G.side (prevSide h).1 (prevSide h).2)) := by
  obtain ⟨f, n⟩ := h
  obtain ⟨r, hr⟩ := hx f
  refine ⟨r, ?_⟩
  fin_cases n <;> simp [nextSide, prevSide] <;> omega

/-- Twice the corner coordinate. -/
theorem two_mul_corner {x : E → ℤ} (hx : G.IsBalanced x) (h : F × Fin 3) :
    2 * G.corner x h = x (G.side h.1 h.2) + x (G.side (nextSide h).1 (nextSide h).2) -
      x (G.side (prevSide h).1 (prevSide h).2) := by
  obtain ⟨r, hr⟩ := hx.even_around h
  rw [corner]
  omega

/-- The corner coordinates at the two ends of a side add up to its exponent. -/
theorem corner_add_corner_prevSide {x : E → ℤ} (hx : G.IsBalanced x) (h : F × Fin 3) :
    G.corner x h + G.corner x (prevSide h) = x (G.side h.1 h.2) := by
  have h₁ := two_mul_corner hx h
  have h₂ := two_mul_corner hx (prevSide h)
  have h₃ : prevSide (prevSide h) = nextSide h := by
    simp only [prevSide, nextSide, add_assoc, show (2 : Fin 3) + 2 = 1 by decide]
  rw [nextSide_prevSide, h₃] at h₂
  omega

/-- A choice of coordinates at the corners adding up to the exponents is the only one. -/
theorem corner_eq {x : E → ℤ} (hx : G.IsBalanced x) {t : F × Fin 3 → ℤ}
    (ht : ∀ h, t h + t (prevSide h) = x (G.side h.1 h.2)) (h : F × Fin 3) :
    G.corner x h = t h := by
  have h₁ := two_mul_corner hx h
  have h₃ : prevSide (prevSide h) = nextSide h := by
    simp only [prevSide, nextSide, add_assoc, show (2 : Fin 3) + 2 = 1 by decide]
  have h₄ := ht h
  have h₅ := ht (prevSide h)
  have h₆ := ht (nextSide h)
  rw [h₃] at h₅
  rw [prevSide_nextSide] at h₆
  omega

variable [Fintype E] [Fintype F]

/-- The pairing sums, over the sides, the products of exponents on a side and on the next one. -/
theorem dotProduct_mulVec_eq_sum_nextSide (x y : E → ℤ) :
    x ⬝ᵥ G.skewAdjacency *ᵥ y = ∑ h : F × Fin 3,
      (x (G.side h.1 (h.2 + 1)) * y (G.side h.1 h.2) -
        x (G.side h.1 h.2) * y (G.side h.1 (h.2 + 1))) := by
  classical
  have hcount : ∀ a b, (G.cornerCount a b : ℤ) = ∑ h : F × Fin 3,
      if G.side h.1 (h.2 + 1) = a ∧ G.side h.1 h.2 = b then (1 : ℤ) else 0 := fun a b => by
    rw [cornerCount, Set.ncard_eq_toFinset_card', Finset.sum_boole]
    congr 2
    ext p
    simp
  simp only [dotProduct, mulVec, skewAdjacency, of_apply, hcount, Finset.mul_sum, sub_mul,
    mul_sub, Finset.sum_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [ite_and, Finset.sum_ite_eq]
  · rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [ite_and, Finset.sum_ite_eq]

end Canon.TriangleGluing
