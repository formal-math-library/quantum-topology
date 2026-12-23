import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Published.ToricCode.Chain
import Canon.Published3.CombinatorialMap.ChainComplex
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tests for coboundaries, cocycles and boundaries of faces

* The coboundary of a vertex is its star, and the value of a coboundary at an edge is the sum of the
  values at its two ends; the boundary of a face is the sum of its sides.
* The coboundary map of vertices is adjoint to the boundary map of edges. In the dual map the
  coboundary map and the boundary map of faces are exchanged.
* Both maps are those with coefficients in a ring, for the integers modulo 2, where the directions
  of the edges do not matter.
* Coboundaries are cocycles and boundaries of faces are cycles; the images of the two maps are the
  spaces of boundaries of the dual map and of the map.
* On the sphere every cocycle is a coboundary, on the torus not.
* On the square lattice on the torus the coboundary and the cocycle condition are written out. The
  coboundaries have dimension `L ^ 2 - 1` and the cocycles `L ^ 2 + 1`. A cycle around the torus is
  not the boundary of a chain of faces.
-/

namespace Published.ToricCode

namespace ChainSanity

open CombinatorialMapB

section General

variable {D V E F : Type*} [Fintype D] (M : CombinatorialMapB D V E F)

/-- Value. The coboundary of a single vertex is its star. -/
theorem coboundary_single [Fintype V] [DecidableEq V] [DecidableEq E] (v : V) :
    coboundary M (Pi.single v 1) = M.star v := by
  rw [coboundary, Fintype.linearCombination_apply_single, one_smul]

/-- Value. The boundary of a single face is the sum of its sides. -/
theorem faceBoundary_single [Fintype F] [DecidableEq E] [DecidableEq F] (p : F) :
    faceBoundary M (Pi.single p 1) = M.dual.star p := by
  rw [faceBoundary, Fintype.linearCombination_apply_single, one_smul]

/-- Property. The value of a coboundary at an edge is the sum of the values at its two ends. -/
theorem coboundary_edge [Fintype V] [DecidableEq V] [DecidableEq E] (c : V → ZMod 2) (d : D) :
    coboundary M c (M.edge d) = c (M.vert d) + c (M.vert (M.flip d)) := by
  simp [coboundary, Fintype.linearCombination_apply, star_edge, mul_add, Finset.sum_add_distrib]

/-- Property. The value of the boundary of a chain of faces at an edge is the sum of the values at
the faces on its two sides. -/
theorem faceBoundary_edge [Fintype F] [DecidableEq E] [DecidableEq F] (c : F → ZMod 2) (d : D) :
    faceBoundary M c (M.edge d) = c (M.face d) + c (M.face (M.flip d)) :=
  coboundary_edge M.dual c d

/-- Link. With coefficients in the integers modulo 2 the coboundary map for edges with a direction
is the one modulo 2. -/
theorem coboundary_eq_coe [Fintype V] [DecidableEq V] [DecidableEq E] (c : V → ZMod 2) (d : D) :
    coboundary M c (M.edge d) = (Published3.CombinatorialMap.coboundary (ZMod 2) M c).1 d := by
  rw [coboundary_edge, add_comm]
  exact (CharTwo.sub_eq_add _ _).symm

/-- Link. With coefficients in the integers modulo 2 the boundary map to the chains of edges with a
direction is the one modulo 2. -/
theorem faceBoundary_eq_coe [Fintype F] [DecidableEq E] [DecidableEq F] (c : F → ZMod 2) (d : D) :
    faceBoundary M c (M.edge d) = (Published3.CombinatorialMap.faceBoundary (ZMod 2) M c).1 d :=
  (faceBoundary_edge M c d).trans (CharTwo.sub_eq_add _ _).symm

/-- Link. The coboundary map from chains of vertices is the transpose of the boundary map from
chains of edges. -/
theorem coboundary_dotProduct [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (c : V → ZMod 2) (z : E → ZMod 2) : coboundary M c ⬝ᵥ z = c ⬝ᵥ M.boundary z := by
  rw [coboundary, boundary, Matrix.mulVecLin_apply, Fintype.linearCombination_apply, sum_dotProduct]
  exact Finset.sum_congr rfl fun v _ => smul_dotProduct _ _ _

/-- Link. The boundary map from chains of faces is the transpose of the coboundary map from chains
of edges. -/
theorem faceBoundary_dotProduct [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (c : F → ZMod 2) (z : E → ZMod 2) : faceBoundary M c ⬝ᵥ z = c ⬝ᵥ M.dual.boundary z :=
  coboundary_dotProduct M.dual c z

/-- Link. In the dual map the boundary of a chain of faces is the coboundary of the chain. -/
theorem faceBoundary_dual [Fintype V] [DecidableEq V] [DecidableEq E] :
    faceBoundary M.dual = coboundary M := by
  refine LinearMap.ext fun c => funext fun e => ?_
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  refine (faceBoundary_edge M.dual c d).trans ?_
  rw [coboundary_edge, add_comm]
  change c (M.vert (M.flip (M.flip d))) + c (M.vert (M.flip d)) = _
  rw [M.flip_flip]

/-- Link. The space of boundaries is the image of the boundary map from chains of faces. -/
theorem range_faceBoundary [Fintype F] [DecidableEq E] [DecidableEq F] :
    LinearMap.range (faceBoundary M) = M.boundaries :=
  Fintype.range_linearCombination (ZMod 2) M.dual.star

/-- Property. The sum of all faces has no boundary, since the surface is closed. -/
theorem faceBoundary_one [Fintype F] [DecidableEq E] [DecidableEq F] : faceBoundary M 1 = 0 := by
  refine funext fun e => ?_
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  exact (faceBoundary_edge M 1 d).trans (CharTwo.add_self_eq_zero _)

/-- Property. A labelling of the edges is a cocycle when its sum over the sides of every face
vanishes. -/
theorem mem_cocycles_iff [Fintype E] [DecidableEq E] [DecidableEq F] (z : E → ZMod 2) :
    z ∈ cocycles M ↔ ∀ p, ∑ d with M.face d = p, z (M.edge d) = 0 := by
  rw [cocycles, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun p => ?_
  rw [boundary, Matrix.mulVecLin_apply]
  exact Eq.congr_left (star_dotProduct M.dual p z)

/-- Property. Coboundaries are cocycles. -/
theorem coboundary_mem_cocycles [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [DecidableEq F] (c : V → ZMod 2) : coboundary M c ∈ cocycles M := by
  refine LinearMap.mem_ker.2 (funext fun p => ?_)
  rw [boundary, Matrix.mulVecLin_apply]
  change M.dual.star p ⬝ᵥ _ = 0
  rw [dotProduct_comm, coboundary_dotProduct, boundary, Matrix.mulVecLin_apply, dotProduct]
  exact Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ (star_dotProduct_dual_star M v p)

/-- Property. The boundary of a chain of faces is a cycle. -/
theorem boundary_faceBoundary [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E]
    [DecidableEq F] (c : F → ZMod 2) : M.boundary (faceBoundary M c) = 0 := by
  refine funext fun v => ?_
  rw [boundary, Matrix.mulVecLin_apply]
  change M.star v ⬝ᵥ _ = 0
  rw [dotProduct_comm]
  refine (coboundary_dotProduct M.dual c (M.star v)).trans ?_
  rw [boundary, Matrix.mulVecLin_apply, dotProduct]
  exact Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _
    ((dotProduct_comm _ _).trans (star_dotProduct_dual_star M v p))

end General

section Examples

/-- Value. On the theta graph on the sphere, with two vertices and three edges between them, the
coboundary of a chain of vertices has the same value on all edges. -/
theorem coboundary_thetaSphere (c : Fin 2 → ZMod 2) (e : Fin 3) :
    coboundary thetaSphere c e = c 0 + c 1 := by
  revert c e
  decide

/-- Value. On the theta graph on the sphere the edge `e` separates the faces `e` and `e - 1`. -/
theorem faceBoundary_thetaSphere (c : Fin 3 → ZMod 2) (e : Fin 3) :
    faceBoundary thetaSphere c e = c e + c (e - 1) := by
  revert c e
  decide

/-- Value. A single edge on the sphere has the same face on both sides and does not lie in the
boundary of this face. A loop on the sphere is the boundary of each of its two faces. -/
theorem faceBoundary_segmentSphere_loopSphere :
    faceBoundary segmentSphere 1 0 = 0 ∧ ∀ p, faceBoundary loopSphere (Pi.single p 1) 0 = 1 := by
  decide

/-- Example. On the theta graph on the sphere the cocycles are the constant labellings, which are
the coboundaries. -/
theorem mem_cocycles_thetaSphere (z : Fin 3 → ZMod 2) :
    z ∈ cocycles thetaSphere ↔ ∃ c, coboundary thetaSphere c = z := by
  rw [mem_cocycles_iff]
  revert z
  decide

/-- Example. On the torus with one face every labelling of the edges is a cocycle. -/
theorem mem_cocycles_thetaTorus (z : Fin 3 → ZMod 2) : z ∈ cocycles thetaTorus := by
  rw [mem_cocycles_iff]
  revert z
  decide

/-- Non-example. On the torus with one face, two vertices and three edges between them a single edge
is a cocycle that is not a coboundary. -/
theorem single_ne_coboundary_thetaTorus (c : Fin 2 → ZMod 2) :
    coboundary thetaTorus c ≠ Pi.single 0 1 := by
  revert c
  decide

variable (L : ℕ) [NeZero L]

/-- Value. On the square lattice on the torus the coboundary of a chain of vertices is the sum of
its values at the left and the right end of a horizontal edge, and at the lower and the upper end
of a vertical edge. -/
theorem coboundary_squareTorus (c : ZMod L × ZMod L → ZMod 2) (x y : ZMod L) :
    coboundary (squareTorus L) c (x, y, 0) = c (x, y) + c (x + 1, y) ∧
      coboundary (squareTorus L) c (x, y, 1) = c (x, y) + c (x, y + 1) :=
  ⟨coboundary_edge (squareTorus L) c (x, y, 0), coboundary_edge (squareTorus L) c (x, y, 1)⟩

/-- Value. On the square lattice on the torus the boundary of a chain of faces is the sum of its
values above and below a horizontal edge, and on the right and on the left of a vertical edge. -/
theorem faceBoundary_squareTorus (c : ZMod L × ZMod L → ZMod 2) (x y : ZMod L) :
    faceBoundary (squareTorus L) c (x, y, 0) = c (x, y) + c (x, y - 1) ∧
      faceBoundary (squareTorus L) c (x, y, 1) = c (x, y) + c (x - 1, y) := by
  refine ⟨(faceBoundary_edge (squareTorus L) c (x, y, 0)).trans ?_,
    (faceBoundary_edge (squareTorus L) c (x, y, 1)).trans ?_⟩
  · change c (x, y) + c (x + 1 - 1, y - 1) = _
    rw [add_sub_cancel_right]
  · change c (x - 1, y) + c (x, y + 1 - 1) = _
    rw [add_sub_cancel_right, add_comm]

/-- Value. On the square lattice of size at least `2` the boundary of a single face consists of its
four sides. -/
theorem faceBoundary_squareTorus_single (hL : 1 < L) (x y : ZMod L) (e : ZMod L × ZMod L × Fin 2) :
    faceBoundary (squareTorus L) (Pi.single (x, y) 1) e =
      if e = (x, y, 0) ∨ e = (x + 1, y, 1) ∨ e = (x, y + 1, 0) ∨ e = (x, y, 1) then 1 else 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨a, b, k⟩ := e
  fin_cases k
  · refine (faceBoundary_squareTorus L _ a b).1.trans ?_
    simp only [Pi.single_apply, Prod.mk.injEq, sub_eq_iff_eq_add]
    by_cases h : b = y <;> by_cases ha : a = x <;> simp [h, ha]
  · refine (faceBoundary_squareTorus L _ a b).2.trans ?_
    simp only [Pi.single_apply, Prod.mk.injEq, sub_eq_iff_eq_add]
    by_cases h : a = x <;> by_cases hb : b = y <;> simp [h, hb]

/-- Value. On the square lattice on the torus a labelling of the edges is a cocycle when the four
labels around every face add up to zero. -/
theorem mem_cocycles_squareTorus (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    z ∈ cocycles (squareTorus L) ↔
      ∀ x y, z (x, y, 0) + z (x + 1, y, 1) + z (x, y + 1, 0) + z (x, y, 1) = 0 := by
  rw [mem_cocycles_iff, Prod.forall]
  refine forall₂_congr fun x y => ?_
  have h : ∑ d with (squareTorus L).face d = (x, y), z ((squareTorus L).edge d) =
      ∑ j : Fin 4, z ((squareTorus L).edge (squareTorusCorner L (x, y) j)) := by
    refine Finset.sum_nbij' (fun d => d.2.2) (squareTorusCorner L (x, y)) (by simp)
      (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, squareTorusFace_corner L (x, y) j⟩)
      (fun d hd => ?_) (fun j _ => squareTorusCorner_snd_snd L (x, y) j) (fun d hd => ?_)
    · rw [← (Finset.mem_filter.1 hd).2]
      exact squareTorusCorner_face L d
    · rw [← (Finset.mem_filter.1 hd).2]
      exact congrArg (fun d => z ((squareTorus L).edge d)) (squareTorusCorner_face L d).symm
  rw [h, Fin.sum_univ_four]
  simp [squareTorus, ofTables, squareTorusCorner, squareTorusFace, squareTorusEdge]

/-- A function on the torus that does not change in the two directions is constant. -/
theorem eq_of_forall_add_one {c : ZMod L × ZMod L → ZMod 2}
    (h : ∀ x y, c (x + 1, y) = c (x, y) ∧ c (x, y + 1) = c (x, y)) (v : ZMod L × ZMod L) :
    c v = c 0 := by
  have hx : ∀ (n : ℕ) (y : ZMod L), c (n, y) = c (0, y) := fun n y => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, (h _ _).1, ih]
  have hy : ∀ n : ℕ, c (0, n) = c (0, 0) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, (h _ _).2, ih]
  obtain ⟨x, y⟩ := v
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
  exact (hx m n).trans (hy n)

/-- Property. On the square lattice on the torus a chain of vertices has coboundary zero only if it
is constant: the product of all vertex operators is the only relation between them. -/
theorem ker_coboundary_squareTorus :
    LinearMap.ker (coboundary (squareTorus L)) = Submodule.span (ZMod 2) {1} := by
  ext c
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨c 0, funext fun v => ?_⟩
    rw [eq_of_forall_add_one L (c := c) (fun x y => ?_) v]
    · simp
    · have h0 := congrFun h (x, y, 0)
      have h1 := congrFun h (x, y, 1)
      rw [(coboundary_squareTorus L c x y).1] at h0
      rw [(coboundary_squareTorus L c x y).2] at h1
      exact ⟨(CharTwo.add_eq_zero.1 h0).symm, (CharTwo.add_eq_zero.1 h1).symm⟩
  · rintro ⟨a, rfl⟩
    refine funext fun ⟨x, y, i⟩ => ?_
    fin_cases i
    · exact (coboundary_squareTorus L _ x y).1.trans (CharTwo.add_self_eq_zero _)
    · exact (coboundary_squareTorus L _ x y).2.trans (CharTwo.add_self_eq_zero _)

/-- Property. On the square lattice on the torus a chain of faces has boundary zero only if it is
constant. -/
theorem ker_faceBoundary_squareTorus :
    LinearMap.ker (faceBoundary (squareTorus L)) = Submodule.span (ZMod 2) {1} := by
  ext c
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨c 0, funext fun v => ?_⟩
    rw [eq_of_forall_add_one L (c := c) (fun x y => ?_) v]
    · simp
    · have h0 := congrFun h (x, y + 1, 0)
      have h1 := congrFun h (x + 1, y, 1)
      rw [(faceBoundary_squareTorus L c _ _).1, add_sub_cancel_right] at h0
      rw [(faceBoundary_squareTorus L c _ _).2, add_sub_cancel_right] at h1
      exact ⟨CharTwo.add_eq_zero.1 h1, CharTwo.add_eq_zero.1 h0⟩
  · rintro ⟨a, rfl⟩
    refine funext fun ⟨x, y, i⟩ => ?_
    fin_cases i
    · exact (faceBoundary_squareTorus L _ x y).1.trans (CharTwo.add_self_eq_zero _)
    · exact (faceBoundary_squareTorus L _ x y).2.trans (CharTwo.add_self_eq_zero _)

/-- A linear map from the chains of vertices or faces that vanishes on the constant chains alone has
rank `L ^ 2 - 1`. -/
theorem finrank_range_of_ker {f : (ZMod L × ZMod L → ZMod 2) →ₗ[ZMod 2]
    (ZMod L × ZMod L × Fin 2 → ZMod 2)} (hf : LinearMap.ker f = Submodule.span (ZMod 2) {1}) :
    Module.finrank (ZMod 2) (LinearMap.range f) = L ^ 2 - 1 := by
  have h := f.finrank_range_add_finrank_ker
  rw [hf, finrank_span_singleton one_ne_zero, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, ZMod.card] at h
  rw [sq]
  omega

/-- Value. On the square lattice on the torus the coboundaries have dimension `L ^ 2 - 1`. -/
theorem finrank_range_coboundary_squareTorus :
    Module.finrank (ZMod 2) (LinearMap.range (coboundary (squareTorus L))) = L ^ 2 - 1 :=
  finrank_range_of_ker L (ker_coboundary_squareTorus L)

/-- Value. On the square lattice on the torus the boundaries of faces have dimension `L ^ 2 - 1`. -/
theorem finrank_range_faceBoundary_squareTorus :
    Module.finrank (ZMod 2) (LinearMap.range (faceBoundary (squareTorus L))) = L ^ 2 - 1 :=
  finrank_range_of_ker L (ker_faceBoundary_squareTorus L)

/-- Value. On the square lattice on the torus the cocycles have dimension `L ^ 2 + 1`, two more than
the coboundaries: the toric code encodes two qubits. -/
theorem finrank_cocycles_squareTorus :
    Module.finrank (ZMod 2) (cocycles (squareTorus L)) = L ^ 2 + 1 := by
  set A : Matrix (ZMod L × ZMod L) (ZMod L × ZMod L × Fin 2) (ZMod 2) :=
    Matrix.of (squareTorus L).dual.star
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  have hA : Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) = L ^ 2 - 1 := by
    have hT : LinearMap.range A.transpose.mulVecLin =
        LinearMap.range (faceBoundary (squareTorus L)) := by
      rw [Matrix.range_mulVecLin]
      exact (Fintype.range_linearCombination (ZMod 2) (squareTorus L).dual.star).symm
    rw [← finrank_range_faceBoundary_squareTorus L, ← hT]
    exact (Matrix.rank_transpose A).symm
  rw [hA, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod, ZMod.card,
    Fintype.card_fin] at h
  have hL : 0 < L ^ 2 := pow_pos (NeZero.pos L) 2
  change Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = _
  have h2 : L * (L * 2) = 2 * L ^ 2 := by ring
  omega

/-- Non-example. The horizontal edges at height `0`, a cycle around the torus, are not the boundary
of a chain of faces. -/
theorem row_notMem_range_faceBoundary_squareTorus :
    (fun e => if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0) ∉
      LinearMap.range (faceBoundary (squareTorus L)) := by
  rintro ⟨c, hc⟩
  have h (y : ZMod L) : c (0, y) + c (0, y - 1) = if y = 0 then 1 else 0 := by
    rw [← (faceBoundary_squareTorus L c 0 y).1, hc]
    simp
  have hs : ∑ y : ZMod L, (c (0, y) + c (0, y - 1)) = 0 := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ y : ZMod L, c (0, y - 1) = ∑ y, c (0, y) :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun y => c (0, y)
    rw [h1]
    exact CharTwo.add_self_eq_zero _
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  exact one_ne_zero hs

end Examples

end ChainSanity

end Published.ToricCode
