import Canon.Published2.GraphHomology.Basic
import Canon.Published3.CombinatorialMap.ChainComplex
import Canon.CombinatorialMap.Homology.Sanity
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tests for the chain complex of a combinatorial map

The values on small maps fix the signs: the boundary of an edge is its end minus its start, and the
boundary of a face runs around it with the face on the left. On the torus with one vertex and one
face every chain of edges is a cycle and no cycle but zero bounds.

In general a chain is a function on the edges once these are given directions, the coboundary is
the transpose of the boundary, boundaries of faces are cycles, the cycle space of a connected graph
has dimension `E - V + 1`, and the homology in the middle of the complex of a closed surface of
genus `g` has dimension `2 g`. Over `ℤ/2` the boundary maps are those of the chains modulo 2.
-/

namespace Published3

namespace CombinatorialMap

namespace ChainComplexTest

open CombinatorialMapB CombinatorialMapB.BasicTest Module

/-! ### Values on small maps -/

/-- Non-example: a function with the same value at both ends of an edge is no integral chain. -/
theorem one_notMem_edgeChains : (fun _ => 1) ∉ edgeChains ℤ segmentSphere :=
  fun h => absurd (h 0) (by decide)

/-- Example: the edge of the segment directed from the vertex `0` to the vertex `1` is an integral
chain. -/
theorem segment_edge_mem_edgeChains :
    (fun d : Fin 2 => if d = 0 then 1 else -1) ∈ edgeChains ℤ segmentSphere :=
  show ∀ d, _ by decide

/-- Value: on the segment the coefficient of the edge from `0` to `1` is the value of the boundary
at `1`, the end of the edge, and minus its value at `0`. -/
theorem segment_boundary (c : edgeChains ℤ segmentSphere) :
    boundary ℤ segmentSphere c 1 = c.1 0 ∧ boundary ℤ segmentSphere c 0 = -c.1 0 := by
  have h0 : boundary ℤ segmentSphere c 0 = c.1 1 := by
    show ∑ d with segmentSphere.vert d = 0, c.1 (segmentSphere.flip d) = _
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [segmentSphere, ofTables]
  have h1 : boundary ℤ segmentSphere c 1 = c.1 0 := by
    show ∑ d with segmentSphere.vert d = 1, c.1 (segmentSphere.flip d) = _
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [segmentSphere, ofTables]
  exact ⟨h1, h0.trans (c.2 0)⟩

/-- Value: on the segment the coboundary of a function takes at the edge from `0` to `1` its value
at `1` minus its value at `0`. -/
theorem segment_coboundary (f : Fin 2 → ℤ) : (coboundary ℤ segmentSphere f).1 0 = f 1 - f 0 :=
  rfl

/-- Value: on the theta graph the three edges from the vertex `0` to the vertex `1`, with
coefficients, form a cycle exactly when the sum of these coefficients is zero. -/
theorem theta_mem_cycleSpace (c : edgeChains ℤ thetaSphere) :
    c ∈ cycleSpace ℤ thetaSphere ↔ c.1 0 + c.1 1 + c.1 2 = 0 := by
  have h3 : c.1 3 = -c.1 0 := c.2 0
  have h4 : c.1 4 = -c.1 1 := c.2 1
  have h5 : c.1 5 = -c.1 2 := c.2 2
  have h0 : boundary ℤ thetaSphere c 0 = c.1 3 + c.1 4 + c.1 5 := by
    show ∑ d with thetaSphere.vert d = 0, c.1 (thetaSphere.flip d) = _
    rw [Finset.sum_filter, Fin.sum_univ_six]
    simp [thetaSphere, ofTables]
  have h1 : boundary ℤ thetaSphere c 1 = c.1 0 + c.1 1 + c.1 2 := by
    show ∑ d with thetaSphere.vert d = 1, c.1 (thetaSphere.flip d) = _
    rw [Finset.sum_filter, Fin.sum_univ_six]
    simp [thetaSphere, ofTables]
  constructor
  · intro h
    rw [← h1]
    exact congrFun (LinearMap.mem_ker.1 h) 1
  · intro h
    refine LinearMap.mem_ker.2 (funext fun v => ?_)
    fin_cases v
    · refine h0.trans ?_
      show c.1 3 + c.1 4 + c.1 5 = 0
      omega
    · exact h1.trans h

/-- Value: the boundary of the face `0` of the theta graph on the sphere runs along the edge `0`
from the vertex `0` to the vertex `1` and comes back along the edge `1`. -/
theorem theta_faceBoundary :
    (faceBoundary ℤ thetaSphere (Pi.single 0 1)).1 = ![1, -1, 0, -1, 1, 0] :=
  funext (by decide)

/-- Non-example: on the torus with one vertex and one face every chain of edges is a cycle, and no
cycle but zero is the boundary of a chain of faces. -/
theorem torus_cycleSpace : cycleSpace ℤ torus = ⊤ ∧ faceBoundary ℤ torus = 0 := by
  constructor
  · refine LinearMap.ker_eq_top.2 (LinearMap.ext fun c => funext fun _ => ?_)
    have h2 : c.1 2 = -c.1 0 := c.2 0
    have h3 : c.1 3 = -c.1 1 := c.2 1
    show c.1 2 + (c.1 3 + (c.1 0 + (c.1 1 + 0))) = 0
    rw [h2, h3]
    ring
  · exact LinearMap.ext fun z => Subtype.ext (funext fun d => sub_self _)

/-! ### General properties -/

section General

variable {R : Type*} [CommRing R] {D V E F : Type*} [Fintype D]

/-- Property: when every edge is given a direction, by the dart `o e` at which it starts, a chain is
the same as a function on the edges. -/
theorem edgeChains_bijective (M : CombinatorialMapB D V E F) (o : E → D)
    (ho : ∀ e, M.edge (o e) = e) :
    Function.Bijective fun (c : edgeChains R M) (e : E) => c.1 (o e) := by
  classical
  have key : ∀ d, d = o (M.edge d) ∨ d = M.flip (o (M.edge d)) := fun d =>
    (M.edge_eq_iff _ _).1 (ho (M.edge d))
  constructor
  · intro a b h
    refine Subtype.ext (funext fun d => ?_)
    have hd : a.1 (o (M.edge d)) = b.1 (o (M.edge d)) := congrFun h (M.edge d)
    rcases key d with h1 | h1
    · rw [h1]; exact hd
    · rw [h1, a.2, b.2, hd]
  · intro x
    refine ⟨⟨fun d => if d = o (M.edge d) then x (M.edge d) else -x (M.edge d), fun d => ?_⟩,
      funext fun e => ?_⟩
    · have he : M.edge (M.flip d) = M.edge d := ((M.edge_eq_iff d _).2 (Or.inr rfl)).symm
      simp only [he]
      rcases key d with h1 | h1
      · have h2 : M.flip d ≠ o (M.edge d) := fun h => M.flip_ne d (h.trans h1.symm)
        rw [if_neg h2, if_pos h1]
      · have h2 : M.flip d = o (M.edge d) := by
          conv_lhs => rw [h1]
          exact M.flip_flip _
        have h3 : d ≠ o (M.edge d) := fun h => M.flip_ne d (h2.trans h.symm)
        rw [if_pos h2, if_neg h3, neg_neg]
    · simp only [ho, if_true]

/-- Property: over `ℤ/2` a chain is a function with the same value at the two ends of every
edge. -/
theorem mem_edgeChains_zmodTwo (M : CombinatorialMapB D V E F) (c : D → ZMod 2) :
    c ∈ edgeChains (ZMod 2) M ↔ ∀ d, c (M.flip d) = c d :=
  forall_congr' fun d => by rw [ZMod.neg_eq_self_mod_two]

/-- Property: the boundary of an edge with a direction, given by the dart `d` at which it starts,
is its end minus its start. -/
theorem boundary_dart [DecidableEq D] [DecidableEq V] (M : CombinatorialMapB D V E F) (d : D)
    (c : edgeChains R M) (hc : c.1 = Pi.single d 1 - Pi.single (M.flip d) 1) :
    boundary R M c = Pi.single (M.vert (M.flip d)) 1 - Pi.single (M.vert d) 1 := by
  funext v
  have h1 : ∀ x, M.flip x = d ↔ x = M.flip d := fun x =>
    ⟨fun h => by rw [← h, M.flip_flip], fun h => by rw [h, M.flip_flip]⟩
  have h2 : ∀ x, M.flip x = M.flip d ↔ x = d := fun x => M.flip.injective.eq_iff
  show ∑ x with M.vert x = v, c.1 (M.flip x) = _
  simp only [hc, Pi.sub_apply, Pi.single_apply, h1, h2]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

/-- Property: the coboundary is the transpose of the boundary. For a chain `c` and a function `f` on
the vertices, the product of `c` with the coboundary of `f`, summed over the edges, is the product
of the boundary of `c` with `f`, summed over the vertices. -/
theorem sum_mul_coboundary [Fintype V] [DecidableEq V] [Fintype E] (M : CombinatorialMapB D V E F)
    (o : E → D) (ho : ∀ e, M.edge (o e) = e) (c : edgeChains R M) (f : V → R) :
    ∑ e, c.1 (o e) * (coboundary R M f).1 (o e) = ∑ v, boundary R M c v * f v := by
  classical
  have h1 : ∑ v, boundary R M c v * f v = ∑ d, c.1 (M.flip d) * f (M.vert d) := by
    rw [← Finset.sum_fiberwise Finset.univ M.vert]
    refine Finset.sum_congr rfl fun v _ => ?_
    show (∑ d with M.vert d = v, c.1 (M.flip d)) * f v = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.1 hd).2]
  have h2 : ∀ e, (Finset.univ.filter fun d => M.edge d = e) = {o e, M.flip (o e)} := fun e => by
    ext d
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact (M.edge_eq_iff _ _).1 ((ho e).trans h.symm)
    · intro h
      exact ⟨Finset.mem_univ _, ((M.edge_eq_iff _ _).2 h).symm.trans (ho e)⟩
  rw [h1, ← Finset.sum_fiberwise Finset.univ M.edge]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h2, Finset.sum_pair fun h => M.flip_ne _ h.symm, M.flip_flip, c.2 (o e)]
  show c.1 (o e) * (f (M.vert (M.flip (o e))) - f (M.vert (o e))) = _
  ring

/-- Link: up to sign, the boundary of a chain of faces is its coboundary on the dual map. -/
theorem faceBoundary_eq (M : CombinatorialMapB D V E F) (z : F → R) :
    (faceBoundary R M z).1 = -(coboundary R M.dual z).1 :=
  funext fun d => (neg_sub (z (M.face (M.flip d))) (z (M.face d))).symm

/-- Property: the boundary of a chain of faces is a cycle. -/
theorem faceBoundary_mem_cycleSpace [DecidableEq V] (M : CombinatorialMapB D V E F) (z : F → R) :
    faceBoundary R M z ∈ cycleSpace R M := by
  refine LinearMap.mem_ker.2 (funext fun v => ?_)
  show ∑ d with M.vert d = v, (z (M.face (M.flip d)) - z (M.face (M.flip (M.flip d)))) = 0
  simp only [M.flip_flip]
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp M.rot (fun d => if M.vert d = v then z (M.face (M.flip d)) else 0)]
  simp only [ChainTest.vert_rot, ChainTest.face_flip_rot]

/-- Property: on a connected surface the coboundary of a function on the vertices vanishes exactly
when the function is constant. -/
theorem coboundary_eq_zero_iff (M : CombinatorialMapB D V E F)
    (h : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') (f : V → R) :
    coboundary R M f = 0 ↔ ∀ v w, f v = f w := by
  constructor
  · intro hf v w
    obtain ⟨d, rfl⟩ := M.vert_surjective v
    obtain ⟨d', rfl⟩ := M.vert_surjective w
    obtain ⟨s, hs, rfl⟩ := h d d'
    have key : ∀ d, f (M.vert (s d)) = f (M.vert d) := by
      induction hs using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact fun d => congrArg f (ChainTest.vert_rot M d)
        · rw [Set.mem_singleton_iff.1 hx]
          exact fun d => sub_eq_zero.1 (congrFun (congrArg Subtype.val hf) d)
      | one => exact fun _ => rfl
      | mul x y _ _ hx hy => exact fun d => (hx _).trans (hy d)
      | inv x _ hx =>
        intro d
        rw [← hx (x⁻¹ d), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    exact (key d).symm
  · exact fun hf => Subtype.ext (funext fun d => sub_eq_zero.2 (hf _ _))

/-- Link: the chains of edges and their boundary are those of the graph of the map, whose oriented
edges are the darts. -/
theorem boundary_eq_graphHomology [DecidableEq V] (M : CombinatorialMapB D V E F) :
    ∃ Γ : LinkGraph V D, Γ.reverse = M.flip ∧ Γ.source = M.vert ∧
      edgeChains R M = Published2.GraphHomology.chains R Γ ∧
      ∀ c h h', boundary R M ⟨c, h⟩ = Published2.GraphHomology.boundary R Γ ⟨c, h'⟩ := by
  refine ⟨⟨M.flip, M.flip_flip, M.flip_ne, M.vert ∘ M.flip⟩, rfl, funext fun d =>
    congrArg M.vert (M.flip_flip d),
    Submodule.ext fun c => ⟨fun h => ⟨Set.toFinite _, h⟩, And.right⟩,
    fun c h h' => funext fun v => ?_⟩
  refine Eq.trans ?_ (finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)).symm
  refine Finset.sum_equiv M.flip (fun d => ?_) fun d _ => rfl
  simp [M.flip_flip]

/-- Link: over `ℤ/2` the boundary of a chain of edges is the official boundary modulo 2. -/
theorem boundary_zmodTwo [Fintype E] [DecidableEq V] [DecidableEq E] (M : CombinatorialMapB D V E F)
    (c : edgeChains (ZMod 2) M) (z : E → ZMod 2) (hc : ∀ d, c.1 d = z (M.edge d)) :
    boundary (ZMod 2) M c = M.boundary z := by
  funext v
  rw [HomologyTest.boundary_apply]
  exact Finset.sum_congr rfl fun d _ => ((mem_edgeChains_zmodTwo M c.1).1 c.2 d).trans (hc d)

/-- Link: over `ℤ/2` the boundary of a face is its official boundary modulo 2, the star of the face
in the dual map. -/
theorem faceBoundary_zmodTwo [DecidableEq E] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (d : D) : (faceBoundary (ZMod 2) M (Pi.single p 1)).1 d = M.dual.star p (M.edge d) := by
  rw [ChainTest.dual_star_edge]
  show (Pi.single p 1 : F → ZMod 2) _ - (Pi.single p 1 : F → ZMod 2) _ = _
  rw [Pi.single_apply, Pi.single_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  rfl

variable (K : Type*) [Field K]

/-- The rank of the coboundary map on a connected surface is the number of vertices minus one. -/
theorem finrank_range_coboundary [Fintype V] (M : CombinatorialMapB D V E F) [Nonempty V]
    (h : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') :
    finrank K (LinearMap.range (coboundary K M)) + 1 = Fintype.card V := by
  have hk : LinearMap.ker (coboundary K M) = Submodule.span K {fun _ => 1} := by
    ext f
    rw [LinearMap.mem_ker, coboundary_eq_zero_iff M h, Submodule.mem_span_singleton]
    constructor
    · intro hf
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨f v, funext fun w => (mul_one _).trans (hf v w)⟩
    · rintro ⟨a, rfl⟩ v w
      rfl
  have h1 : finrank K (LinearMap.ker (coboundary K M)) = 1 := by
    rw [hk]
    refine finrank_span_singleton fun h => ?_
    obtain ⟨v⟩ := ‹Nonempty V›
    exact one_ne_zero (congrFun h v)
  have h2 := (coboundary K M).finrank_range_add_finrank_ker
  rw [h1, finrank_fintype_fun_eq_card] at h2
  exact h2

/-- The boundary map and the coboundary map have the same rank. -/
theorem finrank_range_boundary [Fintype V] [DecidableEq V] [Fintype E]
    (M : CombinatorialMapB D V E F) :
    finrank K (LinearMap.range (boundary K M)) = finrank K (LinearMap.range (coboundary K M)) := by
  classical
  obtain ⟨o, ho⟩ := M.edge_surjective.hasRightInverse
  let φ : edgeChains K M ≃ₗ[K] (E → K) :=
    LinearEquiv.ofBijective (LinearMap.funLeft K K o ∘ₗ (edgeChains K M).subtype)
      (edgeChains_bijective M o ho)
  let B : (E → K) →ₗ[K] V → K := boundary K M ∘ₗ φ.symm.toLinearMap
  let C : (V → K) →ₗ[K] E → K := φ.toLinearMap ∘ₗ coboundary K M
  have hBC : LinearMap.toMatrix' C = (LinearMap.toMatrix' B).transpose := by
    ext e v
    have := sum_mul_coboundary M o ho (φ.symm (Pi.single e 1)) (Pi.single v 1)
    have h3 : ∀ e', (φ.symm (Pi.single e 1)).1 (o e') = (Pi.single e 1 : E → K) e' := fun e' =>
      congrFun (φ.apply_symm_apply (Pi.single e 1)) e'
    simp only [h3, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    exact this
  have hB : finrank K (LinearMap.range B) = finrank K (LinearMap.range (boundary K M)) := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  have hC : finrank K (LinearMap.range C) = finrank K (LinearMap.range (coboundary K M)) := by
    rw [LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq φ _
  rw [← hB, ← hC, ← Matrix.toLin'_toMatrix' B, ← Matrix.toLin'_toMatrix' C]
  have := Matrix.rank_transpose (LinearMap.toMatrix' B)
  rw [← hBC] at this
  exact this.symm

/-- Property: for a connected graph the dimension of the cycle space is the number of edges minus
the number of vertices plus one. -/
theorem finrank_cycleSpace [Fintype V] [DecidableEq V] [Fintype E] [Nonempty V]
    (M : CombinatorialMapB D V E F)
    (h : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') :
    finrank K (cycleSpace K M) + Fintype.card V = Fintype.card E + 1 := by
  obtain ⟨o, ho⟩ := M.edge_surjective.hasRightInverse
  have h1 : finrank K (edgeChains K M) = Fintype.card E := by
    rw [← finrank_fintype_fun_eq_card K]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (LinearMap.funLeft K K o ∘ₗ (edgeChains K M).subtype) (edgeChains_bijective M o ho))
  have h2 := (boundary K M).finrank_range_add_finrank_ker
  have h3 := finrank_range_coboundary K M h
  rw [h1, finrank_range_boundary] at h2
  show finrank K (LinearMap.ker (boundary K M)) + _ = _
  omega

/-- Property: the homology in the middle of the chain complex of a closed surface of genus `g` has
dimension `2 g`: the cycle space exceeds the space of boundaries of chains of faces by `2 g`. -/
theorem finrank_cycleSpace_of_hasGenus [Fintype V] [DecidableEq V] [Fintype E] [Fintype F]
    (M : CombinatorialMapB D V E F) (g : ℕ) (hg : M.HasGenus g) :
    finrank K (cycleSpace K M) = finrank K (LinearMap.range (faceBoundary K M)) + 2 * g := by
  obtain ⟨_, h2, _⟩ := hasGenus_dual M hg
  obtain ⟨⟨d⟩, h1, hχ⟩ := hg
  have : Nonempty V := ⟨M.vert d⟩
  have : Nonempty F := ⟨M.face d⟩
  have e1 := finrank_cycleSpace K M h1
  have e2 := finrank_range_coboundary K M.dual h2
  have e3 : finrank K (LinearMap.range (faceBoundary K M)) =
      finrank K (LinearMap.range (-coboundary K M.dual)) :=
    congrArg (fun f : (F → K) →ₗ[K] edgeChains K M.dual => finrank K (LinearMap.range f))
      (LinearMap.ext fun z => Subtype.ext (faceBoundary_eq M z))
  rw [LinearMap.range_neg] at e3
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hχ
  omega

end General

end ChainComplexTest

end CombinatorialMap

end Published3
