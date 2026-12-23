/-
Tests of the Turaev–Viro invariant of a pseudo 3-manifold.
-/
import Canon.TuraevViro.PseudoManifold
import Canon.TuraevViro.Invariant.Sanity
import Canon.Topology.PiecewiseLinear.Pachner.Sanity
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic.Sanity
import Canon.Lemmas.TuraevViro.ComplexStateSum
import Canon.Lemmas.PL.ConeNeighborhood

/-!
# Tests of the Turaev–Viro invariant of a pseudo 3-manifold

The state sum `TV_q(M, T)` of a triangulation is the relation
`TuraevViro.GluedTetrahedra.IsStateSum T r q v`, and the invariant `TV_r(M; q)` is the relation
`TuraevViro.IsInvariant M r q v` between a space, a level, a root of unity and a number.  That a
pseudo 3-manifold with a triangulation has a value is the invariance theorem of Turaev and Viro,
which is not proved here; the tests say what the two relations and their helpers determine.

* The factor of an inner vertex: at a root of unity `q` whose square is a primitive `r`-th root of
  unity, `η⁻¹ = (q - q⁻¹)² / (-2r)`, the square `η_r²` of the normalising constant of the state
  sums of Kauffman and Lins; it is `1/2` at the level `3`.
* Vertices and inner vertices: the vertices are as many as the vertices that are not ideal; on a
  3-manifold all of them are inner and every triangulation without ideal vertices is one in the
  sense used for pseudo 3-manifolds; the singular points of a triangulated space are finitely
  many; the vertices are the inner vertices and the singular points.
* The state sum: a triangulation has exactly one, computed with any square root of `q`; on a
  3-manifold it is the state sum `turaevViro`, the invariant `TV_r` of the triangulated manifold;
  in general the two differ by the factors of the singular points; values on the doubled
  tetrahedron, on the 3-sphere (`1/2` at the level `3`) and on the empty space.
* The weights: the state sum does not depend on the numbering of the vertices of the tetrahedra,
  by the symmetry of the tetrahedral coefficients, that is of the quantum `6j`-symbols, under the
  symmetries of the tetrahedron, nor on the side from which the edges of a face are read; and a
  value at the level `5`, on the rotated tetrahedron with its vertex ideal, in which tetrahedral
  coefficients of colours up to `3` enter.
* The invariant: it has at most one value, the state sum of every triangulation; it is `1` on the
  empty space; on the 3-sphere at the level `3` it can only be `1/2`; on a closed 3-manifold it
  is the common value of the state sums `turaevViro` of the triangulations without ideal
  vertices; it depends on the space up to homeomorphism only; a space that is not compact, a
  one-point space, the levels below `3` and `q = 1` have none; and `exp(2πi/r)` is an admissible
  root of unity exactly for odd `r`.
-/

namespace TuraevViro.PseudoManifoldSanity

open GluedTetrahedra GluedTetrahedraSanity

variable {M : Type*} [TopologicalSpace M]

/-! ### The factor of an inner vertex -/

/-- When `q²` is a primitive `r`-th root of unity, `r ≥ 2`, the factor `η⁻¹` of an inner vertex
is `(q - q⁻¹)² / (-2r)`, which is the square `η_r²` of the normalising constant of the state sums
`turaevViro` of Kauffman and Lins at `q = A²`. -/
theorem inv_spinGlobalDimension {r : ℕ} {q : ℂˣ} (hr : 2 ≤ r) (hq : IsPrimitiveRoot (q ^ 2) r) :
    (QuantumGroup.spinGlobalDimension q r)⁻¹ = ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2 / (-2 * r) := by
  have e := QuantumGroup.Sanity.sub_inv_sq_mul_spinGlobalDimension hq hr
  have hη := QuantumGroup.Sanity.spinGlobalDimension_ne_zero hq hr
  have hr0 : (-2 * (r : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (by omega))
  rw [Units.val_inv_eq_inv_val, eq_div_iff hr0, ← e]
  field_simp

/-- At the level `3`, at a root of unity `q` whose square is a primitive cube root of unity, the
factor of an inner vertex is `1/2`: there `η = [1]² + [2]² = 2`. -/
theorem inv_spinGlobalDimension_three {q : ℂˣ} (hq : IsPrimitiveRoot (q ^ 2) 3) :
    (QuantumGroup.spinGlobalDimension q 3)⁻¹ = 1 / 2 := by
  rw [QuantumGroup.Sanity.spinGlobalDimension_three_of_isTuraevViroRoot hq]
  norm_num

/-! ### Vertices, inner vertices and triangulations of pseudo 3-manifolds -/

/-- The vertices of a triangulation, as points of the space, are as many as its vertices that are
not ideal. -/
theorem ncard_vertexPoints (T : GluedTetrahedra M) :
    T.vertexPoints.ncard = Nat.card T.Vertex := by
  rw [← card_vertex_points T]
  have : T.vertexPoints = T.homeo '' {z : T.realization | ∃ (t : T.Tet) (a : Fin 4)
      (h : (Pi.single a 1 : Fin 4 → ℝ) ∈ T.cell t),
        z = Quot.mk T.GlueStep ⟨t, ⟨Pi.single a 1, h⟩⟩} := by
    ext p
    constructor
    · rintro ⟨t, a, h, rfl⟩
      exact ⟨_, ⟨t, a, h, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨t, a, h, rfl⟩, rfl⟩
      exact ⟨t, a, h, rfl⟩
  rw [this, Set.ncard_image_of_injective _ T.homeo.injective, Nat.card_coe_set_eq]

/-- A triangulation has finitely many vertices in the space. -/
theorem finite_vertexPoints (T : GluedTetrahedra M) : T.vertexPoints.Finite := by
  have : T.vertexPoints ⊆ Set.range fun x : {x : T.Tet × Fin 4 //
      (Pi.single x.2 1 : Fin 4 → ℝ) ∈ T.cell x.1} =>
        T.homeo (Quot.mk _ ⟨x.1.1, ⟨Pi.single x.1.2 1, x.2⟩⟩) := by
    rintro p ⟨t, a, ha, rfl⟩
    exact ⟨⟨(t, a), ha⟩, rfl⟩
  exact (Set.finite_range _).subset this

/-- A triangulation all of whose vertices are ideal has no vertex in the space. -/
theorem vertexPoints_eq_empty (T : GluedTetrahedra M) (h : ∀ t a, T.ideal t a) :
    T.vertexPoints = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, a, ha, -⟩
  exact single_not_mem_cell_of_ideal T (h t a) ha

/-- On a 3-manifold no point is singular: every vertex of a triangulation is an inner vertex. -/
theorem innerVertices_eq_vertexPoints [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (T : GluedTetrahedra M) : T.innerVertices = T.vertexPoints :=
  Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, not_isConeSingularPoint_of_chartedSpace p⟩⟩

/-- On a 3-manifold the inner vertices of a triangulation are as many as its vertices that are
not ideal, the number `|V|` of the state sums `turaevViro`. -/
theorem ncard_innerVertices [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (T : GluedTetrahedra M) : T.innerVertices.ncard = Nat.card T.Vertex := by
  rw [innerVertices_eq_vertexPoints, ncard_vertexPoints]

/-- On a 3-manifold, where no point is singular, the triangulations in the sense used for pseudo
3-manifolds are the triangulations by glued tetrahedra without ideal vertices. -/
theorem isPseudoTriangulation_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (T : GluedTetrahedra M) : T.IsPseudoTriangulation ↔ ∀ t a, ¬ T.ideal t a :=
  ⟨fun h => h.1, fun h => ⟨h, fun p hp => absurd hp (not_isConeSingularPoint_of_chartedSpace p)⟩⟩

/-- The singular points of a space with a triangulation in the sense used for pseudo 3-manifolds
are finitely many: they are vertices. -/
theorem finite_setOf_isConeSingularPoint {T : GluedTetrahedra M} (h : T.IsPseudoTriangulation) :
    {p : M | IsConeSingularPoint p}.Finite :=
  (finite_vertexPoints T).subset h.2

/-- The vertices of a triangulation of a pseudo 3-manifold are its inner vertices and the
singular points of the space: the number `|V|` of vertices of the state sums `turaevViro` is the
number of inner vertices plus the number of singular points. -/
theorem ncard_innerVertices_add_ncard_singular {T : GluedTetrahedra M}
    (h : T.IsPseudoTriangulation) :
    T.innerVertices.ncard + {p : M | IsConeSingularPoint p}.ncard = Nat.card T.Vertex := by
  rw [← ncard_vertexPoints]
  have hu : T.vertexPoints = T.innerVertices ∪ {p : M | IsConeSingularPoint p} := by
    ext p
    constructor
    · intro hp
      by_cases hs : IsConeSingularPoint p
      · exact Or.inr hs
      · exact Or.inl ⟨hp, hs⟩
    · rintro (hp | hp)
      · exact hp.1
      · exact h.2 p hp
  have hd : Disjoint T.innerVertices {p : M | IsConeSingularPoint p} :=
    Set.disjoint_left.2 fun p hp hs => hp.2 hs
  rw [hu, Set.ncard_union_eq hd ((finite_vertexPoints T).subset fun p hp => hp.1)
    (finite_setOf_isConeSingularPoint h)]

/-- A triangulation with an ideal vertex, such as the partially ideal triangulation of the closed
3-ball by two tetrahedra, is not a triangulation in the sense used for pseudo 3-manifolds. -/
theorem not_isPseudoTriangulation_closedBall :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      SameGluing (doubled fun a => a = 0) T ∧ ¬ T.IsPseudoTriangulation := by
  obtain ⟨e, -⟩ := exists_realization_doubled_homeomorph_closedBall
  exact ⟨{ doubled fun a => a = 0 with homeo := e }, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
    fun h => h.1 false 0 rfl⟩

/-! ### The state sum -/

/-- The state sum of a triangulation at `q` is computed with any one square root `A` of `q`. -/
theorem isStateSum_iff_of_sq (T : GluedTetrahedra M) (r : ℕ) {q A : ℂˣ} (hA : A ^ 2 = q)
    (v : ℂ) :
    T.IsStateSum r q v ↔
      (QuantumGroup.spinGlobalDimension q r)⁻¹ ^ T.innerVertices.ncard *
        ∑ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c = v := by
  refine ⟨fun h => h A hA, fun h B hB => ?_⟩
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun c _ => kauffmanLinsWeight_congr T (hB.trans hA.symm) c

/-- A triangulation has exactly one state sum at each level and each `q`: the unit `q` has a
square root, and the sum does not depend on which one is taken. -/
theorem existsUnique_isStateSum (T : GluedTetrahedra M) (r : ℕ) (q : ℂˣ) :
    ∃! v, T.IsStateSum r q v := by
  obtain ⟨A, hA⟩ := exists_sq_eq q
  exact ⟨_, (isStateSum_iff_of_sq T r hA _).2 rfl,
    fun v hv => ((isStateSum_iff_of_sq T r hA v).1 hv).symm⟩

/-- On a 3-manifold, at a root of unity `q = A²` whose square is a primitive `r`-th root of unity,
the state sum of a triangulation is the state sum `turaevViro` of Kauffman and Lins at `A`: all
its vertices are inner vertices, and `η⁻¹` is the factor `η_r²` of a vertex there. -/
theorem isStateSum_iff_turaevViro [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (T : GluedTetrahedra M) {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot ((A ^ 2) ^ 2) r) (v : ℂ) :
    T.IsStateSum r (A ^ 2) v ↔ T.turaevViro r A = v := by
  rw [isStateSum_iff_of_sq T r rfl, ncard_innerVertices, inv_spinGlobalDimension hr hA]
  rfl

/-- On a 3-manifold, at such a root of unity, the invariant `TV_r` of the triangulated manifold
is its state sum. -/
theorem isStateSum_invariant [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (T : GluedTetrahedra M) {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot ((A ^ 2) ^ 2) r) : T.IsStateSum r (A ^ 2) (T.invariant r A) :=
  (isStateSum_iff_turaevViro T hr hA _).2 rfl

/-- For a triangulation of a pseudo 3-manifold the state sum `turaevViro` of Kauffman and Lins,
which counts all vertices, is the state sum of the triangulation times the factor `η⁻¹` for each
singular point. -/
theorem turaevViro_eq_of_isStateSum {T : GluedTetrahedra M} (h : T.IsPseudoTriangulation)
    {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot ((A ^ 2) ^ 2) r) {v : ℂ}
    (hv : T.IsStateSum r (A ^ 2) v) :
    T.turaevViro r A =
      (QuantumGroup.spinGlobalDimension (A ^ 2) r)⁻¹ ^ {p : M | IsConeSingularPoint p}.ncard *
        v := by
  rw [← hv A rfl, turaevViro, ← ncard_innerVertices_add_ncard_singular h, pow_add,
    inv_spinGlobalDimension hr hA]
  ring

/-- On the doubled tetrahedron with all four vertices ideal, which has no vertex in its space,
the state sum at the level `3` is the sum `1 + 7 [2]²` of the weights of its eight admissible
colourings, at every `q` with `[2] ≠ 0`. -/
theorem isStateSum_doubledTetrahedron_ideal (q : ℂˣ)
    (h : QuantumGroup.qInt q 2 ≠ (0 : ℂ)) :
    (doubledTetrahedron fun _ => True).IsStateSum 3 q
      (1 + 7 * QuantumGroup.qInt q 2 ^ 2) := by
  intro A hA
  subst hA
  have hV : (doubledTetrahedron fun _ => True).innerVertices = ∅ :=
    Set.eq_empty_of_subset_empty fun p hp =>
      (vertexPoints_eq_empty (doubledTetrahedron fun _ => True) fun _ _ => trivial) ▸ hp.1
  rw [hV, Set.ncard_empty, pow_zero, one_mul, doubledTetrahedron.sum_kauffmanLinsWeight_three A h]

/-- At a root of unity `q` whose square is a primitive cube root of unity this state sum is `8`:
each of the eight admissible colourings has the weight `1`. -/
theorem isStateSum_doubledTetrahedron_ideal_three {q : ℂˣ}
    (hq : IsPrimitiveRoot (q ^ 2) 3) :
    (doubledTetrahedron fun _ => True).IsStateSum 3 q 8 := by
  have hq2 := qInt_two_sq hq
  have h0 : QuantumGroup.qInt q 2 ≠ (0 : ℂ) := fun h => by
    rw [h] at hq2
    norm_num at hq2
  have := isStateSum_doubledTetrahedron_ideal q h0
  rw [hq2] at this
  norm_num at this
  exact this

/-- The number `1`, the weight of the colouring zero alone, is not the state sum at the level `3`
of the doubled tetrahedron with all four vertices ideal. -/
theorem not_isStateSum_doubledTetrahedron_ideal_three_one {q : ℂˣ}
    (hq : IsPrimitiveRoot (q ^ 2) 3) :
    ¬ (doubledTetrahedron fun _ => True).IsStateSum 3 q 1 := fun h => by
  have := (existsUnique_isStateSum (doubledTetrahedron fun _ => True) 3 q).unique h
    (isStateSum_doubledTetrahedron_ideal_three hq)
  norm_num at this

/-- Example. The doubled tetrahedron, two tetrahedra glued along their boundaries, is a
triangulation of the 3-sphere in the sense used for pseudo 3-manifolds.  Its four vertices are
inner vertices, and its state sum at the level `3`, at every `q` whose square is a primitive cube
root of unity, is `1/2`: the eight admissible colourings have the weight `1` and the factor of a
vertex is `1/2`. -/
theorem exists_isPseudoTriangulation_sphere :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SameGluing (doubled fun _ => False) T ∧ T.IsPseudoTriangulation ∧
        T.innerVertices.ncard = 4 ∧
          ∀ q : ℂˣ, IsPrimitiveRoot (q ^ 2) 3 → T.IsStateSum 3 q (1 / 2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨e⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  let T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    { doubled fun _ => False with homeo := e }
  have hV : Nat.card T.Vertex = 4 := card_vertex_doubled_of_forall_not
  refine ⟨T, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, (isPseudoTriangulation_iff T).2
    fun _ _ h => h, (ncard_innerVertices T).trans hV, fun q hq => ?_⟩
  obtain ⟨A, rfl⟩ := exists_sq_eq q
  refine (isStateSum_iff_turaevViro T (by norm_num) hq _).2 ?_
  have hq2 := qInt_two_sq hq
  have h0 : QuantumGroup.qInt (A ^ 2) 2 ≠ (0 : ℂ) := fun h => by
    rw [h] at hq2
    norm_num at hq2
  show (doubledTetrahedron fun _ => False).turaevViro 3 A = 1 / 2
  rw [doubledTetrahedron.turaevViro_level_three A h0, hq2, val_sub_val_inv_sq hq,
    Nat.card_eq_fintype_card]
  norm_num [Fintype.card_subtype_compl]

/-- The state sum of a triangulation of an empty space is `1` at every level and every `q`: there
are no tetrahedra, the only colouring is the empty one, and all products are empty. -/
theorem isStateSum_of_isEmpty [IsEmpty M] (T : GluedTetrahedra M) (r : ℕ) (q : ℂˣ) :
    T.IsStateSum r q 1 := by
  intro A _
  rw [Set.eq_empty_of_isEmpty T.innerVertices, Set.ncard_empty, pow_zero, one_mul,
    sum_kauffmanLinsWeight_of_isEmpty]

/-! ### The weights: symmetries and a value at the level 5 -/

/-- The trihedral coefficient depends only on the multiset of its three colours. -/
theorem theta_congr {K : Type*} [Field K] (A : Kˣ) {i j k i' j' k' : ℕ}
    (h : ({i, j, k} : Multiset ℕ) = {i', j', k'}) : theta A i j k = theta A i' j' k' := by
  have hs : i + j + k = i' + j' + k' := by
    have := congrArg Multiset.sum h
    simpa [Multiset.insert_eq_cons, add_assoc] using this
  rw [theta_eq, theta_eq, h, hs]

/-- The trihedral coefficient of a face does not depend on the side from which its three edges
are read: the two sides of a face carry the same three colours. -/
theorem theta_side {K : Type*} [Field K] (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ)
    (f : T.Face) (s : Bool) :
    theta A (T.sideColours c (T.side (f, false))).1 (T.sideColours c (T.side (f, false))).2.1
        (T.sideColours c (T.side (f, false))).2.2 =
      theta A (T.sideColours c (T.side (f, s))).1 (T.sideColours c (T.side (f, s))).2.1
        (T.sideColours c (T.side (f, s))).2.2 := by
  cases s
  · rfl
  · refine theta_congr A ?_
    rw [T.sideColours_multiset, T.sideColours_multiset]
    exact (T.sideMultiset_glue c f).symm

/-- The tetrahedral coefficient of the colours of the six edges of a tetrahedron does not depend
on the numbering of its vertices: for every permutation `σ` of the vertices it is the coefficient
of the colours of the edges `{σ 0, σ 1}`, `{σ 0, σ 2}`, `{σ 1, σ 2}`, `{σ 2, σ 3}`, `{σ 1, σ 3}`,
`{σ 0, σ 3}`.  This is the symmetry of the tetrahedral coefficient, and with it of the quantum
`6j`-symbol, under the 24 symmetries of the tetrahedron: the transposition of `0` and `1` and the
rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` generate the permutations of the vertices, and each of the two acts
on the six colours by a symmetry of the coefficient. -/
theorem tet_colour_perm {K : Type*} [Field K] (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ)
    (t : T.Tet) (σ : Equiv.Perm (Fin 4)) :
    tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
        (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
        (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide)) =
      tet A (T.colour c t (σ 0) (σ 1) (σ.injective.ne (by decide)))
        (T.colour c t (σ 0) (σ 2) (σ.injective.ne (by decide)))
        (T.colour c t (σ 1) (σ 2) (σ.injective.ne (by decide)))
        (T.colour c t (σ 2) (σ 3) (σ.injective.ne (by decide)))
        (T.colour c t (σ 1) (σ 3) (σ.injective.ne (by decide)))
        (T.colour c t (σ 0) (σ 3) (σ.injective.ne (by decide))) := by
  classical
  -- the colour of the edge `{a, b}`, as a symmetric function of two vertices
  let g : Fin 4 → Fin 4 → ℕ := fun a b => if h : a = b then 0 else T.colour c t a b h
  have hg : ∀ a b, g a b = g b a := by
    intro a b
    by_cases h : a = b
    · rw [h]
    · have h' : b ≠ a := fun h'' => h h''.symm
      simp only [g, dif_neg h, dif_neg h', colour]
      congr 2
      exact Subtype.ext (Finset.pair_comm a b)
  have hcol : ∀ (a b : Fin 4) (h : a ≠ b), T.colour c t a b h = g a b :=
    fun a b h => (dif_neg h).symm
  let W : Equiv.Perm (Fin 4) → K := fun τ => tet A (g (τ 0) (τ 1)) (g (τ 0) (τ 2))
    (g (τ 1) (τ 2)) (g (τ 2) (τ 3)) (g (τ 1) (τ 3)) (g (τ 0) (τ 3))
  have h1 : ∀ τ : Equiv.Perm (Fin 4), W (τ * Equiv.swap (0 : Fin 4) 1) = W τ := by
    intro τ
    have e0 : (τ * Equiv.swap (0 : Fin 4) 1) 0 = τ 1 := by simp
    have e1 : (τ * Equiv.swap (0 : Fin 4) 1) 1 = τ 0 := by simp
    have e2 : (τ * Equiv.swap (0 : Fin 4) 1) 2 = τ 2 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    have e3 : (τ * Equiv.swap (0 : Fin 4) 1) 3 = τ 3 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp only [W, e0, e1, e2, e3]
    rw [CoefficientSanity.tet_swap, CoefficientSanity.tet_rotate, hg (τ 1) (τ 0)]
  have h2 : ∀ τ : Equiv.Perm (Fin 4), W (τ * finRotate 4) = W τ := by
    intro τ
    have e0 : (τ * finRotate 4) 0 = τ 1 := by simp
    have e1 : (τ * finRotate 4) 1 = τ 2 := by simp
    have e2 : (τ * finRotate 4) 2 = τ 3 := by simp
    have e3 : (τ * finRotate 4) 3 = τ 0 := by simp
    simp only [W, e0, e1, e2, e3]
    rw [CoefficientSanity.tet_rotate, CoefficientSanity.tet_swap, CoefficientSanity.tet_flip,
      hg (τ 3) (τ 0), hg (τ 2) (τ 0), hg (τ 1) (τ 0)]
  have hclosure : Subgroup.closure ({finRotate 4, Equiv.swap (0 : Fin 4) (finRotate 4 0)} :
      Set (Equiv.Perm (Fin 4))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by decide))
      (support_finRotate_of_le (by decide)) 0
  have key : ∀ ρ τ : Equiv.Perm (Fin 4), W (τ * ρ) = W τ := by
    intro ρ
    have hρ : ρ ∈ Subgroup.closure ({finRotate 4, Equiv.swap (0 : Fin 4) (finRotate 4 0)} :
        Set (Equiv.Perm (Fin 4))) := by
      rw [hclosure]
      exact Subgroup.mem_top ρ
    induction hρ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact h2
      · exact h1
    | one => intro τ; rw [mul_one]
    | mul x y _ _ hx hy => intro τ; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro τ; rw [← hx (τ * x⁻¹), inv_mul_cancel_right]
  have h := key σ 1
  rw [one_mul] at h
  simp only [hcol]
  exact h.symm.trans (by simp only [W])

/-- The state sum does not depend on the choices made in writing the weights: the number `v` is
the state sum of `T` exactly when it is `η^(-|V|) ∑_c ∏_e |e|_c ∏_Δ |Δ|_c / ∏_f |f|_c` with the
tetrahedral coefficient `|Δ|_c` of each tetrahedron `Δ` computed in any numbering `σ Δ` of its
vertices, and the trihedral coefficient `|f|_c` of each face `f` computed from any one `s f` of
its two sides.  That the numberings do not matter is the symmetry of the quantum `6j`-symbols
under the symmetries of the tetrahedron. -/
theorem isStateSum_iff_perm (T : GluedTetrahedra M) (r : ℕ) (q : ℂˣ) (v : ℂ)
    (σ : T.Tet → Equiv.Perm (Fin 4)) (s : T.Face → Bool) :
    T.IsStateSum r q v ↔ ∀ A : ℂˣ, A ^ 2 = q →
      (QuantumGroup.spinGlobalDimension q r)⁻¹ ^ T.innerVertices.ncard *
        ∑ c ∈ T.admissibleColourings r,
          (∏ e : T.Edge, (-1 : ℂ) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
              (∏ t : T.Tet,
                tet A (T.colour c t (σ t 0) (σ t 1) ((σ t).injective.ne (by decide)))
                  (T.colour c t (σ t 0) (σ t 2) ((σ t).injective.ne (by decide)))
                  (T.colour c t (σ t 1) (σ t 2) ((σ t).injective.ne (by decide)))
                  (T.colour c t (σ t 2) (σ t 3) ((σ t).injective.ne (by decide)))
                  (T.colour c t (σ t 1) (σ t 3) ((σ t).injective.ne (by decide)))
                  (T.colour c t (σ t 0) (σ t 3) ((σ t).injective.ne (by decide)))) /
            ∏ f : T.Face, theta A (T.sideColours c (T.side (f, s f))).1
              (T.sideColours c (T.side (f, s f))).2.1 (T.sideColours c (T.side (f, s f))).2.2 =
        v := by
  refine forall_congr' fun A => forall_congr' fun _ => ?_
  rw [Finset.sum_congr rfl fun c _ => show T.kauffmanLinsWeight A c = _ by
    rw [kauffmanLinsWeight, Finset.prod_congr rfl fun t _ => tet_colour_perm T A c t (σ t),
      Finset.prod_congr rfl fun f _ => theta_side T A c f (s f)]]

/-- The rotated tetrahedron with its vertex ideal: one tetrahedron whose side opposite to the
vertex `0` is glued to the side opposite to `1`, and the side opposite to `2` to the side opposite
to `3`, both times by the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of the vertices, with the four corners,
which are glued to one point, cut off; as a triangulation of the space that it glues. -/
def rotatedIdeal :
    GluedTetrahedra (GluedSpace rotatedTetrahedronSide (fun _ => Equiv.addRight 1)
      fun _ _ => True) where
  Tet := Unit
  Face := Fin 2
  side := rotatedTetrahedronSide
  perm _ := Equiv.addRight 1
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- On the rotated tetrahedron with its vertex ideal, which has no vertex in its space, the state
sum at the level `5`, at `q = A²` for a primitive tenth root of unity `A`, is `2`: the six
admissible colourings, with the colours `(0, 0)`, `(1, 0)`, `(1, 2)`, `(2, 0)`, `(2, 2)` and
`(3, 0)` on the class of the four outer edges and on the class of the two diagonals, have the
weights `1`, `1`, `-1`, `1`, `-1` and `1`.  Here the tetrahedral coefficients of the colours
`(1, 2, 1, 1, 2, 1)`, `(2, 2, 2, 2, 2, 2)` and `(3, 0, 3, 3, 0, 3)` enter, at a root of unity at
which `[5] = 0`. -/
theorem isStateSum_rotatedIdeal_five {A : ℂˣ} (hA : IsPrimitiveRoot A 10) :
    rotatedIdeal.IsStateSum 5 (A ^ 2) 2 := by
  obtain ⟨w00, w10, w12, w20, w22, w30⟩ :=
    StateSumSanity.kauffmanLinsWeight_rotated_level_five hA
  have hV : rotatedIdeal.innerVertices = ∅ :=
    Set.eq_empty_of_subset_empty fun p hp =>
      (vertexPoints_eq_empty rotatedIdeal fun _ _ => trivial) ▸ hp.1
  rw [isStateSum_iff_of_sq rotatedIdeal 5 rfl, hV, Set.ncard_empty, pow_zero, one_mul]
  show ∑ c ∈ rotatedTetrahedron.admissibleColourings 5,
    rotatedTetrahedron.kauffmanLinsWeight A c = 2
  rw [rotatedTetrahedron.sum_admissibleColourings]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]
  have e00 : rotatedTetrahedron.kauffmanLinsWeight A (rotatedTetrahedron.colouring 0 0) = 1 := w00
  have e10 : rotatedTetrahedron.kauffmanLinsWeight A (rotatedTetrahedron.colouring 1 0) = 1 := w10
  have e12 : rotatedTetrahedron.kauffmanLinsWeight A (rotatedTetrahedron.colouring 1 2) = -1 := w12
  have e20 : rotatedTetrahedron.kauffmanLinsWeight A (rotatedTetrahedron.colouring 2 0) = 1 := w20
  have e22 : rotatedTetrahedron.kauffmanLinsWeight A (rotatedTetrahedron.colouring 2 2) = -1 := w22
  have e30 : rotatedTetrahedron.kauffmanLinsWeight A (rotatedTetrahedron.colouring 3 0) = 1 := w30
  rw [e00, e10, e12, e20, e22, e30]
  norm_num

/-- The number `6` of the admissible colourings is not the state sum at the level `5` of the
rotated tetrahedron with its vertex ideal: two of the six weights are `-1`. -/
theorem not_isStateSum_rotatedIdeal_five_six {A : ℂˣ} (hA : IsPrimitiveRoot A 10) :
    ¬ rotatedIdeal.IsStateSum 5 (A ^ 2) 6 := fun h => by
  have := (existsUnique_isStateSum rotatedIdeal 5 (A ^ 2)).unique h
    (isStateSum_rotatedIdeal_five hA)
  norm_num at this

/-! ### The invariant -/

/-- The Turaev–Viro invariant of a pseudo 3-manifold has at most one value. -/
theorem isInvariant_unique {r : ℕ} {q : ℂˣ} {v w : ℂ} (hv : IsInvariant M r q v)
    (hw : IsInvariant M r q w) : v = w := by
  obtain ⟨T, hT⟩ := hv.2.2.2.1
  obtain ⟨A, hA⟩ := exists_sq_eq q
  exact (hv.2.2.2.2 T hT A hA).symm.trans (hw.2.2.2.2 T hT A hA)

/-- The invariant is computed on any triangulation: it is the state sum of each of them. -/
theorem eq_of_isInvariant_of_isStateSum {r : ℕ} {q : ℂˣ} {v w : ℂ}
    (hv : IsInvariant M r q v) {T : GluedTetrahedra M} (hT : T.IsPseudoTriangulation)
    (hw : T.IsStateSum r q w) : v = w := by
  obtain ⟨A, hA⟩ := exists_sq_eq q
  exact (hv.2.2.2.2 T hT A hA).symm.trans (hw A hA)

/-- The invariant of a closed 3-manifold is the state sum `turaevViro` of Kauffman and Lins of
every triangulation of it without ideal vertices, at every square root `A` of `q`; this is the
number `TV_r` of the triangulated manifold. -/
theorem turaevViro_eq_of_isInvariant [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {r : ℕ}
    {A : ℂˣ} {v : ℂ} (hv : IsInvariant M r (A ^ 2) v) (T : GluedTetrahedra M)
    (hT : ∀ t a, ¬ T.ideal t a) : T.turaevViro r A = v ∧ T.invariant r A = v := by
  have h := (isStateSum_iff_turaevViro T (le_trans (by norm_num) hv.2.1) hv.2.2.1 v).1
    (hv.2.2.2.2 T ((isPseudoTriangulation_iff T).2 hT))
  exact ⟨h, h⟩

/-- On a closed 3-manifold, where no point is singular, the invariant is the notion for
3-manifolds: the number `v` is the invariant at `q = A²` exactly when the level and the root of
unity are as required, the manifold has a triangulation by glued tetrahedra without ideal
vertices, and the state sum `turaevViro` of Kauffman and Lins of every such triangulation
is `v`. -/
theorem isInvariant_iff_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (r : ℕ)
    (A : ℂˣ) (v : ℂ) :
    IsInvariant M r (A ^ 2) v ↔ 3 ≤ r ∧ IsPrimitiveRoot ((A ^ 2) ^ 2) r ∧
      (∃ T : GluedTetrahedra M, ∀ t a, ¬ T.ideal t a) ∧
        ∀ T : GluedTetrahedra M, (∀ t a, ¬ T.ideal t a) → T.turaevViro r A = v := by
  constructor
  · rintro ⟨h1, h2, h3, ⟨T, hT⟩, h5⟩
    exact ⟨h2, h3, ⟨T, hT.1⟩, fun T' hT' =>
      (turaevViro_eq_of_isInvariant ⟨h1, h2, h3, ⟨T, hT⟩, h5⟩ T' hT').1⟩
  · rintro ⟨h2, h3, ⟨T, hT⟩, h5⟩
    exact ⟨IsPseudoThreeManifold.of_chartedSpace, h2, h3,
      ⟨T, (isPseudoTriangulation_iff T).2 hT⟩, fun T' hT' =>
        (isStateSum_iff_turaevViro T' (le_trans (by norm_num) h2) h3 v).2 (h5 T' hT'.1)⟩

/-- Example. The invariant of the empty space is `1`, at every level `r ≥ 3` and every `q` whose
square is a primitive `r`-th root of unity: its only triangulation has no tetrahedra. -/
theorem isInvariant_empty {r : ℕ} {q : ℂˣ} (hr : 3 ≤ r) (hq : IsPrimitiveRoot (q ^ 2) r) :
    IsInvariant Empty r q 1 :=
  ⟨fun p => p.elim, hr, hq, ⟨emptyTriangulation, fun t => t.elim, fun p => p.elim⟩,
    fun T _ => isStateSum_of_isEmpty T r q⟩

/-- The invariant of the 3-sphere at the level `3` can only be `1/2`, the state sum of its
triangulation by two tetrahedra. -/
theorem eq_of_isInvariant_sphere_three {q : ℂˣ} {v : ℂ}
    (hv : IsInvariant (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 q v) : v = 1 / 2 := by
  obtain ⟨T, -, hT, -, h⟩ := exists_isPseudoTriangulation_sphere
  exact eq_of_isInvariant_of_isStateSum hv hT (h q hv.2.2.1)

/-- The number `1` is not the invariant of the 3-sphere at the level `3`. -/
theorem not_isInvariant_sphere_three_one (q : ℂˣ) :
    ¬ IsInvariant (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 q 1 := fun h => by
  have := eq_of_isInvariant_sphere_three h
  norm_num at this

/-- A space that is not compact has no triangulation by finitely many tetrahedra, hence no
invariant. -/
theorem not_isInvariant_of_noncompactSpace [NoncompactSpace M] (r : ℕ) (q : ℂˣ) (v : ℂ) :
    ¬ IsInvariant M r q v := fun h => by
  obtain ⟨T, -⟩ := h.2.2.2.1
  have := T.compactSpace
  exact noncompact_univ M isCompact_univ

/-- Euclidean 3-space is a pseudo 3-manifold without invariant: it has no triangulation. -/
theorem not_isInvariant_euclideanSpace (r : ℕ) (q : ℂˣ) (v : ℂ) :
    IsPseudoThreeManifold (EuclideanSpace ℝ (Fin 3)) ∧
      ¬ IsInvariant (EuclideanSpace ℝ (Fin 3)) r q v :=
  ⟨IsPseudoThreeManifold.of_chartedSpace, not_isInvariant_of_noncompactSpace r q v⟩

/-- There is no invariant below the level `3`. -/
theorem not_isInvariant_of_lt_three {r : ℕ} (hr : r < 3) (q : ℂˣ) (v : ℂ) :
    ¬ IsInvariant M r q v := fun h =>
  absurd h.2.1 (not_le.2 hr)

/-- The empty space has no invariant at the level `2`. -/
theorem not_isInvariant_empty_two (q : ℂˣ) (v : ℂ) : ¬ IsInvariant Empty 2 q v :=
  not_isInvariant_of_lt_three (by norm_num) q v

/-- There is no invariant at `q = 1`. -/
theorem not_isInvariant_one (r : ℕ) (v : ℂ) : ¬ IsInvariant M r 1 v := fun h => by
  have h1 : r = 1 := by
    have := h.2.2.1
    rw [one_pow] at this
    exact this.unique IsPrimitiveRoot.one
  have := h.2.1
  omega

/-- A one-point space is not a pseudo 3-manifold and has no invariant. -/
theorem not_isInvariant_punit (r : ℕ) (q : ℂˣ) (v : ℂ) : ¬ IsInvariant PUnit r q v := fun h =>
  PseudoThreeManifold.Sanity.not_isPseudoThreeManifold_punit h.1

/-- The number `exp(2πi/r)`, as a unit of the complex numbers. -/
noncomputable def expRoot (r : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / r)) (Complex.exp_ne_zero _)

/-- The number `q = exp(2πi/r)` has a square that is a primitive `r`-th root of unity exactly
when `r` is odd: for even `r` the square has the order `r/2`.  So the abbreviation `TV_r(M)` for
`TV_r(M; exp(2πi/r))` is available for odd `r` only. -/
theorem isPrimitiveRoot_expRoot_sq_iff {r : ℕ} (hr : r ≠ 0) :
    IsPrimitiveRoot (expRoot r ^ 2) r ↔ Odd r := by
  have h : IsPrimitiveRoot (expRoot r) r :=
    IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp r hr)
  rw [h.pow_iff_coprime (Nat.pos_of_ne_zero hr), Nat.coprime_two_left]

/-- If `exp(2πi/r)` is a root of unity at which a space has an invariant, then `r` is odd. -/
theorem odd_of_isInvariant_expRoot {r : ℕ} {v : ℂ} (h : IsInvariant M r (expRoot r) v) :
    Odd r :=
  (isPrimitiveRoot_expRoot_sq_iff (by have := h.2.1; omega)).1 h.2.2.1

/-- Example. For odd `r ≥ 3` the invariant `TV_r` of the empty space, taken at `exp(2πi/r)`, is
`1`. -/
theorem isInvariant_empty_expRoot {r : ℕ} (hr : 3 ≤ r) (hodd : Odd r) :
    IsInvariant Empty r (expRoot r) 1 :=
  isInvariant_empty hr ((isPrimitiveRoot_expRoot_sq_iff (by omega)).2 hodd)

/-! ### Homeomorphic spaces -/

section Transport

variable {N : Type*} [TopologicalSpace N]

/-- A triangulation of a space carried to a homeomorphic space. -/
def transport (T : GluedTetrahedra M) (e : M ≃ₜ N) : GluedTetrahedra N :=
  { T with homeo := T.homeo.trans e }

/-- The vertices of the carried triangulation are the images of the vertices. -/
theorem vertexPoints_transport (T : GluedTetrahedra M) (e : M ≃ₜ N) :
    (transport T e).vertexPoints = e '' T.vertexPoints := by
  ext p
  constructor
  · rintro ⟨t, a, h, rfl⟩
    exact ⟨_, ⟨t, a, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, a, h, rfl⟩, rfl⟩
    exact ⟨t, a, h, rfl⟩

/-- The inner vertices of the carried triangulation are the images of the inner vertices: a
homeomorphism preserves singular points. -/
theorem innerVertices_transport (T : GluedTetrahedra M) (e : M ≃ₜ N) :
    (transport T e).innerVertices = e '' T.innerVertices := by
  ext p
  constructor
  · rintro ⟨hp, hs⟩
    rw [vertexPoints_transport] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact ⟨x, ⟨hx, fun h => hs ((isConeSingularPoint_homeomorph_iff e x).2 h)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    refine ⟨?_, fun h => hs ((isConeSingularPoint_homeomorph_iff e x).1 h)⟩
    rw [vertexPoints_transport]
    exact ⟨x, hx, rfl⟩

/-- A triangulation of a pseudo 3-manifold is carried to one of any homeomorphic space. -/
theorem isPseudoTriangulation_transport {T : GluedTetrahedra M} (h : T.IsPseudoTriangulation)
    (e : M ≃ₜ N) : (transport T e).IsPseudoTriangulation := by
  refine ⟨h.1, fun p hp => ?_⟩
  rw [vertexPoints_transport]
  refine ⟨e.symm p, h.2 _ ((isConeSingularPoint_homeomorph_iff e _).1 ?_), e.apply_symm_apply p⟩
  rwa [e.apply_symm_apply]

/-- The state sum does not change when the triangulation is carried to a homeomorphic space. -/
theorem isStateSum_transport_iff (T : GluedTetrahedra M) (e : M ≃ₜ N) (r : ℕ) (q : ℂˣ)
    (v : ℂ) : (transport T e).IsStateSum r q v ↔ T.IsStateSum r q v := by
  have h : (transport T e).innerVertices.ncard = T.innerVertices.ncard := by
    rw [innerVertices_transport, Set.ncard_image_of_injective _ e.injective]
  unfold IsStateSum
  rw [h]
  rfl

/-- The invariant depends on the space up to homeomorphism only. -/
theorem isInvariant_of_homeomorph (e : M ≃ₜ N) {r : ℕ} {q : ℂˣ} {v : ℂ}
    (h : IsInvariant M r q v) : IsInvariant N r q v := by
  obtain ⟨h1, h2, h3, ⟨T, hT⟩, h5⟩ := h
  refine ⟨h1.of_homeomorph e, h2, h3, ⟨transport T e, isPseudoTriangulation_transport hT e⟩,
    fun T' hT' => ?_⟩
  have := h5 (transport T' e.symm) (isPseudoTriangulation_transport hT' e.symm)
  exact (isStateSum_transport_iff T' e.symm r q v).1 this

end Transport

end TuraevViro.PseudoManifoldSanity
