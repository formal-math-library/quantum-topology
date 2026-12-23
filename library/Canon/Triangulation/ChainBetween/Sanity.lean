/-
Tests for the cycle of an oriented triangulation and for chains between cycles.
-/
import Canon.Bordism.Witnesses.IntervalChain
import Canon.Lemmas.Bordism.IntervalChain
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.ChainBetween
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.Triangulation.ChainBetween

/-!
# Tests for the cycle of an oriented triangulation and for chains between cycles

The cycle of an oriented triangulation:

* it is the sum of the simplices of the triangulation, composed with the map, with their signs;
  for the identity map it is the chain `∑ sign Δ • Δ`, and a further map carries it on;
* its boundary vanishes, it is zero for the empty space, and the opposite orientation gives the
  opposite cycle;
* the point with the sign `ε`, at the end point `0` or `1` of the interval, has as cycle `ε`
  times that end point: the two are different, and neither is zero; the boundary of the
  simplex, the face omitting the vertex `a` with the sign `(-1) ^ a`, has as cycle the boundary
  of the identity simplex;
* on the sphere triangulated by the boundary of the simplex, with these signs, the cycle
  represents the fundamental class of the sphere with its standard orientation; for the
  circle, the boundary of the triangle, the cycle is the sum of the three edges with the
  signs `+`, `-`, `+`, which represents the fundamental class of the circle; the cycle of the
  point with the sign `ε` represents the fundamental class of the positive point exactly when
  `ε = 1`.

Chains between cycles:

* the chains from `y` to `y'` are the chains `a` with `y' = y + ∂a`, and for two oriented
  triangulations of one space they are the chains of the source; the chain and the first cycle
  determine the second, and a chain that starts at a cycle ends at a cycle;
* the path from `0` to `1` is a chain from the point at the end point `0` of the interval to
  the point at the end point `1`, when the vertex has the sign `1` at both ends; there is a
  chain between the two ends exactly when the two signs agree, so none from the positive to the
  negative point, and the zero chain is not one;
* the identity simplex of the standard `(n + 1)`-simplex is a chain from the empty space to the
  boundary of the simplex;
* the zero chain goes from a cycle to itself, chains add, and the opposite chain goes back; a
  continuous map of the ambient space pushes a chain forward to a chain between the images;
* from the zero cycle to itself the chains are the cycles of the next dimension;
* two cycles of dimension zero joined by a chain have the same sum of signs;
* two cycles which represent the fundamental class of a compact oriented manifold without
  boundary are joined by a chain, and two chains between the same two cycles of such a
  manifold, of its dimension, differ by a boundary.
-/

namespace TriangulationB

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology BordismB

section Cycle

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB Y} {d : ℕ}

/-- **The formula.** The cycle of an oriented triangulation in a space is the sum of the
simplices of the triangulation, each composed with the map to the space, with their signs. -/
theorem Orientation.cycle_eq_sum (o : T.Orientation d) (ι : C(Y, X)) :
    o.cycle ι = ∑ s : T.Simplex d,
      Finsupp.single (SingularSimplex.ofMap (ι.comp (SingularSimplex.toMap s.toSSet)))
        ((o.sign s : ℤˣ) : ℤ) := by
  rw [Orientation.cycle, Orientation.singularChain, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.mapDomain_single]
  refine congrArg (fun σ => Finsupp.single σ ((o.sign s : ℤˣ) : ℤ))
    (SingularSimplex.ext_toMap fun z => ?_)
  rw [SingularSimplex.toMap_ofMap]
  rfl

/-- In the triangulated space itself, for the identity map, the cycle is the chain
`∑ sign Δ • Δ`. -/
theorem Orientation.cycle_id_eq_sum (o : T.Orientation d) :
    o.cycle (ContinuousMap.id Y) =
      ∑ s : T.Simplex d, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ) :=
  o.cycle_id

/-- A further map carries the cycle on: the cycle for a composed map is the image of the
cycle. -/
theorem Orientation.cycle_comp_eq_mapDomain {X' : Type u} [TopologicalSpace X']
    (o : T.Orientation d) (f : C(X, X')) (ι : C(Y, X)) :
    o.cycle (f.comp ι) =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋d⦌)) (o.cycle ι) :=
  o.cycle_comp f ι

/-- **It is a cycle**: the boundary of the cycle of an oriented triangulation vanishes. -/
theorem Orientation.singularChainBoundary_cycle_eq_zero (o : T.Orientation d) (ι : C(Y, X)) :
    singularChainBoundary X d (o.cycle ι) = 0 :=
  o.singularChainBoundary_cycle ι

/-- The cycle of an oriented triangulation of the empty space is zero. -/
theorem Orientation.cycle_eq_zero_of_isEmpty [IsEmpty Y] (o : T.Orientation d) (ι : C(Y, X)) :
    o.cycle ι = 0 :=
  o.cycle_eq_zero ι

/-- The opposite orientation gives the opposite cycle. -/
theorem Orientation.cycle_neg_eq_neg (o : T.Orientation d) (ι : C(Y, X)) :
    o.neg.cycle ι = -o.cycle ι :=
  o.cycle_neg ι

/-- **The point.** The cycle of the point with the sign `ε`, at the end point `0` of the
interval, is `ε` times that end point. -/
theorem cycle_pointOrientation_inEnd (ε : ℤˣ) :
    (pointOrientation ε).cycle interval.inEnd =
      Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) ((ε : ℤˣ) : ℤ) := by
  rw [Orientation.cycle]
  exact mapDomain_interval_inEnd ε

/-- The cycle of the point with the sign `ε`, at the end point `1` of the interval, is `ε`
times that end point. -/
theorem cycle_pointOrientation_outEnd (ε : ℤˣ) :
    (pointOrientation ε).cycle interval.outEnd =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) ((ε : ℤˣ) : ℤ) := by
  rw [Orientation.cycle]
  exact mapDomain_interval_outEnd ε

/-- Non-example. The cycle of the positive point is not zero. -/
theorem cycle_pointOrientation_inEnd_ne_zero :
    (pointOrientation 1).cycle interval.inEnd ≠ 0 := by
  rw [cycle_pointOrientation_inEnd, Units.val_one]
  exact fun h => one_ne_zero (Finsupp.single_eq_zero.1 h)

/-- Non-example. The cycle depends on the map: the positive point at the end point `0` of the
interval and at the end point `1` have different cycles. -/
theorem cycle_pointOrientation_inEnd_ne_outEnd :
    (pointOrientation 1).cycle interval.inEnd ≠ (pointOrientation 1).cycle interval.outEnd := by
  rw [cycle_pointOrientation_inEnd, cycle_pointOrientation_outEnd, Units.val_one]
  intro h
  exact single_vertexAt_one_sub_ne_zero (sub_eq_zero.2 h.symm)

/-- **The boundary of the simplex.** The cycle of the boundary of the standard
`(n + 1)`-simplex, triangulated by its `n + 2` faces, the face omitting the vertex `a` with the
sign `(-1) ^ a`, is the boundary of the identity simplex. -/
theorem cycle_simplexBoundary_orientation (n : ℕ) :
    (simplexBoundaryB.orientation n).cycle (simplexBoundaryB.inclusion n) =
      singularChainBoundary (stdSimplex ℝ (Fin (n + 2))) (n + 1)
        (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1) :=
  Eq.symm (simplexBoundaryB.singularChainBoundary_single_id n)

/-- **The sphere.** The sphere `Sⁿ` triangulated by the boundary of the `(n + 1)`-simplex, the
simplex opposite the vertex `a` with the sign `(-1) ^ a`: its cycle in the sphere itself
represents the fundamental class of the sphere with its standard orientation. -/
theorem isFundamentalCycle_cycle_sphereTriangulationOrientation (n : ℕ) :
    Manifold.IsFundamentalCycle (Manifold.sphereOrientation n)
      ((Manifold.sphereTriangulationOrientation n).cycle (ContinuousMap.id _)) := by
  rw [Orientation.cycle_id]
  exact Manifold.isFundamentalCycle_sphereTriangulation n

/-- **The circle, spelled out.** The circle `S¹` triangulated by the boundary of the triangle,
with its three edges, the edge opposite the vertex `a` with the sign `(-1) ^ a`: its cycle in
the circle is the edge opposite the vertex `0`, minus the edge opposite the vertex `1`, plus
the edge opposite the vertex `2`, each a singular `1`-simplex of the circle in the increasing
order of its vertices; and this sum of the three edges represents the fundamental class of the
circle with its standard orientation. -/
theorem cycle_circle_eq :
    (Manifold.sphereTriangulationOrientation 1).cycle (ContinuousMap.id _) =
        Finsupp.single
            (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 0)) 1 -
          Finsupp.single
            (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 1)) 1 +
          Finsupp.single
            (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 2)) 1 ∧
      Manifold.IsFundamentalCycle (Manifold.sphereOrientation 1)
        (Finsupp.single
            (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 0)) 1 -
          Finsupp.single
            (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 1)) 1 +
          Finsupp.single
            (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 2))
            1) := by
  have h : ∀ a : Fin 3, (Manifold.sphereTriangulationOrientation 1).sign
      (simplexBoundaryB.facet a) = (-1) ^ (a : ℕ) :=
    fun a => simplexBoundaryB.orientation_sign_facet a
  have key : (Manifold.sphereTriangulationOrientation 1).singularChain =
      ∑ a : Fin 3, Finsupp.single
        (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet a))
        ((((-1 : ℤˣ) ^ (a : ℕ) : ℤˣ) : ℤˣ) : ℤ) :=
    (Fintype.sum_equiv (simplexBoundaryB.facetEquiv 1) _ _ fun a => by
      rw [simplexBoundaryB.facetEquiv_apply, h a]).symm
  have e : (Manifold.sphereTriangulationOrientation 1).cycle (ContinuousMap.id _) =
      Finsupp.single
          (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 0)) 1 -
        Finsupp.single
          (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 1)) 1 +
        Finsupp.single
          (Simplex.toSSet (T := Manifold.sphereTriangulation 1) (simplexBoundaryB.facet 2))
          1 := by
    rw [Orientation.cycle_id, key, Fin.sum_univ_three, sub_eq_add_neg, ← Finsupp.single_neg]
    rfl
  exact ⟨e, e ▸ isFundamentalCycle_cycle_sphereTriangulationOrientation 1⟩

/-- **The signs matter.** The cycle of the point with the sign `ε`, in the point itself,
represents the fundamental class of the positive point exactly when `ε = 1`: with the sign `-1`
it does not. -/
theorem isFundamentalCycle_cycle_pointOrientation_iff (ε : ℤˣ) :
    Manifold.IsFundamentalCycle point.orientation
        ((pointOrientation ε).cycle (ContinuousMap.id _)) ↔ ε = 1 := by
  have p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ :=
    SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))
  rw [Orientation.cycle_id, singularChain_pointOrientation ε p,
    isFundamentalCycle_point_iff p, (Finsupp.single_injective p).eq_iff, Units.val_eq_one]

end Cycle

section Source

variable {X : Type u} [TopologicalSpace X] {d : ℕ}

/-- **The chains of the source.** The chains from the cycle `y` to the cycle `y'` are the
chains `a` with `y' = y + ∂a`. -/
theorem exists_chainBetween_chain_eq_iff (y y' : singularChain X d)
    (a : singularChain X (d + 1)) :
    (∃ z : ChainBetween y y', z.chain = a) ↔
      y' = y + (show singularChain X d from singularChainBoundary X (d + 1) a) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact (eq_add_of_sub_eq' z.boundary_eq.symm)
  · intro h
    exact ⟨⟨a, (sub_eq_of_eq_add' h).symm⟩, rfl⟩

/-- For two oriented triangulations of one space, the chains from the cycle of the first to
the cycle of the second are the chains `a` with `∂a = y₁ - y₀`, where `y₀` and `y₁` are the
chains `∑ sign Δ • Δ` of the two triangulations. -/
theorem exists_chainBetween_id_chain_eq_iff {T T' : TriangulationB X} (o : T.Orientation d)
    (o' : T'.Orientation d) (a : singularChain X (d + 1)) :
    (∃ z : ChainBetween (o.cycle (ContinuousMap.id X)) (o'.cycle (ContinuousMap.id X)),
        z.chain = a) ↔
      singularChainBoundary X (d + 1) a = o'.singularChain - o.singularChain := by
  rw [o.cycle_id, o'.cycle_id]
  constructor
  · rintro ⟨z, rfl⟩
    exact z.boundary_eq
  · intro h
    exact ⟨⟨a, h⟩, rfl⟩

/-- The chain and the first cycle determine the second cycle. -/
theorem ChainBetween.eq_of_chain_eq {y y' y'' : singularChain X d} (z : ChainBetween y y')
    (z' : ChainBetween y y'') (h : z.chain = z'.chain) : y' = y'' := by
  have h₁ := z.boundary_eq
  rw [h, z'.boundary_eq] at h₁
  exact (sub_left_injective h₁).symm

/-- A chain that starts at a cycle ends at a cycle: if the boundary of `y` vanishes and there
is a chain from `y` to `y'`, the boundary of `y'` vanishes. -/
theorem ChainBetween.singularChainBoundary_eq_zero {y y' : singularChain X (d + 1)}
    (z : ChainBetween y y') (hy : singularChainBoundary X (d + 1) y = 0) :
    singularChainBoundary X (d + 1) y' = 0 := by
  have h : y' = y +
      (show singularChain X (d + 1) from singularChainBoundary X (d + 1 + 1) z.chain) :=
    eq_add_of_sub_eq' z.boundary_eq.symm
  rw [h, map_add, hy, zero_add]
  exact singularChainBoundary_singularChainBoundary d z.chain

end Source

section Interval

/-- **The interval.** The path from `0` to `1` is a chain from the point at the end point `0`
of the interval to the point at the end point `1`, the vertex having the sign `1` at both
ends: its boundary is the end point `1` minus the end point `0`. -/
theorem exists_chainBetween_interval :
    ∃ z : ChainBetween ((pointOrientation 1).cycle interval.inEnd)
        ((pointOrientation 1).cycle interval.outEnd),
      z.chain = intervalChain :=
  ⟨⟨intervalChain, by
    rw [cycle_pointOrientation_inEnd, cycle_pointOrientation_outEnd, Units.val_one]
    exact singularChainBoundary_intervalChain⟩, rfl⟩

/-- Two cycles of dimension zero joined by a chain have the same sum of the signs of their
vertices. -/
theorem ChainBetween.sum_sign_eq {X Y₀ Y₁ : Type u} [TopologicalSpace X] [TopologicalSpace Y₀]
    [TopologicalSpace Y₁] {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {T₀ : TriangulationB Y₀}
    {T₁ : TriangulationB Y₁} {o₀ : T₀.Orientation 0} {o₁ : T₁.Orientation 0}
    (z : ChainBetween (o₀.cycle ι₀) (o₁.cycle ι₁)) :
    ∑ s : T₁.Simplex 0, ((o₁.sign s : ℤˣ) : ℤ) = ∑ s : T₀.Simplex 0, ((o₀.sign s : ℤˣ) : ℤ) := by
  set φ : singularCochain X ℤ 0 := fun _ => 1 with hφ
  have h0 : Finsupp.linearCombination ℤ φ (singularChainBoundary X (0 + 1) z.chain) = 0 := by
    have hδ : singularCoboundary ℤ X ℤ 0 φ = 0 := by
      funext e
      rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two]
      simp [hφ]
    rw [Manifold.linearCombination_singularChainBoundary, hδ]
    simp
  have key : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(Y, X)) {T : TriangulationB Y}
      (o : T.Orientation 0), Finsupp.linearCombination ℤ φ (o.cycle f) =
        ∑ s : T.Simplex 0, ((o.sign s : ℤˣ) : ℤ) := by
    intro Y _ f T o
    rw [Orientation.cycle, Finsupp.linearCombination_mapDomain, Orientation.singularChain,
      map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.linearCombination_single]
    simp [hφ]
  rw [z.boundary_eq, map_sub, key, key, sub_eq_zero] at h0
  exact h0

/-- **The signs at the two ends.** There is a chain in the interval from the point at the end
point `0`, with the sign `ε₀`, to the point at the end point `1`, with the sign `ε₁`, exactly
when the two signs agree.  So there is none from the positive to the negative point. -/
theorem nonempty_chainBetween_interval_iff (ε₀ ε₁ : ℤˣ) :
    Nonempty (ChainBetween ((pointOrientation ε₀).cycle interval.inEnd)
      ((pointOrientation ε₁).cycle interval.outEnd)) ↔ ε₀ = ε₁ := by
  constructor
  · rintro ⟨z⟩
    have hz := ChainBetween.sum_sign_eq z
    obtain ⟨s₀, -, h₀⟩ := existsUnique_pointTriangulation_simplex
    rw [Fintype.sum_eq_single s₀ (fun s hs => absurd (h₀ s trivial) hs),
      Fintype.sum_eq_single s₀ (fun s hs => absurd (h₀ s trivial) hs)] at hz
    exact (Units.ext hz).symm
  · rintro rfl
    refine ⟨⟨((ε₀ : ℤˣ) : ℤ) • intervalChain, ?_⟩⟩
    rw [cycle_pointOrientation_inEnd, cycle_pointOrientation_outEnd, map_smul,
      singularChainBoundary_intervalChain]
    exact smul_single_vertexAt_one_sub _

/-- Non-example. The zero chain is not a chain between the two end points of the interval:
its boundary is zero. -/
theorem chainBetween_interval_chain_ne_zero
    (z : ChainBetween ((pointOrientation 1).cycle interval.inEnd)
      ((pointOrientation 1).cycle interval.outEnd)) :
    z.chain ≠ 0 := fun h => by
  have hb := z.boundary_eq
  rw [h, map_zero, cycle_pointOrientation_inEnd, cycle_pointOrientation_outEnd,
    Units.val_one] at hb
  exact single_vertexAt_one_sub_ne_zero hb.symm

end Interval

section Simplex

/-- **The simplex.** The identity simplex of the standard `(n + 1)`-simplex is a chain from the
empty space to the boundary of the simplex, triangulated by its `n + 2` faces, the face
omitting the vertex `a` with the sign `(-1) ^ a`. -/
theorem exists_chainBetween_simplex (n : ℕ) :
    ∃ z : ChainBetween
        ((Orientation.ofIsEmpty PEmpty.{1} n).cycle
          (ChainBetween.ofPEmpty (stdSimplex ℝ (Fin (n + 2)))))
        ((simplexBoundaryB.orientation n).cycle (simplexBoundaryB.inclusion n)),
      z.chain = Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1 :=
  ⟨ChainBetween.simplex n, rfl⟩

end Simplex

section General

variable {X : Type u} [TopologicalSpace X] {d : ℕ} {y y' y'' : singularChain X d}

/-- The zero chain is a chain from a cycle to itself. -/
theorem exists_chainBetween_chain_eq_zero (y : singularChain X d) :
    ∃ z : ChainBetween y y, z.chain = 0 :=
  ⟨ChainBetween.refl y, rfl⟩

/-- Chains add: a chain from the first cycle to the second and a chain from the second to the
third have as sum a chain from the first to the third. -/
theorem exists_chainBetween_chain_eq_add (z : ChainBetween y y') (z' : ChainBetween y' y'') :
    ∃ z'' : ChainBetween y y'', z''.chain = z.chain + z'.chain :=
  ⟨z.trans z', rfl⟩

/-- The opposite of a chain from the first cycle to the second is a chain from the second to
the first. -/
theorem exists_chainBetween_chain_eq_neg (z : ChainBetween y y') :
    ∃ z' : ChainBetween y' y, z'.chain = -z.chain :=
  ⟨z.symm, rfl⟩

/-- **Push-forward.** A continuous map `g` from `X` to a space `X₂` carries a chain between
the cycles of two oriented triangulations to a chain between their images in `X₂`: the
push-forward `g_*` of the chain, as for the gluing map of a manifold cut along a
hypersurface. -/
theorem exists_chainBetween_map {Y₀ Y₁ X₂ : Type u} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
    [TopologicalSpace X₂] {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {T₀ : TriangulationB Y₀}
    {T₁ : TriangulationB Y₁} {o₀ : T₀.Orientation d} {o₁ : T₁.Orientation d} (g : C(X, X₂))
    (z : ChainBetween (o₀.cycle ι₀) (o₁.cycle ι₁)) :
    ∃ z' : ChainBetween (o₀.cycle (g.comp ι₀)) (o₁.cycle (g.comp ι₁)),
      z'.chain =
        Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋d + 1⦌)) z.chain :=
  ⟨z.map g, rfl⟩

/-- **Cycles.** From the zero cycle to itself the chains are the cycles of the next
dimension. -/
theorem exists_chainBetween_zero_chain_eq_iff (c : singularChain X (d + 1)) :
    (∃ z : ChainBetween (0 : singularChain X d) 0, z.chain = c) ↔
      singularChainBoundary X (d + 1) c = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [z.boundary_eq, sub_zero]
  · intro h
    refine ⟨⟨c, ?_⟩, rfl⟩
    rw [h, sub_zero]

/-- Between the cycles of two empty spaces the chains are the cycles of `X`. -/
theorem exists_chainBetween_chain_eq_iff_of_isEmpty {Y₀ Y₁ : Type u} [TopologicalSpace Y₀]
    [TopologicalSpace Y₁] {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {T₀ : TriangulationB Y₀}
    {T₁ : TriangulationB Y₁} {o₀ : T₀.Orientation d} {o₁ : T₁.Orientation d} [IsEmpty Y₀]
    [IsEmpty Y₁] (c : singularChain X (d + 1)) :
    (∃ z : ChainBetween (o₀.cycle ι₀) (o₁.cycle ι₁), z.chain = c) ↔
      singularChainBoundary X (d + 1) c = 0 := by
  rw [o₀.cycle_eq_zero, o₁.cycle_eq_zero]
  exact exists_chainBetween_zero_chain_eq_iff c

end General

section ClosedManifold

open scoped Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] {d : ℕ} {y y' : singularChain M d}

/-- **The cycles of the source are joined.** Two cycles which represent the fundamental class
of a compact oriented manifold without boundary are joined by a chain. -/
theorem nonempty_chainBetween_of_isFundamentalCycle {I : ModelWithCorners ℝ E H}
    [IsManifold I 1 M] [BoundarylessManifold I M] {or : Manifold.Orientation I M}
    (hy : Manifold.IsFundamentalCycle or y) (hy' : Manifold.IsFundamentalCycle or y') :
    Nonempty (ChainBetween y y') := by
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub hy hy'
  exact ⟨⟨a, ha⟩⟩

/-- **Uniqueness up to a boundary.** In a compact manifold without boundary of dimension at
most `d`, two chains between the same two `d`-cycles differ by a boundary. -/
theorem ChainBetween.exists_boundary_eq_sub (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    [BoundarylessManifold I M] (hd : Module.finrank ℝ E ≤ d) (z z' : ChainBetween y y') :
    ∃ b : singularChain M (d + 2), singularChainBoundary M (d + 2) b = z'.chain - z.chain := by
  refine Manifold.exists_boundary_eq_of_finrank_lt (I := I) (by omega) ?_
  rw [map_sub, z.boundary_eq, z'.boundary_eq, sub_self]

end ClosedManifold

end TriangulationB
