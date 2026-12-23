/-
Tests of the Turaev–Viro invariant at an odd level with the factor of the Betti numbers.
-/
import Canon.TuraevViro.InvariantOdd
import Canon.TuraevViro.GluedTetrahedra.Sanity
import Canon.TuraevViro.Invariant.Sanity
import Canon.TuraevViro.InvariantSO3.Sanity
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol.Sanity
import Canon.Lemmas.TuraevViro.KleinBundle.StateSum
import Canon.Lemmas.TuraevViro.KleinBundle.Thickening
import Canon.Lemmas.TuraevViro.OddLevel
import Canon.Lemmas.TuraevViro.ThickenedSphere
import Canon.Lemmas.TuraevViro.DoubledLevelFive
import Canon.Lemmas.CWComplex.HemiIcosahedronModTwo
import Canon.Models.ClosedBallThree

/-!
# Tests of the Turaev–Viro invariant at an odd level

The helpers first: the truncation triangles of a triangulation are read off any tetrahedron
through a point, they are empty without ideal vertices, and on a triangulation of the closed
3-ball with one ideal vertex they are the boundary sphere; the number of components without
boundary is the number of all components when no vertex is ideal, and `0` for a connected space
with an ideal vertex.

Then the invariant.  At the level `3` it is `2^(b₂ - b₀)` on every triangulation: `1/2` for the
3-sphere and `1` for the closed 3-ball triangulated with an ideal vertex, both with `b₂ = 0`, and
`2` on every triangulation with an ideal vertex of a connected space of the homotopy type of the
2-sphere, for instance the doubled tetrahedron with two ideal vertices, where `b₂ = 1` and
`b₁ = 0`; and `2` also on every triangulation with an ideal vertex of a connected space of the
homotopy type of the real projective plane, whose second homology vanishes with integral
coefficients and has dimension `1` with coefficients `ℤ/2`.  On the rotated
tetrahedron, a closed triangulation with one vertex, the value at the level `5` is `(5 + √5)/10`
times the value at the level `3`: the three admissible colourings have the weights `1`, `1` and
`-1`.  For every odd `r ≥ 3` and every triangulation the invariant is `2^(b₂ - b₀)` times the
`SO(3)` invariant `invariantSO3` at a unit `A` with `A² = e^(2πi/r)`
(`invariantOdd_eq_mul_invariantSO3`): the `6j`-symbols with square roots of this invariant and
the tetrahedral and trihedral coefficients of that one give the same state sum.  At the level
`1`, outside the source's domain, the invariant is `0` on a triangulation with an edge.  It is
unchanged when the triangulation is carried to another space by a homeomorphism.

The orientable interval bundle over the Klein bottle shows what the factor `2^(b₂ - b₀)` does.  It
is triangulated by four tetrahedra whose truncation triangles make up its boundary torus, and for
every odd `r ≥ 3` the invariant is `r - 1` (`invariantOdd_kleinBundle`), while the `SO(3)` invariant
is `(r - 1)/2` (`invariantSO3_kleinBundle`).  The value `(r - 1)/2` in the source's list of examples
is therefore that of the state sum without the factor, which is `2` here.  The factor is the right
one for the invariant over all the colours `0, …, r - 2`: on this bundle that invariant is `2` at
the level `3` (`invariant_three_kleinBundle`) and agrees with `invariantOdd` at every odd level
(`invariantOdd_kleinBundle_eq_invariant`).

Last, the level `5` on triangulations with ideal vertices, where only the vertices that are not
ideal count in the power of `η₅`: on the doubled tetrahedron with any ideal vertices the state sum
is `25 - 10√5`, which gives `1` for the closed 3-ball with one ideal vertex, `5 - √5` for the
thickened sphere with two and `(5 + √5)/20` for the 3-sphere with none; on the ideal
triangulations of the complements of the unknot and of the figure-eight knot the state sums are
`1` and `(5 + √5)/2`.

At the end, the triangulations of the source: on a 3-manifold with boundary whose boundary is the
union of the truncation triangles, `b₀` is the number of the components without boundary points,
and the closed 3-ball with its charts and the orientable interval bundle over the Klein bottle have
such triangulations.
-/

namespace TuraevViro.InvariantOddSanity

open GluedTetrahedra QuantumGroup GluedTetrahedraSanity

variable {M : Type} [TopologicalSpace M]

/-! ### The truncation triangles -/

/-- Whether a point of a tetrahedron lies on a cut at an ideal vertex is the same for the points
glued to it. -/
theorem onCut_iff_of_glueStep (T : GluedTetrahedra M) (p q : Σ t : T.Tet, T.cell t)
    (h : T.GlueStep p q) :
    (∃ a, T.ideal p.1 a ∧ (p.2 : Fin 4 → ℝ) a = 2 / 3) ↔
      ∃ a, T.ideal q.1 a ∧ (q.2 : Fin 4 → ℝ) a = 2 / 3 := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1 h3
  constructor
  · rintro ⟨a, ha, hxa⟩
    have hne : a ≠ (T.side (f, false)).2 := by
      rintro rfl
      rw [h2] at hxa
      norm_num at hxa
    refine ⟨T.perm f a, (T.ideal_perm f a hne).2 ha, ?_⟩
    rw [h4, Function.comp_apply, Equiv.symm_apply_apply, hxa]
  · rintro ⟨a, ha, hya⟩
    rw [h4, Function.comp_apply] at hya
    have hne : (T.perm f).symm a ≠ (T.side (f, false)).2 := by
      intro h
      rw [h, h2] at hya
      norm_num at hya
    have := T.ideal_perm f _ hne
    rw [Equiv.apply_symm_apply] at this
    exact ⟨(T.perm f).symm a, this.1 ha, hya⟩

/-- The truncation triangles are read off any tetrahedron through a point: the point of `M` given
by the point `p` of the tetrahedron `t` lies on a truncation triangle exactly when `p` lies on
the cut at an ideal vertex of `t`.  The identifications of the gluing respect this. -/
theorem homeo_mk_mem_truncationTriangles_iff (T : GluedTetrahedra M) (t : T.Tet)
    (p : T.cell t) :
    T.homeo (Quot.mk _ ⟨t, p⟩) ∈ T.truncationTriangles ↔
      ∃ a, T.ideal t a ∧ (p : Fin 4 → ℝ) a = 2 / 3 := by
  constructor
  · rintro ⟨t', p', a', ha', hp', h⟩
    exact (QuotInvariant.iff_of_mk_eq (onCut_iff_of_glueStep T) (T.homeo.injective h)).1
      ⟨a', ha', hp'⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨t, p, a, ha, hp, rfl⟩

/-- Without ideal vertices there are no truncation triangles. -/
theorem truncationTriangles_eq_empty (T : GluedTetrahedra M) (h : ∀ t a, ¬ T.ideal t a) :
    T.truncationTriangles = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, p, a, ha, -⟩
  exact h t a ha

/-- With an ideal vertex there are truncation triangles: the centre of the cut at the ideal
vertex `a` of the tetrahedron `t`, with the coordinates `2/3` at `a` and `1/9` elsewhere, gives a
point of one. -/
theorem truncationTriangles_nonempty (T : GluedTetrahedra M) {t : T.Tet} {a : Fin 4}
    (h : T.ideal t a) : T.truncationTriangles.Nonempty :=
  ⟨T.homeo (Quot.mk _ ⟨t, ⟨cutCentre a, cutCentre_mem _ a⟩⟩),
    (homeo_mk_mem_truncationTriangles_iff T t _).2 ⟨a, h, cutCentre_self a⟩⟩

/-- The barycentre of a tetrahedron, an interior point, does not lie on a truncation triangle. -/
theorem homeo_mk_barycentre_notMem_truncationTriangles (T : GluedTetrahedra M) (t : T.Tet) :
    T.homeo (Quot.mk _ ⟨t, ⟨_, barycentre_mem_cell T t⟩⟩) ∉ T.truncationTriangles := by
  rw [homeo_mk_mem_truncationTriangles_iff]
  rintro ⟨a, -, ha⟩
  norm_num at ha

/-! ### The components without boundary -/

/-- Without ideal vertices every component is without boundary: the number `b₀` is the number of
the connected components of `M`. -/
theorem numClosedComponents_of_forall_not_ideal (T : GluedTetrahedra M)
    (h : ∀ t a, ¬ T.ideal t a) : T.numClosedComponents = Nat.card (ConnectedComponents M) := by
  unfold numClosedComponents
  rw [truncationTriangles_eq_empty T h]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun C x _ => Set.notMem_empty x)

/-- A connected space triangulated with an ideal vertex has boundary: `b₀ = 0`. -/
theorem numClosedComponents_of_ideal [ConnectedSpace M] (T : GluedTetrahedra M) {t : T.Tet}
    {a : Fin 4} (h : T.ideal t a) : T.numClosedComponents = 0 :=
  natCard_components_avoiding_of_nonempty (truncationTriangles_nonempty T h)

/-- A connected space triangulated without ideal vertices is closed: `b₀ = 1`. -/
theorem numClosedComponents_of_connectedSpace [ConnectedSpace M] (T : GluedTetrahedra M)
    (h : ∀ t a, ¬ T.ideal t a) : T.numClosedComponents = 1 :=
  natCard_components_avoiding_empty (truncationTriangles_eq_empty T h)

/-! ### The level `3` -/

/-- At the level `3` the only colour is `0`, all the weights are `1` and `η₃ = 1`: on every
triangulation the invariant is `2^(b₂ - b₀)`, with `b₂` the dimension of `H₂(M; ℤ/2)` and `b₀`
the number of the components without boundary. -/
theorem invariantOdd_three (T : GluedTetrahedra M) :
    T.invariantOdd 3 =
      2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :
          ℤ) - T.numClosedComponents) := by
  rw [invariantOdd, sum_filter_even_admissibleColourings_three, eta_three]
  simp [colour, turaevViroSixJSymbol_zero]

/-- Example of the source's kind. On every triangulation of the 3-sphere without ideal vertices
the invariant at the level `3` is `1/2`: the sphere is connected and closed, so `b₀ = 1`, and
`b₂ = 0`. -/
theorem invariantOdd_three_sphere
    (T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h : ∀ t a, ¬ T.ideal t a) : T.invariantOdd 3 = 1 / 2 := by
  have := Manifold.connectedSpace_sphere 3
  rw [invariantOdd_three, finrank_singularHomology_two_sphere,
    numClosedComponents_of_connectedSpace T h]
  norm_num

/-- The 3-sphere has a triangulation without ideal vertices, by two tetrahedra glued along their
boundaries, and its invariant at the level `3` is `1/2`. -/
theorem exists_triangulation_sphere_invariantOdd_three :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ t a, ¬ T.ideal t a) ∧ T.invariantOdd 3 = 1 / 2 := by
  obtain ⟨e⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  have h : ∀ t a, ¬ ({ doubled fun _ => False with homeo := e } :
      GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).ideal t a :=
    fun _ _ h => h
  exact ⟨_, h, invariantOdd_three_sphere _ h⟩

/-- Example with boundary. On every triangulation of the closed 3-ball with an ideal vertex the
invariant at the level `3` is `1`: the ball has boundary, so `b₀ = 0`, and `b₂ = 0`. -/
theorem invariantOdd_three_closedBall
    (T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) {t : T.Tet}
    {a : Fin 4} (h : T.ideal t a) : T.invariantOdd 3 = 1 := by
  have := contractibleSpace_closedBall
  rw [invariantOdd_three, finrank_singularHomology_two_closedBall,
    numClosedComponents_of_ideal T h]
  norm_num

/-- The closed 3-ball has a partially ideal triangulation, by two tetrahedra with one ideal
vertex, whose truncation triangles make up the boundary sphere; it has no component without
boundary and its invariant at the level `3` is `1`. -/
theorem exists_triangulation_closedBall_invariantOdd_three :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∃ t a, T.ideal t a) ∧
        T.truncationTriangles = {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ∧
          T.numClosedComponents = 0 ∧ T.invariantOdd 3 = 1 := by
  obtain ⟨e, he⟩ := exists_realization_doubled_homeomorph_closedBall
  have := contractibleSpace_closedBall
  refine ⟨{ doubled fun a => a = 0 with homeo := e }, ⟨false, 0, rfl⟩, ?_,
    numClosedComponents_of_ideal _ (t := false) (a := 0) rfl,
    invariantOdd_three_closedBall _ (t := false) (a := 0) rfl⟩
  refine Set.ext fun y => ?_
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨⟨b, x⟩, rfl⟩ := Quot.exists_rep z
  rw [homeo_mk_mem_truncationTriangles_iff
    ({ doubled fun a => a = 0 with homeo := e } : GluedTetrahedra _) b x, Set.mem_ofPred_eq, he b x]
  exact ⟨fun ⟨a, ha, hx⟩ => ha ▸ hx, fun hx => ⟨0, rfl, hx⟩⟩

/-! ### Spaces whose second Betti number is not `0` -/

/-- On every triangulation with an ideal vertex of a connected space that has the homotopy type
of the 2-sphere, as the thickened sphere `S² × [0, 1]` has, the invariant at the level `3` is
`2`: such a space has `b₂ = 1`, and `b₀ = 0` because of the boundary. -/
theorem invariantOdd_three_of_homotopyEquiv_sphere [ConnectedSpace M] (T : GluedTetrahedra M)
    {t : T.Tet} {a : Fin 4} (h : T.ideal t a)
    (e : ContinuousMap.HomotopyEquiv M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    T.invariantOdd 3 = 2 := by
  rw [invariantOdd_three, ThickenedSphere.finrank_singularHomology_two_of_homotopyEquiv_sphere e,
    numClosedComponents_of_ideal T h]
  norm_num

/-- Value on a space with `b₂ = 1`. The doubled tetrahedron with the vertices `0` and `1` ideal
is two tetrahedra glued along their whole boundaries, as for the 3-sphere, with the corners at
two vertices cut off.  Its space is connected and has boundary, so `b₀ = 0`; it is homotopy
equivalent to the 2-sphere (`ThickenedSphere.nonempty_homotopyEquiv_sphere`), so `b₂ = 1`; and
the invariant at the level `3` is `2^(b₂ - b₀) = 2`. -/
theorem invariantOdd_three_thickenedSphere :
    (doubledTetrahedron ThickenedSphere.twoIdeal).invariantOdd 3 = 2 :=
  ThickenedSphere.nonempty_homotopyEquiv_sphere.elim
    (invariantOdd_three_of_homotopyEquiv_sphere _ (t := false) (a := 0) (Or.inl rfl))

/-- The same example with what makes it one: there is a connected triangulated space with an
ideal vertex, of the homotopy type of the 2-sphere, with `b₂ = 1` and `b₁ = 0`, whose invariant
at the level `3` is `2`. -/
theorem exists_triangulation_invariantOdd_three_eq_two :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M), ConnectedSpace M ∧
      (∃ t a, T.ideal t a) ∧
      Nonempty (ContinuousMap.HomotopyEquiv M
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
          (TopCat.of M)) = 1 ∧
      Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
          (TopCat.of M)) = 0 ∧
      T.invariantOdd 3 = 2 :=
  ⟨_, _, doubledTetrahedron ThickenedSphere.twoIdeal, ThickenedSphere.connectedSpace,
    ⟨false, 0, Or.inl rfl⟩, ThickenedSphere.nonempty_homotopyEquiv_sphere,
    ThickenedSphere.finrank_singularHomology_two, ThickenedSphere.finrank_singularHomology_one,
    invariantOdd_three_thickenedSphere⟩

/-- The exponent of `2` is the second Betti number with coefficients `ℤ/2`, not the first: on
this triangulation the first homology vanishes, and `2^(b₁ - b₀) = 1` is not the invariant at
the level `3`. -/
theorem invariantOdd_three_thickenedSphere_ne :
    (doubledTetrahedron ThickenedSphere.twoIdeal).invariantOdd 3 ≠
      2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
          (TopCat.of ThickenedSphere.Space)) : ℤ) -
            (doubledTetrahedron ThickenedSphere.twoIdeal).numClosedComponents) := by
  rw [invariantOdd_three_thickenedSphere, ThickenedSphere.finrank_singularHomology_one,
    numClosedComponents_of_ideal _ (t := false) (a := 0) (Or.inl rfl)]
  norm_num

/-! ### The coefficients `ℤ/2` of the second Betti number -/

/-- The second Betti number is taken with coefficients `ℤ/2`. On every triangulation with an ideal
vertex of a connected space that has the homotopy type of the real projective plane, given here
by its six-vertex triangulation `HemiIcosahedron.Space`, the invariant at the level `3` is `2`.
The product of the projective plane with an interval and the projective 3-space minus an open
ball are such spaces: their second integral homology vanishes, so the rational second Betti
number is `0`, while `H₂(M; ℤ/2)` has dimension `1`; and `b₀ = 0` because of the boundary.  The
statement is about all such triangulations; none is constructed in this file. -/
theorem invariantOdd_three_of_homotopyEquiv_projectivePlane [ConnectedSpace M]
    (T : GluedTetrahedra M) {t : T.Tet} {a : Fin 4} (h : T.ideal t a)
    (e : ContinuousMap.HomotopyEquiv M HemiIcosahedron.Space) :
    T.invariantOdd 3 = 2 ∧
      Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  refine ⟨?_, HemiIcosahedron.subsingleton_singularHomology_two_of_homotopyEquiv e⟩
  rw [invariantOdd_three, HemiIcosahedron.finrank_singularHomology_two_of_homotopyEquiv e,
    numClosedComponents_of_ideal T h]
  norm_num

/-! ### The level `5` -/

/-- Value. On the rotated tetrahedron, one tetrahedron glued to itself with one vertex and two
edges, the admissible colourings of the level `5` with even colours are `(0, 0)`, `(2, 0)` and
`(2, 2)`, of the weights `1`, `[3] · (1/[3]) = 1` and `[3]² · (-1/[4]!) = -1`; so the invariant
at the level `5` is `η₅² = (5 + √5)/10` times `2^(b₂ - b₀)`, the invariant at the level `3`. -/
theorem invariantOdd_rotated_five :
    rotatedTetrahedron.invariantOdd 5 =
      rotatedTetrahedron.invariantOdd 3 * (((5 + Real.sqrt 5) / 10 : ℝ) : ℂ) := by
  rw [invariantOdd_three, invariantOdd,
    rotatedTetrahedron.sum_filter_even_admissibleColourings_five, rotatedTetrahedron.card_vertex,
    mul_one, ← Complex.ofReal_pow, eta_five_sq]
  simp only [rotatedTetrahedron.prod_edge, rotatedTetrahedron.prod_tet,
    rotatedTetrahedron.colouring_symm_false, rotatedTetrahedron.colouring_symm_true,
    rotatedTetrahedron.colour_zero_one, rotatedTetrahedron.colour_zero_two,
    rotatedTetrahedron.colour_one_two, rotatedTetrahedron.colour_two_three,
    rotatedTetrahedron.colour_one_three, rotatedTetrahedron.colour_zero_three]
  rw [turaevViroSixJSymbol_zero (by norm_num), turaevViroSixJSymbol_five_two_zero_two,
    turaevViroSixJSymbol_five_two_two_two]
  have h1 := qInt_five_three_mul_inv
  have h2 := qInt_five_three_sq_mul_neg_inv
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_add, pow_zero, one_mul, mul_one, neg_one_sq,
    show (2 : ℤ) + 1 = 3 from rfl, qInt_one]
  rw [h1, h2]
  norm_num

/-! ### The `SO(3)` invariant -/

/-- At the level `3` the invariant is `2^(b₂ - b₀)` times the `SO(3)` invariant `invariantSO3` at
a primitive sixth root of unity, on every triangulation. -/
theorem invariantOdd_three_eq_mul_invariantSO3 {A : ℂˣ} (hA : IsPrimitiveRoot A 6)
    (T : GluedTetrahedra M) :
    T.invariantOdd 3 =
      2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :
          ℤ) - T.numClosedComponents) * T.invariantSO3 3 A := by
  rw [invariantOdd_three, InvariantSO3Sanity.invariantSO3_level_three hA, mul_one]

/-- The factor that a side of a tetrahedron with the multiset `m` of colours contributes to the
`6j`-symbols: `√-1^s Δ(m)`, with `s` the half sum of `m` and `Δ(m)` the principal square root of
`∏_{p ∈ m} [s - p]! / [s + 1]!`, the quantum integers being taken at `A²`. -/
noncomputable def sideFactor (A : ℂˣ) (m : Multiset ℕ) : ℂ :=
  Complex.I ^ (m.sum / 2) *
    (triX A m / QuantumGroup.qFactorial (A ^ 2) (m.sum / 2 + 1)) ^ (1 / 2 : ℂ)

/-- The square of the factor of a side is the face symbol of its three colours. -/
theorem sideFactor_sq (A : ℂˣ) (i j k : ℕ) :
    sideFactor A {i, j, k} ^ 2 = faceSymbol A i j k := by
  rw [faceSymbol_eq, sideFactor, mul_pow, cpow_half_sq, ← pow_mul, mul_comm _ 2, pow_mul,
    Complex.I_sq]
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, add_assoc]
  ring

/-- A triple of even colours that is admissible at an odd level is an admissible triple of the
`6j`-symbols at `e^(2πi/r)`. -/
theorem isAdmissibleTuraevViroTriple_of_admissible {r i j k : ℕ} (hr : Odd r)
    (h : Admissible r i j k) (hi : Even i) (hj : Even j) (hk : Even k) :
    IsAdmissibleTuraevViroTriple r i j k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := h
  obtain ⟨n, rfl⟩ := hr
  have mem : ∀ {a : ℕ}, a + 2 ≤ 2 * n + 1 → Even a → a ∈ turaevViroColors (2 * n + 1) := by
    intro a ha hev
    rw [Nat.even_iff] at hev
    simp only [turaevViroColors, Finset.mem_filter, Finset.mem_range, Nat.even_iff]
    exact ⟨by omega, hev⟩
  exact ⟨mem h1 hi, mem h2 hj, mem h3 hk, by omega, by omega, by omega, by omega⟩

/-- The `6j`-symbol of an admissible 6-tuple of even colours at `e^(2πi/r)` is the product of the
factors of its four triples and of the `6j`-symbol without normalising factors at `A`, where
`A² = e^(2πi/r)`. -/
theorem turaevViroSixJSymbol_eq_sideFactor_mul_sixJ {r : ℕ} (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) {a₁ a₂ a₃ a₄ a₅ a₆ : ℕ}
    (h₁ : IsAdmissibleTuraevViroTriple r a₁ a₂ a₃) (h₂ : IsAdmissibleTuraevViroTriple r a₂ a₄ a₆)
    (h₃ : IsAdmissibleTuraevViroTriple r a₁ a₅ a₆) (h₄ : IsAdmissibleTuraevViroTriple r a₃ a₄ a₅) :
    turaevViroSixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ =
      sideFactor A {a₁, a₂, a₃} * sideFactor A {a₂, a₄, a₆} * sideFactor A {a₁, a₅, a₆} *
        sideFactor A {a₃, a₄, a₅} * sixJ A a₁ a₂ a₃ a₄ a₅ a₆ := by
  have key := turaevViroSixJSymbol_eq_I_pow_mul_sixJSymbol_of_three_le r a₁ a₂ a₃ a₄ a₅ a₆ hr3
    h₁ h₂ h₃ h₄
  dsimp only at key
  have ev : ∀ {a}, a ∈ turaevViroColors r → Even a := fun h => (Finset.mem_filter.1 h).2
  obtain ⟨k₁, e₁⟩ := ev h₁.1
  obtain ⟨k₂, e₂⟩ := ev h₁.2.1
  obtain ⟨k₃, e₃⟩ := ev h₁.2.2.1
  obtain ⟨k₄, e₄⟩ := ev h₂.2.1
  obtain ⟨k₅, e₅⟩ := ev h₃.2.1
  obtain ⟨k₆, e₆⟩ := ev h₂.2.2.1
  have hΔ : ∀ a b c : ℕ,
      (balancedFactorial (turaevViroRoot r) ((a + b - c) / 2) *
        balancedFactorial (turaevViroRoot r) ((b + c - a) / 2) *
          balancedFactorial (turaevViroRoot r) ((a + c - b) / 2) /
            balancedFactorial (turaevViroRoot r) ((a + b + c) / 2 + 1)) ^ (1 / 2 : ℂ) =
        (triX A {a, b, c} / QuantumGroup.qFactorial (A ^ 2) (({a, b, c} : Multiset ℕ).sum / 2 + 1))
          ^ (1 / 2 : ℂ) := by
    intro a b c
    have h1 : (a + b - c) / 2 = (a + (b + c)) / 2 - c := by omega
    have h2 : (b + c - a) / 2 = (a + (b + c)) / 2 - a := by omega
    have h3 : (a + c - b) / 2 = (a + (b + c)) / 2 - b := by omega
    simp only [triX, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      h1, h2, h3, hA, balancedFactorial_eq_qFactorial, add_assoc]
    congr 2
    ring
  have hI : Complex.I ^ (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) =
      Complex.I ^ (({a₁, a₂, a₃} : Multiset ℕ).sum / 2) *
        Complex.I ^ (({a₂, a₄, a₆} : Multiset ℕ).sum / 2) *
          Complex.I ^ (({a₁, a₅, a₆} : Multiset ℕ).sum / 2) *
            Complex.I ^ (({a₃, a₄, a₅} : Multiset ℕ).sum / 2) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  rw [key, hΔ, hΔ, hΔ, hΔ, hI, ← hA, SixJSymbolSanity.sixJSymbol_eq_sixJ]
  simp only [sideFactor]
  ring

/-- Under an admissible colouring with even colours at an odd level, the `6j`-symbol of a
tetrahedron is the product of the factors of its four sides and of its `6j`-symbol without
normalising factors. -/
theorem turaevViroSixJSymbol_colour_eq {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) (T : GluedTetrahedra M) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    (he : ∀ e, Even (c e)) (t : T.Tet) :
    turaevViroSixJSymbol r (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
        (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
        (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide)) =
      (∏ a : Fin 4, sideFactor A (T.sideMultiset c (t, a))) * T.tetWeight A c t := by
  have ev : ∀ (a b : Fin 4) (h : a ≠ b), Even (T.colour c t a b h) := fun a b h => he _
  have h3 := hc (t, 3)
  have h2 := hc (t, 2)
  have h1 := hc (t, 1)
  have h0 := hc (t, 0)
  rw [sideColours_three] at h3
  rw [sideColours_two] at h2
  rw [sideColours_one] at h1
  rw [sideColours_zero] at h0
  have m3 := T.sideColours_multiset c (t, 3)
  have m2 := T.sideColours_multiset c (t, 2)
  have m1 := T.sideColours_multiset c (t, 1)
  have m0 := T.sideColours_multiset c (t, 0)
  rw [sideColours_three] at m3
  rw [sideColours_two] at m2
  rw [sideColours_one] at m1
  rw [sideColours_zero] at m0
  dsimp only at m0 m1 m2 m3 h0 h1 h2 h3
  have a3 := isAdmissibleTuraevViroTriple_of_admissible hr h3 (ev _ _ _) (ev _ _ _) (ev _ _ _)
  have a2 : IsAdmissibleTuraevViroTriple r (T.colour c t 0 1 (by decide))
      (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide)) := by
    have := isAdmissibleTuraevViroTriple_of_admissible hr h2 (ev _ _ _) (ev _ _ _) (ev _ _ _)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := this
    exact ⟨q1, q3, q2, by omega, by omega, by omega, by omega⟩
  have a1 : IsAdmissibleTuraevViroTriple r (T.colour c t 0 2 (by decide))
      (T.colour c t 2 3 (by decide)) (T.colour c t 0 3 (by decide)) := by
    have := isAdmissibleTuraevViroTriple_of_admissible hr h1 (ev _ _ _) (ev _ _ _) (ev _ _ _)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := this
    exact ⟨q1, q3, q2, by omega, by omega, by omega, by omega⟩
  have a0 : IsAdmissibleTuraevViroTriple r (T.colour c t 1 2 (by decide))
      (T.colour c t 2 3 (by decide)) (T.colour c t 1 3 (by decide)) := by
    have := isAdmissibleTuraevViroTriple_of_admissible hr h0 (ev _ _ _) (ev _ _ _) (ev _ _ _)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := this
    exact ⟨q1, q3, q2, by omega, by omega, by omega, by omega⟩
  rw [turaevViroSixJSymbol_eq_sideFactor_mul_sixJ hr3 hA a3 a1 a2 a0, Fin.prod_univ_four,
    tetWeight]
  simp only [sideMultiset]
  rw [← m0, ← m1, ← m2, ← m3,
    multiset_triple_swap (T.colour c t 0 1 (by decide)) (T.colour c t 1 3 (by decide)),
    multiset_triple_swap (T.colour c t 0 2 (by decide)) (T.colour c t 2 3 (by decide)),
    multiset_triple_swap (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))]
  ring

/-- Under an admissible colouring with even colours at an odd level, the product of the
`6j`-symbols of the tetrahedra is the product of the face symbols of the faces and of the
`6j`-symbols without normalising factors of the tetrahedra: each face is a side of two
tetrahedra, and the two factors of its sides multiply to its face symbol. -/
theorem prod_turaevViroSixJSymbol_eq {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) (T : GluedTetrahedra M) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    (he : ∀ e, Even (c e)) :
    ∏ t : T.Tet, turaevViroSixJSymbol r (T.colour c t 0 1 (by decide))
        (T.colour c t 0 2 (by decide)) (T.colour c t 1 2 (by decide))
        (T.colour c t 2 3 (by decide)) (T.colour c t 1 3 (by decide))
        (T.colour c t 0 3 (by decide)) =
      (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t := by
  rw [Finset.prod_congr rfl fun t _ => turaevViroSixJSymbol_colour_eq hr hr3 hA T hc he t,
    Finset.prod_mul_distrib,
    T.prod_side_eq_sq (fun x => sideFactor A (T.sideMultiset c x))
      (fun f => by rw [T.sideMultiset_glue]), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [faceWeight, sideMultiset, ← T.sideColours_multiset, sideFactor_sq]

/-- Property (the definition agrees with the state sum of the `SO(3)` invariant). For every odd
`r ≥ 3`, on every triangulation, the invariant is `2^(b₂ - b₀)` times the `SO(3)` invariant
`invariantSO3` at a unit `A` with `A² = e^(2πi/r)`: the constant `η_r²` is `(A² - A⁻²)² / (-r)`,
and the `6j`-symbols in the normalisation of this invariant multiply to the tetrahedral
coefficients divided by the trihedral coefficients of the faces. -/
theorem invariantOdd_eq_mul_invariantSO3 {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) (T : GluedTetrahedra M) :
    T.invariantOdd r =
      2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :
          ℤ) - T.numClosedComponents) * T.invariantSO3 r A := by
  classical
  have hq : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) (n : ℤ) ≠ (0 : ℂ) := by
    intro n h0 hn
    rw [hA]
    exact balancedInt_turaevViroRoot_ne_zero hr h0 hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hη : ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^ (2 * Nat.card T.Vertex) =
      ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex := by
    rw [pow_mul]
    congr 1
    rw [hA, Units.val_inv_eq_inv_val, turaevViroRoot_sub_inv_eq_I_mul, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hr0.le, turaevViroZeta]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
  rw [invariantOdd, InvariantSO3Sanity.invariantSO3_eq_sum_weights T r A hq, hη, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hc1, he⟩ := Finset.mem_filter.1 hc
  rw [admissibleColourings] at hc1
  rw [prod_turaevViroSixJSymbol_eq hr hr3 hA T (Finset.mem_filter.1 hc1).2 he, hA, mul_assoc]

/-- Such a unit `A` exists for every level, so the agreement with the `SO(3)` invariant says
something at every odd `r ≥ 3` and on every triangulation. -/
theorem exists_invariantOdd_eq_mul_invariantSO3 {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (T : GluedTetrahedra M) :
    ∃ A : ℂˣ, A ^ 2 = turaevViroRoot r ∧ T.invariantOdd r =
      2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :
          ℤ) - T.numClosedComponents) * T.invariantSO3 r A := by
  obtain ⟨A, hA⟩ := SixJSymbolSanity.exists_sq_eq (turaevViroRoot r)
  exact ⟨A, hA, invariantOdd_eq_mul_invariantSO3 hr hr3 hA T⟩

/-! ### The orientable interval bundle over the Klein bottle -/

/-- The truncation triangles of the triangulation `KleinBundle.triangulation` of the orientable
interval bundle over the Klein bottle, by four tetrahedra with one ideal vertex each, make up the
boundary torus. -/
theorem truncationTriangles_kleinBundle :
    KleinBundle.triangulation.truncationTriangles = KleinBundle.boundary := by
  refine Set.ext fun x => ?_
  obtain ⟨g, rfl⟩ := KleinBundle.homeo.surjective x
  obtain ⟨⟨t, X⟩, rfl⟩ := Quot.exists_rep g
  refine (homeo_mk_mem_truncationTriangles_iff KleinBundle.triangulation t X).trans
    (Iff.trans ?_ (KleinBundle.homeo_cls_mem_boundary_iff t X).symm)
  exact exists_eq_left

/-- Value at the level `3`. On every triangulation with an ideal vertex of the orientable interval
bundle over the Klein bottle the invariant is `2`: there is no component without boundary, and
`H₂(M; ℤ/2)` has dimension `1`. -/
theorem invariantOdd_three_kleinBundle (T : GluedTetrahedra KleinBundle.Space) {t : T.Tet}
    {a : Fin 4} (h : T.ideal t a) : T.invariantOdd 3 = 2 := by
  rw [invariantOdd_three, KleinBundle.finrank_singularHomology_two,
    numClosedComponents_of_ideal T h]
  norm_num

/-- The `SO(3)` invariant of the orientable interval bundle over the Klein bottle is `(r - 1)/2`
for every odd `r ≥ 3`.  This is the value in the source's list of examples, which the definition
with the factor `2^(b₂ - b₀)` doubles (`invariantOdd_kleinBundle`). -/
theorem invariantSO3_kleinBundle {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) :
    KleinBundle.triangulation.invariantSO3 r A = (r - 1) / 2 := by
  obtain ⟨n, rfl⟩ := hr
  rw [InvariantSO3Sanity.invariantSO3_eq_turaevViroSO3, KleinBundle.turaevViroSO3_eq (by omega)
    (hA ▸ isPrimitiveRoot_turaevViroRoot (by omega))]
  push_cast
  ring

/-- Value at every odd level. The invariant of the orientable interval bundle over the Klein bottle
is `r - 1` for every odd `r ≥ 3`: the factor `2^(b₂ - b₀)` is `2`, and the state sum is
`(r - 1)/2`. -/
theorem invariantOdd_kleinBundle {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    KleinBundle.triangulation.invariantOdd r = r - 1 := by
  obtain ⟨A, hA⟩ := SixJSymbolSanity.exists_sq_eq (turaevViroRoot r)
  rw [invariantOdd_eq_mul_invariantSO3 hr hr3 hA, invariantSO3_kleinBundle hr hr3 hA,
    KleinBundle.finrank_singularHomology_two,
    numClosedComponents_of_ideal KleinBundle.triangulation (t := (false, false)) (a := 3) rfl]
  norm_num
  ring

/-! ### The invariant over all colours -/

/-- Property (the factor `2^(b₂ - b₀)` and the invariant over all colours). For every odd `r ≥ 3`
and every triangulation, the invariant over all the colours `0, …, r - 2` at the level `r`, times
`2^(b₂ - b₀)`, is this invariant times the invariant over all colours at the level `3`.  So the
two invariants of the level `r` agree where the one over all colours is `2^(b₂ - b₀)` at the
level `3`. -/
theorem invariantOdd_mul_invariant_three {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A B : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) (hA' : IsPrimitiveRoot A (2 * r)) (hB : IsPrimitiveRoot B 6)
    (T : GluedTetrahedra M) :
    T.invariantOdd r * T.invariant 3 B =
      2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :
          ℤ) - T.numClosedComponents) * T.invariant r A := by
  rw [invariantOdd_eq_mul_invariantSO3 hr hr3 hA,
    InvariantSanity.invariant_eq_three_mul_turaevViroSO3 hr hr3 hA' hB,
    InvariantSO3Sanity.invariantSO3_eq_turaevViroSO3]
  ring

/-- At the level `3` the triangulation of the orientable interval bundle over the Klein bottle has
four admissible colourings by `0` and `1`. -/
theorem card_admissibleColourings_three_kleinBundle :
    (KleinBundle.triangulation.admissibleColourings 3).card = 4 := by
  classical
  let S : Finset (Fin 5 → ℕ) := (Fintype.piFinset fun _ => Finset.range 2).filter fun v =>
    Admissible 3 (v 0) (v 1) (v 2) ∧ Admissible 3 (v 3) (v 4) (v 0) ∧
      Admissible 3 (v 3) (v 4) (v 1) ∧ Admissible 3 (v 4) (v 4) (v 2) ∧
        Admissible 3 (v 3) (v 3) (v 2)
  have hS : S.card = 4 := by
    unfold S Admissible
    decide
  rw [← hS]
  refine (Finset.card_equiv (KleinBundle.edgeEquiv.symm.arrowCongr (Equiv.refl ℕ)) fun v => ?_).symm
  change v ∈ S ↔ v ∘ KleinBundle.edgeEquiv ∈ _
  rw [Finset.mem_filter, Fintype.mem_piFinset, admissibleColourings, Finset.mem_filter,
    Fintype.mem_piFinset, KleinBundle.admissible_iff]
  exact and_congr_left fun _ => (KleinBundle.edgeEquiv.forall_congr fun e => Iff.rfl).symm

/-- The invariant over all colours of the orientable interval bundle over the Klein bottle is `2`
at the level `3`: there are four admissible colourings, each of weight `1`, and one vertex that is
not ideal.  This is the factor `2^(b₂ - b₀)`. -/
theorem invariant_three_kleinBundle {B : ℂˣ} (hB : IsPrimitiveRoot B 6) :
    KleinBundle.triangulation.invariant 3 B = 2 := by
  rw [InvariantSanity.invariant_level_three hB, card_admissibleColourings_three_kleinBundle,
    Nat.card_congr KleinBundle.vertexEquiv, Nat.card_unique]
  norm_num

/-- For every odd `r ≥ 3` the invariant of the orientable interval bundle over the Klein bottle is
its invariant over all the colours `0, …, r - 2`: with the factor `2^(b₂ - b₀)` the even colours
give what all colours give. -/
theorem invariantOdd_kleinBundle_eq_invariant {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) (hA' : IsPrimitiveRoot A (2 * r)) :
    KleinBundle.triangulation.invariantOdd r = KleinBundle.triangulation.invariant r A := by
  have hB : IsPrimitiveRoot (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 6))
      (Complex.exp_ne_zero _)) 6 := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    exact Complex.isPrimitiveRoot_exp 6 (by norm_num)
  have h := invariantOdd_mul_invariant_three hr hr3 hA hA' hB KleinBundle.triangulation
  rw [invariant_three_kleinBundle hB, KleinBundle.finrank_singularHomology_two,
    numClosedComponents_of_ideal KleinBundle.triangulation (t := (false, false)) (a := 3) rfl] at h
  norm_num at h
  linear_combination h / 2

/-! ### Outside the source's levels -/

/-- Outside the source's domain the formula is kept: at the level `1` there is no colour, so the
sum is empty and the value is `0` on every triangulation that has an edge. -/
theorem invariantOdd_one (T : GluedTetrahedra M) [Nonempty T.Edge] : T.invariantOdd 1 = 0 := by
  classical
  have h : T.admissibleColourings 1 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    obtain ⟨e⟩ := ‹Nonempty T.Edge›
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset] at hc
    simpa using hc.1 e
  rw [invariantOdd, h, Finset.filter_empty, Finset.sum_empty, mul_zero]

/-! ### Homeomorphic spaces -/

variable {M' : Type} [TopologicalSpace M']

/-- The triangulation of `M'` obtained by carrying a triangulation `T` of `M` along a
homeomorphism `e` from `M` onto `M'`: the same tetrahedra and gluings. -/
abbrev transport (T : GluedTetrahedra M) (e : M ≃ₜ M') : GluedTetrahedra M' :=
  { T with homeo := T.homeo.trans e }

/-- A homeomorphism carries the truncation triangles to the truncation triangles. -/
theorem truncationTriangles_transport (T : GluedTetrahedra M) (e : M ≃ₜ M') :
    (transport T e).truncationTriangles = e '' T.truncationTriangles := by
  ext y
  constructor
  · rintro ⟨t, p, a, ha, hp, rfl⟩
    exact ⟨_, ⟨t, p, a, ha, hp, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨t, p, a, ha, hp, rfl⟩, rfl⟩
    exact ⟨t, p, a, ha, hp, rfl⟩

/-- A homeomorphism matches the connected components of the two spaces. -/
noncomputable def componentsEquiv (e : M ≃ₜ M') :
    ConnectedComponents M ≃ ConnectedComponents M' where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv C := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      Homeomorph.symm_apply_apply]
  right_inv C := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      Homeomorph.apply_symm_apply]

/-- The number of the components without boundary is the same for a triangulation and for the
triangulation of a homeomorphic space that it gives. -/
theorem numClosedComponents_transport (T : GluedTetrahedra M) (e : M ≃ₜ M') :
    (transport T e).numClosedComponents = T.numClosedComponents := by
  unfold numClosedComponents
  rw [truncationTriangles_transport]
  refine (Nat.card_congr (Equiv.subtypeEquiv (componentsEquiv e) fun C => ?_)).symm
  have hφ : ∀ x : M, componentsEquiv e (ConnectedComponents.mk x) =
      ConnectedComponents.mk (e x) := fun x => e.continuous.connectedComponentsMap_mk x
  constructor
  · rintro h y hy ⟨x, hx, rfl⟩
    rw [← hφ] at hy
    exact h x ((componentsEquiv e).injective hy) hx
  · intro h x hx hxT
    exact h (e x) (by rw [← hx, hφ]) ⟨x, hxT, rfl⟩

/-- The invariant is carried by homeomorphisms: the triangulation of a homeomorphic space given
by a triangulation has the same invariant, the dimension of `H₂( ; ℤ/2)` and the number of the
components without boundary being the same for the two spaces. -/
theorem invariantOdd_transport (T : GluedTetrahedra M) (e : M ≃ₜ M') (r : ℕ) :
    (transport T e).invariantOdd r = T.invariantOdd r := by
  have h := LinearEquiv.finrank_eq ((((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M') e)).toLinearEquiv)
  unfold invariantOdd
  rw [numClosedComponents_transport, ← h]
  rfl

/-! ### The level `5` with ideal vertices -/

/-- Value at the level `5` with ideal vertices. On the doubled tetrahedron with the vertices `I`
ideal the fifteen admissible colourings with even colours of the level `5` have the weights `1`,
`[3]²` eight times and `[3]³` six times, of sum `25 - 10√5`, and only the vertices that are not
ideal count in the power of `η₅² = (5 + √5)/10`: the invariant at the level `5` is the invariant
at the level `3`, the factor `2^(b₂ - b₀)`, times `η₅^(2|V|) (25 - 10√5)`. -/
theorem invariantOdd_doubled_five (I : Fin 4 → Prop) :
    (doubledTetrahedron I).invariantOdd 5 =
      (doubledTetrahedron I).invariantOdd 3 *
        ((((5 + Real.sqrt 5) / 10 : ℝ) : ℂ) ^ Nat.card {a : Fin 4 // ¬ I a} *
          ((25 - 10 * Real.sqrt 5 : ℝ) : ℂ)) := by
  obtain ⟨A, hA⟩ := SixJSymbolSanity.exists_sq_eq (turaevViroRoot 5)
  have h2 := balancedInt_turaevViroRoot_five_two
  have h3 := balancedInt_turaevViroRoot_five_three
  have h4 := balancedInt_turaevViroRoot_five_four
  have h5 := balancedInt_turaevViroRoot_five_five
  rw [balancedInt_eq_qInt] at h2 h3 h4 h5
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hη : (((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-5) =
      (((5 + Real.sqrt 5) / 10 : ℝ) : ℂ) := by
    have hr : turaevViroZeta 5 ^ 2 / 5 = (5 + Real.sqrt 5) / 10 := by
      rw [← eta_five_sq, turaevViroZeta, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hA, Units.val_inv_eq_inv_val, turaevViroRoot_sub_inv_eq_I_mul, mul_pow, Complex.I_sq,
      ← hr]
    push_cast
    ring
  rw [invariantOdd_eq_mul_invariantSO3 (by decide) (by norm_num) hA, invariantOdd_three,
    InvariantSO3Sanity.invariantSO3_eq_turaevViroSO3,
    doubledTetrahedron.turaevViroSO3_level_five I (A := A) (by rw [hA, h3, h2]; push_cast; ring)
      (by rw [hA, h4]) (by rw [hA, h5])
      (by
        rw [hA, h2]
        exact Complex.ofReal_ne_zero.2 (by linarith)),
    hη, hA, h2]
  congr 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
  norm_cast
  nlinarith [hs5]

/-- Value with ideal vertices at the level `5`. On the doubled tetrahedron with two ideal
vertices, the thickened sphere of the level `3` test, two vertices are not ideal: the invariant
at the level `5` is `2 η₅⁴ (25 - 10√5) = 5 - √5`. -/
theorem invariantOdd_five_thickenedSphere :
    (doubledTetrahedron ThickenedSphere.twoIdeal).invariantOdd 5 =
      ((5 - Real.sqrt 5 : ℝ) : ℂ) := by
  have hV : Nat.card {a : Fin 4 // ¬ ThickenedSphere.twoIdeal a} = 2 := by
    unfold ThickenedSphere.twoIdeal
    rw [Nat.card_eq_fintype_card]
    decide
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [invariantOdd_doubled_five, invariantOdd_three_thickenedSphere, hV]
  norm_cast
  linear_combination (-(2 * Real.sqrt 5 + 15) / 10) * hs5

/-- Example with boundary at the level `5`. The closed 3-ball has a partially ideal triangulation
with one ideal vertex, whose truncation triangles make up the boundary sphere, and three vertices
that are not ideal; only these three count in the power of `η₅`, and the invariant at the level
`5` is `η₅⁶ (25 - 10√5) = 1`, as at the level `3`. -/
theorem exists_triangulation_closedBall_invariantOdd_five :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∃ t a, T.ideal t a) ∧ Nat.card T.Vertex = 3 ∧
        T.truncationTriangles = {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ∧
          T.invariantOdd 3 = 1 ∧ T.invariantOdd 5 = 1 := by
  obtain ⟨e, he⟩ := exists_realization_doubled_homeomorph_closedBall
  have hV : Nat.card {a : Fin 4 // ¬ a = 0} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : (transport (doubled fun a => a = 0) e).invariantOdd 3 = 1 :=
    invariantOdd_three_closedBall _ (t := false) (a := 0) rfl
  refine ⟨transport (doubled fun a => a = 0) e, ⟨false, 0, rfl⟩,
    (Nat.card_congr (doubledTetrahedron.vertexEquiv fun a => a = 0)).trans hV, ?_, h3, ?_⟩
  · refine Set.ext fun y => ?_
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨⟨b, x⟩, rfl⟩ := Quot.exists_rep z
    refine (homeo_mk_mem_truncationTriangles_iff (transport (doubled fun a => a = 0) e) b x).trans
      ?_
    rw [Set.mem_ofPred_eq, he b x]
    exact ⟨fun ⟨a, ha, hx⟩ => ha ▸ hx, fun hx => ⟨0, rfl, hx⟩⟩
  · rw [invariantOdd_transport] at h3 ⊢
    rw [doubled_eq_doubledTetrahedron] at h3 ⊢
    rw [invariantOdd_doubled_five, h3, hV, one_mul]
    norm_cast
    linear_combination (-(2 * Real.sqrt 5 ^ 2 + 25 * Real.sqrt 5 + 85) / 200) * hs5

/-- Closed example at the level `5`. The 3-sphere has a triangulation without ideal vertices, by
two tetrahedra with four vertices, whose invariant at the level `5` is
`2⁻¹ η₅⁸ (25 - 10√5) = (5 + √5)/20`, that is `η₅²/2`. -/
theorem exists_triangulation_sphere_invariantOdd_five :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ t a, ¬ T.ideal t a) ∧ Nat.card T.Vertex = 4 ∧
        T.invariantOdd 5 = (((5 + Real.sqrt 5) / 20 : ℝ) : ℂ) := by
  obtain ⟨e⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  have hV : Nat.card {a : Fin 4 // ¬ False} = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h : ∀ t a, ¬ (transport (doubled fun _ => False) e).ideal t a := fun _ _ h => h
  have h3 := invariantOdd_three_sphere _ h
  refine ⟨transport (doubled fun _ => False) e, h,
    (Nat.card_congr (doubledTetrahedron.vertexEquiv fun _ => False)).trans hV, ?_⟩
  rw [invariantOdd_transport] at h3 ⊢
  rw [doubled_eq_doubledTetrahedron] at h3 ⊢
  have hc5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast hs5
  rw [invariantOdd_doubled_five, h3, hV]
  push_cast
  linear_combination (-(2 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 3 + 35 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 +
    210 * ((Real.sqrt 5 : ℝ) : ℂ) + 425) / 4000) * hc5

/-- Example of the source at the level `5`, an ideal triangulation. On the triangulation
`figureEight` of the complement of the figure-eight knot by two ideal tetrahedra, which has no
vertex that is not ideal, the invariant at the level `5` is the invariant at the level `3`, the
factor `2^(b₂ - b₀)`, times the state sum `(5 + √5)/2`, with no power of `η₅`. -/
theorem invariantOdd_figureEight_five :
    figureEight.invariantOdd 5 =
      figureEight.invariantOdd 3 * (((5 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have hA : ((Units.mk0 (Complex.exp (Real.pi * Complex.I / 5)) (Complex.exp_ne_zero _) : ℂˣ) : ℂ)
      = Complex.exp (Real.pi * Complex.I / 5) := rfl
  rw [invariantOdd_eq_mul_invariantSO3 (by decide) (by norm_num)
    (FigureEightModel.sq_eq_turaevViroRoot_five hA), invariantOdd_three,
    InvariantSO3Sanity.invariantSO3_figureEight_five_root hA]

/-- Example of the source at the level `5`: the solid torus. On the ideal triangulation
`unknotComplement` of the complement of the unknot by two tetrahedra the state sum of the level
`5` is `1`: the invariant at the level `5` is the invariant at the level `3`, the factor
`2^(b₂ - b₀)`. -/
theorem invariantOdd_unknotComplement_five :
    unknotComplement.invariantOdd 5 = unknotComplement.invariantOdd 3 := by
  have hA : ((Units.mk0 (Complex.exp (Real.pi * Complex.I / 5)) (Complex.exp_ne_zero _) : ℂˣ) : ℂ)
      = Complex.exp (Real.pi * Complex.I / 5) := rfl
  have hprim : IsPrimitiveRoot
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / 5)) (Complex.exp_ne_zero _) : ℂˣ) 10 := by
    rw [← IsPrimitiveRoot.coe_units_iff, hA]
    have h := Complex.isPrimitiveRoot_exp 10 (by norm_num)
    rwa [show 2 * (Real.pi : ℂ) * Complex.I / ((10 : ℕ) : ℂ) = Real.pi * Complex.I / 5 by
      push_cast; ring] at h
  rw [invariantOdd_eq_mul_invariantSO3 (by decide) (by norm_num)
    (FigureEightModel.sq_eq_turaevViroRoot_five hA), invariantOdd_three,
    (InvariantSO3Sanity.invariantSO3_unknotComplement _).2 hprim, mul_one]

/-! ### The triangulations of the source: 3-manifolds with boundary -/

section Manifold

open scoped Manifold

/-- The number `b₀` of the source. On a 3-manifold with boundary `M` with a triangulation as in
the source, whose truncation triangles make up the boundary of `M`, the components that meet no
truncation triangle are the components of `M` that contain no boundary point. -/
theorem numClosedComponents_of_truncationTriangles_eq_boundary
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : GluedTetrahedra M)
    (h : T.truncationTriangles = (𝓡∂ 3).boundary M) :
    T.numClosedComponents = Nat.card {C : ConnectedComponents M //
      ∀ x : M, ConnectedComponents.mk x = C → x ∉ (𝓡∂ 3).boundary M} := by
  rw [numClosedComponents, h]

/-- The notion of the source at the level `3`. On a 3-manifold with boundary `M` with a
triangulation whose truncation triangles make up the boundary of `M`, the invariant is
`2^(b₂ - b₀)` with `b₀` the number of the components of the manifold without boundary. -/
theorem invariantOdd_three_of_truncationTriangles_eq_boundary
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : GluedTetrahedra M)
    (h : T.truncationTriangles = (𝓡∂ 3).boundary M) :
    T.invariantOdd 3 =
      2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :
          ℤ) - Nat.card {C : ConnectedComponents M //
            ∀ x : M, ConnectedComponents.mk x = C → x ∉ (𝓡∂ 3).boundary M}) := by
  rw [invariantOdd_three, numClosedComponents_of_truncationTriangles_eq_boundary T h]

attribute [local instance] ClosedBallThree.ballChartedSpace in
/-- A triangulation of the source's kind. The closed 3-ball, a compact 3-manifold with boundary
by the charts `ClosedBallThree.ballChartedSpace`, has a partially ideal triangulation whose
truncation triangles are exactly the boundary of the manifold; it has no component without
boundary, and its invariants at the levels `3` and `5` are `1`. -/
theorem exists_triangulation_closedBall_truncationTriangles_eq_boundary :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      T.truncationTriangles =
          (𝓡∂ 3).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        T.numClosedComponents = 0 ∧ T.invariantOdd 3 = 1 ∧ T.invariantOdd 5 = 1 := by
  obtain ⟨T, ⟨t, a, hta⟩, -, hT, h3, h5⟩ := exists_triangulation_closedBall_invariantOdd_five
  have := contractibleSpace_closedBall
  refine ⟨T, ?_, numClosedComponents_of_ideal T hta, h3, h5⟩
  rw [hT]
  exact Set.ext fun x => (ClosedBallThree.mem_boundary_iff x).symm

/-- The example of the source as a manifold. The orientable interval bundle over the Klein bottle,
here the 3-manifold with boundary `Manifold.KleinThickening`, has a partially ideal triangulation
whose truncation triangles are exactly the boundary of the manifold, and whose invariant is `r - 1`
for every odd `r ≥ 3`. -/
theorem exists_triangulation_kleinThickening :
    ∃ T : GluedTetrahedra Manifold.KleinThickening,
      T.truncationTriangles =
          (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)).boundary Manifold.KleinThickening ∧
        ∀ r : ℕ, Odd r → 3 ≤ r → T.invariantOdd r = r - 1 := by
  refine ⟨transport KleinBundle.triangulation KleinBundle.thickeningHomeo.symm, ?_,
    fun r hr hr3 => (invariantOdd_transport _ _ r).trans (invariantOdd_kleinBundle hr hr3)⟩
  rw [truncationTriangles_transport, truncationTriangles_kleinBundle, Homeomorph.image_symm]
  exact Set.ext KleinBundle.thickeningHomeo_mem_boundary_iff

end Manifold

end TuraevViro.InvariantOddSanity
