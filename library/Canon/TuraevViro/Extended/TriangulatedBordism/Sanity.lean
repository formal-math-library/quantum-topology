import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.BordismPresentation.Model.TimeReverse
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherNotions.TuraevViro.DiscTriangulation
import Canon.Lemmas.FurtherNotions.TuraevViro.DiscsAndCircles
import Canon.Lemmas.FurtherNotions.TuraevViro.SphereDiscs.Space
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.DiscValue
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeFamily
import Canon.Lemmas.StringNet.ExtendedCylinderSphere
import Canon.Lemmas.StringNet.ExtendedCylinderIdempotent
import Canon.Lemmas.StringNet.ExtendedCylinderUnit
import Canon.Lemmas.TuraevViro.BallTriangulation
import Canon.Lemmas.TuraevViro.ClosureGenus
import Canon.Lemmas.TuraevViro.KinkedSphere
import Canon.Lemmas.TuraevViro.SphereTriangulation
import Canon.TuraevViro.Extended.DiscClosure.Sanity
import Canon.TuraevViro.Extended.Projector
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary.Sanity
import Canon.TuraevViro.Extended.RelativeComplex.Sanity
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# Tests for triangulated surfaces and cobordisms with corners

* `S²` with the boundary of the tetrahedron is a triangulated surface with no circle, and `S³`
  with the boundary of the 4-simplex a triangulated cobordism between empty surfaces.
* The closed unit ball with one tetrahedron is a triangulated cobordism from the empty surface to
  `S²`, and backwards one from `S²`.  With its corners permuted it is none.  The simplices of the
  source and of the target are simplices of the cobordism, on its collars.
* One triangle with its corners on the circle, marked at a corner and closed by a disc, is the
  sphere with one embedded disc; with a marked point that is no corner it is none.
* Every boundary circle carries exactly one embedded disc and one marked point.
* Closed by discs, a triangulated disc and a triangulated annulus are spheres.
* The spaces of the sphere with one, with two and with any number of embedded discs are the
  morphisms of the centre from the unit to the product of the colours.
* Joining two embedded discs by a tube gives the sum of the spaces with a simple object of the
  centre and its dual on the two discs.
* A triangulated extended surface is determined by its triangulation: the cell decomposition of the
  closed surface is no choice.
* The bent `S²` is no triangulated extended surface.
* Reversing exchanges the positive orderings, and a surface with points has no triangulation
  without vertices.
* The value is one state sum over the triangulation with a collar of prisms and tubes, lands in
  the space of the theory for all colours, and on `S³` is `(dim C)⁻¹`.
-/

namespace TuraevViro.TriangulatedBordismSanity

open scoped Manifold
open BordismB Manifold TriangulationB CategoryTheory MonoidalCategory TensorCat SphereTriangulation

/-- The triangulated `S²`, with its own orientation. -/
noncomputable def sphereSurface :
    SurfaceTriangulation false (BordismB.sphere 1)
      (Fin.elim0 : Fin 0 → (BordismB.ClosedOrientedManifold.empty 1).carrier) where
  triangulation := BordismB.sphere.triangulation 1
  smooth := isSmoothlyOrientable_sphere
  marked := Fin.elim0
  simplex_marked j := j.elim0
  closure := cast (congrArg (fun P => DiscClosure sphereComplex P _)
    setOf_isPositiveOrdering_sphere.symm) sphereClosure

/-- The empty surface has its empty triangulation. -/
noncomputable def emptySurface :
    SurfaceTriangulation false
      (emptyBordism (BordismB.ClosedOrientedManifold.empty 1) (BordismB.ClosedOrientedManifold.empty 1))
      (Fin.elim0 : Fin 0 → (BordismB.ClosedOrientedManifold.empty 1).carrier) where
  triangulation := emptyTriangulation _
  smooth _ hs := hs.elim
  marked := Fin.elim0
  simplex_marked j := j.elim0
  closure := emptyClosure _ _ _

/-- No segment is collapsed in `S³`. -/
theorem not_sameSegment (a b : threeSphere.carrier) : ¬ threeSphere.SameSegment a b :=
  fun ⟨_, _, y, _⟩ => isEmptyElim y

/-- The complex of the triangulated `S³` is a combinatorial manifold. -/
theorem isManifold_threeSphereComplex (dec : DecidableEq (Fin 5 →₀ ℝ)) :
    @Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary _ _ _ dec
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
        (AbstractSimplicialComplex.simplexBoundaryB 3).toPreAbstractSimplicialComplex) 3 := by
  have h : Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
      (AbstractSimplicialComplex.simplexBoundaryB 3).toPreAbstractSimplicialComplex =
        Geometry.SimplicialComplex.stdSimplexBoundary 4 := rfl
  obtain rfl : dec = fun a b => Finsupp.instDecidableEq a b := Subsingleton.elim _ _
  open Geometry.SimplicialComplex.BasicSanity in
  exact h ▸ isCombinatorialManifoldWithBoundary_of_isCombinatorialManifold
    (isCombinatorialManifold_stdSimplexBoundary 3)

/-- The triangulated `S³` has no boundary. -/
theorem boundary_threeSphereComplex :
    ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
      (AbstractSimplicialComplex.simplexBoundaryB 3).toPreAbstractSimplicialComplex).boundary
        3).faces = ∅ :=
  Geometry.SimplicialComplex.BoundarySanity.faces_boundary_stdSimplexBoundary 3

/-- The triangulated `S³` as a cobordism between empty surfaces. -/
noncomputable def threeSphereCobordism :
    CobordismTriangulation threeSphere emptySurface emptySurface where
  triangulation := threeSphereTriangulation _ not_sameSegment
  relative :=
    { source := Fin.elim0
      target := Fin.elim0
      source_strictMono := fun a => a.elim0
      target_strictMono := fun a => a.elim0
      singleton_mem := (threeSphereTriangulation _ not_sameSegment).singleton_mem
      isManifold := isManifold_threeSphereComplex _
      boundary_faces := fun s => iff_of_false
        (fun h => Set.notMem_empty _ (boundary_threeSphereComplex ▸ h))
        (fun h => h.elim (fun ⟨_, ha, _⟩ => ha.elim) fun ⟨_, ha, _⟩ => ha.elim)
      common_faces := fun a ha => ha.elim
      isOrientation := Eq.mpr
        (congrArg _ (setOf_isPositiveOrdering_threeSphere _ not_sameSegment))
        isOrientation_positiveFacets_three
      source_orientation := fun t => (t 0).elim0
      target_orientation := fun t => (t 0).elim0
      disc_sides := fun j => j.elim0 }
  source_point x := by
    have h : (1 : ℝ) = 0 := x.2.2.symm.trans (Finset.sum_eq_zero fun i _ => i.elim0)
    exact absurd h one_ne_zero
  target_point x := by
    have h : (1 : ℝ) = 0 := x.2.2.symm.trans (Finset.sum_eq_zero fun i _ => i.elim0)
    exact absurd h one_ne_zero

/-- Every tetrahedron of a triangulated cobordism has a positive ordering. -/
theorem exists_isPositiveOrdering {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
    {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier} {W : TwoBordism S S'}
    {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
    (K : CobordismTriangulation W T T') (s : Finset (Fin K.triangulation.numVertices))
    (hs : s ∈ K.triangulation.faces) (h4 : s.card = 4) :
    ∃ v : Fin 4 → Fin K.triangulation.numVertices, Finset.univ.image v = s ∧
      K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) v := by
  have him : Finset.univ.image (s.orderEmbOfFin h4) = s := Finset.image_orderEmbOfFin_univ _ _
  by_cases h : K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
      ⇑(s.orderEmbOfFin h4)
  · exact ⟨_, him, h⟩
  · refine ⟨⇑(s.orderEmbOfFin h4) ∘ ⇑(Equiv.swap 0 1), ?_, ?_⟩
    · rw [← Finset.image_image, Finset.image_univ_equiv, him]
    · refine (K.relative.isOrientation.2.1 _ (s.orderEmbOfFin h4).injective
        (him.symm ▸ hs) (Equiv.swap 0 1)).2 (iff_of_false h ?_)
      rw [Equiv.Perm.sign_swap (by decide)]
      decide

/-- Every triangle of a triangulated surface has a positive ordering. -/
theorem exists_isPositiveOrdering_triangle {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier} (T : SurfaceTriangulation reversed S p)
    (s : Finset (Fin T.triangulation.numVertices)) (hs : s ∈ T.triangulation.faces)
    (h3 : s.card = 3) :
    ∃ v : Fin 3 → Fin T.triangulation.numVertices, Finset.univ.image v = s ∧
      T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) v :=
  (T.smooth s hs).2 h3

/-- **A non-example.**  The bent triangulation of `S²`, which is not smooth on an open triangle,
is no triangulation of the extended surface `S²`, whatever cell decomposition comes with it. -/
theorem not_exists_surfaceTriangulation_kinked :
    ¬ ∃ T : SurfaceTriangulation false (BordismB.sphere 1)
        (Fin.elim0 : Fin 0 → (BordismB.ClosedOrientedManifold.empty 1).carrier),
      T.triangulation = kinked := by
  rintro ⟨T, hT⟩
  have key : ∀ (U : TriangulationB (BordismB.sphere 1).carrier), U = kinked →
      ¬ ∀ s ∈ U.faces, s.card = 3 → ∃ v : Fin 3 → Fin U.numVertices,
        Finset.univ.image v = s ∧
          U.IsPositiveOrdering (orientBy false (BordismB.sphere 1).orientation) v := by
    rintro U rfl h
    obtain ⟨v, hv, hpos⟩ := h ({0, 1, 2} : Finset (Fin 4))
      (mem_sphereComplex.2 ⟨by decide, by decide⟩) (by decide)
    refine not_isPositiveOrdering_kinked (fun a ha => ?_) hpos
    have h3 : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) :=
      hv ▸ Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩
    revert h3
    decide
  exact key _ hT fun s hs h3 => exists_isPositiveOrdering_triangle T s hs h3

/-- The triangulated `S²` has four vertices and the triangulated `S³` five. -/
theorem numVertices_examples :
    sphereSurface.triangulation.numVertices = 4 ∧
      threeSphereCobordism.triangulation.numVertices = 5 :=
  ⟨rfl, rfl⟩

/-- The facets of positive determinant are the positive ones for the orientation itself. -/
theorem positive_orientBy_false :
    {s | (BordismB.sphere.triangulation 1).IsPositiveOrdering
        (orientBy false (BordismB.sphere 1).orientation) s} = positiveFacets 2 :=
  setOf_isPositiveOrdering_sphere

/-- They are not positive for the reversed orientation. -/
theorem not_positive_orientBy_true :
    ¬ (BordismB.sphere.triangulation 1).IsPositiveOrdering
      (orientBy true (BordismB.sphere 1).orientation) (![1, 2, 3] : Fin 3 → Fin 4) := by
  have hpos := (Set.ext_iff.1 setOf_isPositiveOrdering_sphere (![1, 2, 3] : Fin 3 → Fin 4)).2
    ⟨by decide, by decide +kernel⟩
  rintro ⟨_, _, F, hF, hpres⟩
  obtain ⟨_, _, G, hG, hpres'⟩ := hpos
  obtain rfl : F = G := funext fun t => (hF t).trans (hG t).symm
  have hne : Nonempty (openSimplex 2) := ⟨⟨WithLp.toLp 2 fun _ => 1 / 3, fun i => by
    show (0 : ℝ) < 1 / 3
    norm_num, by simp; norm_num⟩⟩
  exact (hpres' hne.some).not_neg (hpres hne.some)

/-- A surface with a point has no triangulation without vertices. -/
theorem numVertices_ne_zero {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} [Nonempty S.carrier] {ι : Type} {p : ι → N.carrier}
    (T : SurfaceTriangulation reversed S p) : T.triangulation.numVertices ≠ 0 := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  obtain ⟨y, hy⟩ := T.triangulation.toHomeomorph.symm x
  obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 hy
  obtain ⟨i, -⟩ := T.triangulation.nonempty_of_mem s hs
  exact (Fin.cast h i).elim0

/-- **The closed surface is determined.**  A triangulated extended surface is determined by its
triangulation: the vertices at the marked points and the cells of the surface closed by discs are
forced. -/
theorem triangulation_injective {N : ClosedOrientedManifold 1} {reversed : Bool}
    {S : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier} :
    Function.Injective
      (SurfaceTriangulation.triangulation (reversed := reversed) (S := S) (p := p)) := by
  rintro ⟨A, hA, m, hm, c⟩ ⟨A', hA', m', hm', c'⟩ h
  obtain rfl : A = A' := h
  obtain rfl : m = m' := funext fun j =>
    BallTriangulation.eq_of_simplex_singleton_eq A ((hm j).trans (hm' j).symm)
  obtain rfl : c = c' := ShortProofs.TuraevViro.subsingleton_discClosure.elim _ _
  rfl

/-! ### The boundary of a triangulated cobordism -/

/-- **The source.**  The closed simplices of the triangulated source are those of the cobordism on
the collar of the source. -/
theorem simplex_source {N : ClosedOrientedManifold 1} {reversed : Bool}
    {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
    {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
    {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W T T')
    {s : Finset (Fin T.triangulation.numVertices)} (hs : s ∈ T.triangulation.faces) :
    K.triangulation.simplex (s.image K.relative.source) =
      (fun q => Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, q))) '' T.triangulation.simplex s :=
  BallTriangulation.simplex_image_eq _ _ K.relative.source_strictMono.injective K.source_point hs
    (by convert K.relative.image_source_mem s hs)

/-- **The target.**  The closed simplices of the triangulated target are those of the cobordism on
the collar of the target. -/
theorem simplex_target {N : ClosedOrientedManifold 1} {reversed : Bool}
    {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
    {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
    {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W T T')
    {s : Finset (Fin T'.triangulation.numVertices)} (hs : s ∈ T'.triangulation.faces) :
    K.triangulation.simplex (s.image K.relative.target) =
      (fun q => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q))) '' T'.triangulation.simplex s :=
  BallTriangulation.simplex_image_eq _ _ K.relative.target_strictMono.injective K.target_point hs
    (by convert K.relative.image_target_mem s hs)

section Ball

open BallTriangulation

variable {V : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1)) (BordismB.sphere 1)}
  {ι : V.carrier → EuclideanSpace ℝ (Fin (2 + 1))}

/-- The closed unit ball as a cobordism from the empty surface to `S²`: one tetrahedron, whose faces
are the triangles of `S²`. -/
noncomputable def ballFrom (h : IsBall V ι) :
    CobordismTriangulation V emptySurface sphereSurface where
  triangulation := ballTriangulation h 1 _ fun _ _ ⟨_, _, y, _⟩ => isEmptyElim y
  relative := relativeFrom _ _ (fun _ => Iff.rfl) setOf_isPositiveOrdering_sphere
    (setOf_isPositiveOrderingOver h 1 _ _)
  source_point x := by
    have h : (1 : ℝ) = 0 := x.2.2.symm.trans (Finset.sum_eq_zero fun i _ => i.elim0)
    exact absurd h one_ne_zero
  target_point := toHomeomorph_ballTriangulation h 1 _ _

/-- The same ball backwards, as a cobordism from `S²` to the empty surface. -/
noncomputable def ballTo (h : IsBall V ι) :
    CobordismTriangulation (BordismPresentation.timeReverse V) sphereSurface emptySurface where
  triangulation := ballTriangulation h 1 _ fun _ _ ⟨_, _, y, _⟩ => isEmptyElim y
  relative := relativeTo _ _ (fun _ => Iff.rfl) setOf_isPositiveOrdering_sphere
    (setOf_isPositiveOrderingOver_neg h 1 _ _)
  source_point := toHomeomorph_ballTriangulation h 1 _ _
  target_point x := by
    have h : (1 : ℝ) = 0 := x.2.2.symm.trans (Finset.sum_eq_zero fun i _ => i.elim0)
    exact absurd h one_ne_zero

/-- There is such a ball, so both are triangulated cobordisms with a boundary. -/
theorem exists_ball : ∃ V : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1)) (BordismB.sphere 1),
    Nonempty (V.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∃ K : CobordismTriangulation V emptySurface sphereSurface,
        {s | s ∈ K.triangulation.faces ∧ s.card = 4}.ncard = 1) ∧
      ∃ K : CobordismTriangulation (BordismPresentation.timeReverse V) sphereSurface emptySurface,
        {s | s ∈ K.triangulation.faces ∧ s.card = 4}.ncard = 1 := by
  obtain ⟨V, ι, h⟩ := exists_isBall
  have h1 : {s : Finset (Fin 4) | s.Nonempty ∧ s.card = 4}.ncard = 1 := by
    refine Set.ncard_eq_one.2 ⟨Finset.univ, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨Finset.univ_nonempty, rfl⟩, fun s hs => Finset.eq_univ_of_card s hs.2⟩⟩
  have he := (h.1.contMDiff.continuous.isClosedEmbedding h.1.injective).isEmbedding
  exact ⟨V, ⟨he.toHomeomorph.trans (Homeomorph.setCongr h.2.2.1)⟩, ⟨ballFrom h, h1⟩,
    ⟨ballTo h, h1⟩⟩

/-- **Non-examples.**  With its corners permuted the tetrahedron is no triangulation of the ball
that restricts to that of `S²`, whether `S²` is the target or the source. -/
theorem not_exists_permuted (h : IsBall V ι) {σ : Equiv.Perm (Fin 4)} (hσ : σ ≠ 1) :
    (¬ ∃ K : CobordismTriangulation V emptySurface sphereSurface,
      K.triangulation = ballTriangulation h σ _ fun _ _ ⟨_, _, y, _⟩ => isEmptyElim y) ∧
    ¬ ∃ K : CobordismTriangulation (BordismPresentation.timeReverse V) sphereSurface emptySurface,
      K.triangulation = ballTriangulation h σ _ fun _ _ ⟨_, _, y, _⟩ => isEmptyElim y := by
  constructor
  · rintro ⟨⟨A, R, _, ht⟩, hK⟩
    obtain rfl : A = _ := hK
    exact hσ (eq_one_of_toHomeomorph h σ _ _ R.target_strictMono ht)
  · rintro ⟨⟨A, R, hs, _⟩, hK⟩
    obtain rfl : A = _ := hK
    exact hσ (eq_one_of_toHomeomorph h σ _ _ R.source_strictMono hs)

end Ball

section Discs

open FurtherNotions.RoundTriangle
open scoped unitInterval DirectSum

variable {W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle}
  {e : W.carrier → ℂ}

/-- The disc in the plane as one triangle with its corners on the circle, closed by an embedded
disc that is marked at the corner `1`. -/
noncomputable def discSurface (h : IsStandardDisc W e) :
    SurfaceTriangulation false W (fun _ : Fin 1 => (1 : Circle)) where
  triangulation := discTriangulation h
  smooth := isSmoothlyOrientable_discTriangulation h
  marked _ := (0 : Fin 3)
  simplex_marked _ := simplex_discTriangulation h 0
  closure := cast (congrArg (fun P => DiscClosure DiscClosureSanity.triangle P _)
    (setOf_isPositiveOrdering h).symm) DiscClosureSanity.closedTriangle

/-- **An example with a disc.**  The triangle with its corners on the circle is a triangulation of
the disc in the plane with the marked point `1`. -/
theorem exists_discTriangulation (h : IsStandardDisc W e) :
    ∃ T : SurfaceTriangulation false W (fun _ : Fin 1 => (1 : Circle)),
      T.triangulation = discTriangulation h :=
  ⟨discSurface h, rfl⟩

/-- The corners of the triangle are three points of the circle. -/
theorem circleCorner_injective : Function.Injective circleCorner := by
  have h3 : (0 : ℝ) < √3 := by positivity
  intro i j h
  have hr := congrArg (fun z : Circle => (z : ℂ).re) h
  have hi := congrArg (fun z : Circle => (z : ℂ).im) h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; simp [circleCorner, corner] at hr hi <;> linarith)

/-- On the disc with one triangle the marked point is a corner. -/
theorem circleCorner_marked (h : IsStandardDisc W e) {p : Circle}
    (T : SurfaceTriangulation false W (fun _ : Fin 1 => p)) (hT : T.triangulation =
      discTriangulation h) : ∃ i : Fin 3, circleCorner i = p ∧ (T.marked 0 : ℕ) = i := by
  obtain ⟨U, hU, m, hm, S⟩ := T
  subst hT
  exact ⟨m 0, congrArg Prod.snd (W.injective_outCollar (Set.singleton_injective
    ((simplex_discTriangulation h (m 0)).symm.trans (hm 0)))), rfl⟩

/-- **A non-example.**  A triangulation without a vertex at the marked point is no triangulation of
the surface with that point. -/
theorem not_exists_of_ne_circleCorner (h : IsStandardDisc W e) {p : Circle}
    (hp : ∀ i, circleCorner i ≠ p) : ¬ ∃ T : SurfaceTriangulation false W (fun _ : Fin 1 => p),
      T.triangulation = discTriangulation h :=
  fun ⟨T, hT⟩ => let ⟨i, hi, _⟩ := circleCorner_marked h T hT; hp i hi

/-- The two ends of the first side of the embedded disc, as numbers of vertices. -/
def firstSide {p : Circle} (T : SurfaceTriangulation false W (fun _ : Fin 1 => p)) : ℕ × ℕ :=
  ((T.closure.discBase 0).1.1, (T.closure.discBase 0).1.2)

/-- **The embedded disc.**  The corners `0, 1, 2` of the triangle follow one another anticlockwise,
and the disc outside it, which lies to the left of its sides and starts at the marked corner `0`,
has the side from `0` to `2` first. -/
theorem firstSide_discTriangulation (h : IsStandardDisc W e)
    (T : SurfaceTriangulation false W (fun _ : Fin 1 => (1 : Circle)))
    (hT : T.triangulation = discTriangulation h) : firstSide T = (0, 2) := by
  obtain ⟨i, hi, hm⟩ := circleCorner_marked h T hT
  obtain rfl : i = 0 := circleCorner_injective hi
  obtain ⟨U, hU, m, _, S⟩ := T
  subst hT
  have key : ∀ (P : Set (Fin 3 → Fin 3)) (_ : P = DiscClosureSanity.positive)
      (S : DiscClosure DiscClosureSanity.triangle P m),
      (((S.discBase 0).1.1 : ℕ), ((S.discBase 0).1.2 : ℕ)) = (0, 2) := by
    rintro _ rfl S
    have hf := (DiscClosureSanity.face_next m S).1
    have h0 := (S.vert_discBase 0).trans (Fin.ext hm : m 0 = (0 : Fin 3))
    have hd := S.face_discBase 0
    have hcases : ∀ d : DiscClosureSanity.triangle.Dart, d.1.1 = 0 →
        d = DiscClosureSanity.dart 0 1 (by decide) ∨ ((d.1.1 : ℕ), (d.1.2 : ℕ)) = (0, 2) := by
      decide
    refine (hcases _ h0).resolve_left fun he => ?_
    rw [he, hf] at hd
    exact Sum.inl_ne_inr hd
  exact key _ (setOf_isPositiveOrdering h) S

/-- **One disc on every circle.**  The embedded discs, with their marked points, correspond to the
boundary circles. -/
theorem bijective_mk_marked {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool} {ι : Type}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {p : ι → N.carrier}
    (T : SurfaceTriangulation reversed S p) :
    Function.Bijective fun j => ConnectedComponents.mk (p j) :=
  FurtherNotions.SurfaceCircles.bijective_mk_marked T

/-- **A non-example.**  The disc is no extended surface with two marked points on its circle, and
none without a marked point. -/
theorem nonempty_unique_of_disc {reversed : Bool} {ι : Type} {p : ι → Circle}
    (T : SurfaceTriangulation reversed BordismB.disc p) : Nonempty (Unique ι) := by
  have hb := bijective_mk_marked T
  have : ConnectedSpace BordismB.circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨j, -⟩ := hb.2 (ConnectedComponents.mk (1 : Circle))
  exact ⟨⟨⟨j⟩, fun i => hb.1 (Subsingleton.elim _ _)⟩⟩

/-- The closure of a triangulated disc is a sphere. -/
theorem hasGenus_closure_disc {reversed : Bool} {ι : Type} [Unique ι] {p : ι → Circle}
    (T : SurfaceTriangulation reversed BordismB.disc p) : T.closure.toMap.HasGenus 0 := by
  obtain ⟨e, h⟩ : ∃ e, IsStandardDisc BordismB.disc e := Classical.choose_spec exists_isStandardDisc
  have : ContractibleSpace realisation := by
    rw [realisation_eq]
    exact (convex_stdSimplex ℝ (Fin 3)).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin 3)).2⟩
  have : ContractibleSpace BordismB.disc.carrier := (discHomeomorph h).symm.contractibleSpace
  have : T2Space BordismB.disc.carrier := inferInstance
  refine Surfaces.hasGenus_closure T ?_
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]
  simp

open Classical in
/-- A map that is a bijection from the range of a sum of maps gives the sum of their ranges. -/
private theorem nonempty_equiv_of_bijOn {k : Type*} [Field k] {J : Type*} {M : J → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (f : ∀ i, M i →ₗ[k] M i) {N : Type*}
    [AddCommGroup N] [Module k N] (g : (⨁ i, M i) →ₗ[k] N) {Q : Submodule k N}
    (h : Set.BijOn g (LinearMap.range (DirectSum.lmap f) : Set (⨁ i, M i)) Q) :
    Nonempty ((⨁ i, LinearMap.range (f i)) ≃ₗ[k] Q) := by
  let e : (⨁ i, LinearMap.range (f i)) →ₗ[k] ⨁ i, M i :=
    DirectSum.lmap fun i => (LinearMap.range (f i)).subtype
  have he : Function.Injective e := (DirectSum.lmap_injective _).2 fun i => Subtype.val_injective
  have hr : ∀ x, e x ∈ LinearMap.range (DirectSum.lmap f) := fun x => by
    obtain ⟨y, rfl⟩ := (DirectSum.lmap_surjective fun i => (f i).rangeRestrict).2
      (fun i => (f i).surjective_rangeRestrict) x
    exact ⟨y, by rw [← LinearMap.comp_apply, ← DirectSum.lmap_comp]; rfl⟩
  have hs : ∀ y ∈ LinearMap.range (DirectSum.lmap f), ∃ x, e x = y := by
    rintro _ ⟨y, rfl⟩
    exact ⟨DirectSum.lmap (fun i => (f i).rangeRestrict) y, by
      rw [← LinearMap.comp_apply, ← DirectSum.lmap_comp]; rfl⟩
  refine ⟨LinearEquiv.ofBijective ((g ∘ₗ e).codRestrict Q fun x => h.mapsTo (hr x))
    ⟨fun x y hxy => he (h.injOn (hr x) (hr y) (congrArg Subtype.val hxy)), fun z => ?_⟩⟩
  obtain ⟨y, hy, hyz⟩ := h.surjOn z.2
  obtain ⟨x, rfl⟩ := hs y hy
  exact ⟨x, Subtype.ext hyz⟩

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

include hdim

/-- **The sphere with one embedded disc.**  For every triangulation outside the disc its space is
that of the morphisms of the centre from the unit to the colour of the disc. -/
theorem nonempty_space_disc {reversed : Bool} {ι : Type} [Unique ι] {p : ι → Circle}
    (T : SurfaceTriangulation reversed BordismB.disc p) (Y : ι → DrinfeldCenter C) :
    Nonempty (LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) r) ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ Y default)) :=
  ShortProofs.TuraevViroExtended.nonempty_discValue hdim r T.closure (hasGenus_closure_disc T) Y

/-- **The sphere with two embedded discs.**  For every triangulation of the annulus outside the
discs its space is that of the morphisms of the centre from the unit to the product of the two
colours. -/
theorem nonempty_space_annulus {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} (a : S.carrier ≃ₜ Circle × I)
    {p : Fin 2 → N.carrier} (T : SurfaceTriangulation reversed S p) (Y : Fin 2 → DrinfeldCenter C) :
    Nonempty (LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) r) ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ Y 0 ⊗ Y 1)) :=
  let ⟨Φ, _⟩ := ShortProofs.TuraevViroExtended.exists_annulusValue k hdim r T.closure
    (a := 1) (b := 0) (by decide) (by decide)
    (Surfaces.hasGenus_closure_of_annulus (by simp) a T)
  ⟨Φ Y⟩

/-- **The sphere with any number of embedded discs.**  If the surface, closed by its discs, is a
sphere, its space is that of the morphisms of the centre from the unit to the product of the colours
of the discs, in any order. -/
theorem nonempty_space_sphere {N : ClosedOrientedManifold 1} {reversed : Bool}
    {S : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
    (T : SurfaceTriangulation reversed S p) (hT : T.closure.toMap.HasGenus 0)
    (Y : ι → DrinfeldCenter C) {l : List ι} (hl : l.Nodup) (hl' : ∀ j, j ∈ l) :
    Nonempty (LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) r) ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ Autonomous.listObj Y l)) :=
  FurtherNotions.SphereDiscs.nonempty_sphereValue hdim r T.closure hT Y hl hl'

open ShortProofs.TuraevViroExtended in
open Classical in
/-- **Gluing.**  Let a tube with one 2-cell and one new edge join two embedded discs of a
triangulated surface.  The space of the new surface is the sum, over the simple objects of the
centre, of the spaces with the object and its dual on the two discs. -/
theorem nonempty_space_tube {N : ClosedOrientedManifold 1} {reversed : Bool}
    {S : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
    (T : SurfaceTriangulation reversed S p) {a b : ι}
    (h : (Sum.inr a : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ ι) ≠
      Sum.inr b) (Y : ι → DrinfeldCenter C) :
    Nonempty ((⨁ z : TensorCat.SimpleClass (DrinfeldCenter C),
        LinearMap.range (T.closure.projector k (fun j =>
          (Function.update (Function.update Y a z.out) b (z.outᘁ) j : Center C)) r)) ≃ₗ[k]
      LinearMap.range (cylinderOperator k (tubeMap T.closure.toMap T.closure.base h)
        (tubeOrientation T.closure.base T.closure.orientation h)
        (tubeBase T.closure.toMap T.closure.base h)
        (tubeColours (Sum.inr a) (Sum.inr b) (T.closure.colours fun j => (Y j : Center C))) r)) := by
  have hba : b ≠ a := fun e => h (congrArg Sum.inr e.symm)
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) hdim
  have : Finite (TensorCat.SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)
  have : Finite T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  let f : ∀ z : TensorCat.SimpleClass (DrinfeldCenter C), _ →ₗ[k] _ := fun z =>
    T.closure.projector k
      (fun j => (Function.update (Function.update Y a z.out) b (z.outᘁ) j : Center C)) r
  have key := bijOn_tubeSum (base := T.closure.base) k T.closure.orientation h
    (Y := fun z : TensorCat.SimpleClass (DrinfeldCenter C) =>
      T.closure.colours fun j =>
        (Function.update (Function.update Y a z.out) b (z.outᘁ) j : Center C))
    (z₁ := fun z => (z.out : Center C)) (z₂ := fun z => ((z.outᘁ : DrinfeldCenter C) : Center C))
    (Y₀ := T.closure.colours fun j => (Y j : Center C))
    (fun z => congrArg some ((Function.update_of_ne hba.symm _ _).trans (Function.update_self ..)))
    (fun z => congrArg some (Function.update_self ..))
    (fun z c ha hb => by
      obtain c | j := c
      · rfl
      · exact congrArg some ((Function.update_of_ne (fun e => hb (congrArg Sum.inr e)) _ _).trans
          (Function.update_of_ne (fun e => ha (congrArg Sum.inr e)) _ _)))
    (fun z => ε_ (z.out) ((z.out)ᘁ : DrinfeldCenter C)) r
    (bijective_tubeGlue_evaluation k hdim (Equiv.refl _) fun z => Iso.refl _)
  exact nonempty_equiv_of_bijOn f _ key

end Discs

open Classical in
/-- A map out of a direct sum, after a finite sum of maps into summands, is the sum of the
components. -/
private theorem toModule_comp_finsum {k : Type} [Field k] {Λ Λ₁ Λ₂ Κ : Type*} [Finite Λ₁] [Finite Λ₂]
    [Finite Κ] {H : Λ → Type*} [∀ l, AddCommMonoid (H l)] [∀ l, Module k (H l)]
    {M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
    (t : Λ₁ → Λ) (a : Λ₁ → k) (b : Λ → Λ₂ → Κ → k) (X : ∀ ℓ, M →ₗ[k] H (t ℓ))
    (G : ∀ l, Λ₂ → Κ → H l →ₗ[k] M') :
    (DirectSum.toModule k Λ M' fun l => ∑ᶠ l', ∑ᶠ κ, b l l' κ • G l l' κ) ∘ₗ
        (∑ᶠ ℓ, a ℓ • (DirectSum.lof k Λ H (t ℓ) ∘ₗ X ℓ)) =
      ∑ᶠ ℓ, ∑ᶠ l', ∑ᶠ κ, (a ℓ * b (t ℓ) l' κ) • (G (t ℓ) l' κ ∘ₗ X ℓ) := by
  let _ := Fintype.ofFinite Λ₁
  let _ := Fintype.ofFinite Λ₂
  let _ := Fintype.ofFinite Κ
  simp only [finsum_eq_sum_of_fintype]
  refine LinearMap.ext fun x => ?_
  simp [DirectSum.toModule_lof, Finset.smul_sum, smul_smul]

open Classical in
/-- **Gluing.**  The value is one state sum over a decomposition with tubes: the triangulation with a collar of
prisms and tubes over the target.  The sum is over the labellings `ℓ`, `l'`, `κ` of all its edges,
those of the triangulation, the top ones and the vertical ones, with the factors of inner and
boundary cells. -/
theorem value_eq_stateSum {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
    {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} [Fintype ι] {p : ι → N.carrier}
    {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
    {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W T T')
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
    (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    K.value k Y r D =
      ∑ᶠ ℓ : K.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge → TensorCat.SimpleClass C,
        ∑ᶠ l' : T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge → TensorCat.SimpleClass C,
          ∑ᶠ κ : Fin T'.triangulation.numVertices → TensorCat.SimpleClass C,
            ((∏ᶠ x : Fin K.triangulation.numVertices,
                  if x ∈ Set.range K.relative.source then D.1⁻¹
                  else (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out)⁻¹) *
                D.1⁻¹ ^ T'.triangulation.numVertices *
                (∏ᶠ e, if e ∈ Set.range K.relative.sourceEdge then r.1 (ℓ e)
                  else PivotalCategoryB.scalarDim k (ℓ e).out) *
                ((∏ᶠ e, r.1 (l' e)) * ∏ᶠ x, PivotalCategoryB.scalarDim k (κ x).out)) •
              (T'.closure.include_ k Y l' ∘ₗ
                StringNet.discProject k T'.closure.toMap T'.closure.orientation
                  T'.closure.base.1 (T'.closure.colours Y)
                  (StringNet.loopColour T'.closure.orientation (fun x => (κ x).out)
                    fun e => (ℓ (K.relative.targetEdge e)).out)
                  (fun e => (l' e).out) ∘ₗ
                StringNet.discLoopsTensor k T'.closure.toMap T'.closure.orientation
                  T'.closure.base.1 (T'.closure.colours Y) (fun x => (κ x).out)
                  (fun e => (ℓ (K.relative.targetEdge e)).out) ∘ₗ
                K.relative.labelledMap k Y ℓ ∘ₗ
                DirectSum.component k
                  (T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge → TensorCat.SimpleClass C)
                  (fun l => StringNet.extendedLabelledStateSpace k T.closure.toMap
                    T.closure.orientation T.closure.base (T.closure.colours Y) fun e => (l e).out)
                  (ℓ ∘ K.relative.sourceEdge)) := by
  let L := K.triangulation.complex.toPreAbstractSimplicialComplex
  let A := T'.triangulation.complex.toPreAbstractSimplicialComplex
  have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite A.OrdEdge := Subtype.finite
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  let _ := Fintype.ofFinite L.OrdEdge
  let _ := Fintype.ofFinite A.OrdEdge
  let _ : Fintype (L.OrdEdge → TensorCat.SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (A.OrdEdge → TensorCat.SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (Fin T'.triangulation.numVertices → TensorCat.SimpleClass C) := Fintype.ofFinite _
  -- the dimensions are the squares of the roots, `dim C` that of `D`
  have hsq : ∀ i : TensorCat.SimpleClass C, PivotalCategoryB.scalarDim k i.out = r.1 i * r.1 i := fun i =>
    ((StringNet.eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)).symm.trans (pow_two _))
  have hD : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) = D.1 * D.1 :=
    D.2.symm.trans (pow_two _)
  have hinv : (∑ᶠ i : TensorCat.SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ = D.1⁻¹ * D.1⁻¹ := by
    rw [← mul_inv, ← hD]; rfl
  -- the factors of the vertices
  have hv : ((∏ x : Fin K.triangulation.numVertices,
        if x ∈ Set.range K.relative.source then D.1⁻¹
        else (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out)⁻¹) *
      D.1⁻¹ ^ T'.triangulation.numVertices) =
      (∏ x : Fin K.triangulation.numVertices, RelativeComplex.cellFactor k
        (x ∈ Set.range K.relative.source) (x ∈ Set.range K.relative.target)
        (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out)⁻¹ D.1⁻¹) *
      (D.1⁻¹ * D.1⁻¹) ^ T'.triangulation.numVertices := by
    have hn : (∏ x : Fin K.triangulation.numVertices,
        if x ∈ Set.range K.relative.target then D.1⁻¹ else 1) =
          D.1⁻¹ ^ T'.triangulation.numVertices := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      rw [show (Finset.univ.filter fun x => x ∈ Set.range K.relative.target) =
          Finset.univ.image K.relative.target from by ext; simp,
        Finset.card_image_of_injective _ K.relative.target_strictMono.injective,
        Finset.card_univ, Fintype.card_fin]
    rw [mul_pow, ← mul_assoc]
    congr 1
    rw [← hn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases h₁ : x ∈ Set.range K.relative.source <;>
      by_cases h₂ : x ∈ Set.range K.relative.target <;>
      simp [RelativeComplex.cellFactor, h₁, h₂, hD]
  -- the factors of the edges
  have he : ∀ ℓ : L.OrdEdge → TensorCat.SimpleClass C,
      (∏ e, if e ∈ Set.range K.relative.sourceEdge then r.1 (ℓ e)
        else PivotalCategoryB.scalarDim k (ℓ e).out) =
      (∏ e, RelativeComplex.cellFactor k (e ∈ Set.range K.relative.sourceEdge)
        (e ∈ Set.range K.relative.targetEdge) (PivotalCategoryB.scalarDim k (ℓ e).out)
        (r.1 (ℓ e))) * ∏ e : A.OrdEdge, r.1 (ℓ (K.relative.targetEdge e)) := fun ℓ => by
    have hinj : Function.Injective K.relative.targetEdge := fun e e' h =>
      Subtype.ext (Prod.ext
        (K.relative.target_strictMono.injective (congrArg (fun a : L.OrdEdge => a.1.1) h))
        (K.relative.target_strictMono.injective (congrArg (fun a : L.OrdEdge => a.1.2) h)))
    have hn : (∏ e, if e ∈ Set.range K.relative.targetEdge then r.1 (ℓ e) else 1) =
        ∏ e : A.OrdEdge, r.1 (ℓ (K.relative.targetEdge e)) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
        show (Finset.univ.filter fun e => e ∈ Set.range K.relative.targetEdge) =
          Finset.univ.image K.relative.targetEdge from by ext; simp,
        Finset.prod_image (fun a _ b _ h => hinj h)]
    rw [← hn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases h₁ : e ∈ Set.range K.relative.sourceEdge <;>
      by_cases h₂ : e ∈ Set.range K.relative.targetEdge <;>
      simp [RelativeComplex.cellFactor, h₁, h₂, hsq]
  unfold CobordismTriangulation.value RelativeComplex.map RelativeComplex.cellWeight
  unfold DiscClosure.projector cylinderOperator
  refine Eq.symm ?_
  refine Eq.trans ?_ (LinearMap.smul_comp _ _ _).symm
  refine Eq.trans ?_ (congrArg _ (toModule_comp_finsum (fun ℓ : L.OrdEdge → TensorCat.SimpleClass C =>
    ℓ ∘ K.relative.targetEdge) _ _ _ _)).symm
  refine Eq.trans ?_ (smul_finsum _ _).symm
  refine finsum_congr fun ℓ => ?_
  refine Eq.trans ?_ (smul_finsum _ _).symm
  refine finsum_congr fun l' => ?_
  refine Eq.trans ?_ (smul_finsum _ _).symm
  refine finsum_congr fun κ => ?_
  refine Eq.trans ?_ (smul_smul _ _ _).symm
  refine congr_arg₂ _ ?_ rfl
  simp only [finprod_eq_prod_of_fintype, Function.comp_apply, Finset.prod_mul_distrib, Nat.card_fin,
    hinv]
  rw [hv, he ℓ]
  ring

/-- For all colours of the discs the value lands in the space of the theory: the operator of the
target fixes it. -/
theorem projector_comp_value {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
    {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} [Fintype ι] {p : ι → N.carrier}
    {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
    {T' : SurfaceTriangulation reversed S' p}
    (K : CobordismTriangulation W T T') (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
    (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.value k Y r D = K.value k Y r D := by
  unfold CobordismTriangulation.value
  exact (LinearMap.comp_assoc _ _ _).symm.trans (congrArg (· ∘ₗ _)
    (StringNet.cylinderOperator_comp_self k T'.closure.toMap T'.closure.orientation
      T'.closure.base (T'.closure.colours Y) ⟨r.1, r.2.1⟩))

section Values

open PreAbstractSimplicialComplex

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- A surface without vertices has no decomposition but the empty one. -/
theorem eq_emptySurface {K : PreAbstractSimplicialComplex (Fin 0)} {P : Set (Fin 3 → Fin 0)}
    {v : Fin 0 → Fin 0} (S : DiscClosure K P v) :
    K = RelativeComplexSanity.noVertex ∧ P = ∅ ∧ v = Fin.elim0 ∧
      HEq S RelativeComplexSanity.emptySurface := by
  have hK : K = RelativeComplexSanity.noVertex :=
    PreAbstractSimplicialComplex.ext (Set.ext fun s =>
      iff_of_false (fun h => (K.isRelLowerSet_faces h).1.choose.elim0) fun h => h.1.choose.elim0)
  have hP : P = ∅ := Set.eq_empty_of_forall_notMem fun t _ => (t 0).elim0
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  subst hK hP hv
  refine ⟨rfl, rfl, rfl, heq_of_eq ?_⟩
  have : IsEmpty RelativeComplexSanity.noVertex.Dart := ⟨fun d => d.1.1.elim0⟩
  obtain ⟨rot, face, base, _, _, _, _, _, _, _, _, _, _⟩ := S
  unfold RelativeComplexSanity.emptySurface
  congr 1 <;> exact Subsingleton.elim _ _

/-- Without vertices the operator of the cylinder is the identity. -/
theorem projector_empty (Y : Fin 0 → Center C)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    RelativeComplexSanity.emptySurface.projector k Y r = LinearMap.id := by
  classical
  have : IsEmpty RelativeComplexSanity.noVertex.OrdEdge := ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty RelativeComplexSanity.noVertex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  refine @DirectSum.linearMap_ext _ _ _ _ _ _ (fun a b => Classical.propDecidable _) _ _ _ _ _
    fun l => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  show cylinderOperator k _ _ _ _ r (RelativeComplexSanity.emptySurface.include_ k Y l
    (PiTensorProduct.tprod k a)) = RelativeComplexSanity.emptySurface.include_ k Y l
      (PiTensorProduct.tprod k a)
  have hT : IsEmpty (RelativeComplexSanity.noVertex.OrdTriangle ⊕ Fin 0) := inferInstance
  have hterm : ∀ (l' : RelativeComplexSanity.noVertex.OrdEdge → TensorCat.SimpleClass C)
      (κ : Fin 0 → TensorCat.SimpleClass C),
      RelativeComplexSanity.emptySurface.include_ k Y l'
        (StringNet.discProject k RelativeComplexSanity.emptySurface.toMap
          RelativeComplexSanity.emptySurface.orientation RelativeComplexSanity.emptySurface.base.1
          (RelativeComplexSanity.emptySurface.colours Y)
          (StringNet.loopColour RelativeComplexSanity.emptySurface.orientation
            (fun x => (κ x).out) fun e => (l e).out) (fun e => (l' e).out)
          (StringNet.discLoopsTensor k RelativeComplexSanity.emptySurface.toMap
            RelativeComplexSanity.emptySurface.orientation RelativeComplexSanity.emptySurface.base.1
            (RelativeComplexSanity.emptySurface.colours Y) (fun x => (κ x).out)
            (fun e => (l e).out) (PiTensorProduct.tprod k a))) =
      RelativeComplexSanity.emptySurface.include_ k Y l (PiTensorProduct.tprod k a) := by
    intro l' κ
    obtain rfl : l' = l := Subsingleton.elim _ _
    refine congrArg (RelativeComplexSanity.emptySurface.include_ k Y l') ?_
    unfold StringNet.discLoopsTensor StringNet.discProject
    refine (congrArg _ (PiTensorProduct.map_tprod _ _)).trans ?_
    rw [finsum_unique]
    refine (PiTensorProduct.map_tprod _ _).trans ?_
    exact congrArg (PiTensorProduct.tprod k) (funext fun f => isEmptyElim f)
  unfold cylinderOperator
  rw [Nat.card_of_isEmpty, pow_zero, one_smul]
  let _ : DecidableEq (RelativeComplexSanity.noVertex.OrdEdge → TensorCat.SimpleClass C) := fun a b =>
    Classical.propDecidable _
  refine (DirectSum.toModule_lof k l _).trans ?_
  rw [finsum_unique]
  erw [finsum_unique]
  simp only [finprod_of_isEmpty, mul_one, one_smul]
  exact hterm default default

/-- **Value of the 3-sphere.**  The triangulated `S³` between empty surfaces has the value
`(dim C)⁻¹`, the invariant of the 3-sphere. -/
theorem value_threeSphere (Y : Fin 0 → Center C)
    (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D})
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0) :
    threeSphereCobordism.value k Y r D =
      (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out)⁻¹ • LinearMap.id := by
  unfold CobordismTriangulation.value
  have key : ∀ {n : ℕ} (_ : n = 0) {K : PreAbstractSimplicialComplex (Fin n)}
      {P : Set (Fin 3 → Fin n)} {v : Fin 0 → Fin n} (S : DiscClosure K P v)
      {L : PreAbstractSimplicialComplex (Fin 5)} (_ : L = skeleton (Fin 5) 3)
      {Q : Set (Fin 4 → Fin 5)} (_ : Q = simplexBoundaryOrientation 4)
      (W : RelativeComplex S S L Q),
      S.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ W.map k Y r D =
        (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out)⁻¹ • LinearMap.id := by
    intro n hn K P v S L hL Q hQ W
    subst hn hL hQ
    obtain ⟨rfl, rfl, rfl, hS⟩ := eq_emptySurface S
    obtain rfl := eq_of_heq hS
    rw [projector_empty, LinearMap.id_comp]
    exact RelativeComplexSanity.map_sphere_of_orientation k r D W
      RelativeComplexSanity.isOrientation_reversed
      (fun v hv => by simp [RelativeComplexSanity.reversedOrientation, hv]) (Or.inr rfl) Y hdim
  refine key rfl _ ?_ ?_ _
  · refine PreAbstractSimplicialComplex.ext (Set.ext fun s => and_congr_right fun _ => ?_)
    refine (Finset.card_lt_iff_ne_univ (s : Finset (Fin 5))).symm.trans ?_
    rw [Fintype.card_fin]
    exact Nat.lt_succ_iff
  · exact (setOf_isPositiveOrdering_threeSphere _ not_sameSegment).trans positiveFacets_three_eq

end Values

end TuraevViro.TriangulatedBordismSanity
