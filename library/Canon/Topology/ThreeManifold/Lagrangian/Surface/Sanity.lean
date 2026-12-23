/-
Tests for the standard piecewise-linear circle `stdPLCircle` (entries p.8381): its points in
coordinates, the three edges that make it up, the centre of the triangle that it leaves out, and
that it is a circle; and for the pairing of an extended surface on the first homology: it is fixed
on the classes of cycles, the torus with its meridian line is an extended surface, and no extended
surface on the torus has the zero pairing; for extended surfaces with boundary: the disc `(D², 0)`,
the annulus and the pair of pants, and a parameterisation runs once around its circle, in the
direction of the boundary; an extended surface is compact with finitely many boundary circles,
and its Lagrangian subspace is its own orthogonal. For homeomorphisms and extended morphisms: an
isotopy fixes the boundary, the integers add up where the Lagrangian subspaces correspond, and the
mapping class group of the empty surface is the group of the integers.
-/
import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.SimplicialComplex.TriangleBoundaryCircle
import Canon.Models.PLExtendedSurface
import Canon.Lemmas.SimplicialComplex.CoordinateTriangle
import Canon.Lemmas.ExtendedSurface.Triangle
import Mathlib.Topology.Separation.Connected

noncomputable section

namespace StdPLCircleSanity

open Geometry Geometry.SimplicialComplex Set

/-- The points of the standard PL circle in coordinates: the triples of nonnegative reals with sum
`1` and at least one zero entry, that is, the boundary of the triangle with vertices the three
basis vectors. -/
theorem exists_coe_eq_iff (y : Fin (2 + 1) →₀ ℝ) :
    (∃ x : stdPLCircle, (x : Fin (2 + 1) →₀ ℝ) = y) ↔
      (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 = 1 ∧ (y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0) := by
  have h : (∃ x : stdPLCircle, (x : Fin (2 + 1) →₀ ℝ) = y) ↔ y ∈ (stdSimplexBoundary 2).space :=
    ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  rw [h, mem_space_stdSimplexBoundary_iff, Fin.sum_univ_three, Fin.exists_fin_succ,
    Fin.exists_fin_succ, Fin.exists_fin_one]
  rfl

/-- The three vertices of the standard PL circle: the basis vectors. -/
def vertex (j : Fin (2 + 1)) : stdPLCircle :=
  ⟨Finsupp.single j 1, by
    rw [mem_space_stdSimplexBoundary_iff]
    refine ⟨fun i => ?_, ?_, j + 1, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs <;> norm_num
    · simp [Finsupp.single_apply]
    · rw [Finsupp.single_apply, if_neg]
      revert j
      decide⟩

@[simp] theorem coe_vertex (j : Fin (2 + 1)) :
    (vertex j : Fin (2 + 1) →₀ ℝ) = Finsupp.single j 1 := rfl

/-- The three vertices are distinct. -/
theorem vertex_injective : Function.Injective vertex := fun _ _ h =>
  Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val h)

/-- The standard PL circle is the union of the three edges of the triangle, each joining a basis
vector to the next one. -/
theorem range_coe_eq_iUnion_segment :
    range (fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ)) =
      ⋃ j : Fin (2 + 1), segment ℝ (Finsupp.single j (1 : ℝ)) (Finsupp.single (j + 1) 1) := by
  ext y
  rw [mem_range, exists_coe_eq_iff, mem_iUnion]
  constructor
  · rintro ⟨h0, h1, hk⟩
    have key : ∀ k : Fin (2 + 1), y k = 0 →
        y ∈ segment ℝ (Finsupp.single (k + 1) (1 : ℝ)) (Finsupp.single (k + 1 + 1) 1) := by
      intro k hk
      refine ⟨y (k + 1), y (k + 1 + 1), h0 _, h0 _, ?_, ?_⟩
      · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at hk ⊢ <;>
          linarith
      · ext i
        fin_cases k <;> fin_cases i <;>
          simp at hk ⊢ <;> linarith
    rcases hk with hk | hk | hk
    · exact ⟨_, key 0 hk⟩
    · exact ⟨_, key 1 hk⟩
    · exact ⟨_, key 2 hk⟩
  · rintro ⟨j, a, b, ha, hb, hab, rfl⟩
    fin_cases j <;> simp [Finsupp.single_apply] <;>
      refine ⟨fun i => ?_, ?_⟩ <;> first
        | (fin_cases i <;> simp <;> linarith)
        | linarith

/-- The centre of the triangle is not a point of the standard PL circle: the circle is the
boundary of the triangle, not the triangle. -/
theorem not_exists_barycentre : ¬ ∃ x : stdPLCircle, ∀ i, (x : Fin (2 + 1) →₀ ℝ) i = 1 / 3 := by
  rintro ⟨x, hx⟩
  obtain ⟨-, -, h⟩ := (exists_coe_eq_iff x).1 ⟨x, rfl⟩
  rcases h with h | h | h <;> rw [hx] at h <;> norm_num at h

/-- The midpoint of every edge is a point of the standard PL circle. -/
theorem exists_midpoint (j : Fin (2 + 1)) : ∃ x : stdPLCircle,
    (x : Fin (2 + 1) →₀ ℝ) = midpoint ℝ (Finsupp.single j (1 : ℝ)) (Finsupp.single (j + 1) 1) := by
  have h : midpoint ℝ (Finsupp.single j (1 : ℝ)) (Finsupp.single (j + 1) 1) ∈
      range (fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ)) := by
    rw [range_coe_eq_iUnion_segment]
    exact mem_iUnion.2 ⟨j, midpoint_mem_segment _ _⟩
  exact h

/-- The standard PL circle is a circle: its set of coordinate vectors, with the topology of
`ℝ³`, is homeomorphic to the unit circle of the complex plane. -/
theorem nonempty_homeomorph_circle :
    Nonempty (↥(range fun x : stdPLCircle => ((x : Fin (2 + 1) →₀ ℝ) : Fin (2 + 1) → ℝ)) ≃ₜ
      Circle) :=
  nonempty_homeomorph_circle_range_coe_space_stdSimplexBoundary_two

/-- Each vertex precedes the next one in the direction of the circle. -/
theorem isForward_vertex (j : Fin (2 + 1)) : stdPLCircle.IsForward (vertex j) (vertex (j + 1)) :=
  ⟨j, 0, 1, le_rfl, zero_lt_one, le_rfl, by simp, by simp⟩

/-- The direction of the standard PL circle on the edge from the first vertex to the second:
between two points of that edge, forward means that the coordinate at the second vertex
increases. -/
theorem isForward_iff_lt_of_apply_two_eq_zero (x y : stdPLCircle)
    (hx : (x : Fin (2 + 1) →₀ ℝ) 2 = 0) (hy : (y : Fin (2 + 1) →₀ ℝ) 2 = 0) :
    stdPLCircle.IsForward x y ↔ (x : Fin (2 + 1) →₀ ℝ) 1 < (y : Fin (2 + 1) →₀ ℝ) 1 := by
  obtain ⟨hx0, hx1, -⟩ := (exists_coe_eq_iff x).1 ⟨x, rfl⟩
  obtain ⟨hy0, hy1, -⟩ := (exists_coe_eq_iff y).1 ⟨y, rfl⟩
  constructor
  · rintro ⟨j, a, b, ha, hab, hb, hxa, hyb⟩
    have e1 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 1) hxa
    have e2 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 2) hxa
    have e3 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 1) hyb
    have e4 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 2) hyb
    fin_cases j <;>
      simp [AffineMap.lineMap_apply_module] at e1 e2 e3 e4 <;> linarith
  · intro h
    refine ⟨0, (x : Fin (2 + 1) →₀ ℝ) 1, (y : Fin (2 + 1) →₀ ℝ) 1, hx0 1, h, ?_, ?_, ?_⟩
    · have := hy0 0
      linarith
    · ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> linarith
    · ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> linarith

/-- The standard PL circle has no end and no interior: from every point one can move forward
along an edge. (A point inside the triangle lies on no edge, and an arc has a last point.) -/
theorem exists_isForward (x : stdPLCircle) : ∃ y : stdPLCircle, stdPLCircle.IsForward x y := by
  obtain ⟨h0, h1, hk⟩ := (exists_coe_eq_iff x).1 ⟨x, rfl⟩
  have key : ∀ k : Fin (2 + 1), (x : Fin (2 + 1) →₀ ℝ) k = 0 →
      ∃ y : stdPLCircle, stdPLCircle.IsForward x y := by
    intro k hk
    have hx : (x : Fin (2 + 1) →₀ ℝ) = AffineMap.lineMap (Finsupp.single (k + 1) (1 : ℝ))
        (Finsupp.single (k + 1 + 1) 1) ((x : Fin (2 + 1) →₀ ℝ) (k + 1 + 1)) := by
      ext i
      fin_cases k <;> fin_cases i <;>
        simp [AffineMap.lineMap_apply_module] at hk ⊢ <;> linarith
    have hle : (x : Fin (2 + 1) →₀ ℝ) (k + 1 + 1) ≤ 1 := by
      have := h0 0
      have := h0 1
      have := h0 2
      fin_cases k <;> simp at hk ⊢ <;> linarith
    rcases hle.lt_or_eq with hlt | heq
    · exact ⟨vertex (k + 1 + 1), k + 1, _, 1, h0 _, hlt, le_rfl, hx, by simp⟩
    · refine ⟨vertex (k + 1 + 1 + 1), k + 1 + 1, 0, 1, le_rfl, zero_lt_one, le_rfl, ?_, by simp⟩
      rw [hx, heq]
      simp
  rcases hk with hk | hk | hk
  · exact key 0 hk
  · exact key 1 hk
  · exact key 2 hk

/-- The standard PL circle closes up: going forward through the three vertices leads back to the
first one. -/
theorem exists_isForward_cycle :
    ∃ x y z : stdPLCircle, stdPLCircle.IsForward x y ∧ stdPLCircle.IsForward y z ∧
      stdPLCircle.IsForward z x :=
  ⟨vertex 0, vertex 1, vertex 2, isForward_vertex 0, isForward_vertex 1, isForward_vertex 2⟩

end StdPLCircleSanity

/-!
Isotopy of homeomorphisms of extended surfaces and their classes.
-/

namespace IsotopySanity

open ExtendedSurface

variable {Y₁ Y₂ : ExtendedSurface}

/-- A homeomorphism is isotopic to itself, by the constant isotopy. -/
theorem isotopic_refl (f : Homeo Y₁ Y₂) : Isotopic f f :=
  ⟨ContinuousMap.Homotopy.refl _, fun _ => ⟨f, fun _ => rfl⟩⟩

/-- Isotopy is symmetric: run the isotopy backwards. -/
theorem isotopic_symm {f g : Homeo Y₁ Y₂} (h : Isotopic f g) : Isotopic g f := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H.symm, fun t => hH (unitInterval.symm t)⟩

/-- Homeomorphisms of one mapping class induce the same map on the first homology. -/
theorem homologyMap_eq_of_isotopic {f g : Homeo Y₁ Y₂} (h : Isotopic f g) :
    realH1MapHomeomorph f.toHomeomorph = realH1MapHomeomorph g.toHomeomorph :=
  congrArg MappingClass.homologyMap (Quot.sound h)

/-- Homeomorphisms that induce different maps on the first homology give different mapping
classes, so they are not isotopic. -/
theorem mappingClass_ne {f g : Homeo Y₁ Y₂}
    (h : realH1MapHomeomorph f.toHomeomorph ≠ realH1MapHomeomorph g.toHomeomorph) :
    (Quot.mk Isotopic f : MappingClass Y₁ Y₂) ≠ Quot.mk Isotopic g ∧ ¬ Isotopic f g :=
  ⟨fun e => h (congrArg MappingClass.homologyMap e), fun hi => h (homologyMap_eq_of_isotopic hi)⟩

/-- Every extended surface has the class of its identity, which acts as the identity on the
first homology. -/
theorem mappingClass_refl (Y : ExtendedSurface) (x : realH1 Y.carrier) :
    MappingClass.homologyMap (Quot.mk Isotopic (Homeo.refl Y) : MappingClass Y Y) x = x := by
  show realH1MapHomeomorph (Homeomorph.refl _) x = x
  rw [realH1MapHomeomorph_refl]
  rfl

end IsotopySanity

end

/-!
The pairing of an extended surface is the intersection pairing of its triangulation.
-/

noncomputable section

namespace IntersectionPairingSanity

open Geometry Geometry.SimplicialComplex LagrangianTorusModel PLExtendedSurfaceModel
  PLIntersection

open scoped Classical in
/-- On the classes of an edge cycle and a dual cycle the pairing takes no other value than the
intersection form of the triangulation: two alternating forms that both are intersection forms
agree there. -/
theorem form_unique (Y : ExtendedSurface) (ω : LinearMap.BilinForm ℝ (realH1 Y.carrier))
    (hω : IsPLIntersectionForm Y.pl Y.orientation ω) (c : Edge Y.pl →₀ ℝ)
    (hc : edgeSing Y.pl c ∈ Zc ℝ Y.carrier) (d : DualEdge Y.pl →₀ ℝ)
    (hd : dualSing Y.pl d ∈ Zc ℝ Y.carrier) :
    Y.form (kap ℝ Y.carrier ⟨_, hc⟩) (kap ℝ Y.carrier ⟨_, hd⟩) =
      ω (kap ℝ Y.carrier ⟨_, hc⟩) (kap ℝ Y.carrier ⟨_, hd⟩) :=
  (Y.form_isPLIntersectionForm c hc d hd).trans (hω c hc d hd).symm

open scoped Classical in
/-- The torus with its intersection form and the meridian line. -/
@[reducible] def torusExtended : ExtendedSurface where
  carrier := torus2
  pl := PLTorusModel.plTorus torusData.K torusData.manifold torusData.coords torusData.angle
  orientation := torusData.orientation
  boundaryIndex := Empty
  param i := i.elim
  param_injective i := i.elim
  param_isPLMap i := i.elim
  param_disjoint i := i.elim
  iUnion_range_param := by
    rw [Set.iUnion_of_empty]
    refine (Set.image_eq_empty.2 (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)).symm
    obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact Set.notMem_empty s (torusData.boundary ▸ hs)
  param_orientation i := i.elim
  form := torusH1Form
  form_isAlt := torusH1Form_isAlt
  form_isPLIntersectionForm := torusData.law
  lagrangian := meridianLine
  maximal_isotropic := PLTorusModel.meridianLine_maximal_isotropic

open scoped Classical in
/-- An extended surface on the triangulated torus never has the zero pairing: some edge cycle
crosses some dual cycle, so the whole first homology is not isotropic. -/
theorem not_isPLIntersectionForm_zero :
    ¬ IsPLIntersectionForm torusExtended.pl torusExtended.orientation 0 := fun h => by
  obtain ⟨c, d, hc, hd, hne⟩ := exists_crossing_ne_zero torusData.K torusData.faces
    torusData.manifold torusData.coords torusData.angle torusData.orientation torusData.positive
  exact hne (h c hc d hd).symm

open scoped Classical in
/-- So some extended surface has a nonzero pairing, and its Lagrangian subspace is not the whole
first homology. -/
theorem exists_form_ne_zero : ∃ Y : ExtendedSurface, Y.form ≠ 0 ∧ Y.lagrangian ≠ ⊤ := by
  refine ⟨torusExtended, fun h => not_isPLIntersectionForm_zero ?_, fun h => ?_⟩
  · rw [← h]
    exact torusExtended.form_isPLIntersectionForm
  · refine not_isPLIntersectionForm_zero fun c hc d hd => ?_
    exact (torusExtended.maximal_isotropic.1 _ (h ▸ Submodule.mem_top) _
      (h ▸ Submodule.mem_top)).symm.trans (torusExtended.form_isPLIntersectionForm c hc d hd)

open scoped Classical in
/-- Some Lagrangian subspace is not zero: that of the torus is the meridian line. -/
theorem exists_lagrangian_ne_bot : ∃ Y : ExtendedSurface, Y.lagrangian ≠ ⊥ :=
  ⟨torusExtended, PLTorusModel.meridianLine_ne.1⟩

open scoped Classical in
/-- The pairing of a dual cycle with an edge cycle is the opposite of their crossing number: the
crossing number is read with the edge cycle first. -/
theorem form_dual_edge (Y : ExtendedSurface) (c : Edge Y.pl →₀ ℝ)
    (hc : edgeSing Y.pl c ∈ Zc ℝ Y.carrier) (d : DualEdge Y.pl →₀ ℝ)
    (hd : dualSing Y.pl d ∈ Zc ℝ Y.carrier) :
    Y.form (kap ℝ Y.carrier ⟨_, hd⟩) (kap ℝ Y.carrier ⟨_, hc⟩) =
      -crossing Y.pl Y.orientation c d := by
  rw [← LinearMap.IsAlt.neg Y.form_isAlt, Y.form_isPLIntersectionForm c hc d hd]

open LagrangianTorusModel AlgebraicTopology in
open FirstHomology (ClosedSolidTorus Disc bdryIncl contractibleSpace_disc) in
/-- The closed surfaces of `BordismB.ExtendedSurface` carry, in the place of a Lagrangian subspace of
the first homology, its Poincaré dual in the first cohomology.  The boundary of the solid torus is an
extended surface of both kinds: here the Lagrangian subspace consists of the classes that die in the
solid torus, there of the classes that extend over it. -/
theorem exists_extendedSurface_torus :
    ∃ (Y : ExtendedSurface) (S : BordismB.ExtendedSurface) (e : Y.carrier ≃ₜ S.surface.carrier)
      (f : C(Y.carrier, ClosedSolidTorus)),
      Function.Injective f ∧ Set.range f = {x | ‖(x.1 : ℂ)‖ = 1} ∧
        Y.lagrangian = LinearMap.ker (realH1Map f) ∧
        S.lagrangian = LinearMap.range (singularCohomologyB.map ℝ ℝ 1
          (f.comp ⟨e.symm, e.symm.continuous⟩)) := by
  let a := BordismB.CircleChart.flat
  refine ⟨torusExtended, a.surface, torusHomeo.symm.trans a.prod.toHomeomorph.symm, solidTorusMap,
    fun x y h => torusHomeo.symm.injective (Prod.ext (Subtype.ext ?_) (Prod.ext_iff.1 h).2),
    Set.Subset.antisymm ?_ fun x hx => ?_, ker_solidTorusMap.symm, ?_⟩
  · have := congrArg (fun z : ClosedSolidTorus => (z.1 : ℂ)) h
    exact this
  · rintro _ ⟨y, rfl⟩
    exact (torusHomeo.symm y).1.norm_coe
  · exact ⟨torusHomeo (⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, x.2),
      congrArg bdryIncl (torusHomeo.symm_apply_apply _)⟩
  suffices h : ∀ s : C(a.surface.surface.carrier, ClosedSolidTorus),
      (∀ x, (s x).2 = (a.prod x).2) →
        a.surface.lagrangian = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 s) from
    h _ fun x => congrArg Prod.snd (torusHomeo.symm_apply_apply (a.prod x))
  intro s hs
  have h₁ : PathConnectedSpace Circle := inferInstance
  have : PathConnectedSpace BordismB.circle.carrier := h₁
  have := contractibleSpace_disc
  obtain ⟨c, hc⟩ := id_nullhomotopic Disc
  let j : C(Circle, ClosedSolidTorus) := (ContinuousMap.const Circle c).prodMk (.id Circle)
  have hj : (j.comp ContinuousMap.snd).Homotopic (.id ClosedSolidTorus) :=
    (hc.symm.comp (.refl ContinuousMap.fst)).prodMk (.refl ContinuousMap.snd)
  rw [a.isProd.2, singularCohomologyB.ker_map_slice ℝ ℝ a.prod.toHomeomorph 1 (fun _ => rfl)
    (g := ContinuousMap.snd.comp s) hs]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨b, rfl⟩
    rw [singularCohomologyB.map_comp]
    exact ⟨_, rfl⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨singularCohomologyB.map ℝ ℝ 1 j b, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← ContinuousMap.comp_assoc,
      singularCohomologyB.map_comp, singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hj,
      singularCohomologyB.map_id]
    rfl

end IntersectionPairingSanity

namespace ExtendedSurfaceSanity

open Geometry Geometry.SimplicialComplex Set Topology PLTorusModel Given_8f384dc2

/-- Forward on a segment is strict and stays on the segment: from the middle one can go to the
far end, but neither back from the far end to the middle nor in from a point before the start. -/
theorem isForwardOnSegment_real : IsForwardOnSegment (0 : ℝ) 1 (1 / 2) 1 ∧
    ¬ IsForwardOnSegment (0 : ℝ) 1 1 (1 / 2) ∧ ¬ IsForwardOnSegment (0 : ℝ) 1 (-1) 1 := by
  refine ⟨⟨1 / 2, 1, by norm_num, by norm_num, le_rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [AffineMap.lineMap_apply_module]
  · simp [AffineMap.lineMap_apply_module]
  · rintro ⟨a, b, -, hab, -, ha, hb⟩
    simp [AffineMap.lineMap_apply_module] at ha hb
    linarith
  · rintro ⟨a, b, h0, -, -, ha, -⟩
    simp [AffineMap.lineMap_apply_module] at ha
    linarith

/-- A parameterisation runs once around its circle: it is not the piecewise linear map that takes
the six half edges of the standard circle to a cycle of six edges repeating a vertex after three
steps, as a double covering of a triangle does. -/
theorem param_not_doubled (Y : ExtendedSurface) (i : Y.boundaryIndex)
    (p : Fin 6 → EuclideanSpace ℝ (Fin Y.pl.N)) (hp : p 0 = p 3) :
    ¬ ∀ s : stdPLCircle, (Y.pl.homeo.symm (Y.param i s) : EuclideanSpace ℝ (Fin Y.pl.N)) =
      PolygonSphere.bwd p (s : Fin (2 + 1) →₀ ℝ) := by
  intro h
  have hval : ∀ j, ∃ s : stdPLCircle, (s : Fin (2 + 1) →₀ ℝ) = PolygonSphere.hexPt j ∧
      (Y.pl.homeo.symm (Y.param i s) : EuclideanSpace ℝ (Fin Y.pl.N)) = p j := fun j => by
    have e := AffineMap.lineMap_apply_zero (k := ℝ) (PolygonSphere.hexPt j)
      (PolygonSphere.hexPt (j + 1))
    refine ⟨⟨_, PolygonSphere.mem_bdry_space.2 ⟨j, 0, left_mem_Icc.2 zero_le_one, e.symm⟩⟩,
      rfl, ?_⟩
    rw [h, PolygonSphere.bwd_eq p (left_mem_Icc.2 zero_le_one) e.symm,
      AffineMap.lineMap_apply_zero]
  obtain ⟨s, hs, hs'⟩ := hval 0
  obtain ⟨t, ht, ht'⟩ := hval 3
  have hst : s = t := Y.param_injective i (Y.pl.homeo.symm.injective
    (Subtype.ext (hs'.trans (hp.trans ht'.symm))))
  have h0 := DFunLike.congr_fun ((congrArg Subtype.val hst).symm.trans hs) 0
  rw [ht, PolygonSphere.hexPt_apply, PolygonSphere.hexPt_apply] at h0
  simp [PolygonSphere.hexC] at h0

/-- The first homology of a space with a contraction vanishes. -/
theorem subsingleton_realH1_of_contraction {X : Type} [TopologicalSpace X] (x₀ : X)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) : Subsingleton (realH1 X) := by
  have h0 : Subsingleton (realH1 PUnit) :=
    ModuleCat.subsingleton_of_isZero
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℝ) 1 (ModuleCat.of ℝ ℝ) (TopCat.of PUnit) one_ne_zero)
  have hmap : realH1Map (ContinuousMap.id X) = realH1Map (ContinuousMap.const X x₀) := by
    unfold realH1Map
    exact congrArg ModuleCat.Hom.hom
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom (ContinuousMap.id X)) (g := TopCat.ofHom (ContinuousMap.const X x₀))
        H (ModuleCat.of ℝ ℝ) 1)
  have key : ∀ z : realH1 X, z = 0 := fun z => by
    have h1 : realH1Map (ContinuousMap.id X) z = z := by rw [realH1Map_id]; rfl
    rw [← h1, hmap,
      show ContinuousMap.const X x₀ =
        (ContinuousMap.const PUnit x₀).comp (ContinuousMap.const X PUnit.unit) from rfl,
      realH1Map_comp, LinearMap.comp_apply,
      Subsingleton.elim (realH1Map (ContinuousMap.const X PUnit.unit) z) 0, map_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

open scoped Classical in
/-- The disc `(D², 0)`: one triangle with one parameterised boundary circle, no first homology,
and so the zero Lagrangian subspace. -/
theorem exists_disc : ∃ Y : ExtendedSurface, Nonempty (Y.boundaryIndex ≃ Fin 1) ∧
    Subsingleton (realH1 Y.carrier) ∧ Y.lagrangian = ⊥ := by
  have hs : (Cap.canon (Cap.TD.map Cap.tri)).space = Cap.hullSet Finset.univ := by
    rw [Cap.canon_space]
    ext x
    simp [Cap.TD, Cap.tri, show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ from by decide]
  have hc : Convex ℝ (Cap.canon (Cap.TD.map Cap.tri)).space := hs ▸ Cap.hullSet_convex _
  have hx₀ : Cap.bv (0 : Fin 3) ∈ (Cap.canon (Cap.TD.map Cap.tri)).space := by
    rw [hs]
    exact ⟨fun i => by rw [Cap.bv_apply]; split_ifs <;> norm_num, by simp [Cap.bv_apply],
      fun i hi => absurd (Finset.mem_univ i) hi⟩
  have := subsingleton_realH1_of_contraction (X := Cap.SD.carrier) ⟨_, hx₀⟩
    { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : Cap.E 3) + (p.1 : ℝ) • Cap.bv 0,
        hc p.2.2 hx₀ (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp) }
  exact ⟨Cap.SD, ⟨Equiv.refl _⟩, this,
    Submodule.eq_bot_iff _ |>.2 fun x _ => Subsingleton.elim _ _⟩

/-- The annulus and the pair of pants are extended surfaces with two, resp. three, parameterised
boundary circles. -/
theorem exists_annulus_pants : (∃ Y : ExtendedSurface, Nonempty (Y.boundaryIndex ≃ Fin 2)) ∧
    ∃ Y : ExtendedSurface, Nonempty (Y.boundaryIndex ≃ Fin 3) :=
  ⟨⟨Cap.SA, ⟨Equiv.refl _⟩⟩, ⟨Cap.SP, ⟨Equiv.refl _⟩⟩⟩

/-- An extended surface has finitely many triangles, edges and vertices, and so is compact. -/
theorem compactSpace_carrier (Y : ExtendedSurface) :
    Y.pl.complex.faces.Finite ∧ CompactSpace Y.carrier := by
  have hK : IsCompact Y.pl.complex.space := by
    rw [SimplicialComplex.space]
    exact Y.pl.isCombinatorialManifoldWithBoundary.1.isCompact_biUnion
      fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have := isCompact_iff_compactSpace.1 hK
  exact ⟨Y.pl.isCombinatorialManifoldWithBoundary.1, Y.pl.homeo.compactSpace⟩

/-- A surface that is not compact, such as the plane, carries no extended surface. -/
theorem not_homeomorph_plane (Y : ExtendedSurface) : IsEmpty (Y.carrier ≃ₜ ℝ × ℝ) :=
  ⟨fun e => by
    have := (compactSpace_carrier Y).2
    have : CompactSpace (ℝ × ℝ) := e.compactSpace
    exact not_compactSpace_iff.2 inferInstance this⟩

open scoped Classical in
/-- Every boundary point lies on a parameterised circle. -/
theorem nonempty_boundaryIndex (Y : ExtendedSurface)
    (hb : ∃ x : Y.pl.complex.space, (x : EuclideanSpace ℝ (Fin Y.pl.N)) ∈
      (Y.pl.complex.boundary 2).space) : Nonempty Y.boundaryIndex := by
  obtain ⟨x, hx⟩ := hb
  have : Y.pl.homeo x ∈ ⋃ i, range (Y.param i) := Y.iUnion_range_param.ge ⟨x, hx, rfl⟩
  exact ⟨(Set.mem_iUnion.1 this).choose⟩

/-- A Lagrangian subspace is its own orthogonal: a class lies in it exactly when it pairs to zero
with all of it. -/
theorem mem_lagrangian_iff (Y : ExtendedSurface) (x : realH1 Y.carrier) :
    x ∈ Y.lagrangian ↔ ∀ y ∈ Y.lagrangian, Y.form x y = 0 := by
  refine ⟨Y.maximal_isotropic.1 x, fun h => ?_⟩
  refine Y.maximal_isotropic.2 (y := Y.lagrangian ⊔ ℝ ∙ x) ?_ le_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  intro a ha b hb
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha₂
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb₂
  have hba : Y.form a₁ x = 0 := by
    rw [← LinearMap.IsAlt.neg Y.form_isAlt, h a₁ ha₁, neg_zero]
  simp [Y.maximal_isotropic.1 a₁ ha₁ b₁ hb₁, h b₁ hb₁, hba, Y.form_isAlt x]

open scoped Classical in
/-- A parameterisation follows the boundary orientation: on the coordinate triangle no
parameterisation is the standard circle with the vertices `1` and `2` exchanged. -/
theorem not_reversed (Y : ExtendedSurface) (hY : Y.carrier = CoordinateTriangle.complex.space)
    (ht : HEq Y.topologicalSpace (inferInstance : TopologicalSpace CoordinateTriangle.complex.space))
    (hp : HEq Y.pl (PLManifold.mk (M := CoordinateTriangle.complex.space) 3
      CoordinateTriangle.complex CoordinateTriangle.isCombinatorialManifoldWithBoundary_complex
      (Homeomorph.refl _)))
    (ho : HEq Y.orientation CoordinateTriangle.orientation) (i : Y.boundaryIndex) :
    ¬ ∀ s : stdPLCircle, HEq (Y.pl.homeo.symm (Y.param i s) : EuclideanSpace ℝ (Fin Y.pl.N))
      (CoordinateTriangle.toEuclid
        (Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ))) := by
  obtain ⟨carrier, pl, o, bI, param, pinj, ppl, pdis, pbd, por, ω, hω, hω', L, hL⟩ := Y
  subst hY ht hp ho
  intro h
  obtain ⟨S, hcov, hS⟩ := por i
  obtain ⟨xy, hxy, -⟩ := hcov (StdPLCircleSanity.vertex 0)
  obtain ⟨⟨j, a, b, -, hab, -, hx, hy⟩, q, p, r, hpos, -, a', b', -, hab', -, hx', hy'⟩ :=
    hS xy hxy
  have hF : CoordinateTriangle.complex.IsOrderedFace ![q, p, r] := by
    by_contra hn
    have := CoordinateTriangle.orientation.toFun_eq_zero _ hn
    omega
  obtain ⟨π, hπ⟩ := CoordinateTriangle.exists_perm_of_isOrderedFace hF
  have hsgn : (Equiv.Perm.sign π : ℤ) = 1 := by
    rw [← CoordinateTriangle.det_incidence, ← hπ]
    exact (if_pos hF).symm.trans hpos
  have h2 : ∀ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℤ) = 1 → π 2 = π 1 + 1 := by decide
  have hp1 : p = CoordinateTriangle.vertex (π 1) := congrFun hπ 1
  have hr1 : r = CoordinateTriangle.vertex (π 1 + 1) := h2 π hsgn ▸ congrFun hπ 2
  rw [eq_of_heq (h xy.1), hx, hp1, hr1] at hx'
  rw [eq_of_heq (h xy.2), hy, hp1, hr1] at hy'
  have ex := fun k : Fin 3 => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hx'
  have ey := fun k : Fin 3 => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hy'
  simp only [CoordinateTriangle.vertex, CoordinateTriangle.toEuclid_apply,
    AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finsupp.equivMapDomain_apply, Finsupp.add_apply, Finsupp.smul_apply] at ex ey
  have ex0 := ex 0
  have ex1 := ex 1
  have ex2 := ex 2
  have ey0 := ey 0
  have ey1 := ey 1
  have ey2 := ey 2
  generalize π 1 = m at ex0 ex1 ex2 ey0 ey1 ey2
  fin_cases m <;> fin_cases j <;>
    simp [Equiv.swap_apply_def] at ex0 ex1 ex2 ey0 ey1 ey2 <;>
    linarith

/-- A point of a segment between two vertices lies on just one boundary edge unless it is one of
them. -/
theorem face_eq_of_mem {N : ℕ} (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    {s t : Finset (EuclideanSpace ℝ (Fin N))} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hs2 : s.card ≤ 2) (ht2 : t.card ≤ 2) {x : EuclideanSpace ℝ (Fin N)}
    (hxs : x ∈ convexHull ℝ (s : Set _)) (hxt : x ∈ convexHull ℝ (t : Set _))
    (hv : x ∉ K.vertices) : s = t := by
  have h := K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  rw [← Finset.coe_inter] at h
  by_contra hne
  have hc : (s ∩ t).card ≤ 1 := by
    by_contra hlt
    have h1 : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
  · rw [Finset.card_eq_zero.1 h0, Finset.coe_empty, convexHull_empty] at h
    exact h
  · obtain ⟨v, hv'⟩ := Finset.card_eq_one.1 h1
    rw [hv', Finset.coe_singleton, convexHull_singleton] at h
    have hvs : v ∈ s := Finset.mem_of_mem_inter_left (hv'.ge (Finset.mem_singleton_self v))
    exact hv ((mem_singleton_iff.1 h) ▸ K.down_closed hs (Finset.singleton_subset_iff.2 hvs)
      (Finset.singleton_nonempty v))

open scoped Classical in
/-- A parameterisation carries paths on the standard circle to paths on the surface. -/
theorem continuous_param (Y : ExtendedSurface) (i : Y.boundaryIndex)
    (γ : unitInterval → stdPLCircle)
    (hγ : ∀ j, Continuous fun t => (γ t : Fin (2 + 1) →₀ ℝ) j) :
    Continuous fun t => Y.param i (γ t) := by
  obtain ⟨-, T, hT, hTs, hg⟩ := Y.param_isPLMap i
  have : Finite T.faces := hT.to_subtype
  let Φ : (Fin (2 + 1) →₀ ℝ) ≃ₗ[ℝ] (Fin (2 + 1) → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ _
  have hc : Continuous fun t => Φ (γ t : Fin (2 + 1) →₀ ℝ) := continuous_pi hγ
  have hs : Continuous fun t => (Y.pl.homeo.symm (Y.param i (γ t)) :
      EuclideanSpace ℝ (Fin Y.pl.N)) := by
    refine (locallyFinite_of_finite fun s : T.faces =>
      (fun t => Φ (γ t : Fin (2 + 1) →₀ ℝ)) ⁻¹'
        (Φ '' convexHull ℝ (s.1 : Set (Fin (2 + 1) →₀ ℝ)))).continuous ?_
        (fun s => ?_) fun s => ?_
    · refine Set.eq_univ_of_forall fun t => ?_
      obtain ⟨u, hu, htu⟩ := SimplicialComplex.mem_space_iff.1 (hTs.ge (γ t).2)
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, Set.mem_image_of_mem _ htu⟩
    · rw [show (Φ '' convexHull ℝ (s.1 : Set (Fin (2 + 1) →₀ ℝ))) =
          convexHull ℝ (Φ '' (s.1 : Set (Fin (2 + 1) →₀ ℝ))) from
        Φ.toLinearMap.image_convexHull _]
      exact ((s.1.finite_toSet.image Φ).isClosed_convexHull ℝ).preimage hc
    · obtain ⟨g, hg⟩ := hg s.1 s.2
      refine (((g.comp Φ.symm.toLinearMap.toAffineMap).continuous_of_finiteDimensional).comp
        hc).continuousOn.congr fun t ht => ?_
      obtain ⟨y, hy, hyt⟩ := ht
      show _ = g (Φ.symm (Φ (γ t : Fin (2 + 1) →₀ ℝ)))
      rw [LinearEquiv.symm_apply_apply]
      exact hg (γ t) (Φ.injective hyt ▸ hy)
  rw [show (fun t => Y.param i (γ t)) =
      fun t => Y.pl.homeo (Y.pl.homeo.symm (Y.param i (γ t))) from
    funext fun t => (Homeomorph.apply_symm_apply _ _).symm]
  exact Y.pl.homeo.continuous.comp (Topology.IsInducing.subtypeVal.continuous_iff.2 hs)

/-- No point of the side from corner `m + 1` to corner `m + 2` is corner `m`. -/
theorem side_ne (m : Fin (2 + 1)) (t : ℝ) :
    AffineMap.lineMap (Finsupp.single (m + 1) (1 : ℝ)) (Finsupp.single (m + 1 + 1) 1) t ≠
      AffineMap.lineMap (Finsupp.single m (1 : ℝ)) (Finsupp.single (m + 1) 1) (0 : ℝ) := fun h => by
  have h' := DFunLike.congr_fun h m
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_module] at h'
  fin_cases m <;> simp at h'

/-- Of three real numbers one lies between the other two. -/
theorem exists_mem_uIcc (w : Fin (2 + 1) → ℝ) :
    ∃ m, w m ∈ uIcc (w (m + 1)) (w (m + 1 + 1)) := by
  have h : w 0 ∈ uIcc (w 1) (w 2) ∨ w 1 ∈ uIcc (w 2) (w 0) ∨ w 2 ∈ uIcc (w 0) (w 1) := by
    simp only [Set.mem_uIcc]
    rcases le_total (w 0) (w 1) with a | a <;> rcases le_total (w 1) (w 2) with b | b <;>
      rcases le_total (w 0) (w 2) with c | c <;> tauto
  rcases h with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

open scoped Classical in
/-- An extended surface has finitely many boundary circles: each runs through a vertex, since a
circle does not fit injectively into an edge. -/
theorem finite_boundaryIndex (Y : ExtendedSurface) : Finite Y.boundaryIndex := by
  let K := Y.pl.complex
  have hfin : K.faces.Finite := (compactSpace_carrier Y).1
  have hV : K.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hfin.biUnion fun s _ => s.finite_toSet
  have : Finite K.vertices := hV.to_subtype
  suffices key : ∀ i, ∃ v : K.vertices, ∃ s,
      (Y.pl.homeo.symm (Y.param i s) : EuclideanSpace ℝ (Fin Y.pl.N)) = v by
    choose v s hvs using key
    refine Finite.of_injective v fun i j h => by_contra fun hne => ?_
    have e : Y.param i (s i) = Y.param j (s j) :=
      Y.pl.homeo.symm.injective (Subtype.ext ((hvs i).trans (h ▸ (hvs j).symm)))
    exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨_, rfl⟩ ⟨_, e.symm⟩
  intro i
  by_contra hno
  push Not at hno
  let f : stdPLCircle → EuclideanSpace ℝ (Fin Y.pl.N) := fun s =>
    Y.pl.homeo.symm (Y.param i s)
  have hnv : ∀ s, f s ∉ K.vertices := fun s h => hno ⟨f s, h⟩ s rfl
  -- every value lies on a boundary face, which has at most two vertices
  have hmem : ∀ s, ∃ e ∈ (K.boundary 2).faces, f s ∈ convexHull ℝ (e : Set _) := fun s => by
    obtain ⟨x, hx, hxs⟩ := Y.iUnion_range_param.le (Set.mem_iUnion.2 ⟨i, s, rfl⟩)
    obtain ⟨e, he, hxe⟩ := mem_space_iff.1 hx
    refine ⟨e, he, ?_⟩
    show (Y.pl.homeo.symm (Y.param i s) : EuclideanSpace ℝ (Fin Y.pl.N)) ∈ _
    rw [← hxs, Homeomorph.symm_apply_apply]
    exact hxe
  have hbd : ∀ e ∈ (K.boundary 2).faces, e ∈ K.faces ∧ e.card ≤ 2 :=
    fun e ⟨he, u, _, heu, hu, _⟩ => ⟨he, (Finset.card_le_card heu).trans hu.le⟩
  -- along a path the face does not change
  have hpath : ∀ (γ : unitInterval → stdPLCircle),
      (∀ j, Continuous fun t => (γ t : Fin (2 + 1) →₀ ℝ) j) →
      ∀ e ∈ (K.boundary 2).faces, f (γ 0) ∈ convexHull ℝ (e : Set _) →
      ∀ t, f (γ t) ∈ convexHull ℝ (e : Set _) := by
    intro γ hγ e he h0 t
    have hc : Continuous fun t => f (γ t) :=
      continuous_subtype_val.comp (Y.pl.homeo.symm.continuous.comp (continuous_param Y i γ hγ))
    let A : Set unitInterval := (fun t => f (γ t)) ⁻¹' convexHull ℝ (e : Set _)
    have hA : IsClopen A := by
      refine ⟨(e.finite_toSet.isClosed_convexHull ℝ).preimage hc, ?_⟩
      have hAc : Aᶜ = ⋃ e' ∈ {e' ∈ (K.boundary 2).faces | e' ≠ e},
          (fun t => f (γ t)) ⁻¹' convexHull ℝ (e' : Set _) := by
        ext t
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_sep_iff]
        constructor
        · intro ht
          obtain ⟨e', he', hx⟩ := hmem (γ t)
          exact ⟨e', ⟨he', fun h => ht (show f (γ t) ∈ _ from h ▸ hx)⟩, hx⟩
        · rintro ⟨e', ⟨he', hne⟩, hx⟩ ht
          exact hne (face_eq_of_mem K (hbd e' he').1 (hbd e he).1 (hbd e' he').2 (hbd e he).2
            hx ht (hnv _))
      rw [← isClosed_compl_iff, hAc]
      exact ((hfin.subset fun e' h => h.1.1).isClosed_biUnion fun e' _ =>
        (e'.finite_toSet.isClosed_convexHull ℝ).preimage hc)
    exact ((hA.eq_univ ⟨0, h0⟩).symm.subset (Set.mem_univ t) : t ∈ A)
  let side : Fin (2 + 1) → unitInterval → stdPLCircle := fun k t =>
    ⟨AffineMap.lineMap (Finsupp.single k (1 : ℝ)) (Finsupp.single (k + 1) 1) (t : ℝ), by
      obtain ⟨x, hx⟩ := (StdPLCircleSanity.range_coe_eq_iUnion_segment).ge
        (Set.mem_iUnion.2 ⟨k, lineMap_mem_segment ℝ (Finsupp.single k (1 : ℝ) : Fin (2 + 1) →₀ ℝ)
          (Finsupp.single (k + 1) 1) t.2⟩)
      exact hx ▸ x.2⟩
  have hside : ∀ k j, Continuous fun t => (side k t : Fin (2 + 1) →₀ ℝ) j := fun k j => by
    simp only [side, AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    fun_prop
  have s0 : ∀ k, side k 0 = StdPLCircleSanity.vertex k := fun k => Subtype.ext (by simp [side])
  have s1 : ∀ k, side k 1 = StdPLCircleSanity.vertex (k + 1) := fun k =>
    Subtype.ext (by simp [side])
  obtain ⟨e, he, he0⟩ := hmem (StdPLCircleSanity.vertex 0)
  have hall : ∀ k t, f (side k t) ∈ convexHull ℝ (e : Set _) := by
    have h0 := hpath _ (hside 0) e he (s0 0 ▸ he0)
    have h1 := hpath _ (hside 1) e he (s0 1 ▸ s1 0 ▸ h0 1)
    have h2 := hpath _ (hside 2) e he (s0 2 ▸ s1 1 ▸ h1 1)
    intro k
    fin_cases k
    exacts [h0, h1, h2]
  obtain ⟨p, q, hpq⟩ : ∃ p q, ∀ k t, f (side k t) ∈ segment ℝ p q := by
    obtain ⟨p, q, h⟩ : ∃ p q, e ⊆ {p, q} := by
      have hne := K.nonempty_of_mem_faces (hbd e he).1
      obtain hc | hc : e.card = 1 ∨ e.card = 2 := by
        have := hne.card_pos; have := (hbd e he).2; omega
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hc
        exact ⟨p, p, by simp⟩
      · obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1 hc
        exact ⟨p, q, subset_rfl⟩
    refine ⟨p, q, fun k t => ?_⟩
    rw [← convexHull_pair, ← Finset.coe_pair]
    exact convexHull_mono (Finset.coe_subset.2 h) (hall k t)
  let φ : Fin (2 + 1) → unitInterval → ℝ := fun k t =>
    inner ℝ (f (side k t) - p) (q - p)
  have hφc : ∀ k, Continuous (φ k) := fun k =>
    ((continuous_subtype_val.comp (Y.pl.homeo.symm.continuous.comp
      (continuous_param Y i _ (hside k)))).sub continuous_const).inner continuous_const
  have hinj : ∀ k k' t t', φ k t = φ k' t' → side k t = side k' t' := by
    intro k k' t t' h
    refine Y.param_injective i (Y.pl.homeo.symm.injective (Subtype.ext ?_))
    show f (side k t) = f (side k' t')
    rw [segment_eq_image'] at hpq
    obtain ⟨a, -, ha⟩ := hpq k t
    obtain ⟨b, -, hb⟩ := hpq k' t'
    simp only [φ, ← ha, ← hb, add_sub_cancel_left, inner_smul_left, conj_trivial] at h
    rw [← ha, ← hb]
    rcases eq_or_ne q p with rfl | hne
    · simp
    · have : inner ℝ (q - p) (q - p) ≠ (0 : ℝ) := inner_self_ne_zero.2 (sub_ne_zero.2 hne)
      rw [mul_right_cancel₀ this h]
  let w : Fin (2 + 1) → ℝ := fun k => φ k 0
  have hw1 : ∀ k, φ k 1 = w (k + 1) := fun k => by simp only [w, φ, s0, s1]
  obtain ⟨m, hm⟩ := exists_mem_uIcc w
  obtain ⟨t, ht⟩ : ∃ t, φ (m + 1) t = φ m 0 := by
    rw [← hw1 (m + 1)] at hm
    have hs : uIcc (φ (m + 1) 0) (φ (m + 1) 1) ⊆ Set.range (φ (m + 1)) :=
      (isPreconnected_range (hφc (m + 1))).ordConnected.uIcc_subset ⟨0, rfl⟩ ⟨1, rfl⟩
    exact hs hm
  exact side_ne m t (congrArg Subtype.val (hinj _ _ _ _ ht))

/-- An isotopy of homeomorphisms of extended surfaces is relative to the boundary: it moves the
image of no boundary point. Each stage takes the point `s` of a boundary circle to the point `s` of
a boundary circle of the target, and there are finitely many of these. -/
theorem isotopy_apply_param {Y₁ Y₂ : ExtendedSurface} {f g : ExtendedSurface.Homeo Y₁ Y₂}
    (H : ContinuousMap.Homotopy (⟨f.toHomeomorph, f.toHomeomorph.continuous⟩ : C(_, _))
      ⟨g.toHomeomorph, g.toHomeomorph.continuous⟩)
    (hH : ∀ t, ∃ k : ExtendedSurface.Homeo Y₁ Y₂, ∀ x, H (t, x) = k.toHomeomorph x)
    (t : unitInterval) (i : Y₁.boundaryIndex) (s : stdPLCircle) :
    H (t, Y₁.param i s) = f.toHomeomorph (Y₁.param i s) := by
  have := finite_boundaryIndex Y₂
  have : T2Space Y₂.carrier := Y₂.pl.homeo.symm.isEmbedding.t2Space
  have hc : Continuous fun t => H (t, Y₁.param i s) := by fun_prop
  have hsub : range (fun t => H (t, Y₁.param i s)) ⊆ range fun j => Y₂.param j s := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨k, hk⟩ := hH t
    obtain ⟨j, hj⟩ := k.map_param i
    exact ⟨j, ((hk _).trans (hj s)).symm⟩
  have hs : (range fun t => H (t, Y₁.param i s)).Subsingleton := by
    by_contra hne
    exact IsPreconnected.infinite_of_nontrivial (isPreconnected_range hc)
      (Set.not_subsingleton_iff.1 hne) ((Set.finite_range _).subset hsub)
  exact (hs ⟨t, rfl⟩ ⟨0, rfl⟩).trans (H.apply_zero _)

end ExtendedSurfaceSanity

/-!
Gluing of an extended surface by an involution of some of its boundary circles.
-/

namespace SurfaceQuotientSanity

open ExtendedSurface Geometry Geometry.SimplicialComplex Set Given_8f384dc2

variable (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)

/-- For every permutation the identification is symmetric: `g` is an involution. -/
theorem gluingRel_symm {x y : Y.carrier} (h : Y.GluingRel τ x y) : Y.GluingRel τ y x := by
  obtain ⟨i, ⟨hi, hi2⟩, s, t, ht, rfl, rfl⟩ := h
  refine ⟨τ i, ⟨fun h' => hi (τ.injective h'), by rw [hi2]⟩, t, s, ?_, rfl, by rw [hi2]⟩
  ext k
  rw [ht]
  simp [Finsupp.equivMapDomain_apply]

/-- No point is identified with itself: `g` has no fixed points. -/
theorem gluingRel_ne {x y : Y.carrier} (h : Y.GluingRel τ x y) : x ≠ y := by
  obtain ⟨i, ⟨hi, -⟩, s, t, -, rfl, rfl⟩ := h
  exact fun he => Set.disjoint_left.1 (Y.param_disjoint (Ne.symm hi)) ⟨s, rfl⟩ ⟨t, he.symm⟩

/-- A point is identified with at most one other: `g` is a map. -/
theorem gluingRel_unique {x y z : Y.carrier} (h : Y.GluingRel τ x y) (h' : Y.GluingRel τ x z) :
    y = z := by
  obtain ⟨i, -, s, t, ht, rfl, rfl⟩ := h
  obtain ⟨i', -, s', t', ht', he, rfl⟩ := h'
  obtain rfl : i = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨s, rfl⟩ ⟨s', he.symm⟩
  obtain rfl := Y.param_injective i he
  rw [Subtype.ext (ht.trans ht'.symm)]

/-- `Z` is a union of whole circles: when one point of a circle is identified, the whole circle is,
with the circle `τ i`. -/
theorem gluingRel_whole_circle {i : Y.boundaryIndex} {s : stdPLCircle} {y : Y.carrier}
    (h : Y.GluingRel τ (Y.param i s) y) (s' : stdPLCircle) :
    ∃ t, Y.GluingRel τ (Y.param i s') (Y.param (τ i) t) := by
  obtain ⟨i', hi', s₀, -, -, he, -⟩ := h
  obtain rfl : i = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨s, rfl⟩ ⟨s₀, he.symm⟩
  refine ⟨⟨Finsupp.equivMapDomain (Equiv.swap 1 2) (s' : Fin (2 + 1) →₀ ℝ), ?_⟩,
    i, hi', s', _, rfl, rfl, rfl⟩
  obtain ⟨h0, h1, l, hl⟩ := (Cap.mem_stdBoundary2 _).1 s'.2
  refine (Cap.mem_stdBoundary2 _).2 ⟨fun m => h0 _, ?_, Equiv.swap 1 2 l, ?_⟩
  · simp only [Finsupp.equivMapDomain_apply]
    rwa [Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2).symm (fun m => (s' : Fin (2 + 1) →₀ ℝ) m)]
  · simp [hl]

/-- When `τ` is an involution, exactly the circles that it moves are glued, as in the source. -/
theorem gluingRel_iff_of_involutive (hτ : Function.Involutive τ) (i : Y.boundaryIndex)
    (s : stdPLCircle) : (∃ y, Y.GluingRel τ (Y.param i s) y) ↔ τ i ≠ i := by
  constructor
  · rintro ⟨y, i', hi', s₀, t, -, he, -⟩
    obtain rfl : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨s, rfl⟩ ⟨s₀, he.symm⟩
    exact hi'.1
  · intro hi
    obtain ⟨h0, h1, l, hl⟩ := (Cap.mem_stdBoundary2 _).1 s.2
    refine ⟨_, i, ⟨hi, hτ i⟩, s,
      ⟨Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ), ?_⟩, rfl, rfl, rfl⟩
    refine (Cap.mem_stdBoundary2 _).2 ⟨fun m => h0 _, ?_, Equiv.swap 1 2 l, ?_⟩
    · simp only [Finsupp.equivMapDomain_apply]
      rwa [Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2).symm (fun m => (s : Fin (2 + 1) →₀ ℝ) m)]
    · simp [hl]

/-- In `Y_g` two points agree exactly when they are equal or exchanged by `g`. -/
theorem gluingMap_eq_iff (x y : Y.carrier) :
    Y.gluingMap τ x = Y.gluingMap τ y ↔ x = y ∨ Y.GluingRel τ x y := by
  refine ⟨fun h => ?_, ?_⟩
  · have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel a b h => exact Or.inr h
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (gluingRel_symm Y τ h)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | h
      · exact ih2
      · rcases ih2 with rfl | h'
        · exact Or.inr h
        · exact Or.inl (gluingRel_unique Y τ (gluingRel_symm Y τ h) h')
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

/-- The map `q` is onto, and a set of `Y_g` is open exactly when its preimage is. -/
theorem gluingMap_isQuotientMap : Topology.IsQuotientMap (Y.gluingMap τ) :=
  isQuotientMap_quot_mk

/-- Gluing along the empty `Z` identifies nothing. -/
theorem gluingRel_one (x y : Y.carrier) : ¬ Y.GluingRel 1 x y :=
  fun ⟨_, hi, _⟩ => hi.1 rfl

/-- The reflection: on some pair of glued circles the vertex `0` meets `0` and `1` meets `2`. -/
theorem exists_gluingRel : ∃ (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (i : Y.boundaryIndex), τ i ≠ i ∧ ∀ (k : Fin 3) (s t : stdPLCircle),
      (s : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1 →
      (t : Fin (2 + 1) →₀ ℝ) = Finsupp.single (Equiv.swap 1 2 k) 1 →
      Y.GluingRel τ (Y.param i s) (Y.param (τ i) t) := by
  refine ⟨Cap.SW, Cap.tauW, Sum.inl 2, by rw [Cap.tauW_l]; simp, fun k s t hs ht =>
    ⟨Sum.inl 2, ⟨by rw [Cap.tauW_l]; simp, by rw [Cap.tauW_l, Cap.tauW_r]⟩, s, t, ?_, rfl, rfl⟩⟩
  rw [hs, ht, Finsupp.equivMapDomain_single]

/-- Three circles permuted cyclically by `τ` are not glued: `g` must be an involution. -/
theorem exists_moved_not_glued : ∃ (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (i : Y.boundaryIndex), τ i ≠ i ∧ ∀ s y, ¬ Y.GluingRel τ (Y.param i s) y := by
  refine ⟨Cap.SP, finRotate 3, (0 : Fin 3), by decide, fun s y h => ?_⟩
  obtain ⟨i', ⟨-, hi2⟩, s', t', -, he, -⟩ := h
  obtain rfl : (0 : Fin 3) = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (Cap.SP.param_disjoint hne) ⟨_, rfl⟩ ⟨_, he.symm⟩
  exact absurd hi2 (by decide)

/-- Some gluing makes two points one. -/
theorem exists_gluingMap_eq : ∃ (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (x y : Y.carrier), x ≠ y ∧ Y.gluingMap τ x = Y.gluingMap τ y := by
  obtain ⟨Y, τ, i, -, h⟩ := exists_gluingRel
  have hm : ∀ k : Fin 3, Finsupp.single k (1 : ℝ) ∈ (stdSimplexBoundary 2).space := fun k =>
    (Cap.mem_stdBoundary2 _).2
      ⟨fun m => by rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp, k + 1, by
        rw [Finsupp.single_apply, if_neg (by revert k; decide)]⟩
  have hr := h 0 ⟨_, hm 0⟩ ⟨_, hm _⟩ rfl rfl
  exact ⟨Y, τ, _, _, gluingRel_ne Y τ hr, Quot.sound hr⟩

/-- A pair of pants capped by a disc is the annulus, and `L_g` is its whole first homology. -/
theorem capping : Nonempty (Cap.SA.carrier ≃ₜ Cap.SW.GluedSpace Cap.tauW) ∧
    Cap.SW.gluingLagrangian Cap.tauW = ⊤ := by
  refine ⟨⟨Cap.gluH⟩, ?_⟩
  show (⊤ : Submodule ℝ (realH1 Cap.XW)).map (realH1Map (Cap.SW.gluingMap Cap.tauW)) = ⊤
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.2 Cap.glue_h1_surj

/-- `L_g` consists of the images of the classes in `L`. -/
theorem mem_gluingLagrangian (x : realH1 Y.carrier) (hx : x ∈ Y.lagrangian) :
    realH1Map (Y.gluingMap τ) x ∈ Y.gluingLagrangian τ := Submodule.mem_map_of_mem hx

/-- Gluing along the empty `Z` changes nothing: `q` is a homeomorphism and `q_*` is one-to-one. -/
theorem realH1Map_gluingMap_one_injective :
    Function.Injective (realH1Map (Y.gluingMap 1)) := by
  let g : C(Y.GluedSpace 1, Y.carrier) :=
    ⟨Quot.lift id fun x y h => absurd h (gluingRel_one Y x y), continuous_quot_lift _ continuous_id⟩
  intro a b h
  have h' := congrArg (realH1Map g) h
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← realH1Map_comp,
    show g.comp (Y.gluingMap 1) = ContinuousMap.id _ from rfl, realH1Map_id] at h'
  exact h'

/-- `L_g` is neither zero nor everything: gluing nothing on the torus carries the meridian line
along. -/
theorem exists_gluingLagrangian_one : ∃ Y : ExtendedSurface,
    Y.gluingLagrangian 1 ≠ ⊥ ∧ Y.gluingLagrangian 1 ≠ ⊤ := by
  refine ⟨IntersectionPairingSanity.torusExtended, fun h => PLTorusModel.meridian_ne_zero ?_,
    fun h => PLTorusModel.meridianLine_ne.2 (Submodule.eq_top_iff'.2 fun x => ?_)⟩
  · refine realH1Map_gluingMap_one_injective IntersectionPairingSanity.torusExtended ?_
    rw [map_zero]
    exact (Submodule.mem_bot ℝ).1 (h ▸ mem_gluingLagrangian
      IntersectionPairingSanity.torusExtended 1 _ (Submodule.mem_span_singleton_self _))
  · have hx : realH1Map (IntersectionPairingSanity.torusExtended.gluingMap 1) x ∈
        IntersectionPairingSanity.torusExtended.gluingLagrangian 1 := h ▸ Submodule.mem_top
    obtain ⟨y, hy, hyx⟩ := hx
    exact realH1Map_gluingMap_one_injective IntersectionPairingSanity.torusExtended hyx ▸ hy

end SurfaceQuotientSanity

/-!
Extended morphisms and the mapping class group of an extended surface.
-/

namespace ExtendedMorphismSanity

open ExtendedSurface Geometry

variable {Y₁ Y₂ Y₃ : ExtendedSurface}

/-- Isotopic homeomorphisms give the same extended morphism exactly when the integers agree: the
integer is a part of an extended morphism. -/
theorem toExtendedMorphism_eq_iff (f g : FramedHomeo Y₁ Y₂) (h : Isotopic f.homeo g.homeo) :
    f.toExtendedMorphism = g.toExtendedMorphism ↔ f.framing = g.framing :=
  ⟨congrArg ExtendedMorphism.framing, fun e => by
    unfold FramedHomeo.toExtendedMorphism
    rw [e, show (Quot.mk _ f.homeo : MappingClass Y₁ Y₂) = Quot.mk _ g.homeo from Quot.sound h]⟩

/-- The integers of extended morphisms that carry the Lagrangian subspaces to each other add up. -/
theorem framing_comp (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂)
    (hf : Y₁.lagrangian.map (f.mappingClass.trans g.mappingClass).homologyMap = Y₃.lagrangian)
    (hg : Y₂.lagrangian.map g.mappingClass.homologyMap = Y₃.lagrangian) :
    (g.comp f).framing = g.framing + f.framing := by
  have key : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V),
      (∀ x, Q x = 0) → sigPos Q = 0 := by
    classical
    intro V _ _ Q hQ
    unfold sigPos
    refine Nat.eq_zero_of_le_zero (Finset.max'_le _ _ _ fun r hr => ?_)
    obtain ⟨-, W, rfl, hpos⟩ := Finset.mem_filter.1 hr
    have : Subsingleton W := ⟨fun a b => by
      by_contra hab
      exact (hpos (a - b) (sub_ne_zero.2 hab)).ne' (hQ ((a - b : W) : V))⟩
    exact Module.finrank_zero_of_subsingleton.le
  have hL := Y₃.maximal_isotropic.1
  have hw : Y₃.form.wallIndex Y₃.lagrangian Y₃.lagrangian Y₃.lagrangian = 0 := by
    unfold LinearMap.BilinForm.wallIndex
    dsimp only
    rw [sigNeg, key _ fun p => hL _ p.1.1.2 _ p.1.2.2, key _ fun p => neg_eq_zero.2
      (hL _ p.1.1.2 _ p.1.2.2)]
    rfl
  show g.framing + f.framing + _ = _
  rw [hf, hg, hw, add_zero]

/-- The first real homology of the empty space is zero. -/
theorem subsingleton_realH1 (X : Type) [TopologicalSpace X] [IsEmpty X] : Subsingleton (realH1 X) :=
  have : TotallyDisconnectedSpace (TopCat.of X) := ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  ModuleCat.subsingleton_of_isZero
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℝ) 1 (ModuleCat.of ℝ ℝ) (TopCat.of X) one_ne_zero)

open scoped Classical in
/-- There is an empty extended surface. -/
theorem exists_isEmpty : ∃ Y : ExtendedSurface, IsEmpty Y.carrier := by
  let P := PLExtendedSurface.emptySurface
  have hP : IsEmpty P.carrier := inferInstanceAs (IsEmpty Empty)
  exact ⟨{ carrier := P.carrier
           pl := P.pl
           orientation := P.orientation
           boundaryIndex := P.boundaryIndex
           param i := P.param i
           param_injective i := (P.param i).injective
           param_isPLMap := P.param_isPLMap
           param_disjoint := P.param_disjoint
           iUnion_range_param := P.iUnion_range_param
           param_orientation := P.param_orientation
           form := 0
           form_isAlt _ := rfl
           form_isPLIntersectionForm c _ d _ := by
             obtain rfl : c = 0 := Finsupp.ext fun e => by
               obtain ⟨s, hs, -⟩ := e.2
               exact (Set.notMem_empty s (SimplicialComplex.faces_bot.subset hs)).elim
             exact Finsupp.sum_zero_index.symm
           lagrangian := ⊤
           maximal_isotropic := ⟨fun _ _ _ _ => rfl, fun _ _ _ => le_top⟩ }, hP⟩

/-- The mapping class group of the empty extended surface is the group of the integers. -/
theorem exists_mappingClassGroup_equiv_int (Y : ExtendedSurface) [IsEmpty Y.carrier] :
    ∃ e : MappingClassGroup Y ≃ ℤ, e 1 = 0 ∧ ∀ f g, e (f * g) = e f + e g := by
  have hH : Subsingleton (Homeo Y Y) := ⟨fun f g => by
    have : f.toHomeomorph = g.toHomeomorph := Homeomorph.ext fun x => isEmptyElim x
    cases f; cases g; cases this; rfl⟩
  have hM : Subsingleton (MappingClass Y Y) := Quot.Subsingleton
  have := subsingleton_realH1 Y.carrier
  exact ⟨⟨ExtendedMorphism.framing, fun n => ⟨Quot.mk _ (Homeo.refl Y), n⟩,
    fun f => congrArg (fun c : MappingClass Y Y => (⟨c, f.framing⟩ : ExtendedMorphism Y Y))
      (Subsingleton.elim _ _), fun _ => rfl⟩, rfl,
    fun f g => framing_comp f g (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

end ExtendedMorphismSanity

end
