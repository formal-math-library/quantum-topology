import Canon.Lemmas.StringNet.SourceRoots
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.StateSum.ModelBasis
import Canon.Lemmas.StateSum.SphereValue
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TuraevViro.Extended.Composition.StateBasis
import Canon.StateSum.Model.Sanity
import Canon.StateSum.StateSumInvariant.Sanity
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary.Sanity
import Canon.TuraevViro.Extended.RelativeComplex
import Canon.TuraevViro.Extended.StateVector.Sanity
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tests for triangulated cobordisms relative to the boundary

* The tetrahedron is a cobordism from the empty surface to its boundary, and back with the other
  orientation; the boundary of the 4-simplex is one between empty surfaces; with one disc, the
  tetrahedron leads from a triangle to the other three triangles of its boundary.
* A surface without tetrahedra, a tetrahedron with uncovered boundary, a point and circles with
  different marked points are no cobordisms.
* Without discs the notion is that of a manifold whose boundary is the disjoint union of the
  surfaces; every triangle of a surface is on one tetrahedron.
* The factors are `D ^ (-2 v)` and the dimensions with exponent `1` or `1 / 2`; between empty
  surfaces the map is the state sum of the closed manifold, and on the boundary of the
  4-simplex its value is `(dim C)⁻¹`, as for the 3-sphere; the empty manifold gives the
  identity, and the bases of the state spaces do not change the contraction of a closed manifold.
* The labelled tetrahedron has the traces of its tetrahedral graph as coefficients; in
  characteristic zero `dim C` and `D` are invertible.
* With a boundary: the tetrahedron from the empty surface to the 2-sphere followed by the one
  back gives `(dim C)⁻¹`, the two balls of a 3-sphere.
-/

namespace TuraevViro.RelativeComplexSanity

open PreAbstractSimplicialComplex CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork

/-- All nonempty sets of vertices with at most `m` elements. -/
abbrev upTo (n m : ℕ) : PreAbstractSimplicialComplex (Fin n) where
  faces := {s | s.Nonempty ∧ s.card ≤ m}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ ht h => ⟨h, (Finset.card_le_card ht).trans hs.2⟩⟩

/-- The empty surface. -/
abbrev noVertex : PreAbstractSimplicialComplex (Fin 0) := upTo 0 2

local instance isEmpty_dart : IsEmpty noVertex.Dart := ⟨fun d => d.1.1.elim0⟩

/-- The empty surface, with no disc. -/
def emptySurface : DiscClosure noVertex ∅ (Fin.elim0 : Fin 0 → Fin 0) where
  rot := 1
  face := isEmptyElim
  discBase j := j.elim0
  vert_surjective x := x.elim0
  card_le_three _ hs := hs.2.trans (by decide)
  vert_eq_iff d := isEmptyElim d
  face_eq_iff d := isEmptyElim d
  face_side t := t.1.1.elim0
  next_side t := t.1.1.elim0
  face_discBase j := j.elim0
  vert_discBase j := j.elim0
  disc_vertex_inj _ _ j := j.elim0
  disc_opposite _ j := j.elim0

/-- The boundary of the tetrahedron. -/
abbrev sphere : PreAbstractSimplicialComplex (Fin 4) := upTo 4 3

/-- The third vertex of the triangle to the left of the edge from `a` to `b`, for the orientation
of the boundary of the tetrahedron in which `0, 1, 2` is positive. -/
def third : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]

/-- The positive triangles of the boundary of the tetrahedron. -/
abbrev spherePositive : Set (Fin 3 → Fin 4) :=
  {t | t 0 ≠ t 1 ∧ third (t 0) (t 1) = t 2}

local instance decidableFace (n m : ℕ) (s : Finset (Fin n)) : Decidable (s ∈ (upTo n m).faces) :=
  decidable_of_iff (s.Nonempty ∧ s.card ≤ m) Iff.rfl

/-- A pair of distinct vertices is a dart. -/
abbrev dart (a b : Fin 4) (h : a ≠ b) : sphere.Dart :=
  ⟨(a, b), h, Finset.insert_nonempty _ _, Finset.card_le_two.trans (by omega)⟩

/-- The next edge around the first vertex. -/
def turn : Equiv.Perm sphere.Dart where
  toFun d := dart d.1.1 (third d.1.1 d.1.2)
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide)
  invFun d := dart d.1.1 (third d.1.1 (third d.1.1 d.1.2))
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide)
  left_inv d := Subtype.ext (Prod.ext rfl
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide))
  right_inv d := Subtype.ext (Prod.ext rfl
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide))

/-- The triangle that contains `a`, `b` and `third a b`, listed increasingly. -/
def sortedFace (d : sphere.Dart) : Fin 4 × Fin 4 × Fin 4 :=
  let c := third d.1.1 d.1.2
  (min d.1.1 (min d.1.2 c), max (min d.1.1 d.1.2) (min (max d.1.1 d.1.2) c),
    max d.1.1 (max d.1.2 c))

theorem sortedFace_mem : ∀ d : sphere.Dart, (sortedFace d).1 < (sortedFace d).2.1 ∧
    (sortedFace d).2.1 < (sortedFace d).2.2 ∧
      ({(sortedFace d).1, (sortedFace d).2.1, (sortedFace d).2.2} : Finset (Fin 4)) ∈
        sphere.faces := by
  decide +kernel

/-- The triangles of a complex on few vertices can be listed. -/
local instance triangleFintype : Fintype sphere.OrdTriangle :=
  inferInstanceAs (Fintype {p : Fin 4 × Fin 4 × Fin 4 // p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    ({p.1, p.2.1, p.2.2} : Finset (Fin 4)) ∈ sphere.faces})

/-- The boundary of the tetrahedron with no disc, as a closed surface. -/
def sphereSurface : DiscClosure sphere spherePositive (Fin.elim0 : Fin 0 → Fin 4) where
  rot := turn
  face d := Sum.inl ⟨sortedFace d, sortedFace_mem d⟩
  discBase j := j.elim0
  vert_surjective := by decide +kernel
  card_le_three _ hs := hs.2.trans (by decide)
  vert_eq_iff := by decide +kernel
  face_eq_iff d d' := by
    have h : ∀ d d' : sphere.Dart, sortedFace d = sortedFace d' ↔
        (turn⁻¹ * Dart.flip sphere).SameCycle d d' := by
      decide +kernel
    rw [← h d d']
    exact Sum.inl.inj_iff.trans Subtype.ext_iff
  face_side t := by
    have h : ∀ t : sphere.OrdTriangle, ∀ b : Bool,
        b = decide (third t.1.1 t.1.2.1 = t.1.2.2) → sortedFace (t.side b 0) = t.1 := by
      decide +kernel
    refine congrArg Sum.inl (Subtype.ext (h t _ ?_))
    simp [t.2.1.ne]
  next_side t i := by
    have h : ∀ t : sphere.OrdTriangle, ∀ b : Bool, ∀ i,
        b = decide (third t.1.1 t.1.2.1 = t.1.2.2) →
          (turn⁻¹ * Dart.flip sphere) (t.side b i) = t.side b (i + 1) := by
      decide +kernel
    exact h t _ i (by simp [t.2.1.ne])
  face_discBase j := j.elim0
  vert_discBase j := j.elim0
  disc_vertex_inj _ _ j := j.elim0
  disc_opposite _ j := j.elim0

/-- The tetrahedron. -/
abbrev ball : PreAbstractSimplicialComplex (Fin 4) := upTo 4 4

/-- The orderings of the tetrahedron of sign `e`. -/
abbrev ballOrientation (e : ℤˣ) : Set (Fin 4 → Fin 4) :=
  {v | ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = e ∧ ⇑π = v}

theorem isOrientation_ball (e : ℤˣ) : ball.IsOrientation (ballOrientation e) := by
  refine ⟨fun v ⟨π, _, hv⟩ => ⟨hv ▸ π.injective, Finset.univ_nonempty.image v, ?_⟩, ?_, ?_,
    Set.toFinite _, fun s _ => (Finset.card_le_univ s).trans (by simp)⟩
  · exact (Finset.card_image_le).trans (le_of_eq (Finset.card_fin 4))
  · intro v hv _ π
    obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), ⇑σ = v :=
      ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv), rfl⟩
    have hmem : ∀ τ : Equiv.Perm (Fin 4),
        ⇑τ ∈ ballOrientation e ↔ Equiv.Perm.sign τ = e := fun τ =>
      ⟨fun ⟨ρ, h, h'⟩ => DFunLike.coe_injective h' ▸ h, fun h => ⟨τ, h, rfl⟩⟩
    rw [show ⇑σ ∘ ⇑π = ⇑(σ * π) from rfl, hmem, hmem, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h' | h' <;>
        rcases Int.units_eq_one_or e with h'' | h'' <;> simp [h, h', h'']
  · intro v w hv _ hw _ h0 hi
    obtain ⟨i, hi0⟩ := (Finite.injective_iff_surjective.1 hw) (v 0)
    by_cases h : i = 0
    · exact absurd (h ▸ hi0).symm h0
    · exact absurd ((hi i h).trans hi0) fun h' => h (hv h')

/-- A renaming of the criterion for the faces of the boundary, for any decidable equality of
the basis vectors. -/
theorem mem_boundary_iff {m : ℕ} (L : PreAbstractSimplicialComplex (Fin m))
    (dec : DecidableEq (Fin m →₀ ℝ)) (s : Finset (Fin m)) :
    (@Finset.image _ _ dec (fun x => Finsupp.single x (1 : ℝ)) s) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L).boundary 3).faces ↔
      s ∈ L.faces ∧ ∃ b ∈ L.faces, s ⊆ b ∧ b.card = 3 ∧
        ∃! c, c ∈ L.faces ∧ b ⊆ c ∧ c.card = 3 + 1 := by
  convert Geometry.SimplicialComplex.BoundarySanity.image_single_mem_faces_boundary_onFinsupp L 3 s
    using 3

/-- The tetrahedron is a manifold with boundary. -/
theorem isManifold_ball (dec : DecidableEq (Fin 4 →₀ ℝ)) :
    @Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary _ _ _ dec
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) ball) 3 := by
  have hball : ball = (⊤ : PreAbstractSimplicialComplex (Fin 4)) :=
    PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun h => h.1, fun h => ⟨h,
      (Finset.card_le_univ s).trans (by simp)⟩⟩)
  rw [hball]
  refine ⟨Geometry.SimplicialComplex.finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨x, -, rfl⟩ :=
    Geometry.SimplicialComplex.exists_single_eq_of_mem_vertices_onFinsupp hv
  exact Or.inr (by
    convert
      (Geometry.SimplicialComplex.BasicSanity.isCombinatorialSphere_link_single_stdSimplexBoundary
      2).2 x
    rfl)

/-- The boundary of the tetrahedron consists of its proper faces. -/
theorem boundary_ball (dec : DecidableEq (Fin 4 →₀ ℝ)) (s : Finset (Fin 4)) :
    (@Finset.image _ _ dec (fun x => Finsupp.single x (1 : ℝ)) s) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) ball).boundary 3).faces ↔
      s.Nonempty ∧ s.card ≤ 3 := by
  have h : ∀ s : Finset (Fin 4), (s ∈ ball.faces ∧ ∃ b : Finset (Fin 4), b ∈ ball.faces ∧ s ⊆ b ∧
      b.card = 3 ∧ ∃ c : Finset (Fin 4), (c ∈ ball.faces ∧ b ⊆ c ∧ c.card = 3 + 1) ∧
        ∀ c' : Finset (Fin 4), c' ∈ ball.faces ∧ b ⊆ c' ∧ c'.card = 3 + 1 → c' = c) ↔
      s.Nonempty ∧ s.card ≤ 3 := by decide +kernel
  exact (mem_boundary_iff ball dec s).trans (h s)

/-- The tetrahedron as a cobordism from the empty surface to its boundary: the boundary triangle
`0, 1, 2` is positive, so `0, 1, 2, 3` is negative. -/
def ballFrom :
    RelativeComplex emptySurface sphereSurface ball (ballOrientation (-1)) where
  source := Fin.elim0
  target := id
  source_strictMono a := a.elim0
  target_strictMono := strictMono_id
  singleton_mem := by decide +kernel
  isManifold := isManifold_ball _
  isOrientation := isOrientation_ball _
  boundary_faces s := (boundary_ball _ s).trans ⟨fun h => Or.inr ⟨s, h, by simp⟩, by
    rintro (⟨a, ⟨⟨x, -⟩, -⟩, -⟩ | ⟨a, ha, rfl⟩)
    · exact x.elim0
    · simpa using ha⟩
  common_faces a ha := ha.1.choose.elim0
  source_orientation t := (t 0).elim0
  target_orientation := by decide +kernel
  disc_sides j := j.elim0

/-- The tetrahedron as a cobordism from its boundary to the empty surface. -/
def ballTo : RelativeComplex sphereSurface emptySurface ball (ballOrientation 1) where
  source := id
  target := Fin.elim0
  source_strictMono := strictMono_id
  target_strictMono a := a.elim0
  singleton_mem := by decide +kernel
  isManifold := isManifold_ball _
  isOrientation := isOrientation_ball _
  boundary_faces s := (boundary_ball _ s).trans ⟨fun h => Or.inl ⟨s, h, by simp⟩, by
    rintro (⟨a, ha, rfl⟩ | ⟨a, ⟨⟨x, -⟩, -⟩, -⟩)
    · simpa using ha
    · exact x.elim0⟩
  common_faces a ha a' ha' := ha'.1.choose.elim0
  source_orientation := by decide +kernel
  target_orientation t := (t 0).elim0
  disc_sides j := j.elim0

/-- The boundary of the tetrahedron with only the increasing ones of its positive triples. -/
def increasingSphere :
    DiscClosure sphere {t : Fin 3 → Fin 4 | t 0 < t 1 ∧ t 1 < t 2 ∧ third (t 0) (t 1) = t 2}
      (Fin.elim0 : Fin 0 → Fin 4) :=
  { sphereSurface with
    face_side := fun t => by
      simpa [t.2.1, t.2.2.1, t.2.1.ne] using sphereSurface.face_side t
    next_side := fun t i => by
      simpa [t.2.1, t.2.2.1, t.2.1.ne] using sphereSurface.next_side t i }

/-- Only increasing triples carry the orientation of a surface: with the other positive triples
left out, the sphere is still the target of the tetrahedron. -/
theorem nonempty_increasingSphere :
    Nonempty (RelativeComplex emptySurface increasingSphere ball (ballOrientation (-1))) :=
  ⟨{ source := Fin.elim0
     target := id
     source_strictMono := fun a => a.elim0
     target_strictMono := strictMono_id
     singleton_mem := ballFrom.singleton_mem
     isManifold := ballFrom.isManifold
     isOrientation := ballFrom.isOrientation
     boundary_faces := ballFrom.boundary_faces
     common_faces := fun a ha => ha.1.choose.elim0
     source_orientation := fun t => (t 0).elim0
     target_orientation := fun t w ht h₁ h₂ h₃ => by
       refine (ballFrom.target_orientation t w ht h₁ h₂ h₃).trans ?_
       simp [ht (show (0 : Fin 3) < 1 by decide), ht (show (1 : Fin 3) < 2 by decide),
         (ht (show (0 : Fin 3) < 1 by decide)).ne]
     disc_sides := fun j => j.elim0 }⟩

/-- A map of `Fin 4` to itself that is increasing is the identity. -/
theorem eq_id_of_strictMono (f : Fin 4 → Fin 4) (hf : StrictMono f) : f = id := by
  have : ∀ g : Fin 4 → Fin 4, g 0 < g 1 → g 1 < g 2 → g 2 < g 3 → g = id := by decide +kernel
  exact this f (hf (by decide)) (hf (by decide)) (hf (by decide))

/-- The tetrahedron with `0, 1, 2, 3` positive is no cobordism from the empty surface to its
boundary. -/
theorem isEmpty_ballFrom :
    IsEmpty (RelativeComplex emptySurface sphereSurface ball (ballOrientation 1)) := by
  refine ⟨fun W => ?_⟩
  have h := W.target_orientation ![0, 1, 2] 3 (by decide) (by decide)
  rw [eq_id_of_strictMono W.target W.target_strictMono] at h
  exact ((h (by decide) (by decide)).1 ⟨1, map_one _, by decide⟩) ⟨by decide, rfl⟩

/-- The tetrahedron with `0, 1, 2, 3` negative is no cobordism from its boundary to the empty
surface. -/
theorem isEmpty_ballTo :
    IsEmpty (RelativeComplex sphereSurface emptySurface ball (ballOrientation (-1))) := by
  refine ⟨fun W => ?_⟩
  have h := W.source_orientation ![0, 1, 2] 3 (by decide) (by decide)
  rw [eq_id_of_strictMono W.source W.source_strictMono] at h
  obtain ⟨π, hπ, hv⟩ := (h (by decide) (by decide)).2 ⟨by decide, rfl⟩
  rw [show π = 1 from Equiv.ext fun i => (congrFun hv i).trans (by fin_cases i <;> rfl)] at hπ
  exact absurd hπ (by decide)

/-- A surface with nothing inside is no cobordism from itself to the empty surface: its
triangles are on no tetrahedron. -/
theorem isEmpty_sphereOnly (Q : Set (Fin 4 → Fin 4)) :
    IsEmpty (RelativeComplex sphereSurface emptySurface sphere Q) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨-, b, -, -, -, c, ⟨hc, -, hc4⟩, -⟩ := (mem_boundary_iff sphere _ _).1
    ((W.boundary_faces _).2 (Or.inl ⟨{0}, ⟨Finset.singleton_nonempty _, by decide⟩, rfl⟩))
  have := hc.2
  omega

/-- The tetrahedron is no cobordism between empty surfaces, as it has a boundary. -/
theorem isEmpty_ballClosed (Q : Set (Fin 4 → Fin 4)) :
    IsEmpty (RelativeComplex emptySurface emptySurface ball Q) := by
  refine ⟨fun W => ?_⟩
  rcases (W.boundary_faces {0}).1 ((boundary_ball _ {0}).2
      ⟨Finset.singleton_nonempty _, by decide⟩) with ⟨a, ha, -⟩ | ⟨a, ha, -⟩
  all_goals exact ha.1.choose.elim0

/-- A single point is no cobordism, though it has no boundary. -/
theorem isEmpty_point (Q : Set (Fin 4 → Fin 1)) :
    IsEmpty (RelativeComplex emptySurface emptySurface (upTo 1 1) Q) := by
  classical
  refine ⟨fun W => ?_⟩
  have hv : Finsupp.single (0 : Fin 1) (1 : ℝ) ∈
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) (upTo 1 1)).vertices :=
    ⟨{0}, ⟨Finset.singleton_nonempty _, by decide⟩, by simp⟩
  have hlink : ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) (upTo 1 1)).link
      {Finsupp.single (0 : Fin 1) (1 : ℝ)}).faces = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun t ⟨ht, hd, _⟩ => ?_
    obtain ⟨u, hu, rfl⟩ :=
      Geometry.SimplicialComplex.exists_image_single_eq_of_mem_faces_onFinsupp ht
    obtain ⟨x, hx⟩ := hu.1
    refine Finset.disjoint_singleton_left.1 hd (Finset.mem_image.2 ⟨x, hx, ?_⟩)
    rw [Subsingleton.elim x 0]
  have hspace : ∀ y, y ∉ ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) (upTo 1 1)).link
      {Finsupp.single (0 : Fin 1) (1 : ℝ)}).space := fun y hy => by
    obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    rw [hlink] at hs
    exact hs
  rcases W.isManifold.2 _ hv with h | h <;> obtain ⟨e⟩ := h
  · exact hspace _ (e.invFun ⟨_,
      (Geometry.SimplicialComplex.single_zero_mem_space_stdSimplex_and_boundary 2).2⟩).2
  · exact hspace _ (e.invFun ⟨_,
      (Geometry.SimplicialComplex.single_zero_mem_space_stdSimplex_and_boundary 2).1⟩).2

/-- The realisation of the proper faces of the 4-simplex. -/
theorem onFinsupp_skeleton : Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) (skeleton (Fin 5) 3) =
    Geometry.SimplicialComplex.stdSimplexBoundary 4 := by
  unfold Geometry.SimplicialComplex.stdSimplexBoundary
  congr 1
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => and_congr_right fun _ => ?_)
  rw [← Finset.card_lt_iff_ne_univ, Fintype.card_fin]
  exact Nat.lt_succ_iff.symm

/-- The boundary of the 4-simplex as a cobordism between empty surfaces. -/
noncomputable def closedSphere :
    RelativeComplex emptySurface emptySurface (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
    where
  source := Fin.elim0
  target := Fin.elim0
  source_strictMono a := a.elim0
  target_strictMono a := a.elim0
  singleton_mem := fun x => ⟨Finset.singleton_nonempty x, by simp⟩
  isManifold := by
    rw [onFinsupp_skeleton]
    open Geometry.SimplicialComplex.BasicSanity in
    convert isCombinatorialManifoldWithBoundary_of_isCombinatorialManifold
      (Geometry.SimplicialComplex.BasicSanity.isCombinatorialManifold_stdSimplexBoundary 3) using 0
  boundary_faces s := iff_of_false
    (fun h => by
      rw [onFinsupp_skeleton,
        Geometry.SimplicialComplex.BoundarySanity.faces_boundary_stdSimplexBoundary 3] at h
      exact h)
    (by rintro (⟨a, ⟨⟨x, -⟩, -⟩, -⟩ | ⟨a, ⟨⟨x, -⟩, -⟩, -⟩) <;> exact x.elim0)
  common_faces a ha := ha.1.choose.elim0
  isOrientation := isOrientation_skeleton
  source_orientation t := (t 0).elim0
  target_orientation t := (t 0).elim0
  disc_sides j := j.elim0

section Generic

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)}

/-- Every vertex of a closed-up surface is a simplex. -/
theorem singleton_mem_surface (S : DiscClosure K P v) (x : Fin n) : {x} ∈ K.faces := by
  obtain ⟨d, rfl⟩ := S.vert_surjective x
  exact (K.isRelLowerSet_faces d.2.2).2 (by simp) (Finset.singleton_nonempty _)

/-- The vertices of the two surfaces are those on the boundary: all the others are inner. -/
theorem mem_range_iff_boundary (W : RelativeComplex S S' L Q) (dec : DecidableEq (Fin m →₀ ℝ))
    (x : Fin m) :
    x ∈ Set.range W.source ∪ Set.range W.target ↔
      (@Finset.image _ _ dec (fun x => Finsupp.single x (1 : ℝ)) {x}) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L).boundary 3).faces := by
  refine Iff.trans ?_ ((mem_boundary_iff L dec {x}).trans
    ((mem_boundary_iff L _ {x}).symm.trans (W.boundary_faces {x}))).symm
  constructor
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl ⟨{y}, singleton_mem_surface S y, by simp⟩
    · exact Or.inr ⟨{y}, singleton_mem_surface S' y, by simp⟩
  · rintro (⟨a, -, ha⟩ | ⟨a, -, ha⟩)
    all_goals obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (ha.ge (Finset.mem_singleton_self x))
    exacts [Or.inl ⟨y, hy⟩, Or.inr ⟨y, hy⟩]

/-- Every triangle of the first surface lies on exactly one tetrahedron. -/
theorem existsUnique_tetrahedron (W : RelativeComplex S S' L Q) {a : Finset (Fin n)}
    (ha : a ∈ K.faces) (h3 : a.card = 3) :
    ∃! c, c ∈ L.faces ∧ a.image W.source ⊆ c ∧ c.card = 4 := by
  obtain ⟨-, b, -, hab, hb, hc⟩ :=
    (mem_boundary_iff L _ _).1 ((W.boundary_faces _).2 (Or.inl ⟨a, ha, rfl⟩))
  have : (a.image W.source).card = 3 := by
    rw [Finset.card_image_of_injective _ W.source_strictMono.injective, h3]
  obtain rfl := Finset.eq_of_subset_of_card_le hab (by omega)
  exact hc

/-- No triangle belongs to both surfaces. -/
theorem image_ne_of_card_eq_three (W : RelativeComplex S S' L Q) {a : Finset (Fin n)}
    {a' : Finset (Fin n')} (ha : a ∈ K.faces) (ha' : a' ∈ K'.faces) (h3 : a.card = 3) :
    a.image W.source ≠ a'.image W.target := by
  intro h
  obtain ⟨j, d, -, hd⟩ := W.common_faces a ha a' ha' h
  have := (Finset.card_le_card hd).trans Finset.card_le_two
  omega

/-- Without discs the surfaces are disjoint, so the boundary is their disjoint union. -/
theorem disjoint_range_of_isEmpty [IsEmpty ι] (W : RelativeComplex S S' L Q) :
    Disjoint (Set.range W.source) (Set.range W.target) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨j, -⟩ := W.common_faces {x} (singleton_mem_surface S x) {y}
    (singleton_mem_surface S' y) (by simp [hy])
  exact isEmptyElim j

/-- Without discs the notion is that of the source: an oriented triangulated manifold whose
boundary is the disjoint union of the reversed first surface and the second. -/
theorem nonempty_of_disjoint [IsEmpty ι] (source : Fin n → Fin m) (target : Fin n' → Fin m)
    (hs : StrictMono source) (ht : StrictMono target) (hv : ∀ x, {x} ∈ L.faces)
    (hL : ∀ dec : DecidableEq (Fin m →₀ ℝ),
      @Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary _ _ _ dec
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L) 3)
    (hQ : L.IsOrientation Q)
    (hb : ∀ (dec : DecidableEq (Fin m →₀ ℝ)) (s : Finset (Fin m)),
      (@Finset.image _ _ dec (fun x => Finsupp.single x (1 : ℝ)) s) ∈
          ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L).boundary 3).faces ↔
        (∃ a ∈ K.faces, a.image source = s) ∨ ∃ a ∈ K'.faces, a.image target = s)
    (hd : Disjoint (Set.range source) (Set.range target))
    (ho : ∀ (t : Fin 3 → Fin n) (w : Fin m), StrictMono t →
      Finset.univ.image t ∈ K.faces → w ∉ Set.range (source ∘ t) →
      Finset.univ.image ![source (t 0), source (t 1), source (t 2), w] ∈ L.faces →
        (![source (t 0), source (t 1), source (t 2), w] ∈ Q ↔ t ∈ P))
    (ho' : ∀ (t : Fin 3 → Fin n') (w : Fin m), StrictMono t →
      Finset.univ.image t ∈ K'.faces → w ∉ Set.range (target ∘ t) →
      Finset.univ.image ![target (t 0), target (t 1), target (t 2), w] ∈ L.faces →
        (![target (t 0), target (t 1), target (t 2), w] ∈ Q ↔ t ∉ P')) :
    Nonempty (RelativeComplex S S' L Q) :=
  ⟨{  source := source
      target := target
      source_strictMono := hs
      target_strictMono := ht
      singleton_mem := hv
      isManifold := hL _
      isOrientation := hQ
      boundary_faces := hb _
      common_faces := fun a ha a' ha' h => by
        obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces ha).1
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (h.le (Finset.mem_image_of_mem source hx))
        exact absurd ⟨y, hy⟩ (Set.disjoint_left.1 hd ⟨x, rfl⟩)
      source_orientation := ho
      target_orientation := ho'
      disc_sides := fun j => isEmptyElim j }⟩

/-- The sides of a disc with the same index in the two surfaces lie on both. -/
theorem circle_mem_both (W : RelativeComplex S S' L Q) (j : ι) {d : K.Dart}
    (hd : d ∈ StringNet.walk S.toMap (S.base.1 (Sum.inr j))) :
    W.source d.1.1 ∈ Set.range W.target ∧ W.source d.1.2 ∈ Set.range W.target := by
  have h : (W.source d.1.1, W.source d.1.2) ∈
      (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map
        fun d => (W.target d.1.1, W.target d.1.2) :=
    W.disc_sides j ▸ List.mem_map.2 ⟨d, hd, rfl⟩
  obtain ⟨e, -, he⟩ := List.mem_map.1 h
  exact ⟨⟨_, congrArg Prod.fst he⟩, ⟨_, congrArg Prod.snd he⟩⟩

/-- The two circles of one index start with the same side. -/
theorem discBase_eq (W : RelativeComplex S S' L Q) (j : ι) :
    (W.source (S.discBase j).1.1, W.source (S.discBase j).1.2) =
      (W.target (S'.discBase j).1.1, W.target (S'.discBase j).1.2) := by
  classical
  have h := congrArg List.head? (W.disc_sides j)
  have hk : ∀ {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {R : Set (Fin 3 → Fin p)}
      {u : ι → Fin p} (T : DiscClosure A R u),
      (StringNet.walk T.toMap (T.base.1 (Sum.inr j))).head? = some (T.discBase j) := by
    intro p A R u T
    show (List.iterate _ (T.discBase j) (Function.minimalPeriod _ (T.discBase j))).head? = _
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero
      (Function.minimalPeriod_pos_of_mem_periodicPts
        (Function.Injective.mem_periodicPts (T.rot⁻¹ * Dart.flip A).injective _)).ne'
    rw [show Function.minimalPeriod (T.toMap.rot⁻¹ * T.toMap.flip) (T.discBase j) = q + 1 from hq]
    rfl
  rw [List.head?_map, List.head?_map, hk S, hk S'] at h
  exact Option.some.inj h

/-- The marked points of the two circles of one index coincide. -/
theorem source_eq_target (W : RelativeComplex S S' L Q) (j : ι) :
    W.source (v j) = W.target (v' j) := by
  rw [← S.vert_discBase j, ← S'.vert_discBase j]
  exact congrArg Prod.fst (discBase_eq W j)

/-- **Numbering.**  Vertices of a surface that sit injectively in `L` can be renumbered in the
order that `L` induces on them. -/
theorem exists_perm_strictMono {f : Fin n → Fin m} (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (f ∘ σ) :=
  ⟨Tuple.sort f, (Tuple.monotone_sort f).strictMono_of_injective
    (hf.comp (Tuple.sort f).injective)⟩

end Generic

/-- The complex of one triangle. -/
abbrev triangle : PreAbstractSimplicialComplex (Fin 3) := upTo 3 3

/-- The cyclic orderings, which are the positive ones. -/
abbrev trianglePositive : Set (Fin 3 → Fin 3) :=
  {t | t 1 = t 0 + 1 ∧ t 2 = t 0 + 2}

/-- A pair of distinct vertices is a dart of the triangle. -/
abbrev triangleDart (a b : Fin 3) (h : a ≠ b) : triangle.Dart :=
  ⟨(a, b), h, Finset.insert_nonempty _ _, Finset.card_le_two.trans (by omega)⟩

/-- The dart at the same vertex towards the third one. -/
def otherEnd (d : triangle.Dart) : triangle.Dart :=
  triangleDart d.1.1 (-(d.1.1 + d.1.2))
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide)

theorem otherEnd_otherEnd : ∀ d : triangle.Dart, otherEnd (otherEnd d) = d := by decide +kernel

/-- The only ordered triangle. -/
abbrev triangleFace : triangle.OrdTriangle :=
  ⟨(0, 1, 2), by decide, by decide, Finset.insert_nonempty _ _, by decide⟩

theorem eq_triangleFace (t : triangle.OrdTriangle) : t = triangleFace := by
  obtain ⟨⟨x, y, z⟩, h, h', h''⟩ := t
  have key : ∀ x y z : Fin 3, x < y → y < z → x = 0 ∧ y = 1 ∧ z = 2 := by decide
  obtain ⟨rfl, rfl, rfl⟩ := key x y z h h'
  rfl

theorem side_triangleFace {inst : Decidable (![triangleFace.1.1, triangleFace.1.2.1,
    triangleFace.1.2.2] ∈ trianglePositive)} (i : Fin 3) :
    triangleFace.side (@decide _ inst) i = triangleFace.side true i :=
  congrArg (fun b => triangleFace.side b i) (@decide_eq_true _ inst (by simp))

/-- A triangle closed by a disc that is marked at `a`. -/
def markedTriangle (a : Fin 3) : DiscClosure triangle trianglePositive (fun _ : Fin 1 => a) where
  rot := Function.Involutive.toPerm otherEnd otherEnd_otherEnd
  face d := if d.1.2 = d.1.1 + 1 then Sum.inl triangleFace else Sum.inr 0
  discBase _ := triangleDart a (a + 2) (by revert a; decide)
  vert_surjective := by decide +kernel
  card_le_three _ hs := hs.2.trans (by decide)
  vert_eq_iff := by decide +kernel
  face_eq_iff d d' := by
    have h : ∀ d d' : triangle.Dart, (d.1.2 = d.1.1 + 1 ↔ d'.1.2 = d'.1.1 + 1) ↔
        ((Function.Involutive.toPerm otherEnd otherEnd_otherEnd)⁻¹ *
          Dart.flip triangle).SameCycle d d' := by
      decide +kernel
    rw [← h d d']
    split_ifs <;> simp [*]
  face_side t := by
    obtain rfl := eq_triangleFace t
    exact (congrArg (fun d : triangle.Dart =>
      if d.1.2 = d.1.1 + 1 then Sum.inl triangleFace else Sum.inr 0)
        (side_triangleFace 0)).trans rfl
  next_side t i := by
    obtain rfl := eq_triangleFace t
    have h : ∀ i, ((Function.Involutive.toPerm otherEnd otherEnd_otherEnd)⁻¹ * Dart.flip triangle)
        (triangleFace.side true i) = triangleFace.side true (i + 1) := by decide +kernel
    exact ((congrArg _ (side_triangleFace i)).trans (h i)).trans (side_triangleFace (i + 1)).symm
  face_discBase j := by
    rw [if_neg (by revert a; decide), Fin.fin_one_eq_zero j]
  vert_discBase _ := rfl
  disc_vertex_inj d d' j j' hd hd' h := by
    have key : ∀ d d' : triangle.Dart, ¬ d.1.2 = d.1.1 + 1 → ¬ d'.1.2 = d'.1.1 + 1 →
        d.1.1 = d'.1.1 → d = d' := by decide +kernel
    refine key d d' (fun h1 => ?_) (fun h1 => ?_) h
    · rw [if_pos h1] at hd; cases hd
    · rw [if_pos h1] at hd'; cases hd'
  disc_opposite d j hd := by
    have key : ∀ d : triangle.Dart, ¬ d.1.2 = d.1.1 + 1 → d.swap.1.2 = d.swap.1.1 + 1 := by
      decide +kernel
    refine ⟨triangleFace, if_pos (key d fun h1 => ?_)⟩
    rw [if_pos h1] at hd; cases hd

/-- Circles that are run through from different marked points bound no cobordism, whatever
the complex: the first sides would run in opposite directions. -/
theorem isEmpty_of_marked {m : ℕ} (L : PreAbstractSimplicialComplex (Fin m))
    (Q : Set (Fin 4 → Fin m)) :
    IsEmpty (RelativeComplex (markedTriangle 0) (markedTriangle 1) L Q) := by
  refine ⟨fun W => ?_⟩
  have h := discBase_eq W 0
  have h0 : W.source 0 = W.target 1 := congrArg Prod.fst h
  have h2 : W.source 2 = W.target 0 := congrArg Prod.snd h
  exact lt_asymm (h0 ▸ h2 ▸ W.source_strictMono (show (0 : Fin 3) < 2 by decide))
    (W.target_strictMono (show (0 : Fin 3) < 1 by decide))

/-- The positive triangles of the coned triangle and of the triangle under it, for the opposite
orientation of the boundary of the tetrahedron. -/
def thirdOut : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]]

/-- The three triangles at the vertex `3`, with their edges and vertices. -/
abbrev cap : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ s.card ≤ 3 ∧ s ≠ {0, 1, 2}}
  isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t h ht => ⟨ht, (Finset.card_le_card h).trans hs.2.1,
    fun e => hs.2.2 (Finset.eq_of_subset_of_card_le (e ▸ h) (by simpa using hs.2.1)).symm⟩⟩

local instance decidableCapFace (s : Finset (Fin 4)) : Decidable (s ∈ cap.faces) :=
  decidable_of_iff (s.Nonempty ∧ s.card ≤ 3 ∧ s ≠ {0, 1, 2}) Iff.rfl

/-- The positive triangles of the cap. -/
abbrev capPositive : Set (Fin 3 → Fin 4) :=
  {t | t 0 ≠ t 1 ∧ thirdOut (t 0) (t 1) = t 2}

/-- A pair of distinct vertices is a dart of the cap. -/
abbrev capDart (a b : Fin 4) (h : a ≠ b) : cap.Dart :=
  ⟨(a, b), h, by revert h; revert a b; decide +kernel⟩

/-- The next edge around the first vertex. -/
def capTurn : Equiv.Perm cap.Dart where
  toFun d := capDart d.1.1 (thirdOut d.1.1 d.1.2)
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide)
  invFun d := capDart d.1.1 (thirdOut d.1.1 (thirdOut d.1.1 d.1.2))
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide)
  left_inv d := Subtype.ext (Prod.ext rfl
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide))
  right_inv d := Subtype.ext (Prod.ext rfl
    (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide))

/-- The triangle to the left of a dart, listed increasingly, on the whole boundary of the
tetrahedron. -/
def capSorted (d : cap.Dart) : Fin 4 × Fin 4 × Fin 4 :=
  let c := thirdOut d.1.1 d.1.2
  (min d.1.1 (min d.1.2 c), max (min d.1.1 d.1.2) (min (max d.1.1 d.1.2) c),
    max d.1.1 (max d.1.2 c))

theorem capSorted_mem : ∀ d : cap.Dart, capSorted d ≠ (0, 1, 2) →
    (capSorted d).1 < (capSorted d).2.1 ∧
    (capSorted d).2.1 < (capSorted d).2.2 ∧
      ({(capSorted d).1, (capSorted d).2.1, (capSorted d).2.2} : Finset (Fin 4)) ∈ cap.faces := by
  decide +kernel

local instance capTriangleFintype : Fintype cap.OrdTriangle :=
  inferInstanceAs (Fintype {p : Fin 4 × Fin 4 × Fin 4 // p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    ({p.1, p.2.1, p.2.2} : Finset (Fin 4)) ∈ cap.faces})

/-- The cell to the left of a dart of the cap. -/
def capFace (d : cap.Dart) : cap.OrdTriangle ⊕ Fin 1 :=
  if h : capSorted d = (0, 1, 2) then Sum.inr 0 else Sum.inl ⟨capSorted d, capSorted_mem d h⟩

theorem capFace_eq_iff (d d' : cap.Dart) : capFace d = capFace d' ↔ capSorted d = capSorted d' := by
  unfold capFace
  split_ifs with h h' h'
  · simp [h, h']
  · simp [h, Ne.symm h']
  · simp [h', h]
  · exact Sum.inl.inj_iff.trans Subtype.ext_iff

theorem capFace_eq_inr_iff (d : cap.Dart) (j : Fin 1) :
    capFace d = Sum.inr j ↔ capSorted d = (0, 1, 2) := by
  unfold capFace
  split_ifs with h
  · simp [h, Subsingleton.elim j 0]
  · simp [h]

theorem capFace_eq_inl (d : cap.Dart) (h : capSorted d ≠ (0, 1, 2)) :
    capFace d = Sum.inl ⟨capSorted d, capSorted_mem d h⟩ :=
  dif_neg h

/-- The cap as a surface with one circle, closed by a disc marked at `0`. -/
def capSurface : DiscClosure cap capPositive (fun _ : Fin 1 => (0 : Fin 4)) where
  rot := capTurn
  face := capFace
  discBase _ := capDart 0 2 (by decide)
  vert_surjective := by decide +kernel
  card_le_three _ hs := hs.2.1
  vert_eq_iff := by decide +kernel
  face_eq_iff d d' := by
    have h : ∀ d d' : cap.Dart, capSorted d = capSorted d' ↔
        (capTurn⁻¹ * Dart.flip cap).SameCycle d d' := by
      decide +kernel
    exact (capFace_eq_iff d d').trans (h d d')
  face_side t := by
    have h : ∀ t : cap.OrdTriangle, ∀ b : Bool,
        b = decide (thirdOut t.1.1 t.1.2.1 = t.1.2.2) →
          capSorted (t.side b 0) = t.1 ∧ t.1 ≠ (0, 1, 2) := by
      decide +kernel
    refine Eq.trans (congrArg (fun b => capFace (t.side b 0))
      (show _ = decide (thirdOut t.1.1 t.1.2.1 = t.1.2.2) by simp [t.2.1.ne])) ?_
    obtain ⟨h1, h2⟩ := h t _ rfl
    exact (capFace_eq_inl _ (fun e => h2 (h1.symm.trans e))).trans
      (congrArg Sum.inl (Subtype.ext h1))
  next_side t i := by
    have h : ∀ t : cap.OrdTriangle, ∀ b : Bool, ∀ i,
        b = decide (thirdOut t.1.1 t.1.2.1 = t.1.2.2) →
          (capTurn⁻¹ * Dart.flip cap) (t.side b i) = t.side b (i + 1) := by
      decide +kernel
    exact h t _ i (by simp [t.2.1.ne])
  face_discBase j := (capFace_eq_inr_iff _ j).2 (by decide +kernel)
  vert_discBase _ := rfl
  disc_vertex_inj d d' j j' hd hd' := by
    have h : ∀ d d' : cap.Dart, capSorted d = (0, 1, 2) → capSorted d' = (0, 1, 2) →
        d.1.1 = d'.1.1 → d = d' := by decide +kernel
    exact h d d' ((capFace_eq_inr_iff d j).1 hd) ((capFace_eq_inr_iff d' j').1 hd')
  disc_opposite d j hd := by
    have h : ∀ d : cap.Dart, capSorted d = (0, 1, 2) → capSorted d.swap ≠ (0, 1, 2) := by
      decide +kernel
    exact ⟨_, dif_neg (h d ((capFace_eq_inr_iff d j).1 hd))⟩

theorem walk_markedTriangle :
    (StringNet.walk (markedTriangle 0).toMap ((markedTriangle 0).base.1 (Sum.inr 0))).map
      (fun d => d.1) = [(0, 2), (2, 1), (1, 0)] := by
  show (List.iterate _ (triangleDart 0 2 (by decide))
    (Function.minimalPeriod _ (triangleDart 0 2 (by decide)))).map _ = _
  have h3 : Function.minimalPeriod
      (⇑((markedTriangle 0).toMap.rot⁻¹ * (markedTriangle 0).toMap.flip))
      (triangleDart 0 2 (by decide)) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine Function.minimalPeriod_eq_prime ?_ ?_
    · show (⇑((Function.Involutive.toPerm otherEnd otherEnd_otherEnd)⁻¹ *
        Dart.flip triangle))^[3] _ = _
      decide +kernel
    · show ¬ ((Function.Involutive.toPerm otherEnd otherEnd_otherEnd)⁻¹ *
        Dart.flip triangle) _ = _
      decide +kernel
  rw [h3]
  decide +kernel

theorem walk_capSurface :
    (StringNet.walk capSurface.toMap (capSurface.base.1 (Sum.inr 0))).map
      (fun d => d.1) = [(0, 2), (2, 1), (1, 0)] := by
  show (List.iterate _ (capDart 0 2 (by decide))
    (Function.minimalPeriod _ (capDart 0 2 (by decide)))).map _ = _
  have h3 : Function.minimalPeriod (⇑(capSurface.toMap.rot⁻¹ * capSurface.toMap.flip))
      (capDart 0 2 (by decide)) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine Function.minimalPeriod_eq_prime ?_ ?_
    · show (⇑(capTurn⁻¹ * Dart.flip cap))^[3] _ = _
      decide +kernel
    · show ¬ (capTurn⁻¹ * Dart.flip cap) _ = _
      decide +kernel
  rw [h3]
  decide +kernel

/-- The tetrahedron as a cobordism from one triangle to the other three, relative to the circle
through `0, 1, 2`. -/
def capped : RelativeComplex (markedTriangle 0) capSurface ball (ballOrientation 1) where
  source := Fin.castSucc
  target := id
  source_strictMono := Fin.strictMono_castSucc
  target_strictMono := strictMono_id
  singleton_mem := by decide +kernel
  isManifold := isManifold_ball _
  isOrientation := isOrientation_ball _
  boundary_faces s := by
    have h : ∀ s : Finset (Fin 4), (s.Nonempty ∧ s.card ≤ 3) ↔
        (∃ a : Finset (Fin 3), a ∈ triangle.faces ∧ a.image Fin.castSucc = s) ∨
          ∃ a : Finset (Fin 4), a ∈ cap.faces ∧ a.image id = s := by decide +kernel
    refine (boundary_ball _ s).trans ((h s).trans ?_)
    exact or_congr (exists_congr fun a => and_congr_right fun _ => by convert Iff.rfl)
      (exists_congr fun a => and_congr_right fun _ => by convert Iff.rfl)
  common_faces a ha a' ha' h := by
    have key : ∀ a : Finset (Fin 3), a ∈ triangle.faces → a.image Fin.castSucc ∈ cap.faces →
        ∃ e ∈ [((0 : Fin 3), (2 : Fin 3)), (2, 1), (1, 0)], a ⊆ {e.1, e.2} := by decide +kernel
    obtain ⟨e, he, hsub⟩ := key a ha (by
      have h' : a.image Fin.castSucc = a'.image id := by convert h
      rw [h', Finset.image_id]
      exact ha')
    rw [← walk_markedTriangle] at he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact ⟨0, d, hd, hsub⟩
  source_orientation := by decide +kernel
  target_orientation := by decide +kernel
  disc_sides j := by
    rw [Subsingleton.elim j 0]
    show List.map ((fun p : Fin 3 × Fin 3 => (Fin.castSucc p.1, Fin.castSucc p.2)) ∘
          fun d : triangle.Dart => d.1) _
      = List.map ((fun p : Fin 4 × Fin 4 => (id p.1, id p.2)) ∘ fun d : cap.Dart => d.1) _
    rw [← List.map_map, ← List.map_map, walk_markedTriangle, walk_capSurface]
    rfl

universe w v' u

section Sums

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v'} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The regime of the source.**  In characteristic zero `dim C` and its root `D` are not zero,
so no factor of a state sum is a default. -/
theorem categoryDim_ne_zero_and_root_ne_zero [CharZero k] :
    PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0 ∧ D.1 ≠ 0 := by
  have h : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0 := by
    rw [← globalDim_eq_categoryDim k]
    intro h0
    obtain ⟨x, hx, hx'⟩ := isTotallyPositive_globalDim k C 0
      (by rw [h0, minpoly.zero, Polynomial.aeval_X])
    exact hx.ne' (Complex.ofReal_eq_zero.1 hx'.symm)
  refine ⟨h, fun h0 => h ?_⟩
  have hD : D.1 ^ 2 = PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) := D.2
  rw [← hD, h0]
  exact zero_pow two_ne_zero

/-- Roots of the dimensions with the laws asked of the state sum map exist. -/
theorem exists_roots : Nonempty {r : SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1} :=
  let ⟨r, h1, h2, h3⟩ := StringNet.exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  ⟨⟨r, h1, h3, h2⟩⟩

/-- An edge lies in the image of a surface only with both of its ends. -/
theorem fst_mem_range_of_mem_range {n m : ℕ} {A : PreAbstractSimplicialComplex (Fin n)}
    {L : PreAbstractSimplicialComplex (Fin m)} {f : Fin n → Fin m} {hf : StrictMono f}
    {hA : ∀ s ∈ A.faces, s.image f ∈ L.faces} {e : L.OrdEdge}
    (he : e ∈ Set.range (RelativeComplex.mapEdge f hf hA)) :
    e.1.1 ∈ Set.range f ∧ e.1.2 ∈ Set.range f := by
  obtain ⟨a, rfl⟩ := he
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
open Classical in
/-- Without discs the factors are the source's: `D ^ (-2 v)`, where `v` is the number of inner
vertices and half the number of boundary vertices, times the dimensions of the colours with the
exponent `1` for inner edges and `1 / 2` for edges of the boundary. -/
theorem cellWeight_eq {n n' m : ℕ} {ι : Type} [IsEmpty ι]
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
    {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
    {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
    (W : RelativeComplex S S' L Q) (ℓ : L.OrdEdge → SimpleClass C) :
    W.cellWeight k r D ℓ =
      D.1⁻¹ ^ (2 * (Finset.univ.filter fun x : Fin m =>
            x ∉ Set.range W.source ∪ Set.range W.target).card +
          (Finset.univ.filter fun x : Fin m =>
            x ∈ Set.range W.source ∪ Set.range W.target).card) *
        ∏ᶠ e : L.OrdEdge, if e ∈ Set.range W.sourceEdge ∪ Set.range W.targetEdge then r.1 (ℓ e)
          else PivotalCategoryB.scalarDim k (ℓ e).out := by
  have hd := Set.disjoint_left.1 (disjoint_range_of_isEmpty W)
  unfold RelativeComplex.cellWeight RelativeComplex.cellFactor
  congr 1
  · rw [finprod_eq_prod_of_fintype, pow_add, pow_mul, ← Finset.prod_const, ← Finset.prod_const]
    rw [← Finset.prod_filter_not_mul_prod_filter Finset.univ
      (fun x : Fin m => x ∈ Set.range W.source ∪ Set.range W.target)]
    congr 1
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.1 hx).2
      rw [if_neg (fun h => hd h.1 h.2), if_neg (show ¬(_ ∨ _) from fun h => hx' h), inv_pow,
        show D.1 ^ 2 = _ from D.2]
      rfl
    · refine Finset.prod_congr rfl fun x hx => ?_
      rw [if_neg (fun h => hd h.1 h.2), if_pos (show _ ∨ _ from (Finset.mem_filter.1 hx).2)]
  · refine finprod_congr fun e => ?_
    rw [if_neg fun h => hd (fst_mem_range_of_mem_range h.1).1 (fst_mem_range_of_mem_range h.2).1]
    rfl

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Over the boundary of the tetrahedron the four vertices give `D⁻⁴` and every edge the square
root of its dimension. -/
theorem cellWeight_ballFrom (ℓ : ball.OrdEdge → SimpleClass C) :
    ballFrom.cellWeight k r D ℓ = D.1⁻¹ ^ 4 * ∏ᶠ e, r.1 (ℓ e) := by
  classical
  have hx : ∀ x : Fin 4, x ∈ Set.range ballFrom.source ∪ Set.range ballFrom.target :=
    fun x => Or.inr ⟨x, rfl⟩
  have he : ∀ e : ball.OrdEdge, e ∈ Set.range ballFrom.targetEdge := fun e =>
    ⟨⟨e.1, e.2.1, ⟨Finset.insert_nonempty _ _, Finset.card_le_two.trans (by omega)⟩⟩,
      Subtype.ext rfl⟩
  rw [cellWeight_eq, finprod_congr fun e => if_pos (show e ∈ _ ∪ _ from Or.inr (he e)),
    Finset.filter_false_of_mem (fun x _ => not_not_intro (hx x)),
    Finset.filter_true_of_mem (fun x _ => hx x)]
  simp

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
open Classical in
/-- In the cobordism between the triangle and the cap the circle has the factor `1`: only the
vertex `3` and its three edges count, as on the boundary. -/
theorem cellWeight_capped (ℓ : ball.OrdEdge → SimpleClass C) :
    capped.cellWeight k r D ℓ =
      D.1⁻¹ * ∏ᶠ e : ball.OrdEdge, if e.1.2 = 3 then r.1 (ℓ e) else 1 := by
  unfold RelativeComplex.cellWeight RelativeComplex.cellFactor
  have hs : ∀ x : Fin 4, x ∈ Set.range capped.source ↔ x ≠ 3 := by
    have h : ∀ x : Fin 4, (∃ y : Fin 3, Fin.castSucc y = x) ↔ x ≠ 3 := by decide +kernel
    exact h
  have ht : ∀ x : Fin 4, x ∈ Set.range capped.target := fun x => ⟨x, rfl⟩
  have hcap : ∀ a b : Fin 4, a < b → ({a, b} : Finset (Fin 4)) ∈ cap.faces := by decide +kernel
  have hte : ∀ e : ball.OrdEdge, e ∈ Set.range capped.targetEdge := fun e =>
    ⟨⟨e.1, e.2.1, hcap _ _ e.2.1⟩, Subtype.ext rfl⟩
  have hse : ∀ e : ball.OrdEdge, e ∈ Set.range capped.sourceEdge ↔ e.1.2 ≠ 3 := by
    refine fun e => ⟨fun h => (hs _).1 (fst_mem_range_of_mem_range h).2, fun h => ?_⟩
    have h1 : e.1.1 ≠ 3 := fun h1 => by
      have := e.2.1
      rw [h1] at this
      exact absurd this (by revert h; generalize e.1.2 = b; revert b; decide)
    obtain ⟨a, ha⟩ := (hs _).2 h1
    obtain ⟨b, hb⟩ := (hs _).2 h
    have hab : a < b := capped.source_strictMono.lt_iff_lt.1 (by rw [ha, hb]; exact e.2.1)
    exact ⟨⟨(a, b), hab, Finset.insert_nonempty _ _, Finset.card_le_two.trans (by omega)⟩,
      Subtype.ext (Prod.ext ha hb)⟩
  congr 1
  · rw [finprod_eq_prod_of_fintype, Finset.prod_eq_single (3 : Fin 4)]
    · rw [if_neg fun h => (hs 3).1 h.1 rfl, if_pos (Or.inr (ht 3))]
    · exact fun x _ hx => if_pos ⟨(hs x).2 hx, ht x⟩
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine finprod_congr fun e => ?_
    by_cases h : e.1.2 = 3
    · rw [if_neg fun h' => (hse e).1 h'.1 h, if_pos (Or.inr (hte e)), if_pos h]
    · rw [if_pos ⟨(hse e).2 h, hte e⟩, if_neg h]

section States

open scoped TensorProduct

variable {n n' m : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q)

omit [Fintype ι] in
/-- The component of a state on a product of vectors: coordinates on the triangles of the first
surface, vectors of the state on those of the second, and on a disc the same vector. -/
theorem stateMap_tprod [Fintype K.OrdTriangle] (Y : ι → Center C)
    (ℓ : L.OrdEdge → SimpleClass C) (s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t)
    (a : ∀ f, 𝟙_ C ⟶ StringNet.discWord (S.colours Y f) (StringNet.boundaryWord S.toMap
      S.orientation S.base.1 (fun e => (ℓ (W.sourceEdge e)).out) f)) :
    W.stateMap k Y ℓ s (PiTensorProduct.tprod k a) =
      (∏ t : K.OrdTriangle, S.triangleCoordinates k (ℓ ∘ W.sourceEdge) t (a (Sum.inl t))
          (s (RelativeComplex.mapTriangle W.source W.source_strictMono W.image_source_mem t))) •
        PiTensorProduct.tprod k fun f : K'.OrdTriangle ⊕ ι =>
          (Sum.rec (fun t => S'.triangleStateVector k (ℓ ∘ W.targetEdge) t
              (s (RelativeComplex.mapTriangle W.target W.target_strictMono W.image_target_mem t)))
            (fun j => a (Sum.inr j) ≫
              (Y j).1 ◁ eqToHom (W.boundaryWord_disc (fun e => (ℓ e).out) j)) f :
            𝟙_ C ⟶ StringNet.discWord (S'.colours Y f) (StringNet.boundaryWord S'.toMap
              S'.orientation S'.base.1 (fun e => (ℓ (W.targetEdge e)).out) f)) := by
  obtain rfl : (‹Fintype K.OrdTriangle›) = @Fintype.ofFinite _ (Subtype.finite) :=
    Subsingleton.elim _ _
  unfold RelativeComplex.stateMap
  let NS : K.OrdTriangle ⊕ ι → Type _ := fun f =>
    (𝟙_ C ⟶ StringNet.discWord (S.colours Y f) (StringNet.boundaryWord S.toMap S.orientation
      S.base.1 (fun e => (ℓ (W.sourceEdge e)).out) f))
  let NT : K'.OrdTriangle ⊕ ι → Type _ := fun f =>
    (𝟙_ C ⟶ StringNet.discWord (S'.colours Y f) (StringNet.boundaryWord S'.toMap S'.orientation
      S'.base.1 (fun e => (ℓ (W.targetEdge e)).out) f))
  let _ : ∀ f, AddCommMonoid (NS f) := fun f => inferInstanceAs (AddCommMonoid (_ ⟶ _))
  let _ : ∀ f, Module k (NS f) := fun f => inferInstanceAs (Module k (_ ⟶ _))
  let _ : ∀ f, AddCommMonoid (NT f) := fun f => inferInstanceAs (AddCommMonoid (_ ⟶ _))
  let _ : ∀ f, Module k (NT f) := fun f => inferInstanceAs (Module k (_ ⟶ _))
  refine Eq.trans (congrArg (PiTensorProduct.tmulEquivDep k NT) (congrArg (TensorProduct.map _ _)
    (PiTensorProduct.tmulEquivDep_symm_apply k NS a))) ?_
  refine Eq.trans (congrArg (PiTensorProduct.tmulEquivDep k NT)
    ((TensorProduct.map_tmul _ _ _ _).trans
    (congrArg₂ (fun x y => x ⊗ₜ[k] y) (congrArg (LinearMap.toSpanSingleton k _ _)
      (PiTensorProduct.lift.tprod _)) (PiTensorProduct.map_tprod _ _)))) ?_
  refine Eq.trans (congrArg (PiTensorProduct.tmulEquivDep k NT)
    (TensorProduct.smul_tmul' _ _ _).symm) ?_
  refine (map_smul _ _ _).trans (congrArg₂ (fun c x => c • x) ?_
    (PiTensorProduct.tmulEquivDep_apply k NT _ _))
  rfl

/-- A finite sum of linear maps is evaluated term by term. -/
theorem finsum_apply {k : Type*} [Semiring k] {M N : Type*} {_ : AddCommMonoid M}
    {_ : AddCommMonoid N} {_ : Module k M} {_ : Module k N} {α : Type*} [Fintype α]
    (F : α → M →ₗ[k] N) (x : M) : (∑ᶠ a, F a) x = ∑ a, F a x := by
  rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]
  [Fintype ι] in
/-- The coordinate of a vector of one labelling at that labelling is the vector. -/
theorem component_include {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)}
    {R : Set (Fin 3 → Fin p)} {u : ι → Fin p} {T : DiscClosure A R u} (Y : ι → Center C)
    (l : A.OrdEdge → SimpleClass C)
    (y : StringNet.extendedLabelledStateSpace k T.toMap T.orientation T.base (T.colours Y)
      (fun e => (l e).out)) :
    DirectSum.component k (A.OrdEdge → SimpleClass C)
      (fun l => StringNet.extendedLabelledStateSpace k T.toMap T.orientation T.base (T.colours Y)
        fun e => (l e).out) l (T.include_ k Y l y) = y := by
  classical
  exact DirectSum.component.lof_self k l _

omit [Fintype ι] in
open Classical in
/-- The map on the vectors of one labelling of the first surface. -/
theorem map_include [Fintype L.OrdEdge] [Fintype (SimpleClass C)]
    (Y : ι → Center C) (l : K.OrdEdge → SimpleClass C)
    (y : StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
      (fun e => (l e).out)) :
    W.map k Y r' D (S.include_ k Y l y) =
      ∑ ℓ : L.OrdEdge → SimpleClass C, W.cellWeight k ⟨r'.1, r'.2.1⟩ D ℓ •
        S'.include_ k Y (ℓ ∘ W.targetEdge) (W.labelledMap k Y ℓ
          (DirectSum.component k (K.OrdEdge → SimpleClass C)
            (fun l => StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base
              (S.colours Y) fun e => (l e).out) (ℓ ∘ W.sourceEdge) (S.include_ k Y l y))) := by
  unfold RelativeComplex.map
  refine (finsum_apply (k := k) _ _).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
  rfl

end States

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Between empty surfaces every vertex counts `(dim C)⁻¹` and every edge the dimension of its
colour. -/
theorem cellWeight_closed {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex emptySurface emptySurface L Q)
    (ℓ : L.OrdEdge → SimpleClass C) :
    W.cellWeight k r D ℓ =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ ^ m *
        ∏ᶠ e, PivotalCategoryB.scalarDim k (ℓ e).out := by
  classical
  have hx : ∀ x : Fin m, x ∉ Set.range W.source ∪ Set.range W.target := by
    rintro x (⟨y, -⟩ | ⟨y, -⟩) <;> exact y.elim0
  have he : ∀ e : L.OrdEdge, e ∉ Set.range W.sourceEdge ∪ Set.range W.targetEdge := by
    rintro e (⟨y, -⟩ | ⟨y, -⟩) <;> exact y.1.1.elim0
  rw [cellWeight_eq, Finset.filter_true_of_mem (fun x _ => hx x),
    Finset.filter_false_of_mem (fun x _ => hx x), finprod_congr fun e => if_neg (he e),
    Finset.card_univ, Fintype.card_fin, Finset.card_empty, add_zero, pow_mul, inv_pow,
    show D.1 ^ 2 = _ from D.2]
  rfl

/-- Between empty surfaces the vector of a labelled manifold is the number that the contraction
of all its tetrahedra gives. -/
theorem labelledMap_closed {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex emptySurface emptySurface L Q)
    (Y : Fin 0 → Center C) (ℓ : L.OrdEdge → SimpleClass C)
    (a : ∀ f, 𝟙_ C ⟶ StringNet.discWord (emptySurface.colours Y f) (StringNet.boundaryWord
      emptySurface.toMap emptySurface.orientation emptySurface.base.1
        (fun e => (ℓ (W.sourceEdge e)).out) f)) :
    emptySurface.include_ k Y (ℓ ∘ W.targetEdge)
        (W.labelledMap k Y ℓ (PiTensorProduct.tprod k a)) =
      (StateSum.categoryModel k C).contraction (fun a b c => modelBasis k a b c) L Qᶜ
          (fun e => label k (ℓ e)) •
        emptySurface.include_ k Y (ℓ ∘ W.sourceEdge) (PiTensorProduct.tprod k a) := by
  classical
  have : Finite L.OrdTriangle := Subtype.finite
  have : IsEmpty noVertex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  have : IsEmpty noVertex.OrdEdge := ⟨fun t => t.1.1.elim0⟩
  let _ : Fintype L.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype noVertex.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  have hone : ∀ (l l' : noVertex.OrdEdge → SimpleClass C)
      (a : ∀ f, 𝟙_ C ⟶ StringNet.discWord (emptySurface.colours Y f) (StringNet.boundaryWord
        emptySurface.toMap emptySurface.orientation emptySurface.base.1 (fun e => (l e).out) f))
      (b : ∀ f, 𝟙_ C ⟶ StringNet.discWord (emptySurface.colours Y f) (StringNet.boundaryWord
        emptySurface.toMap emptySurface.orientation emptySurface.base.1 (fun e => (l' e).out) f)),
      emptySurface.include_ k Y l (PiTensorProduct.tprod k a) =
        emptySurface.include_ k Y l' (PiTensorProduct.tprod k b) := by
    intro l l' a b
    obtain rfl : l = l' := Subsingleton.elim _ _
    rw [show a = b from funext fun f => isEmptyElim f]
  unfold RelativeComplex.labelledMap
  refine (congrArg (emptySurface.include_ k Y _) (finsum_apply (k := k) _ _)).trans
    ((map_sum _ _ _).trans ?_)
  rw [StateSum.Model.contraction, finsum_eq_sum_of_fintype, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine (congrArg (emptySurface.include_ k Y _) (LinearMap.smul_apply _ _ _)).trans
    (((emptySurface.include_ k Y _).map_smul _ _).trans ?_)
  refine congrArg (HSMul.hSMul _) ?_
  refine (congrArg (emptySurface.include_ k Y _) ((stateMap_tprod k W Y ℓ s a).trans
    (by rw [Fintype.prod_empty, one_smul]))).trans (hone _ _ _ _)

/-- Between empty surfaces the map is multiplication by the state sum of Barrett and Westbury,
`(dim C)⁻ᵛ` times the sum over the labellings of the contraction with the dimensions of the
edges. -/
theorem map_closed {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
    (W : RelativeComplex emptySurface emptySurface L Q) (Y : Fin 0 → Center C) :
    W.map k Y r' D = ((PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ ^ m *
        ∑ᶠ ℓ : L.OrdEdge → SimpleClass C,
          (StateSum.categoryModel k C).contraction (fun a b c => modelBasis k a b c) L Qᶜ
              (fun e => label k (ℓ e)) *
            ∏ᶠ e, PivotalCategoryB.scalarDim k (ℓ e).out) • LinearMap.id := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : IsEmpty noVertex.OrdEdge := ⟨fun t => t.1.1.elim0⟩
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype L.OrdEdge := Fintype.ofFinite _
  generalize hc : (_ * _ : k) = c
  refine @DirectSum.linearMap_ext _ _ _ _ _ _ (fun a b => Classical.propDecidable _) _ _ _ _ _
    fun l => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  show W.map k Y r' D (emptySurface.include_ k Y l (PiTensorProduct.tprod k a)) =
    c • emptySurface.include_ k Y l (PiTensorProduct.tprod k a)
  subst hc
  erw [map_include]
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  obtain rfl : l = ℓ ∘ W.sourceEdge := Subsingleton.elim _ _
  refine (congrArg (fun y => W.cellWeight k ⟨r'.1, r'.2.1⟩ D ℓ •
    emptySurface.include_ k Y (ℓ ∘ W.targetEdge) (W.labelledMap k Y ℓ y))
      (component_include k Y _ _)).trans ?_
  refine (congrArg (fun x => W.cellWeight k ⟨r'.1, r'.2.1⟩ D ℓ • x) (labelledMap_closed k W Y ℓ a)).trans ?_
  refine (smul_smul _ _ _).trans (congrArg (fun (c : k) => c •
    emptySurface.include_ k Y (ℓ ∘ W.sourceEdge) (PiTensorProduct.tprod k a)) ?_)
  rw [cellWeight_closed]
  ring

/-- A spherical fusion category over an algebraically closed field is finite semisimple
spherical. -/
theorem isFiniteSemisimpleSpherical_fusion : IsFiniteSemisimpleSpherical k C := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hS := isSplittingFamily_out k (C := C)
  refine ⟨⟨inferInstance, isNonDegenerate_of_isFusion k inferInstance,
    Set.range fun a : SimpleClass C => a.out, ?_⟩, ?_⟩
  · refine hS.of_complete (fun a => ?_) (fun a b h => ?_) fun X hX => ?_
    · obtain ⟨_, s, rfl⟩ := a
      exact hS.isSimpleObject s
    · obtain ⟨_, s, rfl⟩ := a
      obtain ⟨_, t, rfl⟩ := b
      obtain rfl := hS.2.1 s t h
      rfl
    · obtain ⟨s, hs⟩ := hS.exists_iso hX
      exact ⟨⟨s.out, s, rfl⟩, hs⟩
  · refine Set.Finite.subset (Set.finite_range fun s : SimpleClass C =>
      (Quotient.mk (isIsomorphicSetoid C) s.out)) ?_
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨s, ⟨e⟩⟩ := hS.exists_iso hX
    exact ⟨s, Quotient.sound ⟨e.symm⟩⟩

/-- The other orientation of the boundary of the 4-simplex. -/
def reversedOrientation : Set (Fin 4 → Fin 5) :=
  {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4}

/-- It is an orientation. -/
theorem isOrientation_reversed : (skeleton (Fin 5) 3).IsOrientation reversedOrientation := by
  obtain ⟨h1, h2, h3, h4⟩ := (isOrientation_skeleton :
    (skeleton (Fin 5) 3).IsOrientation (simplexBoundaryOrientation 4))
  refine ⟨fun v hv => ⟨hv.1, Finset.univ_nonempty.image _, ?_⟩, fun v hv hf π => ?_,
    fun v w hv hvf hw hwf h0 he => ?_, h4⟩
  · exact Finset.card_image_le.trans (by simp)
  · have hp : Function.Injective (v ∘ π) := hv.comp π.injective
    simp only [reversedOrientation, Set.mem_ofPred_eq, hv, hp, true_and, h2 v hv hf π]
    by_cases a : v ∈ simplexBoundaryOrientation 4 <;>
      by_cases b : Equiv.Perm.sign π = 1 <;> simp [a, b]
  · simp only [reversedOrientation, Set.mem_ofPred_eq, hv, hw, true_and, h3 v w hv hvf hw hwf h0 he]

/-- The boundary of the 4-simplex with the other orientation, between empty surfaces. -/
noncomputable def reversedSphere :
    RelativeComplex emptySurface emptySurface (skeleton (Fin 5) 3) reversedOrientation :=
  { closedSphere with
    isOrientation := isOrientation_reversed
    source_orientation := fun t => (t 0).elim0
    target_orientation := fun t => (t 0).elim0 }

/-- The two orientations of the boundary of the 4-simplex differ by a transposition of two
vertices. -/
theorem image_swap_simplexBoundaryOrientation :
    (fun v => Equiv.swap (0 : Fin 5) 1 ∘ v) '' simplexBoundaryOrientation 4 =
      reversedOrientation := by
  ext v
  constructor
  · rintro ⟨w, ⟨σ, hσ, rfl⟩, rfl⟩
    refine ⟨((Equiv.swap (0 : Fin 5) 1).injective.comp σ.injective).comp (Fin.succ_injective _),
      fun h => ?_⟩
    have h1 := (comp_succ_mem_simplexBoundaryOrientation (Equiv.swap (0 : Fin 5) 1 * σ)).1 h
    rw [map_mul, Equiv.Perm.sign_swap (by decide), hσ] at h1
    exact absurd h1 (by decide)
  · rintro ⟨hv, hn⟩
    obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hv
    have hσ : Equiv.Perm.sign σ = -1 := (Int.units_eq_one_or _).resolve_left
      fun h => hn ((comp_succ_mem_simplexBoundaryOrientation σ).2 h)
    refine ⟨(Equiv.swap (0 : Fin 5) 1 * σ : Equiv.Perm (Fin 5)) ∘ Fin.succ,
      (comp_succ_mem_simplexBoundaryOrientation _).2 ?_, funext fun i => ?_⟩
    · rw [map_mul, Equiv.Perm.sign_swap (by decide), hσ]
      decide
    · simp

/-- A permutation of the vertices preserves the boundary of the 4-simplex. -/
theorem map_skeleton_perm (π : Equiv.Perm (Fin 5)) :
    (skeleton (Fin 5) 3).map π = skeleton (Fin 5) 3 := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, fun hs => ?_⟩)
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht.1.image _, Finset.card_image_le.trans ht.2⟩
  · exact ⟨s.image π.symm, ⟨hs.1.image _, Finset.card_image_le.trans hs.2⟩,
      by simp [Finset.image_image, Function.comp_def]⟩

/-- With either orientation the boundary of the 4-simplex between empty surfaces gives
`(dim C)⁻¹`. -/
theorem map_sphere_of_orientation {Q O : Set (Fin 4 → Fin 5)}
    (W : RelativeComplex emptySurface emptySurface (skeleton (Fin 5) 3) Q)
    (hO : (skeleton (Fin 5) 3).IsOrientation O)
    (hQO : ∀ v : Fin 4 → Fin 5, Function.Injective v → (v ∉ Q ↔ v ∈ O))
    (hO' : O = simplexBoundaryOrientation 4 ∨ O = reversedOrientation) (Y : Fin 0 → Center C)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    W.map k Y r' D =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ • LinearMap.id := by
  have hinj : Function.Injective (label k (C := C)) := fun a b h =>
    SimpleClass.eq_of_nonempty_out_iso
      ⟨eqToIso (show a.out = b.out from congrArg (fun x => (x.1 : C)) h)⟩
  have hJ : ∀ X : C, IsSimpleObject k X → ∃! a : {X : C // IsSimpleObject k X},
      a ∈ Set.range (label k (C := C)) ∧ Nonempty (X ≅ (a : C)) := by
    intro X hX
    obtain ⟨s, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out X
      ((isSimpleObject_iff_simple_of_isSemisimple k X).1 hX)
    refine ⟨label k s, ⟨⟨s, rfl⟩, ⟨e⟩⟩, ?_⟩
    rintro _ ⟨⟨t, rfl⟩, ⟨e'⟩⟩
    exact congrArg _ (SimpleClass.eq_of_nonempty_out_iso ⟨e'.symm ≪≫ e⟩)
  have hd : IsAdditiveSpherical.categoryDim k C ≠ 0 := by
    rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass]
    exact hdim
  have key : StateSum.stateSumInvariant k (Set.range (label k (C := C))) (skeleton (Fin 5) 3) O =
      (∑ᶠ a : Set.range (label k (C := C)),
        StateSum.sphericalTrace k ((a : {X : C // IsSimpleObject k X}) : C) (𝟙 _) ^ 2)⁻¹ := by
    have h0 := StateSum.StateSumInvariantSanity.stateSumInvariant_sphere k
      (Set.range (label k (C := C))) (isFiniteSemisimpleSpherical_fusion k) hJ hd
    rcases hO' with rfl | rfl
    · exact h0
    · -- the transposition of two vertices exchanges the two orientations
      have hmap : (skeleton (Fin 5) 3).map (Equiv.swap (0 : Fin 5) 1) = skeleton (Fin 5) 3 :=
        map_skeleton_perm _
      have : ((skeleton (Fin 5) 3).map (Equiv.swap (0 : Fin 5) 1)).IsOrdered := hmap.symm ▸ inferInstance
      have h1 := StateSum.StateSumInvariantSanity.stateSumInvariant_map_of_injOn k
        (Set.range (label k (C := C))) (isFiniteSemisimpleSpherical_fusion k) hJ hd
        (M := skeleton (Fin 5) 3) (P := simplexBoundaryOrientation 4)
        (isSingularManifold_skeleton (by simp)) isOrientation_skeleton (Equiv.swap (0 : Fin 5) 1)
        (Equiv.injective _).injOn
      rw [image_swap_simplexBoundaryOrientation] at h1
      exact ((congrArg (fun M => StateSum.stateSumInvariant k (Set.range (label k (C := C))) M
        reversedOrientation) hmap).symm.trans h1).trans h0
  rw [map_closed k r' D W]
  congr 1
  have hsum : (∑ᶠ a : Set.range (label k (C := C)),
      StateSum.sphericalTrace k ((a : {X : C // IsSimpleObject k X}) : C) (𝟙 _) ^ 2) =
        PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out := by
    rw [← finsum_comp_equiv (Equiv.ofInjective _ hinj)]
    exact finsum_congr fun a => by rw [StateSum.sphericalTrace_id]; rfl
  rw [hsum] at key
  refine Eq.trans ?_ key
  have hsm : (skeleton (Fin 5) 3).IsSingularManifold := isSingularManifold_skeleton (by simp)
  have hv : (skeleton (Fin 5) 3).vertices.ncard = 5 := by
    rw [show (skeleton (Fin 5) 3).vertices = Set.univ from Set.eq_univ_of_forall fun x =>
      ⟨Finset.singleton_nonempty x, by simp⟩]
    simp
  rw [StateSum.stateSumInvariant, if_pos ⟨hsm, hO, hJ⟩, hsum, hv]
  congr 1
  let e : (SimpleClass C) ≃ Set.range (label k (C := C)) := Equiv.ofInjective _ hinj
  refine Eq.trans ?_
    (finsum_comp_equiv (Equiv.piCongrRight fun _ : (skeleton (Fin 5) 3).OrdEdge => e))
  refine finsum_congr fun ℓ => ?_
  congr 1
  · rw [StateSum.simplicialInvariant,
      dif_pos ⟨PreAbstractSimplicialComplex.IsOrdered.isVertexOrder, hsm, hO⟩]
    refine finsum_congr fun s => finprod_congr fun σ => ?_
    have hσ : σ.toFun ∈ Qᶜ ↔ σ.toFun ∈ O := hQO _ σ.toFun_injective
    simp only [StateSum.Model.tetrahedronWeight]
    by_cases h : σ.toFun ∈ O
    · rw [if_pos (hσ.2 h), if_pos h]
      rfl
    · rw [if_neg (mt hσ.1 h), if_neg h]
      rfl
  · exact finprod_congr fun d => (StateSum.sphericalTrace_id k _).symm

/-- **Value on an actual complex.**  For every spherical fusion category with `dim C ≠ 0` the
boundary of the 4-simplex between empty surfaces gives `(dim C)⁻¹`, the invariant of the
3-sphere. -/
theorem map_reversedSphere (Y : Fin 0 → Center C)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    reversedSphere.map k Y r' D =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ • LinearMap.id :=
  map_sphere_of_orientation k r' D reversedSphere isOrientation_skeleton
    (fun v hv => by simp [reversedOrientation, hv]) (Or.inl rfl) Y hdim

omit [IsAlgClosed k] in
/-- The contraction only reads which ordered tetrahedra are positive. -/
theorem contraction_congr {m : ℕ} {I : Type*} (M : StateSum.Model k I)
    {κ : I → I → I → Type*} (b : ∀ x y z, Module.Basis (κ x y z) k (M.H x y z))
    {L : PreAbstractSimplicialComplex (Fin m)} {P P' : Set (Fin 4 → Fin m)}
    (h : ∀ σ : L.OrdTetrahedron, σ.toFun ∈ P ↔ σ.toFun ∈ P') {ℓ : L.OrdEdge → I} :
    M.contraction b L P ℓ = M.contraction b L P' ℓ := by
  refine finsum_congr fun s => finprod_congr fun σ => ?_
  simp only [StateSum.Model.tetrahedronWeight]
  by_cases hP : σ.toFun ∈ P
  · rw [if_pos hP, if_pos ((h σ).1 hP)]
  · rw [if_neg hP, if_neg (mt (h σ).2 hP)]

omit [IsAlgClosed k] in
/-- **The bases are harmless.**  On a closed manifold the contraction of the tetrahedra is the
same in all bases of the state spaces, so the bases in the definition of the vector do not
matter. -/
theorem contraction_modelBasis {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    {Q : Set (Fin 4 → Fin m)} (hL : L.IsSingularManifold) (hQ : L.IsOrientation Q)
    {κ : {X : C // IsSimpleObject k X} → {X : C // IsSimpleObject k X} →
      {X : C // IsSimpleObject k X} → Type*}
    (b : ∀ x y z, Module.Basis (κ x y z) k ((StateSum.categoryModel k C).H x y z))
    (ℓ : L.OrdEdge → {X : C // IsSimpleObject k X}) :
    (StateSum.categoryModel k C).contraction (fun x y z => modelBasis k x y z) L Qᶜ ℓ =
      (StateSum.categoryModel k C).contraction b L Qᶜ ℓ := by
  classical
  have hO : L.IsOrientation
      {v | Function.Injective v ∧ Finset.univ.image v ∈ L.faces ∧ v ∉ Q} := by
    obtain ⟨h1, h2, h3, h4⟩ := hQ
    refine ⟨fun v hv => ⟨hv.1, hv.2.1⟩, fun v hv hf π => ?_,
      fun v w hv hvf hw hwf h0 he => ?_, h4⟩
    · have hp : Function.Injective (v ∘ π) := hv.comp π.injective
      have himg : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
        rw [← Finset.image_image, Finset.image_univ_equiv]
      simp only [Set.mem_ofPred_eq, hv, hp, himg, hf, true_and, h2 v hv hf π]
      by_cases a : v ∈ Q <;> by_cases c : Equiv.Perm.sign π = 1 <;> simp [a, c]
    · simp only [Set.mem_ofPred_eq, hv, hw, hvf, hwf, true_and, h3 v w hv hvf hw hwf h0 he]
  have hiff : ∀ σ : L.OrdTetrahedron, σ.toFun ∈ Qᶜ ↔
      σ.toFun ∈ {v | Function.Injective v ∧ Finset.univ.image v ∈ L.faces ∧ v ∉ Q} := by
    intro σ
    have hf : Finset.univ.image σ.toFun ∈ L.faces := by rw [σ.image_toFun]; exact σ.verts_mem
    simp [σ.toFun_injective, hf]
  rw [contraction_congr k _ _ hiff, contraction_congr k _ _ hiff,
    StateSum.ModelSanity.contraction_eq_simplicialInvariant _ hL hO,
    StateSum.ModelSanity.contraction_eq_simplicialInvariant _ hL hO]

/-- **Value on the empty manifold.**  It acts as the identity on the line of the empty
surface. -/
theorem map_empty {L : PreAbstractSimplicialComplex (Fin 0)} {Q : Set (Fin 4 → Fin 0)}
    (W : RelativeComplex emptySurface emptySurface L Q) (Y : Fin 0 → Center C) :
    W.map k Y r' D = LinearMap.id := by
  classical
  have : IsEmpty L.OrdEdge := ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty L.OrdTriangle := ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty L.OrdTetrahedron := ⟨fun e => e.1.1.elim0⟩
  rw [map_closed k r' D W]
  simp [StateSum.Model.contraction, finsum_unique, finprod_of_isEmpty]

/-- A sum over the families indexed by four places is an iterated sum. -/
theorem sum_pi_four {T : Type*} [Fintype T] [DecidableEq T] {κ : T → Type*}
    [∀ t, Fintype (κ t)] {M : Type*} [AddCommMonoid M] (e : Fin 4 ≃ T)
    (f : κ (e 0) → κ (e 1) → κ (e 2) → κ (e 3) → M) :
    ∑ s : ∀ t, κ t, f (s (e 0)) (s (e 1)) (s (e 2)) (s (e 3)) =
      ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  rw [← (Equiv.piCongrLeft κ e).sum_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rw [← (Fin.consEquiv fun i => κ (e i)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun i : Fin 3 => κ (e i.succ)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv fun i : Fin 2 => κ (e i.succ.succ)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← (Fin.consEquiv fun i : Fin 1 => κ (e i.succ.succ.succ)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  rfl

/-- Padding a dual pair by zero does not change a sum over its index. -/
theorem sum_extend {R X Y : Type*} [AddCommMonoid R] [Zero X] [Zero Y] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {e : ι → κ} (he : Function.Injective e) (b : ι → X) (b' : ι → Y) (F : X → Y → R)
    (h0 : F 0 0 = 0) :
    ∑ j, F (Function.extend e b 0 j) (Function.extend e b' 0 j) = ∑ i, F (b i) (b' i) := by
  refine (Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun i => ?_).symm
  · rw [Function.extend_apply' b (0 : κ → X) j (by simpa using hj),
      Function.extend_apply' b' (0 : κ → Y) j (by simpa using hj)]
    exact h0
  · rw [he.extend_apply, he.extend_apply]

/-- The edges of the tetrahedron, in the order `02, 03, 23, 01, 12, 13`. -/
def ballEdge : Fin 6 → ball.OrdEdge :=
  ![⟨(0, 2), by decide +kernel⟩, ⟨(0, 3), by decide +kernel⟩, ⟨(2, 3), by decide +kernel⟩,
    ⟨(0, 1), by decide +kernel⟩, ⟨(1, 2), by decide +kernel⟩, ⟨(1, 3), by decide +kernel⟩]

/-- The tetrahedron of the ball. -/
def ballTet : ball.OrdTetrahedron :=
  ⟨(0, 1, 2, 3), by decide, by decide, by decide, Finset.insert_nonempty _ _, Finset.card_le_four⟩

/-- The faces of the tetrahedron, in the order `023, 012, 013, 123`. -/
def ballFace : Fin 4 → ball.OrdTriangle :=
  ![ballTet.face1, ballTet.face3, ballTet.face2, ballTet.face0]

/-- The six edges are all the edges, once each. -/
theorem bijective_ballEdge : Function.Bijective ballEdge := by
  refine ⟨fun a b h => ?_, fun e => ?_⟩
  · have key : ∀ a b, (ballEdge a).1 = (ballEdge b).1 → a = b := by decide
    exact key a b (congrArg Subtype.val h)
  · obtain ⟨⟨x, y⟩, hxy, -⟩ := e
    have key : ∀ x y : Fin 4, x < y → ∃ a, (ballEdge a).1 = (x, y) := by decide
    obtain ⟨a, ha⟩ := key x y hxy
    exact ⟨a, Subtype.ext ha⟩

/-- The four faces are all the triangles, once each. -/
theorem bijective_ballFace : Function.Bijective ballFace := by
  refine ⟨fun a b h => ?_, fun t => ?_⟩
  · have key : ∀ a b, (ballFace a).1 = (ballFace b).1 → a = b := by decide
    exact key a b (congrArg Subtype.val h)
  · obtain ⟨⟨x, y, z⟩, hxy, hyz, -⟩ := t
    have key : ∀ x y z : Fin 4, x < y → y < z → ∃ a, (ballFace a).1 = (x, y, z) := by decide
    obtain ⟨a, ha⟩ := key x y z hxy hyz
    exact ⟨a, Subtype.ext ha⟩

/-- The tetrahedron is the only one. -/
theorem eq_ballTet (σ : ball.OrdTetrahedron) : σ = ballTet := by
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, -⟩ := σ
  have key : ∀ a b c d : Fin 4, a < b → b < c → c < d → (a, b, c, d) = (0, 1, 2, 3) := by decide
  exact Subtype.ext (key a b c d hab hbc hcd)

/-- The weight of the tetrahedron with orientation `e` in a state. -/
noncomputable def ballWeight (e : ℤˣ) (ℓ : ball.OrdEdge → SimpleClass C)
    (s : ∀ t : ball.OrdTriangle, DiscClosure.State k ℓ t) : k :=
  (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) (ballOrientation e)ᶜ
    (fun d => label k (ℓ d)) s ballTet

/-- The increasing order of the four vertices. -/
theorem toFun_ballTet : ballTet.toFun = ![0, 1, 2, 3] := by
  funext i; fin_cases i <;> rfl

open Classical in
/-- **The two weights together.**  Summed over all states and labellings with the dimensions of
the six labels they give the third power of `dim C`. -/
theorem sum_ballWeight_mul [Fintype (SimpleClass C)] [Fintype ball.OrdEdge]
    [Fintype ball.OrdTriangle] :
    ∑ ℓ : ball.OrdEdge → SimpleClass C, (∏ e, PivotalCategoryB.scalarDim k (ℓ e).out) *
        ∑ s : (∀ t : ball.OrdTriangle, DiscClosure.State k ℓ t),
          ballWeight k (-1) ℓ s * ballWeight k 1 ℓ s =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out) ^ 3 := by
  classical
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  let S : SimpleClass C → C := fun i => i.out
  have hsplit : IsSplittingFamily k S := isSplittingFamily_out k (C := C)
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    (inferInstance : IsFusion k C).unit_end
  have hnd : IsNonDegenerate C := isNonDegenerate_of_isFusion k inferInstance
  obtain ⟨N₀, B₀, B₀', hB₀⟩ := exists_isDualPair_scalarTraceForm k hunit hnd S
  have htr : (sphericalTrace k : ∀ X : C, (X ⟶ X) →ₗ[k] k) = scalarTraceForm k :=
    sphericalTrace_eq_scalarTraceForm k
  choose W hW hW' using fun a b c : SimpleClass C =>
    (hB₀ a b c).exists_dual_of_basis (modelBasis k (label k a) (label k b) (label k c))
  let rk : SimpleClass C × SimpleClass C × SimpleClass C → ℕ := fun t =>
    Module.finrank k ((categoryModel k C).H (label k t.1) (label k t.2.1) (label k t.2.2))
  let N := Finset.univ.sup rk
  have hN : ∀ a b c, rk (a, b, c) ≤ N := fun a b c => Finset.le_sup (Finset.mem_univ (a, b, c))
  let B : ∀ a b c, Fin N → (S b ⟶ S a ⊗ S c) := fun a b c =>
    Function.extend (Fin.castLE (hN a b c))
      (fun i => modelBasis k (label k a) (label k b) (label k c) i) 0
  let B' : ∀ a b c, Fin N → (S a ⊗ S c ⟶ S b) := fun a b c =>
    Function.extend (Fin.castLE (hN a b c)) (W a b c) 0
  have hB : ∀ a b c, IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c)
      (B' a b c) := fun a b c => (hW a b c).extend (Fin.castLE_injective _)
  have key := categoryLabelModel_sum_gp_mul_gn (scalarTraceForm k) S B B' hsplit.exists_smul_id_eq
    hB (fun j => by
      rw [scalarTraceForm_id k hunit]
      exact scalarDim_ne_zero_of_isSimpleObject k hunit hnd (label k j).2)
    (sum_scalarTraceForm_id_mul_finrank k hunit hsplit)
    (fun p q => sum_tr_id_smul_sum_comp _ hsplit (S p ⊗ S q) (fun j => B p j q)
      (fun j => B' p j q) (fun j => hB p j q))
  have hdim : PivotalCategoryB.categoryDim k S =
      ∑ j, scalarTraceForm k (S j) (𝟙 (S j)) ^ 2 := by
    unfold PivotalCategoryB.categoryDim
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ => by rw [scalarTraceForm_id k hunit]
  refine Eq.trans ?_ (key.trans (congrArg (· ^ 3) hdim.symm))
  change _ = ∑ e02, ∑ e03, ∑ e23, ∑ e01, ∑ e12, ∑ e13, _
  let eE : Fin 6 ≃ ball.OrdEdge := Equiv.ofBijective _ bijective_ballEdge
  rw [← (eE.symm.arrowCongr (Equiv.refl _)).symm.sum_comp, sum_fin_six_arrow]
  refine Finset.sum_congr rfl fun e02 _ => Finset.sum_congr rfl fun e03 _ =>
    Finset.sum_congr rfl fun e23 _ => Finset.sum_congr rfl fun e01 _ =>
    Finset.sum_congr rfl fun e12 _ => Finset.sum_congr rfl fun e13 _ => ?_
  generalize hℓ : ((eE.symm.arrowCongr (Equiv.refl (SimpleClass C))).symm
    ![e02, e03, e23, e01, e12, e13]) = ℓ
  have hl : ∀ i, ℓ (ballEdge i) = ![e02, e03, e23, e01, e12, e13] i := fun i => by
    subst hℓ
    exact congrArg ![e02, e03, e23, e01, e12, e13] (eE.symm_apply_apply i)
  have h0 : ℓ (ballEdge 0) = e02 := hl 0
  have h1 : ℓ (ballEdge 1) = e03 := hl 1
  have h2 : ℓ (ballEdge 2) = e23 := hl 2
  have h3 : ℓ (ballEdge 3) = e01 := hl 3
  have h4 : ℓ (ballEdge 4) = e12 := hl 4
  have h5 : ℓ (ballEdge 5) = e13 := hl 5
  clear hℓ hl
  subst h0 h1 h2 h3 h4 h5
  have hprod : ∏ e, PivotalCategoryB.scalarDim k (ℓ e).out =
      ∏ i, scalarTraceForm k (S (ℓ (ballEdge i))) (𝟙 _) := by
    rw [← eE.prod_comp]
    exact Finset.prod_congr rfl fun i _ => (scalarTraceForm_id k hunit _).symm
  rw [hprod, Fin.prod_univ_six]
  congr 1
  let mb : ∀ a b c, Fin (rk (a, b, c)) → (S b ⟶ S a ⊗ S c) := fun a b c i =>
    modelBasis k (label k a) (label k b) (label k c) i
  let eF : Fin 4 ≃ ball.OrdTriangle := Equiv.ofBijective _ bijective_ballFace
  have hmem : ballTet.toFun ∈ (ballOrientation (-1))ᶜ := by rw [toFun_ballTet]; decide +kernel
  have hnot : ballTet.toFun ∉ (ballOrientation 1)ᶜ := by rw [toFun_ballTet]; decide +kernel
  have hterm : ∀ s : ∀ t, DiscClosure.State k ℓ t, ballWeight k (-1) ℓ s * ballWeight k 1 ℓ s =
      posWeight (scalarTraceForm k) (S (ℓ (ballEdge 3))) (S (ℓ (ballEdge 0))) (S (ℓ (ballEdge 4)))
          (S (ℓ (ballEdge 2))) (S (ℓ (ballEdge 5))) (S (ℓ (ballEdge 1)))
          (mb (ℓ (ballEdge 2)) (ℓ (ballEdge 1)) (ℓ (ballEdge 0)) (s (eF 0)))
          (mb (ℓ (ballEdge 4)) (ℓ (ballEdge 0)) (ℓ (ballEdge 3)) (s (eF 1)))
          (W (ℓ (ballEdge 2)) (ℓ (ballEdge 5)) (ℓ (ballEdge 4)) (s (eF 3)))
          (W (ℓ (ballEdge 5)) (ℓ (ballEdge 1)) (ℓ (ballEdge 3)) (s (eF 2))) *
        negWeight (scalarTraceForm k) (S (ℓ (ballEdge 3))) (S (ℓ (ballEdge 0))) (S (ℓ (ballEdge 4)))
          (S (ℓ (ballEdge 2))) (S (ℓ (ballEdge 5))) (S (ℓ (ballEdge 1)))
          (mb (ℓ (ballEdge 2)) (ℓ (ballEdge 5)) (ℓ (ballEdge 4)) (s (eF 3)))
          (mb (ℓ (ballEdge 5)) (ℓ (ballEdge 1)) (ℓ (ballEdge 3)) (s (eF 2)))
          (W (ℓ (ballEdge 2)) (ℓ (ballEdge 1)) (ℓ (ballEdge 0)) (s (eF 0)))
          (W (ℓ (ballEdge 4)) (ℓ (ballEdge 0)) (ℓ (ballEdge 3)) (s (eF 1))) := by
    intro s
    refine congrArg₂ (· * ·) ((if_pos hmem).trans ?_) ((if_neg hnot).trans ?_)
    · simp only [categoryModel, htr]
      exact (repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (hW _ _ _) (hW _ _ _) (hW' _ _ _)
        (hW' _ _ _) _ _ _).trans (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)
    · simp only [categoryModel, htr]
      exact (repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (hW _ _ _) (hW _ _ _) (hW' _ _ _)
        (hW' _ _ _) _ _ _).trans (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)
  refine ((Finset.sum_congr rfl fun s _ => hterm s).trans
    (sum_pi_four (κ := fun t => DiscClosure.State k ℓ t) eF fun a b c d =>
      posWeight (scalarTraceForm k) (S (ℓ (ballEdge 3))) (S (ℓ (ballEdge 0))) (S (ℓ (ballEdge 4)))
          (S (ℓ (ballEdge 2))) (S (ℓ (ballEdge 5))) (S (ℓ (ballEdge 1)))
          (mb (ℓ (ballEdge 2)) (ℓ (ballEdge 1)) (ℓ (ballEdge 0)) a) (mb (ℓ (ballEdge 4)) (ℓ (ballEdge 0)) (ℓ (ballEdge 3)) b)
          (W (ℓ (ballEdge 2)) (ℓ (ballEdge 5)) (ℓ (ballEdge 4)) d) (W (ℓ (ballEdge 5)) (ℓ (ballEdge 1)) (ℓ (ballEdge 3)) c) *
        negWeight (scalarTraceForm k) (S (ℓ (ballEdge 3))) (S (ℓ (ballEdge 0))) (S (ℓ (ballEdge 4)))
          (S (ℓ (ballEdge 2))) (S (ℓ (ballEdge 5))) (S (ℓ (ballEdge 1)))
          (mb (ℓ (ballEdge 2)) (ℓ (ballEdge 5)) (ℓ (ballEdge 4)) d) (mb (ℓ (ballEdge 5)) (ℓ (ballEdge 1)) (ℓ (ballEdge 3)) c)
          (W (ℓ (ballEdge 2)) (ℓ (ballEdge 1)) (ℓ (ballEdge 0)) a) (W (ℓ (ballEdge 4)) (ℓ (ballEdge 0)) (ℓ (ballEdge 3)) b))).trans ?_
  change _ = ∑ a, ∑ b, ∑ c, ∑ d, posWeight _ _ _ _ _ _ _ (B _ _ _ a) (B _ _ _ b) (B' _ _ _ d)
    (B' _ _ _ c) * negWeight _ _ _ _ _ _ _ (B _ _ _ d) (B _ _ _ c) (B' _ _ _ a) (B' _ _ _ b)
  symm
  have hz₁ : ∀ (a b c d e f : C) (δ : b ⟶ c ⊗ a) (α : d ⊗ c ⟶ e) (γ : e ⊗ a ⟶ f),
      posWeight (scalarTraceForm k) a b c d e f 0 δ α γ = 0 := by simp [posWeight]
  have hz₂ : ∀ (a b c d e f : C) (β : f ⟶ d ⊗ b) (α : d ⊗ c ⟶ e) (γ : e ⊗ a ⟶ f),
      posWeight (scalarTraceForm k) a b c d e f β 0 α γ = 0 := by simp [posWeight]
  have hz₃ : ∀ (a b c d e f : C) (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : d ⊗ c ⟶ e),
      posWeight (scalarTraceForm k) a b c d e f β δ α 0 = 0 := by simp [posWeight]
  have hz₄ : ∀ (a b c d e f : C) (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (γ : e ⊗ a ⟶ f),
      posWeight (scalarTraceForm k) a b c d e f β δ 0 γ = 0 := by simp [posWeight]
  refine (sum_extend (Fin.castLE_injective _) _ _ (fun x y => ∑ b, ∑ c, ∑ d,
    posWeight _ _ _ _ _ _ _ x (B _ _ _ b) (B' _ _ _ d) (B' _ _ _ c) *
      negWeight _ _ _ _ _ _ _ (B _ _ _ d) (B _ _ _ c) y (B' _ _ _ b)) (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_left (hz₁ _ _ _ _ _ _ _ _ _) _)).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  refine (sum_extend (Fin.castLE_injective _) _ _ (fun x y => ∑ c, ∑ d,
    posWeight _ _ _ _ _ _ _ _ x (B' _ _ _ d) (B' _ _ _ c) *
      negWeight _ _ _ _ _ _ _ (B _ _ _ d) (B _ _ _ c) _ y) (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_left (hz₂ _ _ _ _ _ _ _ _ _) _)).trans
    (Finset.sum_congr rfl fun b _ => ?_)
  refine (sum_extend (Fin.castLE_injective _) _ _ (fun x y => ∑ d,
    posWeight _ _ _ _ _ _ _ _ _ (B' _ _ _ d) y *
      negWeight _ _ _ _ _ _ _ (B _ _ _ d) x _ _) (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_left (hz₃ _ _ _ _ _ _ _ _ _) _)).trans
    (Finset.sum_congr rfl fun c _ => ?_)
  exact sum_extend (Fin.castLE_injective _) _ _ (fun x y =>
    posWeight _ _ _ _ _ _ _ _ _ y _ * negWeight _ _ _ _ _ _ _ x _ _ _) (mul_eq_zero_of_left (hz₄ _ _ _ _ _ _ _ _ _) _)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The coordinate of a vector of one labelling at another labelling vanishes. -/
theorem component_include_of_ne {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {ι : Type}
    {R : Set (Fin 3 → Fin p)} {u : ι → Fin p} {T : DiscClosure A R u} (Y : ι → Center C)
    {l l' : A.OrdEdge → SimpleClass C} (h : l' ≠ l)
    (y : StringNet.extendedLabelledStateSpace k T.toMap T.orientation T.base (T.colours Y)
      (fun e => (l e).out)) :
    DirectSum.component k (A.OrdEdge → SimpleClass C)
      (fun l => StringNet.extendedLabelledStateSpace k T.toMap T.orientation T.base (T.colours Y)
        fun e => (l e).out) l' (T.include_ k Y l y) = 0 := by
  classical
  exact DFinsupp.single_eq_of_ne h

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Over the boundary of the tetrahedron as first surface the factors are the same. -/
theorem cellWeight_ballTo
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (ℓ : ball.OrdEdge → SimpleClass C) :
    ballTo.cellWeight k r D ℓ = D.1⁻¹ ^ 4 * ∏ᶠ e, r.1 (ℓ e) := by
  classical
  have hx : ∀ x : Fin 4, x ∈ Set.range ballTo.source ∪ Set.range ballTo.target :=
    fun x => Or.inl ⟨x, rfl⟩
  have he : ∀ e : ball.OrdEdge, e ∈ Set.range ballTo.sourceEdge := fun e =>
    ⟨⟨e.1, e.2.1, ⟨Finset.insert_nonempty _ _, Finset.card_le_two.trans (by omega)⟩⟩,
      Subtype.ext rfl⟩
  rw [cellWeight_eq, finprod_congr fun e => if_pos (show e ∈ _ ∪ _ from Or.inl (he e)),
    Finset.filter_false_of_mem (fun x _ => not_not_intro (hx x)),
    Finset.filter_true_of_mem (fun x _ => hx x)]
  simp

/-- The vector of a state over the boundary of the tetrahedron. -/
noncomputable def ballVector (Y : Fin 0 → Center C) (ℓ : ball.OrdEdge → SimpleClass C)
    (s : ∀ t : ball.OrdTriangle, DiscClosure.State k ℓ t) :
    sphereSurface.space k Y :=
  sphereSurface.include_ k Y (ℓ ∘ ballFrom.targetEdge) (PiTensorProduct.tprod k fun f =>
    Sum.rec (fun t => sphereSurface.triangleStateVector k (ℓ ∘ ballFrom.targetEdge) t
      (s (RelativeComplex.mapTriangle ballFrom.target ballFrom.target_strictMono
        ballFrom.image_target_mem t))) (fun j => j.elim0) f)

/-- The family `modelDualBasis` takes the coordinates. -/
theorem tracePairing_modelDualBasis (a b c : {X : C // IsSimpleObject k X})
    (x : b.1 ⟶ a.1 ⊗ c.1) (j) :
    tracePairing (sphericalTrace k) b.1 (a.1 ⊗ c.1) x (modelDualBasis k a b c j) =
      (modelBasis k a b c).repr x j := by
  have hb := bijective_tracePairing_sphericalTrace k (a.1 ⊗ c.1) b.1
  have h : tracePairing (sphericalTrace k) (a.1 ⊗ c.1) b.1 (modelDualBasis k a b c j) x =
      (modelBasis k a b c).coord j x := by
    refine LinearMap.congr_fun ?_ x
    unfold modelDualBasis inverseOrZero
    rw [dif_pos hb]
    exact (LinearEquiv.ofBijective _ hb).apply_symm_apply _
  refine Eq.trans ?_ h
  simp only [tracePairing_apply]
  rw [sphericalTrace_eq_scalarTraceForm]
  exact scalarTraceForm_comp_comm k _ _


/-- With `TuraevViro.modelBasis` it forms a dual pair. -/
theorem isDualPair_modelDualBasis (a b c : {X : C // IsSimpleObject k X}) :
    IsDualPair (tracePairing (scalarTraceForm k) b.1 (a.1 ⊗ c.1)) (modelBasis k a b c)
      (modelDualBasis k a b c) := by
  obtain ⟨e, e', he⟩ := exists_isDualPair_scalarTraceForm k ‹IsFusion k C› b.1 (a.1 ⊗ c.1)
  obtain ⟨W, hW, hW'⟩ := he.exists_dual_of_basis (modelBasis k a b c)
  have hi : modelDualBasis k a b c = W := funext fun j => by
    refine (bijective_tracePairing_sphericalTrace k (a.1 ⊗ c.1) b.1).1 (LinearMap.ext fun x => ?_)
    have h1 := tracePairing_modelDualBasis k a b c x j
    have h2 := hW' x j
    rw [sphericalTrace_eq_scalarTraceForm] at h1 ⊢
    simp only [tracePairing_apply] at h1 h2 ⊢
    rw [scalarTraceForm_comp_comm k, scalarTraceForm_comp_comm k (W j) x]
    exact h1.trans h2.symm
  rwa [hi]

/-- **The 6j-symbol.**  The labelled ball out of the empty surface gives the vectors of the states
with the traces of the tetrahedral graph of their morphisms as coefficients. -/
theorem labelledMap_ballFrom_eq (Y : Fin 0 → Center C) (ℓ : ball.OrdEdge → SimpleClass C)
    [Fintype noVertex.OrdTriangle] [Fintype ball.OrdTriangle] [Fintype ball.OrdEdge]
    (a : ∀ f : noVertex.OrdTriangle ⊕ Fin 0, 𝟙_ C ⟶ StringNet.discWord (emptySurface.colours Y f)
      (StringNet.boundaryWord emptySurface.toMap emptySurface.orientation emptySurface.base.1
        (fun e => (ℓ (ballFrom.sourceEdge e)).out) f)) :
    sphereSurface.include_ k Y (ℓ ∘ ballFrom.targetEdge)
        (ballFrom.labelledMap k Y ℓ (PiTensorProduct.tprod k a)) =
      ∑ᶠ s : (∀ t : ball.OrdTriangle, DiscClosure.State k ℓ t),
        posWeight (scalarTraceForm k) (ℓ (ballEdge 3)).out (ℓ (ballEdge 0)).out
            (ℓ (ballEdge 4)).out (ℓ (ballEdge 2)).out (ℓ (ballEdge 5)).out (ℓ (ballEdge 1)).out
            (modelBasis k _ _ _ (s (ballFace 0))) (modelBasis k _ _ _ (s (ballFace 1)))
            (modelDualBasis k _ _ _ (s (ballFace 3))) (modelDualBasis k _ _ _ (s (ballFace 2))) •
          ballVector k Y ℓ s := by
  classical
  have : IsEmpty noVertex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have : Unique ball.OrdTetrahedron := ⟨⟨ballTet⟩, eq_ballTet⟩
  have htr : (sphericalTrace k : ∀ X : C, (X ⟶ X) →ₗ[k] k) = scalarTraceForm k :=
    sphericalTrace_eq_scalarTraceForm k
  have hW' : ∀ (a b c : {X : C // IsSimpleObject k X}) x j,
      tracePairing (scalarTraceForm k) b.1 (a.1 ⊗ c.1) x (modelDualBasis k a b c j) =
        (modelBasis k a b c).repr x j := fun a b c x j => by
    rw [← htr]
    exact tracePairing_modelDualBasis k a b c x j
  rw [finsum_eq_sum_of_fintype]
  unfold RelativeComplex.labelledMap
  refine (congrArg (sphereSurface.include_ k Y _) (finsum_apply (k := k) _ _)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_))
  refine (congrArg (sphereSurface.include_ k Y _) (LinearMap.smul_apply _ _ _)).trans
    (((sphereSurface.include_ k Y _).map_smul _ _).trans (congrArg₂ (· • ·) ?_ ?_))
  · have hmem : ballTet.toFun ∈ (ballOrientation (-1))ᶜ := by rw [toFun_ballTet]; decide +kernel
    refine (finprod_eq_single _ ballTet fun σ h => absurd (eq_ballTet σ) h).trans
      ((if_pos hmem).trans ?_)
    simp only [categoryModel, htr]
    exact (repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (isDualPair_modelDualBasis k _ _ _)
      (isDualPair_modelDualBasis k _ _ _) (hW' _ _ _) (hW' _ _ _) _ _ _).trans
        (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)
  · refine (congrArg (sphereSurface.include_ k Y _) ((stateMap_tprod k ballFrom Y ℓ s a).trans
      ((congrArg (fun c : k => c • _) (Fintype.prod_empty _)).trans (one_smul k _)))).trans ?_
    refine congrArg (fun x => sphereSurface.include_ k Y _ (PiTensorProduct.tprod k x))
      (funext fun f => ?_)
    rcases f with t | j
    · rfl
    · exact j.elim0

/-- **Value with a boundary.**  The ball from the empty surface to its boundary sphere followed by
the ball back, the two halves of a 3-sphere, multiplies by `(dim C)⁻¹`. -/
theorem map_ballTo_comp_ballFrom (Y : Fin 0 → Center C)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    ballTo.map k Y r' D ∘ₗ ballFrom.map k Y r' D =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ • LinearMap.id := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite ball.OrdEdge := Subtype.finite
  have : Finite ball.OrdTriangle := Subtype.finite
  have : IsEmpty noVertex.OrdEdge := ⟨fun t => t.1.1.elim0⟩
  have : IsEmpty noVertex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  have : Unique ball.OrdTetrahedron := ⟨⟨ballTet⟩, eq_ballTet⟩
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype ball.OrdEdge := Fintype.ofFinite _
  let _ : Fintype ball.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype noVertex.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  let _ : Fintype sphere.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  let K := PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out
  refine @DirectSum.linearMap_ext _ _ _ _ _ _ (fun a b => Classical.propDecidable _) _ _ _ _ _
    fun l => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  show ballTo.map k Y r' D (ballFrom.map k Y r' D
      (emptySurface.include_ k Y l (PiTensorProduct.tprod k a))) =
    K⁻¹ • emptySurface.include_ k Y l (PiTensorProduct.tprod k a)
  -- the ball from the empty surface: the vectors of the states
  have hfrom : ballFrom.map k Y r' D (emptySurface.include_ k Y l (PiTensorProduct.tprod k a)) =
      ∑ ℓ : ball.OrdEdge → SimpleClass C, ballFrom.cellWeight k ⟨r'.1, r'.2.1⟩ D ℓ •
        ∑ s : (∀ t, DiscClosure.State k ℓ t), ballWeight k (-1) ℓ s • ballVector k Y ℓ s := by
    erw [map_include]
    refine Finset.sum_congr rfl fun ℓ _ => congrArg (_ • ·) ?_
    obtain rfl : l = ℓ ∘ ballFrom.sourceEdge := Subsingleton.elim _ _
    refine (congrArg (fun y => sphereSurface.include_ k Y (ℓ ∘ ballFrom.targetEdge)
      (ballFrom.labelledMap k Y ℓ y)) (component_include k Y _ _)).trans ?_
    unfold RelativeComplex.labelledMap
    refine (congrArg (sphereSurface.include_ k Y _) (finsum_apply (k := k) _ _)).trans
      ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_))
    refine (congrArg (sphereSurface.include_ k Y _) (LinearMap.smul_apply _ _ _)).trans
      (((sphereSurface.include_ k Y _).map_smul _ _).trans (congrArg₂ (· • ·) ?_ ?_))
    · exact (finprod_eq_single _ ballTet fun σ h => absurd (eq_ballTet σ) h).trans rfl
    · refine (congrArg (sphereSurface.include_ k Y _) ((stateMap_tprod k ballFrom Y ℓ s a).trans
        ((congrArg (fun c : k => c • _) (Fintype.prod_empty _)).trans (one_smul k _)))).trans ?_
      refine congrArg (fun x => sphereSurface.include_ k Y _ (PiTensorProduct.tprod k x))
        (funext fun f => ?_)
      rcases f with t | j
      · rfl
      · exact j.elim0
  -- the ball back: the coordinates of those vectors
  have hto : ∀ (ℓ : ball.OrdEdge → SimpleClass C) (s : ∀ t, DiscClosure.State k ℓ t),
      ballTo.map k Y r' D (ballVector k Y ℓ s) =
        (ballTo.cellWeight k ⟨r'.1, r'.2.1⟩ D ℓ * ballWeight k 1 ℓ s) •
          emptySurface.include_ k Y l (PiTensorProduct.tprod k a) := by
    intro ℓ s
    unfold ballVector
    erw [map_include]
    rw [Finset.sum_eq_single ℓ]
    · refine (congrArg (fun y => ballTo.cellWeight k ⟨r'.1, r'.2.1⟩ D ℓ •
        emptySurface.include_ k Y (ℓ ∘ ballTo.targetEdge) (ballTo.labelledMap k Y ℓ y))
          (component_include k Y (ℓ ∘ ballTo.sourceEdge) _)).trans ?_
      rw [← smul_smul]
      refine congrArg (_ • ·) ?_
      unfold RelativeComplex.labelledMap
      refine (congrArg (emptySurface.include_ k Y _) (finsum_apply (k := k) _ _)).trans
        ((map_sum _ _ _).trans ?_)
      rw [Finset.sum_eq_single s]
      · refine (congrArg (emptySurface.include_ k Y _) (LinearMap.smul_apply _ _ _)).trans
          (((emptySurface.include_ k Y _).map_smul _ _).trans (congrArg₂ (· • ·)
            ((finprod_eq_single _ ballTet fun σ h => absurd (eq_ballTet σ) h).trans rfl) ?_))
        refine (congrArg (emptySurface.include_ k Y _) ((stateMap_tprod k ballTo Y ℓ s _).trans
          ?_)).trans (?_ : emptySurface.include_ k Y (ℓ ∘ ballTo.targetEdge)
            (PiTensorProduct.tprod k fun f => isEmptyElim f) = _)
        · rw [Finset.prod_eq_one fun t _ => ?_, one_smul]
          · exact congrArg _ (funext fun f => isEmptyElim f)
          · exact (congrFun (StateVectorSanity.triangleCoordinates_triangleVector k sphereSurface
              (ℓ ∘ ballTo.sourceEdge) t _) _).trans (Pi.single_eq_same _ _)
        · obtain rfl : l = ℓ ∘ ballTo.targetEdge := Subsingleton.elim _ _
          rw [show a = fun f => isEmptyElim f from funext fun f => isEmptyElim f]
      · intro s' _ hs
        obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hs
        refine (congrArg (emptySurface.include_ k Y _) ((LinearMap.smul_apply _ _ _).trans
          (congrArg (_ • ·) ((stateMap_tprod k ballTo Y ℓ s' _).trans ?_)))).trans
          (by rw [smul_zero, map_zero])
        obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t₀
        have hA : ({x, y, z} : Finset (Fin 4)) ∈ sphere.faces :=
          ⟨Finset.insert_nonempty _ _, Finset.card_le_three⟩
        refine smul_eq_zero_of_left (Finset.prod_eq_zero (i := (⟨(x, y, z), hxy, hyz, hA⟩ :
          sphere.OrdTriangle)) ?hm ?hz) _
        case hm => exact @Fintype.complete _ (_) _
        exact (congrFun (StateVectorSanity.triangleCoordinates_triangleVector k sphereSurface
          (ℓ ∘ ballTo.sourceEdge) _ _) _).trans (Pi.single_eq_of_ne ht₀ _)
      · exact fun h => absurd (Finset.mem_univ s) h
    · intro ℓ' _ hne
      have hne' : ℓ' ∘ ballTo.sourceEdge ≠ ℓ ∘ ballFrom.targetEdge := fun h => hne (funext fun e => by
        obtain ⟨x, rfl⟩ : e ∈ Set.range ballTo.sourceEdge :=
          ⟨⟨e.1, e.2.1, ⟨Finset.insert_nonempty _ _, Finset.card_le_two.trans (by omega)⟩⟩,
            Subtype.ext rfl⟩
        exact congrFun h x)
      erw [component_include_of_ne k Y hne']
      rw [map_zero, map_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ ℓ) h
  rw [hfrom, map_sum]
  simp only [map_smul, map_sum, hto, smul_smul, ← Finset.sum_smul]
  congr 1
  have hr : ∀ i, r'.1 i * r'.1 i = PivotalCategoryB.scalarDim k i.out := fun i => by
    have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
      (inferInstance : IsFusion k C).unit_end
    refine hunit.1 ?_
    rw [← pow_two, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (r'.2.1 i).trans (TensorCat.endScalar_smul_id_eq hunit _).symm
  have hterm : ∀ ℓ : ball.OrdEdge → SimpleClass C,
      ballFrom.cellWeight k ⟨r'.1, r'.2.1⟩ D ℓ * ∑ s, ballWeight k (-1) ℓ s *
          (ballTo.cellWeight k ⟨r'.1, r'.2.1⟩ D ℓ * ballWeight k 1 ℓ s) =
        K⁻¹ ^ 4 * ((∏ e, PivotalCategoryB.scalarDim k (ℓ e).out) *
          ∑ s, ballWeight k (-1) ℓ s * ballWeight k 1 ℓ s) := by
    intro ℓ
    rw [cellWeight_ballFrom, cellWeight_ballTo, finprod_eq_prod_of_fintype,
      ← Finset.prod_congr rfl fun e _ => hr (ℓ e), Finset.prod_mul_distrib, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show K = D.1 ^ 2 from D.2.symm, inv_pow D.1 4, inv_pow (D.1 ^ 2), ← pow_mul]
    field_simp
  rw [Finset.sum_congr rfl fun ℓ _ => hterm ℓ, ← Finset.mul_sum, sum_ballWeight_mul k]
  change K⁻¹ ^ 4 * K ^ 3 = K⁻¹
  have hK : K ≠ 0 := hdim
  field_simp

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The state space of the empty surface is a line. -/
theorem finrank_space_empty (Y : Fin 0 → Center C) :
    Module.finrank k (emptySurface.space k Y) = 1 := by
  classical
  have : IsEmpty noVertex.OrdEdge := ⟨fun t => t.1.1.elim0⟩
  have : IsEmpty noVertex.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  let _ : Unique (noVertex.OrdEdge → SimpleClass C) := Pi.uniqueOfIsEmpty _
  have hb : Function.Bijective (DirectSum.component k (noVertex.OrdEdge → SimpleClass C)
      (fun l => StringNet.extendedLabelledStateSpace k emptySurface.toMap emptySurface.orientation
        emptySurface.base (emptySurface.colours Y) fun e => (l e).out) default) :=
    ⟨fun a b h => DirectSum.ext_component k fun i => Unique.eq_default i ▸ h,
      fun y => ⟨emptySurface.include_ k Y default y, component_include k Y _ _⟩⟩
  refine (LinearEquiv.ofBijective _ hb).finrank_eq.trans ?_
  exact (PiTensorProduct.isEmptyEquiv _).finrank_eq.trans (Module.finrank_self k)

/-- **The space of the 2-sphere is a line.**  The ball back followed by the ball from the empty
surface, times `dim C`, is a projector on the state space of the boundary of the tetrahedron
whose image is a line. -/
theorem map_sphere_projector (Y : Fin 0 → Center C)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    let P := PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) •
      (ballFrom.map k Y r' D ∘ₗ ballTo.map k Y r' D)
    P ∘ₗ P = P ∧ Module.finrank k (LinearMap.range P) = 1 := by
  intro P
  set F := ballFrom.map k Y r' D with hF
  set T := ballTo.map k Y r' D with hT
  set c := PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out with hc
  have h : T ∘ₗ F = c⁻¹ • LinearMap.id := map_ballTo_comp_ballFrom k r' D Y hdim
  have hx : ∀ x, T (F x) = c⁻¹ • x := fun x => LinearMap.congr_fun h x
  refine ⟨LinearMap.ext fun x => ?_, ?_⟩
  · show c • F (T (c • F (T x))) = c • F (T x)
    simp only [map_smul, hx, smul_smul]
    congr 1
    field_simp
  · have hr : LinearMap.range P = LinearMap.range F := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨c • T x, by rw [map_smul]; rfl⟩
      · rintro _ ⟨x, rfl⟩
        refine ⟨F x, ?_⟩
        show c • F (T (F x)) = F x
        rw [hx, map_smul, smul_smul, mul_inv_cancel₀ hdim, one_smul]
    have hinj : Function.Injective F := fun a b hab => by
      have h2 := congrArg T hab
      rw [hx, hx] at h2
      exact smul_right_injective _ (inv_ne_zero hdim) h2
    rw [hr, LinearMap.finrank_range_of_inj hinj]
    exact finrank_space_empty k Y

end Sums

end TuraevViro.RelativeComplexSanity
