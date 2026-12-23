/-
Tests for geometric symplectic bases.
-/
import Canon.Lemmas.Links2.Heegaard.CircleEmbeddings
import Canon.Lemmas.Links2.Surface.PairedCurves
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Lemmas.Surface.PairedCurves.Standard
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeGenus
import Canon.Published2.GeometricSymplecticBasis
import Canon.Published2.Heegaard.DualCurves.Sanity

/-!
# Tests for geometric symplectic bases

* The standard surface of every genus has a geometric symplectic basis; on the torus the meridian
  and the longitude are one.
* The number of pairs is the genus; in particular no curves at all are none on the torus.
* Two meridians and two longitudes paired crosswise are no symplectic system, although they are
  geometrically dual.
* The algebraic intersection numbers are those of a symplectic basis, up to signs.
* The two halves of the system can be exchanged.
-/

namespace Published2.GeometricSymplecticBasisSanity

open scoped Manifold ContDiff
open Set Module

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ι : Type*} {α β : ι → Circle → S}

/-- Property. The two systems play the same role. -/
theorem isSymplecticSystem_comm : IsSymplecticSystem J α β ↔ IsSymplecticSystem J β α := by
  constructor <;> exact fun h =>
    ⟨Heegaard.DualCurvesSanity.isGeometricallyDual_comm.1 h.toIsGeometricallyDual,
      fun _ _ hij => (h.disjoint_pairs hij).symm⟩

/-- Property. Two curves of one system have the algebraic intersection number zero, as in a
symplectic basis; curves of different systems have the number `1` or `-1` if they belong to one pair
and zero otherwise. -/
theorem intersectionNumber [FiniteDimensional ℝ E] [IsManifold J 1 S] [DecidableEq ι]
    (hE : finrank ℝ E = 2) (o : Manifold.Orientation J S) (h : IsSymplecticSystem J α β)
    (i j : ι) :
    |Manifold.intersectionNumber Surface.circleOrientation Surface.circleOrientation o
        (α i) (β j)| = (if i = j then 1 else 0) ∧
      (i ≠ j → Manifold.intersectionNumber Surface.circleOrientation Surface.circleOrientation o
        (α i) (α j) = 0 ∧
        Manifold.intersectionNumber Surface.circleOrientation Surface.circleOrientation o
        (β i) (β j) = 0) :=
  ⟨Heegaard.DualCurvesSanity.abs_intersectionNumber hE o h.toIsGeometricallyDual i j, fun hij =>
    ⟨Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _ fun a b hab =>
      Set.disjoint_left.1 (h.disjoint_pairs hij).1 (mem_range_self a) ⟨b, hab.symm⟩,
    Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _ fun a b hab =>
      Set.disjoint_left.1 (h.disjoint_pairs hij).2 (mem_range_self a) ⟨b, hab.symm⟩⟩⟩

/-- Property. There are as many pairs of curves as the surface has handles. -/
theorem eq_genus {g g' n p : ℕ} {α β : Fin g → Circle → S} (h : IsGeometricSymplecticBasis J α β)
    (hS : Surface.IsOfType S g' n p) : g = g' := by
  obtain ⟨_, -, h⟩ := h.isOfType
  exact h.genus_unique hS

end General

/-- Example. The standard closed surface of every genus has a geometric symplectic basis. -/
theorem exists_standard (g : ℕ) :
    ∃ α β : Fin g → Circle → Surface.standard g, IsGeometricSymplecticBasis (𝓡 2) α β :=
  ⟨_, _, (SymplecticSystem.isPairedCurves_iff (by simp) fun _ _ =>
    BoundarylessManifold.isInteriorPoint).1 (Surface.isPairedCurves_standardPairs g), 0,
    zero_le_one, Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩

/-- Example. The meridian and the longitude of the torus. -/
theorem isGeometricSymplecticBasis_torus :
    IsGeometricSymplecticBasis ((𝓡 1).prod (𝓡 1))
      (fun (_ : Fin 1) (z : Circle) => (z, (1 : Circle))) (fun _ z => ((1 : Circle), z)) :=
  ⟨⟨Heegaard.DualCurvesSanity.isGeometricallyDual_torus,
    fun i j h => absurd (Subsingleton.elim i j) h⟩,
    0, zero_le_one, Surface.isOfType_torus⟩

/-- Non-example. The system without curves is no geometric symplectic basis of the torus. -/
theorem not_isGeometricSymplecticBasis_empty (α β : Fin 0 → Circle → Circle × Circle) :
    IsSymplecticSystem ((𝓡 1).prod (𝓡 1)) α β ∧
      ¬ IsGeometricSymplecticBasis ((𝓡 1).prod (𝓡 1)) α β :=
  ⟨⟨⟨nofun, nofun, nofun, nofun, nofun⟩, nofun⟩,
    fun h => zero_ne_one (eq_genus h Surface.isOfType_torus)⟩

/-- The meridian over `1` and the longitude over `-1` of the torus. -/
noncomputable def crossed (i : Bool) (z : Circle) : Circle × Circle :=
  if i then (-1, z) else (z, 1)

/-- Their partners, the longitude over `1` and the meridian over `-1`. -/
noncomputable def crossed' (i : Bool) (z : Circle) : Circle × Circle :=
  if i then (z, -1) else (1, z)

/-- Non-example. Two meridians and two longitudes of the torus, each meridian paired with the
longitude that is not its neighbour, are geometrically dual; but the first curves of the two pairs
meet. -/
theorem not_isSymplecticSystem_crossed :
    Heegaard.IsGeometricallyDual ((𝓡 1).prod (𝓡 1)) crossed crossed' ∧
      ¬ IsSymplecticSystem ((𝓡 1).prod (𝓡 1)) crossed crossed' := by
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at h1
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩, fun h => ?_⟩
  · cases i
    exacts [Torus.isSmoothEmbedding_prodMk_const 1, Heegaard.isSmoothEmbedding_longitude (-1)]
  · cases i
    exacts [Heegaard.isSmoothEmbedding_longitude 1, Torus.isSmoothEmbedding_prodMk_const (-1)]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    cases i <;> cases j
    exacts [hij rfl, hne (congrArg Prod.snd hw), hne (congrArg Prod.fst hw).symm, hij rfl]
  · cases i
    · refine ⟨(1, 1), ⟨⟨1, rfl⟩, 1, rfl⟩, ?_⟩
      rintro _ ⟨⟨z, rfl⟩, w, hw⟩
      exact Prod.ext (congrArg Prod.fst hw).symm rfl
    · refine ⟨(-1, -1), ⟨⟨-1, rfl⟩, -1, rfl⟩, ?_⟩
      rintro _ ⟨⟨z, rfl⟩, w, hw⟩
      exact Prod.ext rfl (congrArg Prod.snd hw).symm
  · cases i
    exacts [Surface.transverse_horizontal_vertical 1 1,
      Surface.transverse_vertical_horizontal (-1) (-1)]
  · exact Set.disjoint_left.1 (h.disjoint_pairs Bool.false_ne_true).1 ⟨-1, rfl⟩ ⟨1, rfl⟩

end Published2.GeometricSymplecticBasisSanity
