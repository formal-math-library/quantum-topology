/-
Tests for isotopy classes of simple closed curves and their intersection numbers.
-/
import Canon.Surface.CurveClass
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.IntersectionLift
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionValues

/-!
# Tests for `Surface.CurveClass` and `Surface.CurveClass.intersection`

Classes: two curves have the same class exactly when an isotopy with compact support carries one
onto the other, on a compact space exactly when they are ambient isotopic; all meridians of the
torus have one class, the longitudes another, and the boundary circles of the two holes of the
surface of genus two have different classes.  A point is no curve and has no class.

A class determines the class of the curve as a multicurve.

Intersection numbers: the least number of common points of representatives; symmetric, invariant
under homeomorphisms, zero for disjoint curves, `|p s - q r|` for the classes of coprime slopes
of the torus, and one for a hole and a section crossing it on the surface of genus two.
-/

namespace Surface

open Topology Set
open CurveSystem (isSimpleClosedCurve_torus_snd_eq isSimpleClosedCurve_torus_fst_eq
  ambientIsotopic_torus_snd_eq not_ambientIsotopic_torus_snd_eq_fst_eq)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Classes -/

/-- Two curves have the same class exactly when they are isotopic with compact support. -/
theorem curveClass_mk_eq_mk_iff {C D : Set X} (hC : IsSimpleClosedCurve C)
    (hD : IsSimpleClosedCurve D) :
    CurveClass.mk C hC = CurveClass.mk D hD ↔ IsotopicWithCompactSupport C D :=
  @Quotient.eq _ (curveSetoid X) ⟨C, hC⟩ ⟨D, hD⟩

/-- On a compact space the classes are those of ambient isotopy. -/
theorem curveClass_mk_eq_mk_iff_ambientIsotopic [CompactSpace X] {C D : Set X}
    (hC : IsSimpleClosedCurve C) (hD : IsSimpleClosedCurve D) :
    CurveClass.mk C hC = CurveClass.mk D hD ↔ Knot.AmbientIsotopic C D :=
  (curveClass_mk_eq_mk_iff hC hD).trans IsotopicWithCompactSupport.iff_ambientIsotopic

/-- Link with `Surface.MulticurveClass`: curves of one class are isotopic through embeddings, so
essential ones have the same class as multicurves. -/
theorem multicurveClass_eq_of_curveClass_eq {C D : Set X} (hC : IsSimpleClosedCurve C)
    (hD : IsSimpleClosedCurve D) (hC' : IsMulticurve C) (hD' : IsMulticurve D)
    (h : CurveClass.mk C hC = CurveClass.mk D hD) :
    IsotopicB C D ∧ MulticurveClass.mk C hC' = MulticurveClass.mk D hD' :=
  have hCD : IsotopicB C D :=
    IsotopicB.of_ambientIsotopic ((curveClass_mk_eq_mk_iff hC hD).1 h).ambientIsotopic
  ⟨hCD, Quot.sound hCD⟩

/-- Every class is the class of a simple closed curve. -/
theorem curveClass_exists_mk (a : CurveClass X) : ∃ C hC, CurveClass.mk C hC = a :=
  Quotient.inductionOn a fun C => ⟨C.1, C.2, rfl⟩

/-- Example: all meridians of the torus have the same class. -/
theorem curveClass_torus_meridians (s s' : Circle) :
    CurveClass.mk _ (isSimpleClosedCurve_torus_snd_eq s) =
      CurveClass.mk _ (isSimpleClosedCurve_torus_snd_eq s') :=
  (curveClass_mk_eq_mk_iff_ambientIsotopic _ _).2 (ambientIsotopic_torus_snd_eq s s')

/-- Non-example: a meridian and a longitude of the torus have different classes. -/
theorem curveClass_torus_meridian_ne_longitude (s s' : Circle) :
    CurveClass.mk _ (isSimpleClosedCurve_torus_snd_eq s) ≠
      CurveClass.mk _ (isSimpleClosedCurve_torus_fst_eq s') := fun h =>
  not_ambientIsotopic_torus_snd_eq_fst_eq s s'
    ((curveClass_mk_eq_mk_iff_ambientIsotopic _ _).1 h)

/-- On the surface of genus two the boundary circles of the holes have different classes. -/
theorem curveClass_genusTwo_holes_ne :
    CurveClass.mk _ (GenusTwo.isSimpleClosedCurve_range_holeLoop 0) ≠
      CurveClass.mk _ (GenusTwo.isSimpleClosedCurve_range_holeLoop 1) := fun h =>
  GenusTwo.not_ambientIsotopic_range_holeLoop (by decide)
    (((curveClass_mk_eq_mk_iff _ _).1 h).ambientIsotopic)

/-- Non-example: a point of the torus is no simple closed curve, so it has no class. -/
theorem not_isSimpleClosedCurve_torus_point (x : Circle × Circle) :
    ¬ IsSimpleClosedCurve ({x} : Set (Circle × Circle)) := by
  rintro ⟨γ, hγ, h⟩
  have h1 : γ 1 = γ (-1) := by
    have a : γ 1 ∈ range γ := mem_range_self _
    have b : γ (-1) ∈ range γ := mem_range_self _
    rw [h, mem_singleton_iff] at a b
    rw [a, b]
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) (hγ.injective h1)
  norm_num at h2

/-! ### Intersection numbers -/

/-- The intersection number of classes is that of their curves. -/
theorem curveClass_intersection_mk {C D : Set X} (hC : IsSimpleClosedCurve C)
    (hD : IsSimpleClosedCurve D) :
    (CurveClass.mk C hC).intersection (CurveClass.mk D hD) = geometricIntersection C D :=
  rfl

/-- It is at most the number of common points of any two representatives. -/
theorem curveClass_intersection_le {a b : CurveClass X} {C D : Set X} (hC : IsSimpleClosedCurve C)
    (hD : IsSimpleClosedCurve D) (ha : CurveClass.mk C hC = a) (hb : CurveClass.mk D hD = b) :
    a.intersection b ≤ (C ∩ D).encard := by
  subst ha hb
  exact geometricIntersection_le_encard_inter_self C D

/-- It is attained by representatives. -/
theorem curveClass_exists_intersection_eq (a b : CurveClass X) :
    ∃ (C D : Set X) (hC : IsSimpleClosedCurve C) (hD : IsSimpleClosedCurve D),
      CurveClass.mk C hC = a ∧ CurveClass.mk D hD = b ∧ (C ∩ D).encard = a.intersection b := by
  obtain ⟨C, hC, rfl⟩ := curveClass_exists_mk a
  obtain ⟨D, hD, rfl⟩ := curveClass_exists_mk b
  obtain ⟨D', hD', he⟩ := exists_isotopic_encard_inter_eq C D
  obtain ⟨k, -, -, -, hk⟩ := id hD'
  have hD'' : IsSimpleClosedCurve D' := hk ▸ hD.image (k 1).isEmbedding
  exact ⟨C, D', hC, hD'', rfl, ((curveClass_mk_eq_mk_iff hD hD'').2 hD').symm, he⟩

/-- It is symmetric. -/
theorem curveClass_intersection_comm (a b : CurveClass X) :
    a.intersection b = b.intersection a := by
  obtain ⟨C, hC, rfl⟩ := curveClass_exists_mk a
  obtain ⟨D, hD, rfl⟩ := curveClass_exists_mk b
  exact geometricIntersection_comm C D

/-- It is invariant under homeomorphisms. -/
theorem curveClass_intersection_map (h : X ≃ₜ Y) (a b : CurveClass X) :
    (CurveClass.map h a).intersection (CurveClass.map h b) = a.intersection b := by
  obtain ⟨C, hC, rfl⟩ := curveClass_exists_mk a
  obtain ⟨D, hD, rfl⟩ := curveClass_exists_mk b
  exact geometricIntersection_image h C D

/-- Disjoint curves have intersection number zero. -/
theorem curveClass_intersection_eq_zero_of_disjoint {C D : Set X} (hC : IsSimpleClosedCurve C)
    (hD : IsSimpleClosedCurve D) (h : Disjoint C D) :
    (CurveClass.mk C hC).intersection (CurveClass.mk D hD) = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self h

/-- Value: a meridian of the torus has intersection number zero with itself, although the curve
has infinitely many points. -/
theorem curveClass_intersection_torus_meridian_self :
    (CurveClass.mk _ (isSimpleClosedCurve_torus_snd_eq 1)).intersection
      (CurveClass.mk _ (isSimpleClosedCurve_torus_snd_eq 1)) = 0 :=
  geometricIntersection_torus_meridian_self

/-- Value: a meridian and a longitude of the torus have intersection number one. -/
theorem curveClass_intersection_torus_meridian_longitude :
    (CurveClass.mk _ (isSimpleClosedCurve_torus_snd_eq 1)).intersection
      (CurveClass.mk _ (isSimpleClosedCurve_torus_fst_eq 1)) = 1 :=
  geometricIntersection_torus_meridian_longitude

/-- The class of the curve of slope `(p, q)` of the torus. -/
noncomputable def slopeClass {p q : ℤ} (h : IsCoprime p q) : CurveClass (Circle × Circle) :=
  CurveClass.mk (range fun z : Circle => (z ^ p, z ^ q))
    ⟨_, Torus.isEmbedding_slopeMap h, rfl⟩

/-- Values on the torus: `|p s - q r|` for the classes of the slopes `(p, q)` and `(r, s)`. -/
theorem curveClass_intersection_slope {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    (slopeClass hpq).intersection (slopeClass hrs) = (p * s - q * r).natAbs :=
  geometricIntersection_torus_slope hpq hrs

/-- The meridian and the slope `(1, 2)` have intersection number two. -/
theorem curveClass_intersection_slope_two :
    (slopeClass (p := 1) (q := 0) isCoprime_one_left).intersection
      (slopeClass (p := 1) (q := 2) isCoprime_one_left) = 2 := by
  rw [curveClass_intersection_slope]
  rfl

/-- The left section of the plane `y = 0` of the surface of genus two is a simple closed curve. -/
theorem isSimpleClosedCurve_leftSection :
    IsSimpleClosedCurve (GenusTwo.axisSection (-1) (-2 / 3)) := by
  have h := GenusTwo.isSimpleClosedCurve_axisSection (m := -5 / 6) (h := 1 / 6) (by norm_num)
    (R := fun x => (1 - x) * (2 / 3 - x) * (1 / 3 - x) * (-(x + 1 / 3))) (by fun_prop)
    (fun x h1 h2 => by
      have : 0 < 1 - x := by linarith
      have : 0 < 2 / 3 - x := by linarith
      have : 0 < 1 / 3 - x := by linarith
      have : 0 < -(x + 1 / 3) := by linarith
      positivity)
    (fun x => by simp only [GenusTwo.prof]; ring)
  norm_num at h ⊢
  exact h

/-- Value on the surface of genus two: the left hole and the left section of the plane `y = 0`
have intersection number one. -/
theorem curveClass_intersection_genusTwo :
    (CurveClass.mk _ (GenusTwo.isSimpleClosedCurve_range_holeLoop 0)).intersection
      (CurveClass.mk _ isSimpleClosedCurve_leftSection) = 1 :=
  GenusTwo.geometricIntersection_holeLoop_axisSection

end Surface
