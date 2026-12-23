/-
Tests for non-trivial cables of knots in the 3-sphere.
-/
import Canon.Published3.Knot.NontrivialCable
import Canon.Published3.Knot.SatelliteConstruction.Sanity

/-!
# Tests for non-trivial cables

* A non-trivial `(p, q)`-cable is an iterated cable, `Knot.IsIteratedCable`, with one cabling.
* Every knot has a non-trivial `(p, q)`-cable exactly when `p` and `q` are coprime and `|q| > 1`.
* Examples: the trefoil `T(3, 2)` is a non-trivial cable of the unknot; every non-trivial cable of a
  non-trivial knot is a satellite knot.
* Non-examples: a knot is a `(p, 1)`-cable of itself but not a non-trivial one; a meridian of a
  knot, a `(1, 0)`-cable, is not a non-trivial cable.
* The relation is invariant under isotopy of both knots, and reversing the cable changes the signs
  of `p` and `q`.
-/

namespace Published3

open Knot Metric
open scoped Manifold

variable {K K' C C' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}

/-- Link. A non-trivial `(p, q)`-cable is an iterated cable with the single pair `(p, q)` of cabling
parameters. -/
theorem isNontrivialCable_iff_isIteratedCable :
    IsNontrivialCable p q K C ↔ IsIteratedCable [(p, q)] K C := by
  constructor
  · rintro ⟨h, hq⟩
    exact ⟨List.cons_ne_nil _ _, fun a ha => by rwa [List.mem_singleton.1 ha], C, h, rfl⟩
  · rintro ⟨-, hq, J, h, rfl⟩
    exact ⟨h, hq (p, q) (List.mem_singleton_self _)⟩

/-- Property. A knot has a non-trivial `(p, q)`-cable exactly when `p` and `q` are coprime and `q`
is at least two in absolute value. -/
theorem exists_isNontrivialCable_iff (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (p q : ℤ) : (∃ C, IsNontrivialCable p q K C) ↔ IsCoprime p q ∧ 2 ≤ |q| := by
  rw [← exists_isCable_iff K p q]
  exact ⟨fun ⟨C, h, hq⟩ => ⟨⟨C, h⟩, hq⟩, fun ⟨⟨C, h⟩, hq⟩ => ⟨C, h, hq⟩⟩

/-- Example. The trefoil, the torus knot `T(3, 2)`, is a non-trivial cable of the unknot: it runs
twice along the unknot and turns three times around it. -/
theorem isNontrivialCable_unknot_trefoil :
    IsNontrivialCable 3 2 unknot.toSphere (torusKnot 3 2 (by decide)) :=
  ⟨isCable_unknot_torusKnot 3 2 (by decide), by norm_num⟩

/-- Non-example. A knot is a `(p, 1)`-cable of itself, but it is not a non-trivial one. -/
theorem isCable_and_not_isNontrivialCable_one
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p : ℤ) :
    IsCable p 1 K K ∧ ¬ IsNontrivialCable p 1 K K :=
  ⟨isCable_one K p, fun h => by simpa using h.2⟩

/-- Non-example. No knot is a non-trivial `(1, 0)`-cable: the `(1, 0)`-cables are meridians. -/
theorem not_isNontrivialCable_one_zero : ¬ IsNontrivialCable 1 0 K C := fun h => by
  simpa using h.2

/-- Property. A knot isotopic to a non-trivial cable is a non-trivial cable of every knot isotopic
to the companion. -/
theorem IsNontrivialCable.of_isotopic (h : IsNontrivialCable p q K C) (hK : K.IsotopicB K')
    (hC : C'.IsotopicB C) : IsNontrivialCable p q K' C' :=
  ⟨(h.1.of_isotopic hC).of_isotopic_companion hK, h.2⟩

/-- Property. Reversing a non-trivial `(p, q)`-cable gives a non-trivial `(-p, -q)`-cable. -/
theorem IsNontrivialCable.neg_neg (h : IsNontrivialCable p q K C) :
    IsNontrivialCable (-p) (-q) K C.reverse :=
  ⟨h.1.neg_neg, by rw [abs_neg]; exact h.2⟩

/-- Property (satellites). A non-trivial cable of a non-trivial knot is a satellite knot. -/
theorem IsNontrivialCable.isSatellite (h : IsNontrivialCable p q K C) (hK : IsKnotted K.carrier) :
    IsSatellite C.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hpq := h.1.isCoprime
  obtain ⟨⟨T, -, -, c, hc, hiso⟩, hq⟩ := h
  have hs := isSatelliteOf_cablePattern_of_isTorusCurve hc
  have htame : IsTame c.carrier := by
    obtain ⟨T', -⟩ :=
      Tube.exists_isZeroFramed_preservesOrientation_sphere c isOpen_univ (Set.subset_univ _)
    have h1 := isTame_range_of_tube T' 0
    have h2 : c.carrier = Set.range (c 0) := iSup_unique _
    rwa [h2]
  exact (isSatellite_iff_exists_isSatelliteOf.2
    ⟨htame, _, _, (isPattern_cablePattern_iff hpq).2 hq, hK, hs⟩).of_ambientIsotopic
    hiso.symm.ambientIsotopic_carrier_sphere

end Published3
