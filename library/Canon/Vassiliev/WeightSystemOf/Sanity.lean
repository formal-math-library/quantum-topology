import Canon.Vassiliev.WeightSystemOf
import Canon.Lemmas.Vassiliev.ChordResolutionMap
import Canon.ChordDiagram.WeightFunctional
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Vassiliev.Universal
import Canon.Lemmas.Vassiliev.SymbolConst
import Canon.Lemmas.MelvinMorton.ConwayCoefficientSymbol
import Canon.Lemmas.Kontsevich.Universal
import Canon.Lemmas.Kontsevich.Invariance.Final

/-!
# Tests for the weight system of a Vassiliev invariant

* The induced map `v̄`: it takes at the class in `F_d / F_{d + 1}` of an element of `F_d` the
  value of the linear extension of `v`; at the class of a singular knot with `d` double points
  the alternating sum of `v` over a positive resolution; at the class of a knot modulo `F_1` the
  value of `v`; and it is additive in `v`.
* The setting of the source: the free modules on the isotopy classes of knots of `ℝ³` and of the
  3-sphere are identified, term by term of the Vassiliev filtration.
* Values, existence and uniqueness: the weight system of `v` takes at the class of every chord
  diagram with `d` chords the value of the symbol of `v`, and it is the only linear functional
  with these values; on every singular knot with `d` double points the extension of `v`, the
  alternating sum over a positive resolution, is the value of the weight system at the class of
  the chord diagram of the singular knot.
* Link with the symbol as a function on chord diagrams and with the unframed weight systems: the
  weight system of `v` is the functional of the unframed weight system `w` exactly when `w` is
  the symbol of `v`.
* It is linear in `v`; in degree `n + 1` it vanishes exactly on the invariants of degree at most
  `n`; over a ring that contains the rational numbers every linear functional on the space of
  unframed chord diagrams of order `d` is the weight system of an invariant.
* Degree zero: the weight system takes at the diagram without chords the value of the invariant,
  which is constant.
* The Conway coefficient `c_n`: its weight system takes at a chord diagram the value `1` if
  smoothing all the chords leaves one circle and `0` otherwise; for `c_2` the value at two
  crossing chords is `1`, the difference of `c_2` on the trefoil and on the trivial knot.
* The Kontsevich integral: an unframed weight system `w` of order `n` applied to the term of
  degree `n` of the final integral is an invariant whose weight system is the functional of `w`.
* Non-examples: a constant has the zero weight system in every positive degree, and so has
  `c_2` in degree three, while in degree two its weight system is not zero: the weight system
  depends on the degree in which the invariant is read.
-/

noncomputable section

namespace Vassiliev

namespace WeightSystemOfSanity

open scoped Manifold

open Knot ChordDiagram

variable (R : Type*) [CommRing R] (d : ℕ)

/-! ### The induced map `v̄` -/

/-- Property (the induced map). The map `v̄` takes at the class in `F_d / F_{d + 1}` of an element
`x` of `F_d` the value at `x` of the linear extension of `v` to the free module on the isotopy
classes of knots. -/
theorem gradedFunctional_mk (v : invariantsOfOrderLE R 1 d)
    (x : ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)) :
    gradedFunctional R d v (GradedPiece.mk R d x) =
      Finsupp.linearCombination R (Quot.lift v.1 v.2.1) x.1 :=
  rfl

/-- Property (the induced map on singular knots). The map `v̄` takes at the class of a singular
knot `K` with `d` double points, read as the alternating sum of the knots of a positive complete
resolution `T` of `K`, the value at `K` of the extension of `v` by the Vassiliev skein relation:
the alternating sum of `v` over the resolution. -/
theorem gradedFunctional_mk_sum (v : invariantsOfOrderLE R 1 d)
    (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (x : ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d))
    (hx : x.1 = ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      Finsupp.single (Quot.mk _ (T ε)) (1 : R)) :
    gradedFunctional R d v (GradedPiece.mk R d x) =
      ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        v.1 (T ε) := by
  rw [gradedFunctional_mk, hx, map_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_zsmul, Finsupp.linearCombination_single, one_smul]

/-- Property (the induced map on knots). In degree zero `F_0` is all of `RK`, and `v̄` takes at
the class of a knot modulo `F_1` the value of `v` on the knot. -/
theorem gradedFunctional_zero_apply (v : invariantsOfOrderLE R 1 0)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Finsupp.single (Quot.mk _ L) (1 : R) ∈
      vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 0) :
    gradedFunctional R 0 v (GradedPiece.mk R 0 ⟨_, h⟩) = v.1 L := by
  rw [gradedFunctional_mk, Finsupp.linearCombination_single, one_smul]

/-- Property (the induced map is linear in the invariant). -/
theorem gradedFunctional_add (v w : invariantsOfOrderLE R 1 d) :
    gradedFunctional R d (v + w) = gradedFunctional R d v + gradedFunctional R d w := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  change Finsupp.linearCombination R (Quot.lift (v + w).1 (v + w).2.1) x.1 =
    Finsupp.linearCombination R (Quot.lift v.1 v.2.1) x.1 +
      Finsupp.linearCombination R (Quot.lift w.1 w.2.1) x.1
  rw [← LinearMap.add_apply]
  congr 1
  refine Finsupp.lhom_ext fun q r => ?_
  obtain ⟨L, rfl⟩ := Quot.exists_rep q
  simp only [Finsupp.linearCombination_single, LinearMap.add_apply]
  exact smul_add r (v.1 L) (w.1 L)

/-- The setting of the source. The free modules on the isotopy classes of knots of `ℝ³` and of
the 3-sphere, the unit sphere of `ℝ⁴`, are identified by a linear isomorphism that takes the
class of a knot of `ℝ³` to the class of its image under the inverse stereographic projection, and
every term of the Vassiliev filtration of `ℝ³` onto the term of the 3-sphere. So the quotients
`F_d / F_{d + 1}`, the map `φ_d` and the weight systems are those of knots in the 3-sphere. -/
theorem exists_linearEquiv_sphere :
    ∃ e : (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) ≃ₗ[R]
        (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n := 1)) →₀ R),
      (∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        e (Finsupp.single (Quot.mk _ L) 1) = Finsupp.single (Quot.mk _ L.toSphere) 1) ∧
      ∀ d, (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3)) 1 d).map
            (e : (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
              (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) →ₗ[R] _) =
        vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 d :=
  Knot.exists_linearEquiv_vassilievFiltration_sphere R 1

/-! ### The values of the weight system, existence and uniqueness -/

/-- Property (existence). A Vassiliev invariant of degree at most `d` has a symbol that is linear
on chord diagrams: there is a linear functional on the space of unframed chord diagrams of order
`d` that takes at the class of every chord diagram with `d` chords the value of the symbol of
the invariant. -/
theorem exists_forall_isSymbolAt (v : invariantsOfOrderLE R 1 d) :
    ∃ W : Module.Dual R (ReducedSpace.degree R 1 d),
      ∀ D : {D : OnCircles 1 // D.order = d}, IsSymbolAt v.1 D.1 (W (unframedClass R d D)) :=
  ⟨weightFunctional R d (symbolMap d v), fun D => by
    rw [weightFunctional_apply_unframedClass]
    exact isSymbol_symbolMap v D⟩

/-- Property (the values). The weight system of `v` takes at the class of a chord diagram `D`
with `d` chords the value of the symbol of `v` at `D`: the value of the extension of `v` on
every singular knot with chord diagram `D`. -/
theorem isSymbolAt_weightSystemOf (v : invariantsOfOrderLE R 1 d)
    (D : {D : OnCircles 1 // D.order = d}) :
    IsSymbolAt v.1 D.1 (weightSystemOf R d v (unframedClass R d D)) := by
  have h := isSymbol_comp_chordResolutionMap (R := R) (d := d)
    (Finsupp.linearCombination R (Quot.lift v.1 v.2.1)) (gradedFunctional R d v)
    (fun x => gradedFunctional_mk R d v x) D
  have e : (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
      Finsupp.linearCombination R (Quot.lift v.1 v.2.1) (Finsupp.single (Quot.mk _ L) 1))
        = v.1 := by
    funext L
    rw [Finsupp.linearCombination_single, one_smul]
  rw [e] at h
  exact h

/-- Property (uniqueness). A linear functional with these values is the weight system of `v`. -/
theorem eq_weightSystemOf (v : invariantsOfOrderLE R 1 d)
    (W : Module.Dual R (ReducedSpace.degree R 1 d))
    (hW : ∀ D : {D : OnCircles 1 // D.order = d}, IsSymbolAt v.1 D.1 (W (unframedClass R d D))) :
    W = weightSystemOf R d v :=
  ReducedSpace.degree_hom_ext R d fun D =>
    isSymbolAt_unique (hW D) (isSymbolAt_weightSystemOf R d v D)

/-- Property (the composite `v̄ ∘ φ_d`). On a singular knot `K` with `d` double points the
extension of `v` by the Vassiliev skein relation, the alternating sum of `v` over a positive
resolution of `K`, is the value of the weight system of `v` at the class of the chord diagram
of `K`. -/
theorem sum_resolution_eq (v : invariantsOfOrderLE R 1 d)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hT : K.IsPositiveResolution T) :
    ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v.1 (T ε) =
      weightSystemOf R d v
        (unframedClass R d ⟨K.chordDiagram, MarkedSingularLink.order_chordDiagram K⟩) :=
  (isSymbolAt_weightSystemOf R d v ⟨K.chordDiagram, MarkedSingularLink.order_chordDiagram K⟩).2 d
    K T
    rfl hT

/-- Property. Every class of a chord diagram is reached in this way: every chord diagram with
`d` chords is the chord diagram of a singular knot with `d` double points, which has a positive
resolution. So the values of the extension of `v` on singular knots determine the weight
system. -/
theorem exists_sum_resolution_eq (v : invariantsOfOrderLE R 1 d)
    (D : {D : OnCircles 1 // D.order = d}) :
    ∃ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
      (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      K.chordDiagram = D.1 ∧ K.IsPositiveResolution T ∧
        ∑ ε : Fin d → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v.1 (T ε) =
          weightSystemOf R d v (unframedClass R d D) := by
  obtain ⟨k, K, hK⟩ := exists_chordDiagram_eq D.1
  have hk : k = d := by rw [← D.2, ← hK, MarkedSingularLink.order_chordDiagram]
  subst hk
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  exact ⟨K, T, hK, hT, (isSymbolAt_weightSystemOf R k v D).2 k K T hK hT⟩

/-! ### The symbol and the unframed weight systems -/

/-- Link with `Vassiliev.IsSymbol` and `ChordDiagram.weightFunctional`. The weight system of `v`
is the linear functional of an unframed weight system `w` of order `d` exactly when `w`, a
function on the chord diagrams with `d` chords, is the symbol of `v` in order `d`. -/
theorem weightSystemOf_eq_weightFunctional_iff (v : invariantsOfOrderLE R 1 d)
    (w : unframedWeightSystem R d) :
    weightSystemOf R d v = weightFunctional R d w ↔ IsSymbol d v.1 w.1 := by
  constructor
  · intro h D
    have hD := isSymbolAt_weightSystemOf R d v D
    rwa [h, weightFunctional_apply_unframedClass] at hD
  · intro h
    refine (eq_weightSystemOf R d v _ fun D => ?_).symm
    rw [weightFunctional_apply_unframedClass]
    exact h D

/-- The weight system of `v` is the functional of the symbol of `v`, an unframed weight
system. -/
theorem weightSystemOf_eq_symbolMap (v : invariantsOfOrderLE R 1 d) :
    weightSystemOf R d v = weightFunctional R d (symbolMap d v) :=
  (weightSystemOf_eq_weightFunctional_iff R d v _).2 (isSymbol_symbolMap v)

/-- Property. The weight system is additive in the invariant. -/
theorem weightSystemOf_add (v v' : invariantsOfOrderLE R 1 d) :
    weightSystemOf R d (v + v') = weightSystemOf R d v + weightSystemOf R d v' := by
  rw [weightSystemOf_eq_symbolMap, weightSystemOf_eq_symbolMap, weightSystemOf_eq_symbolMap,
    map_add, map_add]

/-- Property. The weight system of a multiple of an invariant is the multiple of its weight
system. -/
theorem weightSystemOf_smul (c : R) (v : invariantsOfOrderLE R 1 d) :
    weightSystemOf R d (c • v) = c • weightSystemOf R d v := by
  rw [weightSystemOf_eq_symbolMap, weightSystemOf_eq_symbolMap, map_smul, map_smul]

/-- Property. In degree `n + 1` the weight system of an invariant vanishes exactly when the
invariant is of degree at most `n`. -/
theorem weightSystemOf_eq_zero_iff (n : ℕ) (v : invariantsOfOrderLE R 1 (n + 1)) :
    weightSystemOf R (n + 1) v = 0 ↔ Link.IsVassilievOfOrderLE n v.1 := by
  rw [weightSystemOf_eq_symbolMap, LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker,
    ker_symbolMap]
  rfl

/-- Property. Over a commutative ring that contains the rational numbers every linear functional
on the space of unframed chord diagrams of order `d` is the weight system of a Vassiliev
invariant of degree at most `d`. -/
theorem exists_weightSystemOf_eq [Algebra ℚ R] (W : Module.Dual R (ReducedSpace.degree R 1 d)) :
    ∃ v : invariantsOfOrderLE R 1 d, weightSystemOf R d v = W := by
  obtain ⟨w, rfl⟩ := (weightFunctional R d).surjective W
  obtain ⟨v, rfl⟩ := surjective_symbolMap (R := R) d w
  exact ⟨v, weightSystemOf_eq_symbolMap R d v⟩

/-! ### Values -/

/-- The diagram without chords on a circle has no chord. -/
theorem order_empty : (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) isCode_empty).order = 0 := by
  decide

/-- Value (degree zero). An invariant of degree zero is constant, and its weight system takes
at the class of the diagram without chords this constant: the value of the invariant on every
knot. -/
theorem weightSystemOf_zero_apply (v : invariantsOfOrderLE R 1 0)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    weightSystemOf R 0 v (unframedClass R 0 ⟨OnCircles.mk (fun _ => []) isCode_empty, order_empty⟩)
      = v.1 L :=
  (IsSymbolAt.apply_eq_of_empty (h := isCode_empty) (isSymbolAt_weightSystemOf R 0 v
    ⟨OnCircles.mk (fun _ => []) isCode_empty, order_empty⟩) L).symm

/-- The Conway coefficient `c_n` of knots, with rational values, as a Vassiliev invariant of
degree at most `n`. -/
def conway (n : ℕ) : invariantsOfOrderLE ℚ 1 n :=
  ⟨fun K => (K.conwayCoefficient n : ℚ), MelvinMorton.isVassilievOfOrderLE_conwayCoefficient_cast n⟩

/-- Value (the Conway coefficients). The weight system of the Conway coefficient `c_n` takes at
the class of a chord diagram `D` with `n` chords the state sum of `D`: `1` if smoothing all the
chords of `D` leaves one circle, and `0` otherwise. -/
theorem weightSystemOf_conway (n : ℕ) (D : {D : OnCircles 1 // D.order = n}) :
    weightSystemOf ℚ n (conway n) (unframedClass ℚ n D) =
      Jacobi.conwayWeight ℚ (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D.1)) := by
  obtain ⟨D, rfl⟩ := D
  exact isSymbolAt_unique (isSymbolAt_weightSystemOf ℚ _ (conway _) ⟨D, rfl⟩)
    (MelvinMorton.isSymbolAt_conwayCoefficient D)

/-- The diagram of two crossing chords has two chords. -/
theorem order_cross : (OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)).order = 2 := by
  decide

/-- Value (`c_2`). The weight system of the Conway coefficient `c_2` takes the value `1` at the
class of the diagram of two crossing chords. -/
theorem weightSystemOf_conway_two_cross :
    weightSystemOf ℚ 2 (conway 2)
      (unframedClass ℚ 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), order_cross⟩) = 1 := by
  rw [weightSystemOf_conway, Jacobi.conwayWeight_ofChordDiagram ℚ, if_pos (by decide)]

/-- Example (`c_2` on knots). This value is the difference of `c_2` on the left trefoil and on
the trivial knot, two of the four knots of a positive resolution of a singular knot with two
double points whose chord diagram is the diagram of two crossing chords. -/
theorem conway_two_leftTrefoil_sub_unknot :
    (conway 2).1 Knot.leftTrefoil - (conway 2).1 Knot.unknot =
      weightSystemOf ℚ 2 (conway 2)
        (unframedClass ℚ 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), order_cross⟩) := by
  rw [weightSystemOf_conway_two_cross]
  exact MelvinMorton.conwayCoefficient_two_leftTrefoil_sub_unknot

/-- Example (the Kontsevich integral). For every unframed weight system `w` of order `n` with
complex values there is a Vassiliev invariant of degree at most `n` that is `w` applied to the
term of degree `n` of the final Kontsevich integral on the Morse knots, and its weight system is
the functional of `w`. -/
theorem exists_weightSystemOf_finalIntegral (n : ℕ) (w : unframedWeightSystem ℂ n) :
    ∃ v : invariantsOfOrderLE ℂ 1 n,
      (∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, K.IsMorse →
        v.1 K = weightFunctional ℂ n w (Kontsevich.finalIntegral K n)) ∧
      weightSystemOf ℂ n v = weightFunctional ℂ n w := by
  obtain ⟨u, hu, -, -, h⟩ := Kontsevich.exists_finalIntegral_degree_isSymbol_of
    (fun _ _ hK hK' h => Kontsevich.Invariance.finalIntegral_eq_of_isotopic hK hK' h) n
  obtain ⟨hv, hs, -⟩ := h w
  refine ⟨⟨fun K => weightFunctional ℂ n w (u K), hv⟩, fun K hK => ?_,
    (weightSystemOf_eq_weightFunctional_iff ℂ n _ w).2 hs⟩
  exact congrArg (weightFunctional ℂ n w) (hu K hK)

/-! ### Non-examples -/

/-- Non-example. A constant function on knots, read as an invariant of degree at most `n + 1`,
has the zero weight system. -/
theorem weightSystemOf_const (n : ℕ) (c : R)
    (hc : Link.IsVassilievOfOrderLE (n + 1)
      fun _ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 => c) :
    weightSystemOf R (n + 1) ⟨_, hc⟩ = 0 := by
  refine (eq_weightSystemOf R (n + 1) ⟨_, hc⟩ 0 fun D => ?_).symm
  rw [LinearMap.zero_apply]
  exact isSymbolAt_const_zero c (by rw [D.2]; exact Nat.succ_pos n)

/-- Non-example. The weight system depends on the degree in which an invariant is read: the
Conway coefficient `c_2`, an invariant of degree at most three as well, has the zero weight
system in degree three, while its weight system in degree two is not zero. -/
theorem weightSystemOf_conway_two :
    (∀ h : Link.IsVassilievOfOrderLE 3 (conway 2).1, weightSystemOf ℚ 3 ⟨(conway 2).1, h⟩ = 0) ∧
      weightSystemOf ℚ 2 (conway 2) ≠ 0 := by
  refine ⟨fun h => (weightSystemOf_eq_zero_iff ℚ 2 ⟨(conway 2).1, h⟩).2 (conway 2).2, fun h0 => ?_⟩
  have h1 := weightSystemOf_conway_two_cross
  rw [h0, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

end WeightSystemOfSanity

end Vassiliev

end
