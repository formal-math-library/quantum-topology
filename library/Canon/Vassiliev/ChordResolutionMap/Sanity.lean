/-
Tests for the canonical map onto the graded pieces of the Vassiliev filtration of knots.
-/
import Canon.Vassiliev.ChordResolutionMap
import Canon.Lemmas.Vassiliev.ChordResolutionMap

/-!
# Tests for the canonical map onto the graded pieces of the Vassiliev filtration

The graded piece `F_d / F_{d+1}` is the quotient of `F_d` whose kernel is `F_{d+1}`, and the
piece of degree one is zero.  The canonical map sends the class of the chord diagram of every
singular knot with `d` double points to the class of that knot, whatever positive resolution
is used, and it is the only linear map that does; so the singular knot that the definition
takes does not matter.  The map is surjective, and bijective over a field of characteristic
zero.  Followed by the map that a Vassiliev invariant of order at most `d` induces on
`F_d / F_{d+1}`, it is the symbol of the invariant.  Its value at the chord diagram without
chords is the class of any knot, its value at the diagram of two crossing chords is the class of
the left-handed trefoil minus the trivial knot, which is not zero over the rational numbers; a
singular knot whose chord diagram has an isolated chord lies in `F_{d+1}`.  The zero map and
the negative of the canonical map do not have the values of the canonical map.
-/

namespace Vassiliev

namespace ChordResolutionMapSanity

open scoped Manifold

open Knot ChordDiagram

/-! ### The graded pieces -/

/-- Every element of `F_d / F_{d+1}` is the class of an element of `F_d`. -/
theorem mk_surjective (R : Type*) [CommRing R] (d : ℕ) :
    Function.Surjective (GradedPiece.mk R d) :=
  Submodule.mkQ_surjective _

/-- The class of an element of `F_d` in `F_d / F_{d+1}` is zero exactly when the element lies in
`F_{d+1}`. -/
theorem mk_eq_zero_iff {R : Type*} [CommRing R] {d : ℕ}
    (x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) :
    GradedPiece.mk R d x = 0 ↔
      (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) ∈
        vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (d + 1) :=
  Submodule.Quotient.mk_eq_zero _

/-- Two elements of `F_d` have the same class in `F_d / F_{d+1}` exactly when their difference
lies in `F_{d+1}`. -/
theorem mk_eq_mk_iff {R : Type*} [CommRing R] {d : ℕ}
    (x y : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) :
    GradedPiece.mk R d x = GradedPiece.mk R d y ↔
      (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) - y ∈
        vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (d + 1) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  rfl

/-- The graded piece `F_1 / F_2` of knots is zero: the terms `F_1` and `F_2` coincide, as the
space of unframed chord diagrams of order one is zero. -/
theorem subsingleton_gradedPiece_one (R : Type*) [CommRing R] : Subsingleton (GradedPiece R 1) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨x, rfl⟩ := mk_surjective R 1 y
  rw [mk_eq_zero_iff, vassilievFiltration_two_eq_one]
  exact x.2

/-! ### The values on singular knots, and uniqueness -/

/-- The canonical map sends the class of the chord diagram of every singular knot `K` with `d`
double points to the class of `K` modulo `F_{d+1}`: the class of the element `x` of `F_d` that
is the alternating sum over any positive complete resolution `T` of `K`, positive crossing minus
negative crossing at every double point. -/
theorem apply_chordDiagram {R : Type*} [CommRing R] {d : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.chordDiagram.order = d)
    (x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (hT : K.IsPositiveResolution T)
    (hx : (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
      ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk _ (T ε)) (1 : R)) :
    chordResolutionMap R d (unframedClass R d ⟨K.chordDiagram, hK⟩) = GradedPiece.mk R d x :=
  chordResolutionMap_apply K T hK x hT hx

/-- The class that the definition takes for a chord diagram is the class of every singular knot
with that chord diagram: it does not depend on the singular knot and on its resolution. -/
theorem resolutionClass_chordDiagram {R : Type*} [CommRing R] {d : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.chordDiagram.order = d)
    (x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (hT : K.IsPositiveResolution T)
    (hx : (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
      ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk _ (T ε)) (1 : R)) :
    resolutionClass R d ⟨K.chordDiagram, hK⟩ = GradedPiece.mk R d x :=
  (chordResolutionMap_unframedClass R d _).symm.trans (chordResolutionMap_apply K T hK x hT hx)

/-- Every chord diagram with `d` chords is the chord diagram of a singular knot with `d` double
points that has a positive complete resolution, so the values above fix the canonical map on
the class of every chord diagram. -/
theorem exists_singularLink_chordDiagram_eq {d : ℕ}
    (D : {D : OnCircles 1 // D.order = d}) :
    ∃ (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d),
      K.chordDiagram = D.1 ∧ K.IsPositiveResolution T :=
  Vassiliev.exists_isPositiveResolution_chordDiagram_eq D

/-- The canonical map is the only linear map with these values. -/
theorem eq_chordResolutionMap_of_forall {R : Type*} [CommRing R] {d : ℕ}
    {φ : ReducedSpace.degree R 1 d →ₗ[R] GradedPiece R d}
    (h : ∀ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
      (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (hK : K.chordDiagram.order = d)
      (x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d),
      K.IsPositiveResolution T →
      (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
        ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          Finsupp.single (Quot.mk _ (T ε)) (1 : R) →
      φ (unframedClass R d ⟨K.chordDiagram, hK⟩) = GradedPiece.mk R d x) :
    φ = chordResolutionMap R d :=
  eq_chordResolutionMap h

/-- A singular knot with `d` double points whose chord diagram has an isolated chord lies in
`F_{d+1}`: the class of such a diagram is zero in the space of unframed chord diagrams. -/
theorem sum_mem_succ_of_hasIsolatedChord {R : Type*} [CommRing R] {d : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hT : K.IsPositiveResolution T) (hK : K.chordDiagram.HasIsolatedChord) :
    ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) (T ε)) (1 : R) ∈
      vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
        (d + 1) := by
  have h0 : unframedClass R d ⟨K.chordDiagram, MarkedSingularLink.order_chordDiagram K⟩ = 0 :=
    Subtype.ext ((Submodule.Quotient.mk_eq_zero (fourTerm R 1 ⊔ oneTerm R 1)).mpr
      (Submodule.mem_sup_right (Submodule.subset_span ⟨_, hK, rfl⟩)))
  have h1 := chordResolutionMap_apply K T (MarkedSingularLink.order_chordDiagram K)
    ⟨_, sum_single_mem_vassilievFiltration (R := R) K hT.isUnsignedResolution⟩ hT rfl
  rw [h0, map_zero, eq_comm, mk_eq_zero_iff] at h1
  exact h1

/-! ### Surjectivity and injectivity -/

/-- The canonical map is surjective, as the source says: `F_d` is spanned by the singular knots
with `d` double points. -/
theorem surjective_chordResolutionMap (R : Type*) [CommRing R] (d : ℕ) :
    Function.Surjective (chordResolutionMap R d) :=
  chordResolutionMap_surjective R d

/-- Over a field of characteristic zero the canonical map is an isomorphism: it is also
injective, since every unframed weight system is the symbol of a Vassiliev invariant. -/
theorem bijective_chordResolutionMap (k : Type*) [Field k] [Algebra ℚ k] (d : ℕ) :
    Function.Bijective (chordResolutionMap k d) :=
  ⟨chordResolutionMap_injective k d, chordResolutionMap_surjective k d⟩

/-! ### The symbol of a Vassiliev invariant -/

/-- The canonical map computes symbols.  Let `ψ` be a linear map on the free module on the
isotopy classes of knots that vanishes on `F_{d+1}`, that is, the linear extension of a Vassiliev
invariant `v` of order at most `d`, and let `ψ'` be the map that it induces on `F_d / F_{d+1}`.
Then `ψ'` after the canonical map is the symbol of `v` in order `d`: its value at the class of a
chord diagram `D` is the value of the extension of `v` on the singular knots with chord diagram
`D`. -/
theorem isSymbol_comp {R : Type*} [CommRing R] {d : ℕ} {A : Type*} [AddCommGroup A] [Module R A]
    (ψ : (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) →ₗ[R] A)
    (ψ' : GradedPiece R d →ₗ[R] A)
    (h : ∀ x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 d, ψ' (GradedPiece.mk R d x) = ψ x) :
    IsSymbol d (fun L => ψ (Finsupp.single (Quot.mk _ L) 1))
      fun D => ψ' (chordResolutionMap R d (unframedClass R d D)) :=
  isSymbol_comp_chordResolutionMap ψ ψ' h

/-! ### Values -/

/-- The basis element of every knot lies in `F_0`, which is the whole free module. -/
theorem single_mem_vassilievFiltration_zero {R : Type*} [CommRing R]
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Finsupp.single (Quot.mk _ L) (1 : R) ∈
      vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 0 := by
  rw [vassilievFiltration_zero]
  exact Submodule.mem_top

/-- In degree zero the canonical map sends the class of the chord diagram without chords to the
class of any knot modulo `F_1`. -/
theorem apply_empty {R : Type*} [CommRing R]
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    chordResolutionMap R 0
        (unframedClass R 0 ⟨OnCircles.mk (fun _ : Fin 1 => []) (by decide), by decide⟩) =
      GradedPiece.mk R 0 ⟨_, single_mem_vassilievFiltration_zero L⟩ :=
  chordResolutionMap_apply_empty L _

/-- The basis element of the left-handed trefoil minus that of the trivial knot lies in `F_2`:
it is the alternating sum over a resolution of a singular knot with two double points. -/
theorem single_leftTrefoil_sub_single_unknot_mem_two (R : Type*) [CommRing R] :
    Finsupp.single (Quot.mk _ leftTrefoil) (1 : R) - Finsupp.single (Quot.mk _ unknot) 1 ∈
      vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2 :=
  single_leftTrefoil_sub_single_unknot_mem_vassilievFiltration_two R

/-- In degree two the canonical map sends the class of the diagram of two crossing chords to the
class modulo `F_3` of the left-handed trefoil minus the trivial knot: a singular knot with this
chord diagram has the left-handed trefoil as its resolution with two negative crossings and
trivial knots as its other three resolutions. -/
theorem apply_cross (R : Type*) [CommRing R] :
    chordResolutionMap R 2
        (unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩) =
      GradedPiece.mk R 2 ⟨_, single_leftTrefoil_sub_single_unknot_mem_two R⟩ :=
  chordResolutionMap_apply_cross R

/-- Over a nonzero commutative ring that contains the rational numbers, the canonical map of
degree two is not zero at the diagram of two crossing chords: a Vassiliev invariant of order two
tells the trefoil from the trivial knot. -/
theorem apply_cross_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    chordResolutionMap R 2
        (unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩) ≠ 0 :=
  chordResolutionMap_apply_cross_ne_zero R

/-- The canonical map of degree one is zero, as its target is. -/
theorem chordResolutionMap_one (R : Type*) [CommRing R] : chordResolutionMap R 1 = 0 :=
  LinearMap.ext fun _ => (subsingleton_gradedPiece_one R).elim _ _

/-! ### Maps that are not the canonical map -/

/-- Over a nonzero commutative ring the canonical map of degree zero is not zero: the class of
the trivial knot modulo `F_1` is not zero, as the coefficients of an element of `F_1` add up to
zero. -/
theorem chordResolutionMap_zero_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    chordResolutionMap R 0 ≠ 0 := by
  intro h
  have h1 := apply_empty (R := R) unknot
  rw [h, LinearMap.zero_apply, eq_comm, mk_eq_zero_iff, zero_add, vassilievFiltration_one_eq_ker,
    LinearMap.mem_ker, Finsupp.linearCombination_single, smul_eq_mul, mul_one] at h1
  exact one_ne_zero h1

/-- Over a nonzero commutative ring that contains the rational numbers the canonical map of
degree two is not zero. -/
theorem chordResolutionMap_two_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    chordResolutionMap R 2 ≠ 0 :=
  fun h => apply_cross_ne_zero R (by rw [h, LinearMap.zero_apply])

/-- Over a nonzero commutative ring that contains the rational numbers the negative of the
canonical map of degree two is not the canonical map: the positive and the negative resolution
of a double point may not be exchanged. -/
theorem neg_chordResolutionMap_two_ne (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    -chordResolutionMap R 2 ≠ chordResolutionMap R 2 := by
  intro h
  have h1 := LinearMap.congr_fun h
    (unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩)
  rw [LinearMap.neg_apply, neg_eq_iff_add_eq_zero, ← two_smul R] at h1
  have h2 := congrArg (fun z => algebraMap ℚ R 2⁻¹ • z) h1
  have h3 : algebraMap ℚ R 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  simp only [smul_smul, smul_zero, h3, one_smul] at h2
  exact apply_cross_ne_zero R h2

end ChordResolutionMapSanity

end Vassiliev
