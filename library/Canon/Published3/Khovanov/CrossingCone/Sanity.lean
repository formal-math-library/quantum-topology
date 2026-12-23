/-
Tests of `Published3.crossingSplitting` and `Published3.crossingDifferential`: values on the
one-crossing diagrams of the unknot and on the Hopf link diagram, signs included; the differential
of a diagram in terms of the splitting, which is that of the mapping cone; the dimensions of the
chain groups, which lift the rule of the Kauffman bracket; the comparison with the saddle map, which
has no signs.
-/
import Canon.Published3.Khovanov.CrossingCone
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.DifferentialComponent
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Published3.CrossingConeSanity

open Diagram Diagram.Example KhovanovB

/-! ### Values -/

set_option maxRecDepth 100000 in
/-- Value: two circles are joined.  The `0`-smoothing of the diagram of the unknot with one positive
crossing is two circles and its `1`-smoothing one circle; the chain `(3 + 5 x) ⊗ (2 + 7 x)` goes to
the product `6 + 31 x`. -/
theorem crossingDifferential_kink :
    ∀ x : EnhancedState (kink.resolve (0 : Fin 1) true),
      crossingDifferential ℤ kink (0 : Fin 1)
          (fun S =>
            (if S.label ((kink.resolve (0 : Fin 1) false).loopCircle S.state ⟨0, by decide⟩) = true
              then 5 else 3) *
            (if S.label ((kink.resolve (0 : Fin 1) false).loopCircle S.state ⟨1, by decide⟩) = true
              then 7 else 2)) x =
        if x.label ((kink.resolve (0 : Fin 1) true).loopCircle x.state ⟨0, by decide⟩) = true
          then 31 else 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value: a circle is split, with a sign.  Over the `1`-smoothing of the first crossing of the Hopf
link diagram, the `0`-smoothing of the second crossing is one circle and its `1`-smoothing two
circles.  The chain `3 + 5 x` over this smoothing goes to `-3 (1 ⊗ x + x ⊗ 1) - 5 (x ⊗ x)`: the edge
of the cube starts at a vertex with one `1`-smoothing before the second crossing. -/
theorem crossingDifferential_hopf :
    ∀ x : EnhancedState (hopf.resolve (1 : Fin 2) true),
      crossingDifferential ℤ hopf (1 : Fin 2)
          (fun S =>
            if S.state (0 : Fin 1) = true then
              (if S.label ((hopf.resolve (1 : Fin 2) false).dartCircle S.state
                  ((0 : Fin 1), (0 : ZMod 4))) = true then 5 else 3)
            else 0) x =
        if x.state (0 : Fin 1) = true then
          (if x.label ((hopf.resolve (1 : Fin 2) true).dartCircle x.state
              ((0 : Fin 1), (0 : ZMod 4))) = true
          then
            (if x.label ((hopf.resolve (1 : Fin 2) true).dartCircle x.state
                ((0 : Fin 1), (2 : ZMod 4))) = true then -5 else -3)
          else
            (if x.label ((hopf.resolve (1 : Fin 2) true).dartCircle x.state
                ((0 : Fin 1), (2 : ZMod 4))) = true then -3 else 0))
        else 0 := by
  decide +kernel

/-- Value: the splitting.  In height `1` and degree `2` the diagram of the unknot with one positive
crossing has one enhanced state, the `1`-smoothing with its circle labelled `1`; a chain with the
coefficient `r` there has the components `0` and `r`. -/
theorem crossingSplitting_kink (f : bracketPiece ℤ kink 1 2) :
    (crossingSplitting ℤ kink (0 : Fin 1) 1 2 f).1 = 0 ∧
      (crossingSplitting ℤ kink (0 : Fin 1) 1 2 f).2.1 ⟨fun _ => true, fun _ => false⟩ =
        f.1 ⟨fun _ => true, fun _ => false⟩ := by
  have h : ∀ x : EnhancedState (kink.resolve (0 : Fin 1) false), x.height ≠ 1 := by
    decide +kernel
  constructor
  · ext x
    by_contra hx
    exact h x ((crossingSplitting ℤ kink (0 : Fin 1) 1 2 f).1.2 x hx).1
  · exact resolvePart_apply_restrict ℤ f.1 (c := (0 : Fin 1)) (e := true)
      (T := ⟨fun _ => true, fun _ => false⟩) rfl

/-- The splitting carries the basis vector of an enhanced state to the basis vector of the same
smoothings and labels in the component that belongs to the smoothing of `c`. -/
theorem crossingSplitting_symm_single {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) {i j : ℤ}
    (x : EnhancedState (D.resolve c false))
    (hx : (Pi.single x 1 : _ → R) ∈ bracketPiece R (D.resolve c false) i j)
    (y : EnhancedState (D.resolve c true))
    (hy : (Pi.single y 1 : _ → R) ∈ bracketPiece R (D.resolve c true) (i - 1) (j - 1)) :
    ((crossingSplitting R D c i j).symm (⟨_, hx⟩, 0) : EnhancedState D → R) = Pi.single x.lift 1 ∧
      ((crossingSplitting R D c i j).symm (0, ⟨_, hy⟩) : EnhancedState D → R) =
        Pi.single y.lift 1 := by
  constructor
  · show resolveIncl R D c false (Pi.single x 1) + resolveIncl R D c true 0 = _
    rw [resolveIncl_single, map_zero, add_zero]
  · show resolveIncl R D c false 0 + resolveIncl R D c true (Pi.single y 1) = _
    rw [resolveIncl_single, map_zero, zero_add]

/-! ### The differential is that of a mapping cone -/

/-- The rule at a crossing.  In terms of the splitting the differential of `D` is the triangular
differential of a mapping cone: the first component is the differential of the `0`-smoothing, and
the second one is `d` on the first component plus the differential of the `1`-smoothing on the
second one, the latter with the signs that its edges have in the cube of `D`. -/
theorem crossingSplitting_differential {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) {i j : ℤ}
    (f : bracketPiece R D i j) (hf : differential R D f ∈ bracketPiece R D (i + 1) j) :
    ((crossingSplitting R D c (i + 1) j ⟨differential R D f, hf⟩).1 :
        EnhancedState (D.resolve c false) → R) =
      differential R (D.resolve c false) (crossingSplitting R D c i j f).1 ∧
    ((crossingSplitting R D c (i + 1) j ⟨differential R D f, hf⟩).2 :
        EnhancedState (D.resolve c true) → R) =
      crossingDifferential R D c (crossingSplitting R D c i j f).1 +
        laterSignMap R D c true (differential R (D.resolve c true)
          (laterSignMap R D c true (crossingSplitting R D c i j f).2)) := by
  obtain ⟨p, rfl⟩ := (crossingSplitting R D c i j).symm.surjective f
  rw [LinearEquiv.apply_symm_apply]
  have hp : ((crossingSplitting R D c i j).symm p : EnhancedState D → R) =
      resolveIncl R D c false p.1 + resolveIncl R D c true p.2 := rfl
  have h0 : ∀ x : EnhancedState (D.resolve c false), x.lift.state c ≠ true := fun x => by
    rw [x.lift_state_self]
    exact Bool.false_ne_true
  constructor
  · funext x
    show resolvePart R D c false (differential R D ((crossingSplitting R D c i j).symm p)) x = _
    rw [hp, map_add, differential_resolveIncl_false, differential_resolveIncl_true,
      resolvePart_apply, Pi.add_apply, Pi.add_apply, resolveIncl_apply_lift,
      resolveIncl_apply_of_ne R _ (h0 x), resolveIncl_apply_of_ne R _ (h0 x), add_zero, add_zero]
  · funext x
    show resolvePart R D c true (differential R D ((crossingSplitting R D c i j).symm p)) x = _
    rw [hp, map_add, map_add, Pi.add_apply, Pi.add_apply]
    congr 1
    rw [differential_resolveIncl_true, resolvePart_apply, resolveIncl_apply_lift]

/-- The same at the last crossing, where no sign is left: the differential of `D` is the matrix with
the differentials of the two smoothings on the diagonal and `d` off the diagonal. -/
theorem crossingSplitting_differential_of_last {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (hc : ∀ k, k ≤ c) {i j : ℤ} (f : bracketPiece R D i j)
    (hf : differential R D f ∈ bracketPiece R D (i + 1) j) :
    ((crossingSplitting R D c (i + 1) j ⟨differential R D f, hf⟩).2 :
        EnhancedState (D.resolve c true) → R) =
      crossingDifferential R D c (crossingSplitting R D c i j f).1 +
        differential R (D.resolve c true) (crossingSplitting R D c i j f).2 := by
  rw [(crossingSplitting_differential D c f hf).2]
  congr 1
  funext x
  have h := congrFun (differential_resolveIncl_true R (crossingSplitting R D c i j f).2.1) x.lift
  rw [differential_resolveIncl_true_of_last R (isMergeSplit_of_isPlanar D.isPlanar) hc,
    resolveIncl_apply_lift, resolveIncl_apply_lift] at h
  exact h.symm

/-- The map `d` is the component of the differential at the crossing `c`, taken from the chains of
`D` to those of the two smoothings. -/
theorem differentialComponent_eq {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (f : EnhancedState D → R) : differentialComponent R D c f =
      resolveIncl R D c true (crossingDifferential R D c (resolvePart R D c false f)) := by
  funext y
  show ∑ x, f x * (if x.state c = false ∧ y.state c = true then (differentialCoeff D y x : R)
    else 0) = _
  rw [resolveIncl_apply]
  by_cases hy : y.state c = true
  · have h : crossingDifferential R D c (resolvePart R D c false f) (y.restrict c true) =
        differential R D (resolveIncl R D c false (resolvePart R D c false f)) y :=
      resolvePart_apply_restrict R _ hy
    rw [if_pos hy, h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [resolveIncl_apply]
    by_cases hx : x.state c = false
    · rw [if_pos ⟨hx, hy⟩, if_pos hx, resolvePart_apply_restrict R f hx]
      rfl
    · rw [if_neg fun h => hx h.1, if_neg hx, mul_zero, zero_mul]
  · rw [if_neg hy]
    exact Finset.sum_eq_zero fun x _ => by rw [if_neg fun h => hy h.2, mul_zero]

/-- The map `d` has the degrees of the rule: it keeps the height in the two smoothings, which is one
more in `D` over the `1`-smoothing, and as a map to `⟦D₁⟧{1}` it keeps the degree. -/
theorem crossingDifferential_mem_bracketPiece {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    {i j : ℤ} {y : EnhancedState (D.resolve c false) → R}
    (hy : y ∈ bracketPiece R (D.resolve c false) i j) :
    crossingDifferential R D c y ∈ bracketPiece R (D.resolve c true) i (j - 1) := by
  refine resolvePart_mem_bracketPiece R D c ?_
  have h := differential_mem_bracketPiece R D.isPlanar
    ((resolveIncl_mem_bracketPiece_iff R y i j).2 hy)
  simpa using h

/-- Edge by edge `d` is the saddle map, with the sign of the edge: on the basis vector of an
enhanced state it is the saddle map times `-1` to the number of `1`-smoothings before `c`. -/
theorem crossingDifferential_single {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (x : EnhancedState (D.resolve c false)) :
    crossingDifferential R D c (Pi.single x 1) =
      (edgeSign x.lift.state c : R) • saddleMap R D c (Pi.single x 1) := by
  funext z
  have h1 : ∀ y : EnhancedState (D.resolve c false) → R,
      crossingDifferential R D c y z = ∑ w, y w * (incidence D w.lift z.lift : R) := fun y => by
    show resolvePart R D c true (differential R D (resolveIncl R D c false y)) z = _
    rw [resolvePart_apply, differential_resolveIncl_apply_eq_sum]
  rw [h1, Pi.smul_apply, saddleMap_apply, Finset.sum_eq_single x, Finset.sum_eq_single x,
    Pi.single_eq_same, one_mul, one_mul,
    incidence_eq_edgeSign_mul c _ _ x.lift_state_self z.lift_state_self, Int.cast_mul, smul_eq_mul]
  all_goals simp +contextual

/-! ### The chain groups -/

/-- The rule for the dimensions of the chain groups, which lifts the rule `⟨D⟩ = ⟨D₀⟩ - q ⟨D₁⟩` of
the Kauffman bracket. -/
theorem finrank_bracketPiece_resolve (F : Type) [Field F] (D : PD) (c : D.Crossing) (i j : ℤ) :
    Module.finrank F (bracketPiece F D i j) =
      Module.finrank F (bracketPiece F (D.resolve c false) i j) +
        Module.finrank F (bracketPiece F (D.resolve c true) (i - 1) (j - 1)) := by
  rw [(crossingSplitting F D c i j).finrank_eq, Module.finrank_prod]

/-- What fails.  The Khovanov complex is not the direct sum of the complexes of the two smoothings:
`d` is not zero on the diagram of the unknot with one positive crossing. -/
theorem crossingDifferential_kink_ne_zero : crossingDifferential ℤ kink (0 : Fin 1) ≠ 0 := by
  intro h
  have h1 := crossingDifferential_kink ⟨fun _ => false, fun _ => false⟩
  rw [h] at h1
  revert h1
  decide +kernel

end Published3.CrossingConeSanity
