/-
Tests for Khovanov's chain map of the first Reidemeister move.
-/
import Canon.Published3.Khovanov.CurlMap
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.QuantumGrading

/-!
# Tests for `Published3.Khovanov.curlMap`

* On the diagram of the unknot with one positive crossing the map has the source's values on the
  basis `1`, `x`, and its image is the whole of the cycles of degree zero.
* The diagram of the unknot with two crossings has a positive curl and one more crossing.  There
  the map commutes with the differentials and keeps both degrees.
* The curls of the diagram of the unknot with one negative crossing are not positive.
-/

namespace Published3.Khovanov.CurlMapSanity

open Diagram Diagram.Example KhovanovB

set_option maxRecDepth 100000 in
/-- Value. On the unknot diagram with one positive crossing, `1` goes to `1 ⊗ x - x ⊗ 1` and `x` to
`x ⊗ x`; the first factor is the label of the circle through the dart `(0, 2)`, and the second one
that of the small circle of the curl, through the dart `(0, 0)`. -/
theorem curlMap_kink : ∀ (a : Bool) (S : EnhancedState kink),
    curlMap ℤ (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4))) (by decide) (by decide)
        (fun T => if T.label (Sum.inr (0 : Fin 1)) = a then 1 else 0) S =
      if S.state (0 : Fin 1) = true then 0
      else match a, S.label (kink.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))),
          S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) with
        | false, false, true => 1
        | false, true, false => -1
        | true, true, true => 1
        | _, _, _ => 0 := by
  decide +kernel

/-- Two linear maps of chains agree if they agree on the basis vectors. -/
theorem eq_of_forall_basis {X Y : Type*} [Fintype X] [DecidableEq X]
    {f g : (X → ℤ) →ₗ[ℤ] (Y → ℤ)}
    (h : ∀ (x : X) (y : Y), f (fun u => if u = x then 1 else 0) y =
      g (fun u => if u = x then 1 else 0) y) : f = g := by
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
  have hx : (Pi.single x 1 : X → ℤ) = fun u => if u = x then 1 else 0 := by
    funext u
    rw [Pi.single_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply, hx]
  exact h x y

set_option maxRecDepth 100000 in
/-- Law. The map commutes with the differentials: here for the curl at the crossing `0` of the
unknot diagram with two crossings. -/
theorem differential_comp_curlMap :
    differential ℤ twoCrossingUnknot ∘ₗ
        curlMap ℤ (D := twoCrossingUnknot) (d := ((0 : Fin 2), (2 : ZMod 4))) (by decide)
          (by decide) =
      curlMap ℤ (D := twoCrossingUnknot) (d := ((0 : Fin 2), (2 : ZMod 4))) (by decide)
          (by decide) ∘ₗ
        differential ℤ (twoCrossingUnknot.resolve (0 : Fin 2) true) := by
  apply eq_of_forall_basis
  decide +kernel

/-- The orientation of the unknot diagram with two crossings, on the diagram in which the curl at
the crossing `0` is opened. -/
def openedOrientation : (twoCrossingUnknot.resolve (0 : Fin 2) true).Orientation where
  out := fun d : Fin 1 × ZMod 4 => twoCrossingUnknotOrientation.out ((1 : Fin 2), d.2)
  out_edge := by decide
  out_opp := by decide
  loopDir _ := true

set_option maxRecDepth 100000 in
/-- Law. The map keeps the homological and the quantum degree: here for the curl at the crossing `0`
of the unknot diagram with two crossings. -/
theorem degree_curlMap : ∀ (T : EnhancedState (twoCrossingUnknot.resolve (0 : Fin 2) true))
    (S : EnhancedState twoCrossingUnknot),
    curlMap ℤ (D := twoCrossingUnknot) (d := ((0 : Fin 2), (2 : ZMod 4))) (by decide) (by decide)
        (fun U => if U = T then 1 else 0) S ≠ 0 →
      S.homologicalDegree twoCrossingUnknotOrientation = T.homologicalDegree openedOrientation ∧
        S.quantumDegree twoCrossingUnknotOrientation = T.quantumDegree openedOrientation := by
  decide +kernel

/-- The enhanced state of the unknot diagram with one crossing that has the `0`-smoothing and the
label `x` on the small circle, through the dart `(0, 0)`, and the label `a` on the other circle. -/
def outerState (a : Bool) : EnhancedState kink :=
  ⟨fun _ => false, fun C =>
    if C = kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4)) then true else a⟩

/-- The part of a chain of the unknot diagram with one crossing over the `0`-smoothing. -/
def zeroPart : (EnhancedState kink → ℤ) →ₗ[ℤ] (EnhancedState kink → ℤ) :=
  LinearMap.pi fun S => if S.state (0 : Fin 1) = true then 0 else LinearMap.proj S

set_option maxRecDepth 100000 in
/-- Property. On the unknot diagram with one positive crossing, the image consists of all chains
over the `0`-smoothing with differential zero: the map induces an isomorphism in homology. -/
theorem exists_curlMap_eq (w : EnhancedState kink → ℤ)
    (hw : ∀ S, S.state (0 : Fin 1) = true → w S = 0) (hd : differential ℤ kink w = 0) :
    ∃ z, curlMap ℤ (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4))) (by decide) (by decide) z =
      w := by
  have key : zeroPart =
      curlMap ℤ (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4))) (by decide) (by decide) ∘ₗ
          LinearMap.funLeft ℤ ℤ (fun T => outerState (T.label (Sum.inr (0 : Fin 1)))) +
        splitOff ℤ kink (0 : Fin 1) ((0 : Fin 1), (0 : ZMod 4)) false ∘ₗ
          differential ℤ kink ∘ₗ zeroPart := by
    apply eq_of_forall_basis
    decide +kernel
  have h0 : zeroPart w = w := by
    funext S
    by_cases hS : S.state (0 : Fin 1) = true
    · simp [zeroPart, hS, hw S hS]
    · simp [zeroPart, hS]
  refine ⟨LinearMap.funLeft ℤ ℤ (fun T => outerState (T.label (Sum.inr (0 : Fin 1)))) w, ?_⟩
  have h := LinearMap.congr_fun key w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h0, hd,
    map_zero, add_zero] at h
  exact h.symm

/-- Non-example. The curls of the unknot diagram with one negative crossing are not positive: their
loops leave the crossing counterclockwise on the over strand. -/
theorem isOver_of_kinkNeg : ∀ d : kinkNeg.Dart, kinkNeg.edge d = kinkNeg.rot d →
    kinkNeg.isOver d = true := by
  decide

end Published3.Khovanov.CurlMapSanity
