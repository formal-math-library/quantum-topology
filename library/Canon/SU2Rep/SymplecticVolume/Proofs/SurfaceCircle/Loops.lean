/-
Fundamental groups along homeomorphisms and the two notions of a represented loop.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Other.Proofs.Skein.LoopClass
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Loops along homeomorphisms

A homeomorphism gives an isomorphism of fundamental groups, and an element that represents a map
of the circle represents, in the sense of closed curves of period one, every closed curve that
runs like that map.

## Main results

* `ConjectureProofs.SymplecticVolume.exists_mulEquiv_mapOfEq`: the isomorphism.
* `ConjectureProofs.SymplecticVolume.loopRepresents_mapOfEq`: the represented curves.
-/

open CategoryTheory
open scoped unitInterval

namespace ConjectureProofs.SymplecticVolume

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism induces an isomorphism of fundamental groups. -/
theorem exists_mulEquiv_mapOfEq (f : X ≃ₜ Y) {x : X} {y : Y} (h : f x = y) :
    ∃ e : FundamentalGroup X x ≃* FundamentalGroup Y y,
      ∀ p, e p = FundamentalGroup.mapOfEq (f : C(X, Y)) h p := by
  subst h
  have hb : Function.Bijective (FundamentalGroup.map (f : C(X, Y)) x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      f.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _
  refine ⟨MulEquiv.ofBijective _ hb, fun p => ?_⟩
  simp [FundamentalGroup.mapOfEq_apply]
  rfl

/-- An element representing a map of the circle represents every closed curve running like it. -/
theorem loopRepresents_of_representsLoop {x₀ : X} {g : FundamentalGroup X x₀} {c : C(Circle, X)}
    (hg : FundamentalGroup.RepresentsLoop g c) {γ : ℝ → X}
    (hγ : ∀ t, γ t = c (Circle.exp (2 * Real.pi * t))) : Canon.LoopRepresents γ g := by
  obtain ⟨q, hq⟩ := hg
  have h0 : γ 0 = c 1 := by simp [hγ 0]
  refine ⟨(FundamentalGroup.circleLoop c).cast h0 h0, q.cast rfl h0, fun t => (hγ t).symm, ?_⟩
  have hg' := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm hq
  rw [MulEquiv.symm_apply_apply] at hg'
  rw [hg']
  suffices key : ∀ (y : X) (h : y = c 1),
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
          (FundamentalGroup.fromPath (.mk (FundamentalGroup.circleLoop c))) =
        FundamentalGroup.fromPath (.mk (((q.cast rfl h).trans
          ((FundamentalGroup.circleLoop c).cast h h)).trans (q.cast rfl h).symm)) from key _ h0
  rintro y rfl
  simp only [Path.cast_rfl_rfl]
  simp [FundamentalGroup.fundamentalGroupMulEquivOfPath, Groupoid.isoEquivHom,
    Iso.conj, Iso.homCongr, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    -Groupoid.inv_eq_inv]
  rfl

/-- The image of an element representing a map of the circle represents the image curves. -/
theorem loopRepresents_mapOfEq {x₀ : X} {g : FundamentalGroup X x₀} {c : C(Circle, X)}
    (hg : FundamentalGroup.RepresentsLoop g c) (f : C(X, Y)) {y₀ : Y} (hf : f x₀ = y₀) {γ : ℝ → Y}
    (hγ : ∀ t, γ t = f (c (Circle.exp (2 * Real.pi * t)))) :
    Canon.LoopRepresents γ (FundamentalGroup.mapOfEq f hf g) := by
  subst hf
  refine loopRepresents_of_representsLoop (c := f.comp c) ?_ hγ
  simpa [FundamentalGroup.mapOfEq_apply] using hg.map f

end ConjectureProofs.SymplecticVolume
