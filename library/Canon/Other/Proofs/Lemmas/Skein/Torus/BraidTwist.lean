import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Skein.Curve.CrossingTorus
import Canon.Other.Proofs.Lemmas.Skein.Torus.HandleTwist

/-!
# Two twists exchange the classes of two curves crossing once

Two simple closed curves of an oriented surface that cross transversely in one point are the
longitude and the meridian of an embedded punctured torus. There the twist along the second, by
one turn in either sense, carries the first to the curve to which the inverse twist along the
first carries the second. So the twist along the second followed by the twist along the first,
in the same sense, carries the class of the first to that of the second.

## Main results

* `Canon.Skein.Torus.inducedMap_twist_twist`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function

namespace Canon.Skein.Torus

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Twists by one turn in the same sense along positive bands about two curves that cross once,
first about the second, carry the class of the first to that of the second. -/
theorem inducedMap_twist_twist (o : ManifoldOrientation (𝓡 2) F) {R : Type*} [CommRing R]
    (A : Rˣ) {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) {e e' : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hp : IsOrientationPreserving planeManifoldOrientation o e)
    (hc : range (fun x => e (x, 0)) = a.range) (he' : IsAnnularBand (𝓡 2) e')
    (hp' : IsOrientationPreserving planeManifoldOrientation o e')
    (hc' : range (fun x => e' (x, 0)) = b.range) {n : ℤ} (hn : n = 1 ∨ n = -1) :
    SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n) (Band.twistHomeomorph he n).injective
        (Band.isOrientationPreserving_twist o he n)
        (SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he' n)
          (Band.twistHomeomorph he' n).injective (Band.isOrientationPreserving_twist o he' n)
          (SkeinAlgebra.mk o R A a.flatLift)) =
      SkeinAlgebra.mk o R A b.flatLift := by
  obtain ⟨a', b', hra, hrb, h0, ht', hone⟩ := exists_shift_crossing ht h1
  obtain ⟨ι, hι, hi, ho, hx₁, hx₂⟩ := exists_embedding_of_transverse o h0 ht' fun s t h =>
    (hone s t h).1
  have hi₁ : ι '' x₁.range = a.range := by
    rw [SimpleClosedCurve.range, ← range_comp, ← hra]
    exact congrArg range (funext hx₁)
  have hi₂ : ι '' x₂.range = b.range := by
    rw [SimpleClosedCurve.range, ← range_comp, ← hrb]
    rcases hx₂ with h | h
    · exact congrArg range (funext h)
    · rw [show ι ∘ x₂.toFun = b'.toFun ∘ Neg.neg from funext h]
      exact (Equiv.neg ℝ).surjective.range_comp b'.toFun
  obtain ⟨-, h₂⟩ := inducedMap_twist A hι hi ho he hp (hc.trans hi₁.symm) (-n)
  obtain ⟨-, h₁⟩ := inducedMap_twist_meridian A hι hi ho he' hp' (hc'.trans hi₂.symm) n
  have hs : slopeClass A (isCoprime_one_left (x := -n)) =
      slopeClass A (isCoprime_one_right (x := -n)) := by
    rcases hn with rfl | rfl
    · exact (slopeClass_neg A (isCoprime_one_left (x := -1)) _).symm
    · rfl
  have hinv : ∀ x : SkeinAlgebra o R A,
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n)
          (Band.twistHomeomorph he n).injective (Band.isOrientationPreserving_twist o he n)
          (SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he (-n))
            (Band.twistHomeomorph he (-n)).injective
            (Band.isOrientationPreserving_twist o he (-n)) x) = x := fun x => by
    refine (SkeinAlgebra.map_comp_apply _ _ _ _ _ _ x).symm.trans
      (Eq.trans ?_ (SkeinAlgebra.map_id_apply x))
    congr 2
    exact funext fun y => by
      simp only [comp_apply, id, ← Band.twist_add he, add_neg_cancel, Band.twist_zero he]
  rw [← SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x₁ a hi₁,
    ← SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x₂ b hi₂]
  exact (congrArg _ (h₁.trans ((congrArg _ hs).trans h₂.symm))).trans (hinv _)

end Canon.Skein.Torus

end
