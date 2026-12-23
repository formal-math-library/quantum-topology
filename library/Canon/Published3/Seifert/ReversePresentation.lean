/-
The oppositely oriented Seifert manifold.
-/
import Canon.Lemmas.Links3.Seifert.Presentation

/-!
# Reversing the orientation of a Seifert manifold

Reversing the direction of the fibres turns a presentation of an oriented Seifert manifold into one
of the same manifold with the opposite orientation, with the negatives of the slopes.

## Main definitions

* `Published3.SeifertPresentation.reverse P`: the presentation with the fibres reversed.
-/

open scoped Manifold

namespace Published3.SeifertPresentation

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {α β : Fin (n + 2) → ℤ}

/-- The **reverse** of a presentation of an oriented Seifert manifold: the same pieces of the
manifold with the opposite orientation, the direction of the fibres of the circle bundle and of the
cores of the solid tori being reversed.  The slopes `α_i/β_i` become `-α_i/β_i`.

See more: wilkes-profinite-rigidity-seifert p.23
Convention: stated for presentations over the sphere; the base keeps its orientation. -/
noncomputable def reverse (P : SeifertPresentation o α β) :
    SeifertPresentation (-o) (fun i => -α i) β where
  bundle x := P.bundle (x.1, x.2⁻¹)
  tube i x := P.tube i (x.1, x.2⁻¹)
  a := P.a
  b i := -P.b i
  det_eq_one i := by linarith [P.det_eq_one i]
  isDehnFillingGluing := by
    refine isDehnFillingGluing_comp P.isDehnFillingGluing
      ((Homeomorph.refl _).prodCongr (Homeomorph.inv Circle))
      (fun _ => (Homeomorph.refl _).prodCongr (Homeomorph.inv Circle)) (fun i => ?_)
      (fun _ _ => Iff.rfl) fun i u => ?_
    · ext x
      refine ⟨?_, fun hx => ⟨(x.1, x.2⁻¹), hx, Prod.ext rfl (inv_inv x.2)⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact hy
    · have h := P.tube_boundary i u 1
      simp only [one_zpow, mul_one] at h
      refine Eq.trans ?_ (h.trans ?_)
      · exact congrArg (P.tube i) (Prod.ext rfl inv_one)
      · exact congrArg P.bundle (Prod.ext rfl (by simp))
  tube_boundary i u w := by
    rw [P.tube_boundary]
    exact congrArg P.bundle (Prod.ext (by simp) (by simp [mul_comm]))
  isPositive := by
    obtain ⟨f, hf, hs⟩ := P.isPositive
    refine ⟨fun y => f !₂[y 0, y 1, 0 - y 2], fun y h => ?_, fun y hy =>
      hasLocalSign_reflect 0 (fun z => rfl) (hs _ hy)⟩
    refine (hf !₂[y 0, y 1, 0 - y 2] h).trans (congrArg P.bundle (Prod.ext rfl ?_))
    exact (congrArg Circle.exp (zero_sub _)).trans (Circle.exp_neg _)

end Published3.SeifertPresentation
