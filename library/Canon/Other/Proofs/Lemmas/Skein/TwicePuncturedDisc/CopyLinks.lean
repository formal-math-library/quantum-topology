import Canon.Other.Proofs.Lemmas.Skein.Diagram.Product
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.FigureEightResolution
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.StandardLoops

/-!
# Parallel copies of the standard loops at one height

Distinct parallel copies of the three standard loops at a common height, framed vertically, form a
link whose class is the product of the classes of their loops.

## Main definitions

* `Canon.Skein.TwicePuncturedDisc.copyPoint`: the planar coordinates of the copies.

## Main results

* `Canon.Skein.TwicePuncturedDisc.mk_copies`: the class of the copies at any height.
-/

noncomputable section

open Real Set Function
open scoped ContDiff Manifold

namespace Canon.Skein.TwicePuncturedDisc

variable {n : ℕ}

/-- The copies of standard loops numbered by `p`. -/
def copyPoint (p : Fin n → Fin 3 × ℕ) (i : Fin n) (t : ℝ) : ℝ × ℝ :=
  circlePoint (centre (p i).1) (copyRadius (p i).1 (p i).2) t

/-- Distinct copies at one height form a link. -/
lemma isDiscLink_copies {p : Fin n → Fin 3 × ℕ} (hp : Injective p) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) : IsDiscLink (copyPoint p) fun _ _ => z := by
  have hr := fun i => (admissible_radius (copyRadius_admissible (p i).1 (p i).2)).1
  refine ⟨fun i => contDiff_circlePoint _ _, fun _ => contDiff_const,
    fun i t => ((copyCurve (p i).1 (p i).2).toFun t).2, fun _ _ => hz, fun i t => ?_,
    fun _ _ => rfl, fun i j s t e _ => ?_, fun i t => ?_⟩
  · simp [copyPoint, circlePoint, mul_add]
  · rcases eq_or_ne i j with rfl | hij
    · exact ⟨rfl, circlePoint_injective (hr i).ne' s t e⟩
    · exact absurd ⟨t, Subtype.ext e.symm⟩ (Set.disjoint_left.1
        (disjoint_copyCurve (i := (p i).1) (j := (p i).2) (i' := (p j).1) (j' := (p j).2)
          fun h => hij (hp (by simpa [Prod.ext_iff] using h))) ⟨s, rfl⟩)
  · intro h0
    have hd := (hasDerivAt_circlePoint (centre (p i).1) (copyRadius (p i).1 (p i).2) t).deriv
    rw [show copyPoint p i = circlePoint (centre (p i).1) (copyRadius (p i).1 (p i).2) from rfl,
      hd, Prod.mk_eq_zero] at h0
    have := sin_sq_add_cos_sq (2 * π * t)
    simp [(hr i).ne', pi_ne_zero] at h0
    rw [h0.1, h0.2] at this
    norm_num at this

/-- Copies at one height are the product of their loops. -/
theorem mk_copies {p : Fin n → Fin 3 × ℕ} (hp : Injective p) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra.mk orientation R A (discLink 1 one_ne_zero (isDiscLink_copies hp hz)) =
      (List.ofFn fun i => SkeinAlgebra.mk orientation R A
        (standardLoop (p i).1).flatLift).prod := by
  let D : SimpleDiagram 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
    ⟨n, fun i => copyCurve (p i).1 (p i).2, fun i j hij => disjoint_copyCurve fun h =>
      hij (hp (by simpa [Prod.ext_iff] using h)), fun i => by
      obtain ⟨_, _, _, _, a, ha, hin⟩ :=
        admissible_radius (copyRadius_admissible (p i).1 (p i).2)
      exact not_boundsDisc_circleCurve _ _ _ _ ha hin⟩
  have hhalf : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hiso : SkeinAlgebra.mk orientation R A (discLink 1 one_ne_zero (isDiscLink_copies hp hz)) =
      SkeinAlgebra.mk orientation R A D.flatLift := by
    refine (SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ ?_).trans (SkeinAlgebra.mk_eq_of_isIsotopic
      _ _ _ (FramedLink.isIsotopic_of_band_eq
        (L := discLink 1 one_ne_zero (isDiscLink_copies hp hhalf)) (L' := D.flatLift)
        (Equiv.refl (Fin n)) fun (i : Fin n) => funext fun t =>
          flatBand_eq (copyCurve (p i).1 (p i).2) t))
    exact isIsotopic_discLink (fun _ => 1) (fun i q => copyPoint p i q.2)
      (fun _ q => (1 - q.1) * z + q.1 * (1 / 2)) contDiff_const
      (fun i => (contDiff_circlePoint _ _).comp contDiff_snd) (fun _ => by fun_prop)
      (fun _ _ => one_ne_zero)
      (fun u hu => isDiscLink_copies hp
        (z := (1 - u) * z + u * (1 / 2))
        ⟨lt_blend hu.1 hu.2 hz.1 (by norm_num), blend_lt hu.1 hu.2 hz.2 (by norm_num)⟩)
      ⟨rfl, fun _ _ => ⟨rfl, by simp⟩⟩ ⟨rfl, fun _ _ => ⟨rfl, by simp⟩⟩
  rw [hiso, D.mk_flatLift_eq_prod orientation R A]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
    SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (isIsotopic_copyCurve (p i).1 (p i).2).flatLift))

end Canon.Skein.TwicePuncturedDisc

end
