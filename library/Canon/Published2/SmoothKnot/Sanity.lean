import Canon.Published2.SmoothKnot
import Canon.Knot.Standard
import Canon.Lemmas.Surface.CircleImmersion

/-!
# Tests for smooth knots as links

The link has the points of the knot, every link with one component comes from exactly one smoothly
embedded circle, and the plane circle gives the standard unknot with its standard direction.
-/

namespace Published2.SmoothKnotSanity

open scoped Manifold ContDiff
open Set Function Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The points of the link are the points of the knot. -/
theorem carrier_toLink (γ : Circle → M) (hγ : ContMDiff (𝓡 1) I ∞ γ) (hinj : Injective γ)
    (hd : ∀ z, Injective (mfderiv (𝓡 1) I γ z)) :
    (SmoothKnot.toLink γ hγ hinj hd).carrier = range γ := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range]
  refine ⟨fun ⟨_, t, ht⟩ => ⟨_, ht⟩, fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨0, t, hz⟩

/-- **Smooth knots are the links with one component.** Every link with exactly one component comes
from exactly one smoothly embedded circle. -/
theorem existsUnique_toLink_eq (K : Link I M 1) :
    ∃! γ : Circle → M, ∃ (hγ : ContMDiff (𝓡 1) I ∞ γ) (hinj : Injective γ)
      (hd : ∀ z, Injective (mfderiv (𝓡 1) I γ z)), SmoothKnot.toLink γ hγ hinj hd = K := by
  obtain ⟨γ, hγ, hd, -, hexp⟩ := Surface.CircleImmersion.exists_of_periodic (K.contMDiff 0)
    (K.periodic 0) (K.mfderiv_ne_zero 0)
  have hinj : Injective γ := fun z w hzw => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [hexp, hexp] at hzw
    obtain ⟨k, hk⟩ := (K.injective hzw).2
    exact Circle.exp_eq_exp.mpr ⟨k, by linarith⟩
  refine ⟨γ, ⟨hγ, hinj, hd, ?_⟩, ?_⟩
  · ext i t
    rw [Subsingleton.elim i 0]
    exact hexp t
  · rintro γ' ⟨_, _, _, rfl⟩
    funext z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (hexp t).symm

/-- The unit circle of the plane `z = 0`, run anticlockwise, gives the standard unknot. -/
theorem exists_toLink_eq_unknot :
    ∃ (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun z : Circle => !₂[(z : ℂ).re, (z : ℂ).im, 0])
      (hinj : Injective fun z : Circle => !₂[(z : ℂ).re, (z : ℂ).im, 0])
      (hd : ∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun z : Circle => !₂[(z : ℂ).re, (z : ℂ).im, 0]) z)),
      SmoothKnot.toLink _ hγ hinj hd = unknot := by
  obtain ⟨γ, ⟨hγ, hinj, hd, h⟩, -⟩ := existsUnique_toLink_eq unknot
  have e : γ = fun z : Circle => !₂[(z : ℂ).re, (z : ℂ).im, 0] := by
    funext z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h1 : γ (Circle.exp t) = unknot 0 t := congrArg (fun K => K 0 t) h
    rw [h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  subst e
  exact ⟨hγ, hinj, hd, h⟩

end Published2.SmoothKnotSanity
