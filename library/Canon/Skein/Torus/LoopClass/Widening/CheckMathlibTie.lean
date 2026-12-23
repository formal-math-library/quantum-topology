import Canon.Skein.Torus.LoopClass
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace LoopClass.Sanity

open Real

/-- For maps `f, g : S¹ → X`, the closed curves `s ↦ f(e^{2πis})` and `s ↦ g(e^{2πis})` are
freely homotopic (a continuous `F : ℝ × ℝ → X` with `1`-periodic slices from one to the other)
exactly when `f` and `g` are homotopic as maps of the circle. One way, a homotopy `H` of
`f, g` gives `F(t, s) = H(t, e^{2πis})` (time clamped to `[0, 1]`); the other way, `F` is
constant on the fibres of the open quotient map `(t, s) ↦ (t, e^{2πis})`, so descends to
`ℝ × S¹`, and its restriction to `[0, 1] × S¹` is a homotopy from `f` to `g`.
Catalogue: qt-def-simple-closed-curve-an-element-of-1-freely-homotopic-to-one. -/
theorem freelyHomotopicLoops_iff_homotopic {X : Type*} [TopologicalSpace X] (f g : C(Circle, X)) :
    FreelyHomotopicLoops (fun s ↦ f (Circle.exp (2 * π * s))) (fun s ↦ g (Circle.exp (2 * π * s)))
      ↔ ContinuousMap.Homotopic f g := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have he : IsOpenQuotientMap (fun s : ℝ ↦ Circle.exp (2 * π * s)) :=
    Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.comp
      (Homeomorph.mulLeft₀ (2 * π) hπ).isOpenQuotientMap
  constructor
  · rintro ⟨F, hF, h0, h1, hp⟩
    set r : Circle → ℝ := Function.surjInv he.surjective with hr
    have hre (z : Circle) : Circle.exp (2 * π * r z) = z := Function.surjInv_eq he.surjective z
    have hfib (t s : ℝ) : F (t, r (Circle.exp (2 * π * s))) = F (t, s) := by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hre (Circle.exp (2 * π * s)))
      have hs : r (Circle.exp (2 * π * s)) = s + m * 1 :=
        mul_left_cancel₀ hπ (by rw [hm]; ring)
      rw [hs]
      exact (hp t).int_mul m s
    let G : ℝ × Circle → X := fun p ↦ F (p.1, r p.2)
    have hGq : G ∘ Prod.map id (fun s : ℝ ↦ Circle.exp (2 * π * s)) = F := by
      funext p
      exact hfib p.1 p.2
    have hG : Continuous G :=
      (IsOpenQuotientMap.id.prodMap he).continuous_comp_iff.mp (hGq ▸ hF)
    refine ⟨{ toFun := fun p ↦ G ((p.1 : ℝ), p.2)
              continuous_toFun := hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk
                continuous_snd)
              map_zero_left := fun z ↦ ?_
              map_one_left := fun z ↦ ?_ }⟩
    · change F (0, r z) = f z
      rw [h0]
      exact congrArg f (hre z)
    · change F (1, r z) = g z
      rw [h1]
      exact congrArg g (hre z)
  · rintro ⟨H⟩
    refine ⟨fun p ↦ H (Set.projIcc 0 1 zero_le_one p.1, Circle.exp (2 * π * p.2)),
      by fun_prop, fun s ↦ ?_, fun s ↦ ?_, fun t s ↦ ?_⟩
    · change H (Set.projIcc 0 1 zero_le_one 0, _) = f _
      rw [Set.projIcc_left]
      exact H.apply_zero _
    · change H (Set.projIcc 0 1 zero_le_one 1, _) = g _
      rw [Set.projIcc_right]
      exact H.apply_one _
    · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]

end LoopClass.Sanity
