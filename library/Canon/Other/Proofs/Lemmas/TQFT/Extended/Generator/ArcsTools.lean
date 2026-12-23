import Canon.Other.Proofs.Lemmas.TQFT.Extended.ArcIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ConnectedShape
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Profile

/-!
# Bordisms made of arcs

A bordism is made of arcs if and only if it has no circle. This holds for the bordism of a curve
profile whose function has at most one zero at which its derivative in position vanishes: a circle
has two.

## Main results

* `MooreBordism.isArcs_iff_circles_eq_empty`.
* `Bord2.CurveProfile.isArcs_bordism`.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

namespace MooreBordism

variable {M N : MooreBordism X Y} {γ : ℝ → ℝ × BordismAmbient}

/-- A curve is a circle or an arc. -/
theorem IsCurve.periodic_or_injective (hγ : M.IsCurve γ) :
    Injective γ ∨ ∃ T > 0, Periodic γ T := by
  rcases IsUnitCurve.periodic_or_injective (M.toSubmanifold.isSubmanifold.image_equiv _) hγ with
    hi | ⟨T, hT, hper, -⟩
  · exact Or.inl (Injective.of_comp hi)
  · exact Or.inr ⟨T, hT, fun s ↦ timeSpaceEquiv.injective (hper s)⟩

/-- A bordism is made of arcs exactly if it has no circle. -/
theorem isArcs_iff_circles_eq_empty : M.IsArcs ↔ M.circles = ∅ := by
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun C hC ↦ ?_, fun h γ hγ ↦ ?_⟩
  · obtain ⟨γ, T, hγ, hT, hper, -⟩ := hC
    exact hT.ne' (h γ hγ (by simpa using hper 0) )
  · refine hγ.periodic_or_injective.resolve_right fun ⟨T, hT, hper⟩ ↦ ?_
    exact eq_empty_iff_forall_notMem.1 h _ ⟨γ, T, hγ, hT, hper, rfl⟩

end MooreBordism

namespace Bord2

variable {p q : ℝ → ℝ} {a : ε}

/-- The derivative of a curve on the line: a change of time and one of position. -/
theorem exists_lineCurve_deriv {G : ℝ × ℝ → ℝ} (hG : IsRegularFunction G)
    {γ : ℝ → ℝ × BordismAmbient} (hγ : ContDiff ℝ ∞ γ)
    (hmem : ∀ t, γ t ∈ (lineCurve hG a).carrier) (t : ℝ) :
    deriv γ t = ((deriv γ t).1, firstCoord (deriv γ t).2 • firstAxis) ∧
      fderiv ℝ G ((γ t).1, firstCoord (γ t).2) ((deriv γ t).1, firstCoord (deriv γ t).2) = 0 := by
  have hd := (hγ.differentiable (by simp) t).hasDerivAt
  have hπ := (((ContinuousLinearMap.fst ℝ ℝ BordismAmbient).prod
    (firstCoord.comp (ContinuousLinearMap.snd ℝ ℝ BordismAmbient))).hasFDerivAt).comp_hasDerivAt
      t hd
  refine ⟨Prod.ext rfl ?_, ?_⟩
  · have h1 := ((ContinuousLinearMap.smulRight (firstCoord.comp (ContinuousLinearMap.snd ℝ ℝ
      BordismAmbient)) firstAxis).hasFDerivAt).comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun s ↦ (γ s).2) (deriv γ t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ BordismAmbient).hasFDerivAt.comp_hasDerivAt t hd
    have e : (fun s ↦ (γ s).2) = fun s ↦ firstCoord (γ s).2 • firstAxis :=
      funext fun s ↦ ((mem_lineCurve hG).1 (hmem s)).2.symm
    rw [e] at h2
    exact h2.unique h1
  · have h3 := ((hG.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hπ
    have e : (G ∘ fun s ↦ ((γ s).1, firstCoord (γ s).2)) = fun _ ↦ 0 :=
      funext fun s ↦ ((mem_lineCurve hG).1 (hmem s)).1
    exact h3.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall
      fun s ↦ congrFun e s))

/-- The bordism of a curve profile whose function has at most one zero with vanishing derivative
in position is made of arcs. -/
theorem CurveProfile.isArcs_bordism (γ : CurveProfile p q) (hX : IsLineEnd X p a)
    (hY : IsLineEnd Y q a)
    (h : {x | γ.fn x = 0 ∧ fderiv ℝ γ.fn x (0, 1) = 0}.Subsingleton) :
    (γ.bordism hX hY).IsArcs := fun δ hδ ↦ by
  refine hδ.periodic_or_injective.resolve_right fun ⟨T, hT, hper⟩ ↦ ?_
  set u := fun s ↦ (δ s).1
  set π := fun s ↦ ((δ s).1, firstCoord (δ s).2)
  have hu : Continuous u := hδ.contDiff.continuous.fst
  have hd := fun s ↦ (hδ.contDiff.differentiable (by simp) s).hasDerivAt
  have key : ∀ s, IsExtrFilter u (𝓝 s) s → π s ∈ {x | γ.fn x = 0 ∧ fderiv ℝ γ.fn x (0, 1) = 0} := by
    intro s hs
    obtain ⟨h1, h2⟩ := exists_lineCurve_deriv γ.regular hδ.contDiff hδ.mem s
    have h0 : (deriv δ s).1 = 0 := by
      have := IsLocalExtr.hasDerivAt_eq_zero (f := u) hs
        ((ContinuousLinearMap.fst ℝ ℝ BordismAmbient).hasFDerivAt.comp_hasDerivAt s (hd s))
      simpa using this
    refine ⟨((mem_lineCurve γ.regular).1 (hδ.mem s)).1, ?_⟩
    have hne : firstCoord (deriv δ s).2 ≠ 0 := fun hc ↦
      MooreBordism.CurveMatch.deriv_source_ne_zero hδ s (by rw [h1, h0, hc, zero_smul]; rfl)
    have := h2
    rw [h0, show ((0 : ℝ), firstCoord (deriv δ s).2) = firstCoord (deriv δ s).2 • ((0 : ℝ), (1 : ℝ))
      by simp, map_smul, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left hne
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0 : ℝ) T) (nonempty_Icc.2 hT.le)
    hu.continuousOn
  obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (0 : ℝ) T) (nonempty_Icc.2 hT.le)
    hu.continuousOn
  have hmin : ∀ s, u m ≤ u s := fun s ↦ by
    obtain ⟨s', hs', e⟩ := hper.exists_mem_Ico₀ hT s
    exact (hm ⟨hs'.1, hs'.2.le⟩).trans_eq (congrArg Prod.fst e.symm)
  have hmax : ∀ s, u s ≤ u M := fun s ↦ by
    obtain ⟨s', hs', e⟩ := hper.exists_mem_Ico₀ hT s
    exact (congrArg Prod.fst e).trans_le (hM ⟨hs'.1, hs'.2.le⟩)
  have hmM := h (key m (Or.inl (Eventually.of_forall hmin)))
    (key M (Or.inr (Eventually.of_forall hmax)))
  have hconst : ∀ s, u s = u m := fun s ↦
    le_antisymm ((hmax s).trans_eq (congrArg Prod.fst hmM).symm) (hmin s)
  have hall : ∀ s, δ s = δ m := fun s ↦ by
    have hs : π s = π m := h (key s (Or.inl (Eventually.of_forall fun r ↦ by simp [hconst])))
      (key m (Or.inl (Eventually.of_forall hmin)))
    have e1 := ((mem_lineCurve γ.regular).1 (hδ.mem s)).2
    have e2 := ((mem_lineCurve γ.regular).1 (hδ.mem m)).2
    refine Prod.ext (congrArg Prod.fst hs :) ?_
    rw [← e1, ← e2, show firstCoord (δ s).2 = firstCoord (δ m).2 from congrArg Prod.snd hs]
  exact MooreBordism.CurveMatch.deriv_source_ne_zero hδ 0 (by rw [funext hall]; simp)

end Bord2

end Canon
