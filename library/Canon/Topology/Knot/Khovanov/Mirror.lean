import Canon.Topology.Knot.Khovanov.Presents
import Canon.Topology.Knot.Invariant.Symmetry


open Function

/-- The reflection of `ℝ³` in the plane `x₂ = 0` is an involution. -/
theorem ParametrizedKnot.mirrorMap_mirrorMap (x : EuclideanSpace ℝ (Fin 3)) :
    ParametrizedKnot.mirrorMap (ParametrizedKnot.mirrorMap x) = x := by
  ext k
  fin_cases k
  · simp [ParametrizedKnot.mirrorMap]
  · simp [ParametrizedKnot.mirrorMap]
  · simp [ParametrizedKnot.mirrorMap]
    ring

/-- The mirror image `L!` of a parametrized link: its image under the reflection of `ℝ³` in the
plane `x₂ = 0`. -/
noncomputable def ParametrizedLink.mirror {n : ℕ} (L : ParametrizedLink n) : ParametrizedLink n :=
  have hf : Injective ParametrizedKnot.mirrorMap :=
    Involutive.injective ParametrizedKnot.mirrorMap_mirrorMap
  { toFun := fun z => ParametrizedKnot.mirrorMap (L.toFun z)
    injective' := hf.comp L.injective'
    contDiff' := fun i => ParametrizedKnot.mirrorMap.contDiff.comp (L.contDiff' i)
    deriv_ne_zero' := fun i t h => by
      have hd : DifferentiableAt ℝ (fun t => L.toFun (i, Circle.exp t)) t := by
        by_contra h'; exact L.deriv_ne_zero' i t (deriv_zero_of_not_differentiableAt h')
      change deriv (⇑ParametrizedKnot.mirrorMap ∘ fun t => L.toFun (i, Circle.exp t)) t = 0 at h
      rw [(ParametrizedKnot.mirrorMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv] at h
      exact L.deriv_ne_zero' i t (hf (h.trans ParametrizedKnot.mirrorMap.map_zero.symm)) }

/-- Isotopic links have isotopic mirror images. -/
theorem ParametrizedLink.Isotopic.mirror {n : ℕ} {L L' : ParametrizedLink n}
    (h : L.Isotopic L') : L.mirror.Isotopic L'.mirror := by
  obtain ⟨I, F, hF, a, ha, b, hb, rfl, rfl⟩ := h
  refine ⟨I, fun u => (F u).mirror, fun i => ⟨(hF i).1, ?_⟩, a, ha, b, hb, rfl, rfl⟩
  exact ParametrizedKnot.mirrorMap.contDiff.comp_contDiffOn (hF i).2

namespace Khovanov.PlaneDiagram

variable (D : PlaneDiagram)

/-- The mirror image `D!` of a link diagram `D`: the same oriented plane curves with the same
parametrization, every height negated, so that the crossings are those of `D` and the over and
under branches are exchanged at each of them.
See more: standard textbooks -/
def mirrorImage : PlaneDiagram where
  n := D.n
  toFun i t := ((D.toFun i t).1, -(D.toFun i t).2)
  smooth i := (D.smooth i).fst.prodMk (D.smooth i).snd.neg
  periodic i t := by simp only [D.periodic i t]
  eq i j s t h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact D.eq i j s t (Prod.ext h1 (neg_injective h2))
  deriv_ne_zero i t := D.deriv_ne_zero i t
  no_triple i j k s t u h h' := by
    rcases D.no_triple i j k s t u h h' with e | e | e
    · exact Or.inl (congrArg (fun p : (ℝ × ℝ) × ℝ => (p.1, -p.2)) e)
    · exact Or.inr (Or.inl (congrArg (fun p : (ℝ × ℝ) × ℝ => (p.1, -p.2)) e))
    · exact Or.inr (Or.inr (congrArg (fun p : (ℝ × ℝ) × ℝ => (p.1, -p.2)) e))
  transverse i j s t h hne :=
    D.transverse i j s t h fun e => hne (congrArg (fun p : (ℝ × ℝ) × ℝ => (p.1, -p.2)) e)
  finite := D.finite.subset fun _ ⟨i, j, s, t, hs, ht, hne⟩ =>
    ⟨i, j, s, t, hs, ht, fun e => hne (congrArg (fun p : (ℝ × ℝ) × ℝ => (p.1, -p.2)) e)⟩

end Khovanov.PlaneDiagram
