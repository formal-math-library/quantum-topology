import Canon.Other.Proofs.Skein.Stated.Tangle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Paths of framed points over a surface, judged within an interval

A path of framed points of the thickening is a band at a time, within a set of times, when it is
smooth there and has there a velocity that is independent of its vector. This is kept by changes
of the path away from the time, by affine changes of parameter and by passing to smaller sets.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {P Q : ℝ → FramedPoint F} {s s' : Set ℝ} {t : ℝ}

/-- A path of framed points is a band at a time within a set of times: it is smooth there, and it
has a velocity there which is independent of its vector. -/
def IsBandWithinAt (P : ℝ → FramedPoint F) (s : Set ℝ) (t : ℝ) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ) thickeningModel.tangent ∞ P s t ∧
    ∃ v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ,
      HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => (P u).proj) s t v ∧
        LinearIndependent ℝ ![v 1, (P t).vector]

/-- A band within a set is one within every neighbourhood of the time in that set. -/
lemma IsBandWithinAt.mono_of_mem_nhdsWithin (h : IsBandWithinAt P s t) (hs : s ∈ 𝓝[s'] t) :
    IsBandWithinAt P s' t :=
  let ⟨v, hv, hi⟩ := h.2
  ⟨h.1.mono_of_mem_nhdsWithin hs, v, hv.mono_of_mem_nhdsWithin hs, hi⟩

/-- A band within a set is one within each subset. -/
lemma IsBandWithinAt.mono (h : IsBandWithinAt P s t) (hs : s' ⊆ s) : IsBandWithinAt P s' t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin hs)

/-- The band property depends only on the path near the time. -/
lemma IsBandWithinAt.congr (h : IsBandWithinAt P s t) (e : Q =ᶠ[𝓝[s] t] P) (he : Q t = P t) :
    IsBandWithinAt Q s t := by
  obtain ⟨v, hv, hi⟩ := h.2
  refine ⟨h.1.congr_of_eventuallyEq e he, v, hv.congr_of_eventuallyEq (e.fun_comp (·.proj))
    (congrArg (·.proj) he), ?_⟩
  rw [show (Q t).vector = (P t).vector from
    congrArg (fun z : FramedPoint F => z.vector) he]
  exact hi

/-- The band property is kept by an affine change of the parameter. -/
lemma IsBandWithinAt.comp_affine {a d : ℝ} (h : IsBandWithinAt P s (a + d * t)) (hd : d ≠ 0)
    (hm : MapsTo (fun τ => a + d * τ) s' s) : IsBandWithinAt (fun τ => P (a + d * τ)) s' t := by
  obtain ⟨v, hv, hi⟩ := h.2
  have hu : ContDiff ℝ ∞ fun τ : ℝ => a + d * τ := contDiff_const.add
      (contDiff_const.mul contDiff_id)
  have hd' : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ => a + d * τ) s' t
      (d • ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (((hasFDerivAt_id t).const_mul d).const_add a).hasFDerivWithinAt
  refine ⟨h.1.comp t (hu.contMDiff t).contMDiffWithinAt hm, v.comp (d • ContinuousLinearMap.id ℝ ℝ),
    HasMFDerivWithinAt.comp (g := fun u => (P u).proj) (f := fun τ : ℝ => a + d * τ) t hv hd' hm,
    ?_⟩
  have e : (v.comp (d • ContinuousLinearMap.id ℝ ℝ)) 1 = d • v 1 := by
    show v ((d • ContinuousLinearMap.id ℝ ℝ) 1) = d • v 1
    simp [← map_smul]
  rw [e]
  have h2 := hi.units_smul ![Units.mk0 d hd, 1]
  have e' : (![d • v 1, (P (a + d * t)).vector] : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ) =
      ![Units.mk0 d hd, 1] • ![v 1, (P (a + d * t)).vector] := by
    funext j
    fin_cases j <;> simp [Units.smul_def]
  exact e' ▸ h2

/-- An arc of a tangle is a band at every time of the unit interval. -/
lemma Tangle.isBandWithinAt_arc (T : Tangle F) (i : Fin T.numArcs) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsBandWithinAt (T.arc i) (Icc 0 1) t :=
  ⟨T.isTangleBand.smooth i t ht, _,
    ((((Bundle.contMDiff_proj _).comp_contMDiffOn (T.isTangleBand.smooth i)) t
      ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt,
    T.isTangleBand.independent i t ht⟩

/-- A loop of a tangle is a band at every time. -/
lemma Tangle.isBandWithinAt_loop (T : Tangle F) (i : Fin T.numLoops) (t : ℝ) :
    IsBandWithinAt (T.loop i) univ t :=
  ⟨(T.isTangleBand.loops.smooth i t).contMDiffWithinAt, _,
    ((((Bundle.contMDiff_proj _).comp (T.isTangleBand.loops.smooth i))
      t).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
    T.isTangleBand.loops.independent i t⟩

end Canon.Skein

end
