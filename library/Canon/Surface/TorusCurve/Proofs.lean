/-
Proofs of the statements about loops and simple closed curves on the torus.
-/
import Canon.Surface.TorusCurve.Statements
import Canon.Models.TorusLoopHomology
import Canon.Lemmas.Surface.SimpleLoopTorus

/-!
# Loops and curves on the torus: proofs

A loop on the torus is homotopic to the linear curve with the same two coordinate degrees.  The
class of an embedded essential loop is primitive, and two parametrisations of a curve differ by a
homeomorphism of the circle, which changes the class by a sign at most.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Topology FirstHomology

namespace Surface

/-- Every loop on the torus is freely homotopic to a `(p, q)`-curve.

Route: a self-map of the circle is determined up to homotopy by its degree; apply this to the two
coordinates of the loop and of the curve `z ↦ (z ^ p, z ^ q)`, with `p` and `q` the two degrees. -/
theorem exists_homotopic_torusCurve_proved (γ : C(Circle, Circle × Circle)) :
    ∃ p q : ℤ, γ.Homotopic
      ⟨fun z : Circle => (z ^ p, z ^ q), (continuous_zpow p).prodMk (continuous_zpow q)⟩ := by
  refine ⟨Torus.loopClass γ 0, Torus.loopClass γ 1, ?_⟩
  have h1 : (ContinuousMap.fst.comp γ).Homotopic
      (ContinuousMap.fst.comp (torusCurve (Torus.loopClass γ 0) (Torus.loopClass γ 1))) :=
    Circle.homotopic_of_degree_eq (congrFun (Torus.loopClass_slopeMap _ _) 0).symm
  have h2 : (ContinuousMap.snd.comp γ).Homotopic
      (ContinuousMap.snd.comp (torusCurve (Torus.loopClass γ 0) (Torus.loopClass γ 1))) :=
    Circle.homotopic_of_degree_eq (congrFun (Torus.loopClass_slopeMap _ _) 1).symm
  exact h1.prodMk h2

/-- A simple closed curve on the torus which is not null-homotopic has a slope.

Route: the coordinate degrees of one parametrisation are coprime, because an injective loop which
unrolls into the punctured plane winds at most once; they determine the loop on first homology,
and another parametrisation changes them by a sign at most. -/
theorem exists_hasTorusSlope_proved {C : Set (Circle × Circle)} (hC : IsSimpleClosedCurve C)
    (hess : ¬ IsContractibleCurve C) : ∃ r : OnePoint ℚ, HasTorusSlope C r := by
  obtain ⟨g, hg, hgC⟩ := hC
  let γ : C(Circle, Circle × Circle) := ⟨g, hg.continuous⟩
  have hne : Torus.loopClass γ ≠ 0 := fun h =>
    hess ⟨γ, hg, hgC, Torus.loopClass_eq_zero_iff.1 h⟩
  have hcop := SimpleLoop.isCoprime_loopClass_of_injective γ hg.injective hne
  refine ⟨Slope.ofPair (Torus.loopClass γ 0) (Torus.loopClass γ 1), ⟨g, hg, hgC⟩, _, _, hcop, rfl,
    fun δ hδ hr => ?_⟩
  -- a second parametrisation differs by a homeomorphism of the circle
  have hγ : IsEmbedding γ := hg
  let s : Circle ≃ₜ Circle := hδ.toHomeomorph.trans
    ((Homeomorph.setCongr (hr.trans hgC.symm)).trans hγ.toHomeomorph.symm)
  have hs : δ = γ.comp (s : C(Circle, Circle)) := by
    refine ContinuousMap.ext fun z => ?_
    have e : hγ.toHomeomorph (s z) =
        (Homeomorph.setCongr (hr.trans hgC.symm)) (hδ.toHomeomorph z) :=
      Homeomorph.apply_symm_apply _ _
    exact (congrArg Subtype.val e).symm
  have key : ∀ p q : ℤ, torusLoopHomology (torusCurve p q) =
      p • torusLoopHomology (torusCurve 1 0) + q • torusLoopHomology (torusCurve 0 1) :=
    fun p q => ModuleCat.hom_ext (H1map_torusCurve p q)
  have hδeq : torusLoopHomology δ =
      torusLoopHomology (torusCurve (Torus.loopClass δ 0) (Torus.loopClass δ 1)) :=
    ModuleCat.hom_ext (H1map_eq_torusCurve δ)
  rw [hδeq, key]
  rcases Torus.loopClass_comp_homeomorph γ s with e | e <;> rw [← hs] at e <;> rw [e]
  · exact Or.inl rfl
  · exact Or.inr (by rw [Pi.neg_apply, Pi.neg_apply, neg_smul, neg_smul, neg_add])

end Surface
