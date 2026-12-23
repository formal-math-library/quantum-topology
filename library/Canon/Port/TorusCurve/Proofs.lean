/-
Simple closed curves on the torus: proof of their classification up to ambient isotopy.
-/
import Canon.Port.TorusCurve.Statements
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusCurve

/-!
# Essential simple closed curves on the torus: proof
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Port

/-- An essential simple closed curve on the torus is ambient isotopic to a slope curve.

Route: `Port.exists_areAmbientIsotopic_torusCurve`. A linear automorphism of the torus reduces
the bidegree to a multiple of the longitude's; a smooth curve beside the given one is carried to
the longitude by twists, and this diffeomorphism is linear up to isotopy by Baer's theorem on the
torus, `Port.areIsotopic_refl_of_homotopic_id`, where a shorter published argument works with
lifts to the universal cover. The family of homeomorphisms comes from the slices of a level
preserving homeomorphism of the cylinder. -/
theorem exists_ambientIsotopic_torusSlopeCurve_proved (C : Set (Circle × Circle))
    (hC : Surface.IsSimpleClosedCurve C) (hessential : ¬ Surface.IsContractibleCurve C) :
    ∃ (p q : ℤ) (h : IsCoprime p q),
      Knot.AmbientIsotopic C (Set.range (Skein.torusSlopeCurve p q h)) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨p, q, hpq, g, ⟨F, hF, hF0, hF1⟩, hg⟩ := exists_areAmbientIsotopic_torusCurve
    (C := range γ)
    ⟨⟨γ, hγ.continuous⟩, hγ, rfl, fun hn => hessential ⟨⟨γ, hγ.continuous⟩, hγ, rfl, hn⟩⟩
  have hsymm : ∀ t x, F.symm (t, x) = (t, (F.symm (t, x)).2) := fun t x => by
    refine Prod.ext ?_ rfl
    have h := hF (F.symm (t, x))
    rw [F.apply_symm_apply] at h
    exact h.symm
  have hfun : ∀ t x, F (t, x) = (t, (F (t, x)).2) := fun t x => Prod.ext (hF (t, x)) rfl
  let k : I → Circle × Circle ≃ₜ Circle × Circle := fun t =>
    { toFun := fun x => (F (t, x)).2
      invFun := fun x => (F.symm (t, x)).2
      left_inv := fun x => by
        show (F.symm (t, (F (t, x)).2)).2 = x
        rw [← hfun t x, F.symm_apply_apply]
      right_inv := fun x => by
        show (F (t, (F.symm (t, x)).2)).2 = x
        rw [← hsymm t x, F.apply_symm_apply] }
  refine ⟨q, p, hpq.symm, k, continuous_snd.comp F.continuous, ?_, ?_⟩
  · exact Homeomorph.ext fun x => congrArg Prod.snd (hF0 x)
  · exact (image_congr fun x _ => congrArg Prod.snd (hF1 x)).trans hg

end Port

end
