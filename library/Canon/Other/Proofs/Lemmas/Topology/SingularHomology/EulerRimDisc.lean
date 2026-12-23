import Canon.Other.Proofs.Lemmas.TQFT.Surface.PantsBandEuler
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAttach

/-!
# A disc attached along its whole rim

A closed set and a disc that meets it in its rim have together one more than the Euler
characteristic of the set.

## Main results

* `Canon.HasEulerChar.union_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- A disc that meets a closed set in its rim adds one to the Euler characteristic. -/
theorem HasEulerChar.union_disc {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : IsClosed A) {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1))
    (hi : InjOn f (closedBall 0 1)) (hfA : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ A ↔ ‖z‖ = 1) {a : ℤ}
    (ha : HasEulerChar A a) : HasEulerChar ↥(A ∪ f '' closedBall 0 1) (a + 1) := by
  set S := A ∪ f '' closedBall 0 1
  have hfc : Continuous fun z : closedBall (0 : ℂ) 1 => f z :=
    continuousOn_iff_continuous_domRestrict.1 hf
  let g : closedBall (0 : ℂ) 1 → S := fun z => ⟨f z, .inr (mem_image_of_mem f z.2)⟩
  have hg : IsClosedEmbedding g := (hfc.subtype_mk _).isClosedEmbedding fun z w h =>
    Subtype.ext (hi z.2 w.2 (congrArg Subtype.val h))
  have hcover : (Subtype.val ⁻¹' A : Set S) ∪ range g = univ := eq_univ_of_forall fun x => by
    rcases x.2 with h | ⟨z, hz, hzx⟩
    · exact .inl h
    · exact .inr ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  have h := HasEulerChar.of_disc (N := (univ : Set (sphere (0 : ℂ) 1))) (J := univ)
    (hA.preimage continuous_subtype_val) hg hcover isOpen_univ
    (fun y => (hfA y y.2).trans ⟨fun h => ⟨⟨y, mem_sphere_zero_iff_norm.2 h⟩, mem_univ _, rfl⟩,
      fun ⟨z, _, hz⟩ => hz ▸ mem_sphere_zero_iff_norm.1 z.2⟩)
    (subset_univ _) ⟨fun q => q.2, continuous_snd⟩ (fun _ => rfl) (fun _ => mem_univ _)
    (fun _ _ _ => rfl) (ha.of_homeomorph (subsetHomeomorph subset_union_left))
    ((TQFT.hasEulerChar_sphere one_pos).of_homeomorph (Homeomorph.Set.univ _).symm)
  simpa using h

end Canon

end
