import Canon.Lemmas.Schoenflies.SphereBall
import Canon.Port.SphereBall.Statements

/-!
# A bicollared sphere in the 3-sphere bounds a ball off a given connected set: proof
-/

open Metric Set

namespace Port

/-- A two-sided sphere in the 3-sphere bounds a ball avoiding a given connected set off it.

Route: `Schoenflies.exists_ball_sphere_disjoint`, which is Brown's generalized Schoenflies
theorem in a stereographic chart centred at a point of the connected set, in place of choosing
between the two complementary balls. -/
theorem exists_ball_boundary_eq_and_disjoint_proved
    (S K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hS₂ : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(S, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).IsTwoSided)
    (hK : IsConnected K) (hd : Disjoint S K) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding f ∧ f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} = S ∧
        Disjoint (range f) K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨g⟩ := hS
  obtain ⟨-, ⟨C⟩⟩ := hS₂
  have hc := C.isOpenEmbedding.comp (g.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  have hmid : (range fun s => (C.toFun ∘ g.symm.prodCongr (Homeomorph.refl ℝ)) (s, 0)) = S := by
    refine subset_antisymm (range_subset_iff.2 fun s => ?_) fun x hx => ⟨g ⟨x, hx⟩, ?_⟩
    · show C.toFun (g.symm s, 0) ∈ S
      rw [C.zero]
      exact (g.symm s).2
    · exact (C.zero _).trans (congrArg Subtype.val (g.symm_apply_apply ⟨x, hx⟩))
  obtain ⟨f, hf, hfS, hfK⟩ := Schoenflies.exists_ball_sphere_disjoint (n := 3) (by norm_num) hc
    hK.isPreconnected hK.nonempty (by rw [hmid]; exact hd)
  exact ⟨f, hf, hfS.trans hmid, hfK⟩

end Port
