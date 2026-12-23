import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris

/-!
# The connecting map of the Mayer–Vietoris sequence

It kills the classes of the second open set.
-/

noncomputable section

namespace Canon

variable {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}

/-- The connecting map kills the classes of the second open set. -/
theorem connectingMap_reducedMap_right (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (v : ReducedHomology V (n + 1)) :
    connectingMap hU hV hcover n (reducedMap (subtypeInclusion V) (n + 1) v) = 0 := by
  obtain ⟨b, rfl⟩ := reducedClass_surjective v
  rw [reducedMap_reducedClass, connectingMap_reducedClass hU hV hcover (y := 0)
    ⟨0, zero_mem _, _, pushChain_mem (subtypeInclusion V) (fun x ↦ x.2) _,
      ⟨0, by rw [map_zero, zero_add]; exact (sub_self _).symm⟩,
      by rw [AddSubgroup.coe_zero, map_zero, map_zero]⟩, map_zero]

end Canon

end
