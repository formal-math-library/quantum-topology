import Canon.Skein.Cluster.FockGoncharov.Ensemble


noncomputable section

namespace ClusterAlgebra.Feed.EnsembleWrongReadings

theorem not_chiralDual_b2_d :
    ¬ (∀ i : ClusterAlgebra.Feed (Fin 2), i.ε = !![0, 2; -1, 0] → i.d = ![1, 2] →
      i.chiralDual.ε = !![0, 1; -2, 0] ∧ i.chiralDual.d = ![2, 1]) := fun h => by
  have h0 := congrFun (h ⟨!![0, 2; -1, 0], ![1, 2], by decide, by decide⟩ rfl rfl).2 0
  norm_num [ClusterAlgebra.Feed.chiralDual] at h0

theorem not_chiralDual_a2_self :
    ¬ (∀ i : ClusterAlgebra.Feed (Fin 2), i.ε = !![0, 1; -1, 0] → i.d = ![1, 1] →
      i.chiralDual = i) := fun h => by
  have h0 := congrArg (fun j : ClusterAlgebra.Feed (Fin 2) => j.ε 0 1)
    (h ⟨!![0, 1; -1, 0], ![1, 1], by decide, by decide⟩ rfl rfl)
  norm_num [ClusterAlgebra.Feed.chiralDual] at h0

theorem not_mutateACluster_b2_at_one :
    ¬ (∀ i : ClusterAlgebra.Feed (Fin 2), i.ε = !![0, 2; -1, 0] →
      i.mutateACluster 1 ![(2 : ℚ), 3] = ![9 / 8, 1 / 3]) := fun h => by
  have h0 := congrFun (h ⟨!![0, 2; -1, 0], ![1, 2], by decide, by decide⟩ rfl) 0
  norm_num [ClusterAlgebra.Feed.mutateACluster, Function.update] at h0

theorem not_chiralDual_a3_middle :
    ¬ (∀ i : ClusterAlgebra.Feed (Fin 3), i.ε = !![0, 1, 0; -1, 0, 1; 0, -1, 0] →
      i.chiralDual.ε = !![0, -1, 1; 1, 0, -1; -1, 1, 0]) := fun h => by
  have h0 := congrFun (congrFun
    (h ⟨!![0, 1, 0; -1, 0, 1; 0, -1, 0], fun _ => 1, fun _ => one_pos, by decide⟩ rfl) 0) 2
  norm_num [ClusterAlgebra.Feed.chiralDual] at h0
  exact absurd h0 (by decide)

end ClusterAlgebra.Feed.EnsembleWrongReadings
