import Canon.Topology.PiecewiseLinear.LabelledComplex.Sanity


open Geometry TensorProduct
open Geometry Geometry.SimplicialComplex TensorProduct
noncomputable section
namespace LabelledComplexSanity


theorem finite_of_vertices_finite {ι I : Type*} (M : LabelledSimplicialComplex ι I)
    (hV : {v | {v} ∈ M.faces}.Finite) (n : ℕ) :
    M.faces.Finite ∧ Finite (M.OrderedSimplex n) := by
  have hsub : ∀ s ∈ M.faces, ∀ v ∈ s, v ∈ {v | {v} ∈ M.faces} := fun s hs v hv =>
    (M.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  refine ⟨(hV.toFinset.powerset.finite_toSet).subset fun s hs => ?_, ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => hV.mem_toFinset.2 (hsub s hs v hv))
  · have : Finite {v | {v} ∈ M.faces} := hV.to_subtype
    exact Finite.of_injective (β := Fin (n + 1) → {v | {v} ∈ M.faces})
      (fun t i => ⟨t.1 i, let ⟨s, hs, hts⟩ := t.2.2; hsub s hs _ (hts i)⟩)
      fun t t' h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

def pointsNat : LabelledSimplicialComplex ℕ Unit where
  faces := Set.range fun v : ℕ => ({v} : Finset ℕ)
  isRelLowerSet_faces := fun _ ⟨v, hv⟩ => by
    subst hv
    exact ⟨Finset.singleton_nonempty v, fun t hts ht =>
      ⟨v, ((Finset.subset_singleton_iff.1 hts).resolve_left ht.ne_empty).symm⟩⟩
  lt := fun _ _ => False
  exists_mem_of_lt := False.elim
  irrefl := fun _ h => h
  trans := fun _ _ _ _ _ _ _ _ h => h.elim
  total := fun _ ⟨v, hv⟩ a ha b hb hab => (hab (by
    rw [← hv, Finset.mem_singleton] at ha hb; rw [ha, hb])).elim
  label := fun _ => ()

theorem not_finite_pointsNat :
    ¬ {v | {v} ∈ pointsNat.faces}.Finite ∧ ¬ pointsNat.faces.Finite := by
  refine ⟨fun h => Set.infinite_univ (α := ℕ) (h.subset fun v _ => ⟨v, rfl⟩), fun h => ?_⟩
  exact Set.infinite_range_of_injective Finset.singleton_injective h

end LabelledComplexSanity
end
