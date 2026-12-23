import Canon.Skein.Graph.SkeinAlgebra

universe u v

open unitInterval

open scoped MatrixGroups

noncomputable section

namespace Skein

open SikoraGraph

open CellMap

variable (X : Type u) [TopologicalSpace X]

variable (R : Type v) [CommRing R] (n : ℕ)

variable (x₀ : X)

variable {X n x₀}

def IsEmbeddingOf (f : GraphRep X n) (h : RelGraphRep X x₀ n) : Prop :=
  (((ofMap f.graph f.map).postcomp fun y ↦ (y, Set.projIcc 0 1 zero_le_one (1 / 2))).union
    ⟨interval, Sum.elim (fun b ↦ (x₀, bif b then 1 else 0))
      (Sum.elim (fun a ↦ (x₀, a.2)) fun a ↦ a.1.elim)⟩).IsRegluing ∅ (fun _ _ ↦ False)
    h.graph h.map

variable (X n x₀)

structure SkeinEmbedding where
  toAlgHom : GraphSkeinAlgebra X R n →ₐ[R] RelGraphSkeinAlgebra X R n x₀
  map_of : ∀ f h, IsEmbeddingOf f h →
    toAlgHom (GraphSkeinAlgebra.of X R n (Quot.mk _ f)) =
      RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ h)

variable {X n x₀}

def IsClosureOf (f : RelGraphRep X x₀ n) (h : GraphRep X n) : Prop :=
  ((ofMap f.graph f.map).postcomp Prod.fst).IsRegluing {f.s, f.t}
    (fun e e' ↦ f.graph.tgt e = f.t ∧ f.graph.src e' = f.s) h.graph h.map

variable (X n x₀)

structure SkeinClosure where
  toLinearMap : RelGraphSkeinAlgebra X R n x₀ →ₗ[R] GraphSkeinAlgebra X R n
  map_of : ∀ f h, IsClosureOf f h →
    toLinearMap (RelGraphSkeinAlgebra.of X R n x₀ (Quot.mk _ f)) =
      GraphSkeinAlgebra.of X R n (Quot.mk _ h)

end Skein

end
