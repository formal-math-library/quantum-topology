import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs

open Function

namespace Topology

/-- `X` is the union of an increasing sequence of spaces `Xs n`, included by the injective maps
`ι n`, with the topology of the union: a set is open exactly when all its preimages are open. It is
the case of injective maps of the categorical sequential colimit `TopCat.IsSequentialColimit`, with
which it is compared in the tests of that notion. -/
structure IsSeqUnion {X : Type*} [TopologicalSpace X] (Xs : ℕ → Type*)
    [∀ n, TopologicalSpace (Xs n)] (ι : ∀ n, Xs n → X) : Prop where
  injective : ∀ n, Injective (ι n)
  exists_comp : ∀ n, ∃ u : Xs n → Xs (n + 1), Continuous u ∧ ι (n + 1) ∘ u = ι n
  exists_eq : ∀ x, ∃ n y, ι n y = x
  isOpen_iff : ∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen (ι n ⁻¹' U)

namespace IsSeqUnion

open Set

variable {X : Type*} [TopologicalSpace X] {Xs : ℕ → Type*} [∀ n, TopologicalSpace (Xs n)]
  {ι : ∀ n, Xs n → X}

variable {Y : Type*} [TopologicalSpace Y] {Ys : ℕ → Type*} [∀ n, TopologicalSpace (Ys n)]
  {κ : ∀ n, Ys n → Y}

def consHomeomorph {k : ℕ} (Z : Fin (k + 1) → Type*) [∀ i, TopologicalSpace (Z i)] :
    Z 0 × (∀ i : Fin k, Z i.succ) ≃ₜ ∀ i, Z i :=
  { Fin.consEquiv Z with
    continuous_toFun := continuous_fst.finCons continuous_snd
    continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦
      continuous_apply i.succ) }

end IsSeqUnion

end Topology
