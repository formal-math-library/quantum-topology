import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Submodule

namespace AlgHom

variable {k A V : Type*} [Field k] [Semiring A] [Algebra k A] [AddCommGroup V] [Module k V]

def IsInvariantSubmodule (ρ : A →ₐ[k] Module.End k V) (W : Submodule k V) : Prop :=
  W ∈ Representation.invtSubmodule (ρ : A →* Module.End k V)

def IsIrreducible (ρ : A →ₐ[k] Module.End k V) : Prop :=
  Representation.IsIrreducible (ρ : A →* Module.End k V)

def IsIrreducibleMatrix {n : ℕ} (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) : Prop :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] Module.End k (Fin n → k)).toAlgHom.comp
    ρ).IsIrreducible

theorem isInvariantSubmodule_iff (ρ : A →ₐ[k] Module.End k V) (W : Submodule k V) :
    ρ.IsInvariantSubmodule W ↔ ∀ a : A, W ∈ (ρ a).invtSubmodule :=
  Representation.mem_invtSubmodule _

theorem isIrreducible_iff (ρ : A →ₐ[k] Module.End k V) :
    ρ.IsIrreducible ↔
      Nontrivial V ∧ ∀ W : Submodule k V, ρ.IsInvariantSubmodule W → W = ⊥ ∨ W = ⊤ := by
  let S := Subrepresentation (ρ : A →* Module.End k V)
  refine ⟨fun (hs : IsSimpleOrder S) ↦ ⟨?_, fun W hW ↦ ?_⟩, fun ⟨hV, h⟩ ↦ ?_⟩
  · by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact (bot_ne_top : (⊥ : S) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · exact (eq_bot_or_eq_top (⟨W, (ρ.isInvariantSubmodule_iff W).mp hW⟩ : S)).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hne : (⊥ : S) ≠ ⊤ := fun e ↦ hx ((Submodule.mem_bot k).mp
      (show x ∈ (⊥ : S).toSubmodule by
        rw [congrArg Subrepresentation.toSubmodule e]; exact Submodule.mem_top))
    have : Nontrivial S := ⟨⟨⊥, ⊤, hne⟩⟩
    refine { eq_bot_or_eq_top := fun σ ↦ ?_ }
    exact (h σ.toSubmodule ((ρ.isInvariantSubmodule_iff _).mpr σ.apply_mem_toSubmodule)).imp
      (fun h0 ↦ Subrepresentation.toSubmodule_injective h0)
      (fun h1 ↦ Subrepresentation.toSubmodule_injective h1)

end AlgHom
