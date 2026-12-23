import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA
import Canon.Other.Proofs.QuantumGroup.RepresentationRingSL
import Canon.Other.Proofs.QuantumGroup.WeylCharacter
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The basis of irreducible characters of the representation ring of SL(n)

The irreducible characters, given by Weyl's formula, form a basis of the ring of Weyl invariants.

## Main definitions

* `Canon.representationRingSL.irreducibleCharacter n l`, `Canon.representationRingSL.basis n`.
-/

noncomputable section

namespace Canon

namespace representationRingSL

open CartanDatum

variable (n : ℕ)

theorem weylCharacter_mem {l : Fin (n - 1) → ℤ} {χ : AddMonoidAlgebra ℤ (Fin (n - 1) → ℤ)}
    (hχ : (typeA (n - 1)).IsWeylCharacter l χ) : χ ∈ representationRingSL n := by
  refine mem_representationRingSL.2 fun w hw => ?_
  rw [← TypeA.range_act] at hw
  obtain ⟨σ, rfl⟩ := hw
  exact TypeA.transport_weylCharacter hχ σ

/-- The class of the irreducible representation of `SL(n)` with dominant highest weight `l`: the
invariant given by Weyl's character formula.

Weyl's formula has exactly one solution for each dominant weight, so the choice is harmless. -/
def irreducibleCharacter (l : DominantWeightSL n) : representationRingSL n :=
  ⟨(TypeA.exists_isWeylCharacter l.2).choose,
    weylCharacter_mem n (TypeA.exists_isWeylCharacter l.2).choose_spec⟩

theorem isWeylCharacter (l : DominantWeightSL n) :
    (typeA (n - 1)).IsWeylCharacter l.1 (irreducibleCharacter n l).1 :=
  (TypeA.exists_isWeylCharacter l.2).choose_spec

/-- The basis of the representation ring of `SL(n)` by the irreducible representations, indexed by
their highest weights.


-/
def basis : Module.Basis (DominantWeightSL n) ℤ (representationRingSL n) :=
  Module.Basis.mk (v := irreducibleCharacter n)
    (LinearIndependent.of_comp (representationRingSL n).subtype.toAddMonoidHom.toIntLinearMap
      (TypeA.linearIndependent_weylCharacter (isWeylCharacter n)))
    (by
      rintro f -
      have h := TypeA.exists_eq_sum
        (fun σ => TypeA.transport_eq_of_forall_mem (mem_representationRingSL.1 f.2) σ)
        (fun l hl => (irreducibleCharacter n ⟨l, hl⟩).1) fun l hl => isWeylCharacter n ⟨l, hl⟩
      let ι := (representationRingSL n).subtype.toAddMonoidHom.toIntLinearMap
      have e : (Set.range fun l : {l // (typeA (n - 1)).weightLattice.IsDominant l} =>
          (irreducibleCharacter n l).1) = ι '' Set.range (irreducibleCharacter n) := by
        rw [← Set.range_comp]; rfl
      rw [e, Submodule.span_image] at h
      obtain ⟨g, hg, hgf⟩ := h
      rwa [← show g = f from Subtype.ext hgf])

@[simp]
theorem basis_apply (l : DominantWeightSL n) : basis n l = irreducibleCharacter n l :=
  Module.Basis.mk_apply _ _ _

end representationRingSL

end Canon

end
