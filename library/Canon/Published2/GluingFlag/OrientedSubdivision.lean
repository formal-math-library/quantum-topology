/-
The second barycentric subdivision of an oriented gluing of tetrahedra.
-/
import Canon.Lemmas.Links2.GluingFlag.FlagSign
import Canon.Published2.OrientedSingularManifold

/-!
# The second barycentric subdivision of an oriented gluing

* `Published2.GluingFlag.orientedSubdivision`: the second barycentric subdivision of an oriented
  gluing of tetrahedra, an oriented singular manifold.
-/

noncomputable section

namespace Published2.GluingFlag

open GluingOrientation

/-- The second barycentric subdivision of a gluing of finitely many tetrahedra that is oriented by
the signs `s`, as an oriented singular manifold.  Its tetrahedra are the flags of the first
barycentric subdivision, with the signs that subdividing twice gives them.

See more: rst-traversing-three-manifold p.12
See more: barrett-westbury-pl-invariants p.19 -/
def orientedSubdivision {τ : Type*} [Finite τ] (g : TetrahedralGluing τ) {s : τ → ℤˣ}
    (hs : IsOrientation g s) [DecidableEq (simplices (barycentricSubdivision g))] :
    OrientedSingularManifold (simplices (barycentricSubdivision g)) where
  toOrderedSimplicialComplex := secondComplex g
  isSingularManifold := isSingularManifold_secondComplex
  sign σ := flagSign (flagSign s) ((secondFlagEquiv g).symm σ)
  sign_face σ σ' i j hne h := by
    obtain ⟨Φ, rfl⟩ := (secondFlagEquiv g).surjective σ
    obtain ⟨Ψ, rfl⟩ := (secondFlagEquiv g).surjective σ'
    have hv : ∀ k, secondVertex g Φ (i.succAbove k) = secondVertex g Ψ (j.succAbove k) := fun k =>
      congrFun (congrArg Subtype.val h) k
    obtain rfl : i = j :=
      Fin.succAbove_left_injective (funext fun k => eq_of_secondVertex_eq (hv k))
    obtain rfl | rfl := eq_or_eq_adjacent (Φ := Φ) (Ψ := Ψ) (j := i) fun k hk => by
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      exact hv l
    · exact absurd rfl hne
    · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        flagSign_adjacent (isOrientation_flagSign_iff.2 hs), neg_mul, neg_neg]

end Published2.GluingFlag
