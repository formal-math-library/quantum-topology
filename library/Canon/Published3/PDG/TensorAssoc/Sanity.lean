import Canon.Published3.PDG.TensorAssoc

/-!
# Tests for the associativity of the tensor product of p-DG modules

The isomorphism and its inverse move the brackets.
-/

namespace Published3.PDG.TensorAssocSanity

open CategoryTheory TensorProduct

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- Value. The isomorphism takes `(m ⊗ w) ⊗ v` to `m ⊗ (w ⊗ v)`. -/
theorem tensorAssoc_hom_tmul (M : PDG.Mod A) (W V : PDG.Mod B) (m : M.carrier) (w : W.carrier)
    (v : V.carrier) :
    ((tensorAssoc M W).hom.app V).toLinearMap ((m ⊗ₜ[k] w) ⊗ₜ[k] v) = m ⊗ₜ[k] (w ⊗ₜ[k] v) :=
  rfl

/-- Value. The inverse takes `m ⊗ (w ⊗ v)` to `(m ⊗ w) ⊗ v`. -/
theorem tensorAssoc_inv_tmul (M : PDG.Mod A) (W V : PDG.Mod B) (m : M.carrier) (w : W.carrier)
    (v : V.carrier) :
    ((tensorAssoc M W).inv.app V).toLinearMap (m ⊗ₜ[k] (w ⊗ₜ[k] v)) = (m ⊗ₜ[k] w) ⊗ₜ[k] v :=
  rfl

end Published3.PDG.TensorAssocSanity
