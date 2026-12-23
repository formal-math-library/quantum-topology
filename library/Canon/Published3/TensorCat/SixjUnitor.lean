/-
The unit object and the unit isomorphisms of the tensor category of a system of 6j-symbols.
-/
import Canon.Published3.TensorCat.SixjProduct

/-!
# The unit object of a system of 6j-symbols

The unit object of the tensor category of a system of 6j-symbols is the ground field at the vacuum
label. The product of the unit object with a family is that family again, since a label splits in
one way into the vacuum and itself, and not into the vacuum and another label.

## Main definitions

* `Published3.SixjSymbols.tensorUnit`: the unit object.
* `Published3.SixjSymbols.leftUnitorHom`, `Published3.SixjSymbols.leftUnitorInv`: the unit
  isomorphism `𝟙 ⊗ A ⟶ A` and its inverse.
* `Published3.SixjSymbols.rightUnitorHom`, `Published3.SixjSymbols.rightUnitorInv`: the unit
  isomorphism `A ⊗ 𝟙 ⟶ A` and its inverse.
-/

open CategoryTheory TensorProduct DirectSum

universe u w

noncomputable section

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

variable (D) in
/-- The unit object: the ground field at the vacuum label and zero at the other labels. The space
at `a` consists of the functions with values in `k` on the proofs of `a = one`.

See more: kitaev-anyons p.97 ; kitaev-anyons p.99 -/
def tensorUnit : D.Cat where
  space a := ULift.{w} (PLift (a = D.one)) → k

variable (D) in
/-- The coordinate of a vector of the unit object at the vacuum label. -/
def vacuumCoord : (tensorUnit D).space D.one →ₗ[k] k :=
  LinearMap.proj (φ := fun _ : ULift.{w} (PLift (D.one = D.one)) => k) ⟨⟨rfl⟩⟩

/-- The left unit isomorphism `𝟙 ⊗ A ⟶ A`: on the summand of the basic splitting of `c` into the
vacuum and `c` it is the map `s ⊗ x ↦ s x`. It is zero on the other summands.

See more: kitaev-anyons p.99
Convention: the page gives the isomorphism `A → 𝟙 ⊗ A`, and this is its inverse. -/
def leftUnitorHom (A : D.Cat) : tensorObj (tensorUnit D) A ⟶ A := fun c =>
  TensorProduct.lift (LinearMap.lsmul k (A.space c) ∘ₗ vacuumCoord D) ∘ₗ
    DirectSum.component k (Σ a b, D.V a b c)
      (fun p => (tensorUnit D).space p.1 ⊗[k] A.space p.2.1) ⟨D.one, c, D.unitR c⟩

/-- The inverse `A ⟶ 𝟙 ⊗ A` of the left unit isomorphism: it sends `x ∈ A_c` to `1 ⊗ x` in the
summand of the basic splitting of `c` into the vacuum and `c`.

See more: kitaev-anyons p.99 -/
def leftUnitorInv (A : D.Cat) : A ⟶ tensorObj (tensorUnit D) A := fun c =>
  DirectSum.lof k (Σ a b, D.V a b c) (fun p => (tensorUnit D).space p.1 ⊗[k] A.space p.2.1)
    ⟨D.one, c, D.unitR c⟩ ∘ₗ TensorProduct.mk k ((tensorUnit D).space D.one) (A.space c) fun _ => 1

/-- The right unit isomorphism `A ⊗ 𝟙 ⟶ A`: on the summand of the basic splitting of `c` into `c`
and the vacuum it is the map `x ⊗ s ↦ s x`. It is zero on the other summands.

See more: kitaev-anyons p.99
Convention: the page gives the isomorphism `A → A ⊗ 𝟙`, and this is its inverse. -/
def rightUnitorHom (A : D.Cat) : tensorObj A (tensorUnit D) ⟶ A := fun c =>
  TensorProduct.lift (LinearMap.lsmul k (A.space c) ∘ₗ vacuumCoord D).flip ∘ₗ
    DirectSum.component k (Σ a b, D.V a b c)
      (fun p => A.space p.1 ⊗[k] (tensorUnit D).space p.2.1) ⟨c, D.one, D.unitL c⟩

/-- The inverse `A ⟶ A ⊗ 𝟙` of the right unit isomorphism: it sends `x ∈ A_c` to `x ⊗ 1` in the
summand of the basic splitting of `c` into `c` and the vacuum.

See more: kitaev-anyons p.99 -/
def rightUnitorInv (A : D.Cat) : A ⟶ tensorObj A (tensorUnit D) := fun c =>
  DirectSum.lof k (Σ a b, D.V a b c) (fun p => A.space p.1 ⊗[k] (tensorUnit D).space p.2.1)
    ⟨c, D.one, D.unitL c⟩ ∘ₗ
      (TensorProduct.mk k (A.space c) ((tensorUnit D).space D.one)).flip fun _ => 1

end Published3.SixjSymbols
