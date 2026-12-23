import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# Twisted group algebras of cohomologous cochains

Let `ω` be a 3-cocycle on a group `G` and `L` a finite subgroup. A 2-cochain `ψ` on `L` with
`dψ = ω|_L` gives the twisted group algebra `A(L, ψ)` in `Vec_G^ω`, which has one basis vector in
each degree of `L`. Rescaling the basis vectors changes the cochain by a coboundary, so the algebras
of cohomologous cochains are isomorphic.

## Main definition

* `Published.VecG.cohomologousIso`: the isomorphism of twisted group algebras that rescales the
  basis vectors.
-/

namespace Published.VecG

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

universe u

variable {k : Type u} [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  {L : Subgroup G} [Finite L]

/-- The automorphism of the graded vector space `⊕_{a ∈ L} δ_a` that multiplies the basis vector of
degree `a` by `c a`. -/
noncomputable def rescale (c : L → kˣ) : subgroupObj ω L ≅ subgroupObj ω L :=
  monoIso (Equiv.refl _) (Obj.DegPreserving.refl _) c

variable {ω} {ψ ψ' : L → L → kˣ} {c : L → kˣ}

/-- The matrix of a morphism followed by a rescaling. -/
theorem mat_comp_rescale {X : VecG k ω} (f : X ⟶ subgroupObj ω L) (i : X.ι) (a : L) :
    mat (f ≫ (rescale ω c).hom) i a = mat f i a * (c a : k) := by
  rw [rescale, monoIso_hom, mat_comp_mono]
  rfl

/-- The matrix of a morphism after the tensor product of two rescalings. -/
theorem mat_rescale_tensor_comp {X : VecG k ω} (f : subgroupObj ω L ⊗ subgroupObj ω L ⟶ X)
    (p : L × L) (i : X.ι) : mat (((rescale ω c).hom ⊗ₘ (rescale ω c).hom) ≫ f) p i =
      (c p.1 : k) * (c p.2 : k) * mat f p i := by
  rw [rescale, monoIso_hom, tensorHom_mono, mat_mono_comp]
  rfl

/-- Rescaling the basis vectors carries the unit of one twisted group algebra to the unit of the
other. -/
theorem twistedOne_comp_rescale (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b) :
    twistedOne ω L ψ ≫ (rescale ω c).hom = twistedOne ω L ψ' :=
  hom_ext fun i (a : L) => by
    classical
    rw [mat_comp_rescale, mat_twistedOne, mat_twistedOne]
    split_ifs with h
    · subst h
      have := hc 1 1
      rw [mul_one, mul_assoc, mul_comm, mul_right_inj] at this
      rw [← Units.val_mul, this]
      simp
    · exact zero_mul _

/-- Rescaling the basis vectors carries the product of one twisted group algebra to the product of
the other. -/
theorem twistedMul_comp_rescale (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b) :
    twistedMul ω L ψ ≫ (rescale ω c).hom =
      ((rescale ω c).hom ⊗ₘ (rescale ω c).hom) ≫ twistedMul ω L ψ' :=
  hom_ext fun (p : L × L) (a : L) => by
    classical
    rw [mat_comp_rescale, mat_rescale_tensor_comp, mat_twistedMul, mat_twistedMul]
    split_ifs with h
    · subst h
      exact_mod_cast hc p.1 p.2
    · rw [zero_mul, mul_zero]

/-- The isomorphism `A(L, ψ) ≅ A(L, ψ')` of the twisted group algebras of two cochains that differ
by the coboundary of `c`, that is `ψ a b = c a * c b * (c (a * b))⁻¹ * ψ' a b`: it multiplies the
basis vector of degree `a` by the scalar `c a`.

See more: ostrik-module-categories-over p.3
See more: teleman-five-lectures-tft p.16
See more: egno-tensor-categories p.153
Convention: the cochain `c` is given, with the equation without inverses; `c` is not determined by `ψ` and `ψ'`, and another one gives another isomorphism. -/
noncomputable def cohomologousIso (hψ : IsTwistedCochain ω L ψ) (hψ' : IsTwistedCochain ω L ψ')
    (c : L → kˣ) (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b) :
    twistedGroupAlgebra ω L ψ hψ ≅ twistedGroupAlgebra ω L ψ' hψ' :=
  Mon.mkIso (rescale ω c) (twistedOne_comp_rescale hc) (twistedMul_comp_rescale hc)

end Published.VecG
