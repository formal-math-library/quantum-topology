/-
The functor from the Temperley–Lieb category to the tilting modules of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.QuantumSl2.DiagramHom
import Canon.TemperleyLieb.Category

/-!
# The Temperley–Lieb functor of quantum `sl₂`

The fundamental module `V` of quantum `sl₂` is its own dual, through an invariant form and the
invariant tensor dual to it. So a crossingless diagram with `m` points on the bottom and `n` points
on the top gives a morphism from `V^⊗m` to `V^⊗n`.

* `Published3.QuantumSl2.diagramHom`: the morphism of a combination of diagrams.
* `Published3.QuantumSl2.diagramFunctor`: the functor.
-/

noncomputable section

namespace Published3.QuantumSl2

open CategoryTheory TemperleyLiebB
open BraidRep (tensorPow)
open Published3.TemperleyLieb (tensorMatrix tensorMatrix_id)
open _root_.QuantumSl2 (TiltingCat)

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- The morphism of tilting modules `V^⊗m → V^⊗n` given by a formal linear combination of
crossingless diagrams: the same combination of the morphisms with the matrices
`tensorMatrix (fundamentalForm q) d`, in the basis of the words of `v₀` and `v₁`. -/
def diagramHom {m n : ℕ} : (Diagram m n →₀ k) →ₗ[k]
    (tensorPow (TiltingCat.fundamental q) m ⟶ tensorPow (TiltingCat.fundamental q) n) :=
  Finsupp.linearCombination k fun d => (isHomMatrix_tensorMatrix q d).hom

/-- The morphism of a multiple of a diagram. -/
theorem diagramHom_single {m n : ℕ} (d : Diagram m n) (r : k) :
    diagramHom q (Finsupp.single d r) = r • (isHomMatrix_tensorMatrix q d).hom :=
  Finsupp.linearCombination_single k r d

/-- The morphism of the identity diagram. -/
theorem diagramHom_id (n : ℕ) : diagramHom q (Finsupp.single (Diagram.id n) 1) = 𝟙 _ := by
  rw [diagramHom_single, one_smul]
  refine IsHomMatrix.hom_eq q _ (𝟙 _) ?_
  rw [tensorMatrix_id]
  exact (Matrix.submatrix_one_equiv (letters q n)).symm

/-- The morphism of a diagram stacked on a diagram. -/
theorem diagramHom_compose {l m n : ℕ} (f : Diagram l m →₀ k) (g : Diagram m n →₀ k) :
    diagramHom q (compose (-(q : k) - (q : k)⁻¹) f g) = diagramHom q f ≫ diagramHom q g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, Preadditive.add_comp]
  | single a r =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂, Preadditive.comp_add]
    | single b s =>
      rw [compose_single_single, diagramHom_single, diagramHom_single, diagramHom_single,
        Linear.smul_comp, Linear.comp_smul, hom_tensorMatrix_comp, smul_smul, smul_smul, mul_assoc]

/-- The functor from the Temperley–Lieb category to the tilting modules of quantum `sl₂`. It sends
`n` points to the tensor power `V^⊗n` of the fundamental module, a cap to the invariant form
`v₀ ⊗ v₁ ↦ -1`, `v₁ ⊗ v₀ ↦ q⁻¹`, and a cup to the invariant tensor `q v₀ ⊗ v₁ - v₁ ⊗ v₀`.

See more: bpw-quantum-link-homology p.69
Convention: all tensor factors are the fundamental module itself, so a circle has the value `-q - q⁻¹`; the source lets the module and its dual alternate, which turns the signs and gives `q + q⁻¹`. -/
def diagramFunctor : TLCat k (-(q : k) - (q : k)⁻¹) ⥤ TiltingCat q where
  obj n := tensorPow (TiltingCat.fundamental q) n
  map f := diagramHom q f
  map_id n := diagramHom_id q n
  map_comp f g := diagramHom_compose q f g

end Published3.QuantumSl2
