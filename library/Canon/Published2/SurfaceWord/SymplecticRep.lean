/-
The action of the mapping class group of a bordered surface on first homology.
-/
import Canon.Lemmas.Links2.HeisenbergGroup
import Canon.Lemmas.Links2.SurfaceGroup.Homology
import Canon.Published2.SurfaceWord.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The symplectic representation

The first homology group of a surface of genus `g` is `ℤ^{2g}`, with the basis of the classes of the
generators `a i`, `b i` of the fundamental group.  An automorphism of the free fundamental group of
the surface with one boundary circle that fixes the surface word acts on it by a symplectic matrix.

## Main definitions

* `Published2.SurfaceWord.symplecticRep g`: the action on first homology.
-/

noncomputable section

namespace Published2.SurfaceWord

open FreeGroup (of lift)
open commutatorElement
open Matrix Published2.SurfaceGroup

variable {g : ℕ}

/-- The class of a word of the free group in the first homology. -/
private abbrev wordClass (w : FreeGroup (Fin g ⊕ Fin g)) : Fin g ⊕ Fin g → ℤ :=
  (homologyClass ℤ g (PresentedGroup.mk _ w)).toAdd

/-- The homomorphism to the Heisenberg group of a form that sends every generator to its class. -/
private def toHeisenberg (B : LinearMap.BilinForm ℤ (Fin g ⊕ Fin g → ℤ)) :
    FreeGroup (Fin g ⊕ Fin g) →* HeisenbergGroup B :=
  lift fun x => HeisenbergGroup.mk B (Pi.single x 1) 0

private theorem vector_toHeisenberg (B : LinearMap.BilinForm ℤ (Fin g ⊕ Fin g → ℤ))
    (w : FreeGroup (Fin g ⊕ Fin g)) :
    (HeisenbergGroup.vector B (toHeisenberg B w)).toAdd = wordClass w := by
  have h : (HeisenbergGroup.vector B).comp (toHeisenberg B) =
      (homologyClass ℤ g).comp (PresentedGroup.mk _) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rw [MonoidHom.comp_apply, toHeisenberg, FreeGroup.lift_apply_of]
    exact (homologyClass_of ℤ x).symm
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

/-- The sum of the commutators of a form at the images of the handles is fixed. -/
private theorem sum_form_eq (B : LinearMap.BilinForm ℤ (Fin g ⊕ Fin g → ℤ)) (φ : stabilizer g) :
    ∑ i, (B (wordClass (φ.1 (a i))) (wordClass (φ.1 (b i))) -
        B (wordClass (φ.1 (b i))) (wordClass (φ.1 (a i)))) =
      ∑ i, (B (wordClass (a i)) (wordClass (b i)) - B (wordClass (b i)) (wordClass (a i))) := by
  have h (f : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)) :
      toHeisenberg B (f (SurfaceGroup.relator g)) = HeisenbergGroup.mk B 0
        (∑ i, (B (wordClass (f (a i))) (wordClass (f (b i))) -
          B (wordClass (f (b i))) (wordClass (f (a i))))) := by
    simp only [← vector_toHeisenberg B]
    rw [← HeisenbergGroup.prod_commutator_eq, SurfaceGroup.relator, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn]
    exact congrArg _ (congrArg _ (funext fun i => by simp [map_commutatorElement]))
  have h1 := h φ.1.toMonoidHom
  rw [show φ.1.toMonoidHom (SurfaceGroup.relator g) = SurfaceGroup.relator g from φ.2] at h1
  exact congrArg (HeisenbergGroup.scalar B) (h1.symm.trans (h (MonoidHom.id _)))

private theorem mul_J_mul_transpose (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (r s : Fin g ⊕ Fin g) : (A * J (Fin g) ℤ * Aᵀ) r s =
      -∑ i, (A r (.inl i) * A s (.inr i) - A r (.inr i) * A s (.inl i)) := by
  simp [mul_apply, J, fromBlocks, one_apply, Finset.sum_sub_distrib]
  ring

private theorem homologyMatrix_mem (φ : stabilizer g) :
    homologyMatrix ℤ (toClosed g φ).toMonoidHom ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff]
  ext r s
  have h := sum_form_eq ((LinearMap.proj r : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] ℤ).smulRight
    (LinearMap.proj s : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] ℤ)) φ
  have h1 := mul_J_mul_transpose (homologyMatrix ℤ (MonoidHom.id (SurfaceGroup g))) r s
  rw [homologyMatrix_id, Matrix.one_mul, transpose_one, Matrix.mul_one, ← homologyMatrix_id] at h1
  rw [mul_J_mul_transpose, h1]
  exact congrArg Neg.neg h

/-- The **symplectic representation** of the mapping class group of a surface of genus `g` with one
boundary circle: its action on the first homology group `ℤ^{2g}`, written by matrices in the basis
of the classes of `a i` and `b i`.  The columns of the matrix of `φ` are the classes of the images
of the generators.

See more: garoufalidis-levine-tree-level-invariants p.7
Convention: mapping classes are given by their action on the free fundamental group, as the automorphisms that fix the boundary word. -/
def symplecticRep (g : ℕ) : stabilizer g →* symplecticGroup (Fin g) ℤ where
  toFun φ := ⟨homologyMatrix ℤ (toClosed g φ).toMonoidHom, homologyMatrix_mem φ⟩
  map_one' := Subtype.ext <|
    (congrArg (fun f => homologyMatrix ℤ f.toMonoidHom) (map_one (toClosed g))).trans
      (homologyMatrix_id ℤ)
  map_mul' φ ψ := Subtype.ext <|
    (congrArg (fun f => homologyMatrix ℤ f.toMonoidHom) (map_mul (toClosed g) φ ψ)).trans
      (homologyMatrix_comp ℤ (toClosed g φ).toMonoidHom (toClosed g ψ).toMonoidHom)

end Published2.SurfaceWord
