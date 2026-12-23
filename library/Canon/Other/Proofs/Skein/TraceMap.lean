import Canon.Other.Proofs.Algebra.AlgebraicSet
import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Skein.LoopClass
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Skein.Stack
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The trace map of the skein module at `A = -1`

Trace functions on the space of representations in `SL(2, ℂ)` or in a subgroup of it such as
`SU(2)`, the map that sends a link to the product of the negated traces of its components, and
systems of coordinates on the set of characters.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups

namespace Canon

namespace CharacterVariety

/-- The group `SU(2)`, as the subgroup of the unitary matrices in `SL(2, ℂ)`.

-/
def specialUnitarySubgroup : Subgroup SL(2, ℂ) where
  carrier := {A | (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ}
  one_mem' := by simp [one_mem]
  mul_mem' {A B} hA hB := by simpa using mul_mem hA hB
  inv_mem' {A} hA := by
    have h : star (A : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 hA
    have e : ((A⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = star (A : Matrix (Fin 2) (Fin 2) ℂ) :=
      (left_inv_eq_right_inv h (by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one])).symm
    exact Set.mem_ofPred.2 (e.symm ▸ Unitary.star_mem hA)

/-- The algebra `T(Γ, G)` of trace functions of a group `Γ` in a group `G` of matrices in
`SL(2, ℂ)`, such as `⊤` or `specialUnitarySubgroup`: the algebra of complex functions on the set of
homomorphisms `Γ →* G` that the functions `ρ ↦ trace (ρ g)` generate.



-/
def traceFunctionAlgebra (Γ : Type*) [Group Γ] (G : Subgroup SL(2, ℂ)) :
    Subalgebra ℂ ((Γ →* G) → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun g : Γ => fun ρ => character (G.subtype.comp ρ) g)

/-- Finitely many regular functions are coordinates on the set of characters when they generate
the coordinate ring and embed the characters in affine space as a closed algebraic set.


-/
def AreCoordinates {G : Type*} [Group G] {m : ℕ} (f : Fin m → coordinateRing G) : Prop :=
  Algebra.adjoin ℂ (Set.range f) = ⊤ ∧
    Function.Injective (fun (χ : characterVariety G) i => (f i).1 χ) ∧
      IsAlgebraicSet (Set.range fun (χ : characterVariety G) i => (f i).1 χ)

end CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {X : Type*} [TopologicalSpace X]

/-- The Bullock–Przytycki–Sikora trace map at `A = -1` of an oriented manifold `M`, with values in
the trace functions in `G` of the fundamental group of a path-connected space `X` in which the loops
of `M` are read through a continuous map `f`: the linear map that sends a framed link to the product
over its components of minus the trace of a group element represented by the image of the component.


-/
def IsTraceMap [PathConnectedSpace X] {o : ManifoldOrientation I M} (f : C(M, X)) (x : X)
    {G : Subgroup SL(2, ℂ)}
    (ψ : SkeinModule o ℂ (-1) →ₗ[ℂ]
      CharacterVariety.traceFunctionAlgebra (FundamentalGroup X x) G) : Prop :=
  ∀ (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup X x),
    (∀ i, LoopRepresents (fun t => f (L.curve i t)) (g i)) →
      ∀ ρ : FundamentalGroup X x →* G,
        (ψ (SkeinModule.mk o ℂ (-1) L)).1 ρ =
          ∏ i, -CharacterVariety.character (G.subtype.comp ρ) (g i)

end Canon
