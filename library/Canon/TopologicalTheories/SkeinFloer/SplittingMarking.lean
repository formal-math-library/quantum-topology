/-
Markings of Heegaard splittings and the functions of their words.
-/
import Canon.TopologicalTheories.SkeinFloer.TwistedSurface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Markings of Heegaard splittings

A marking of a splitting gives standard generators of the group of the surface and words in them
which form free bases of the groups of the handlebodies.  A word is a function of a tuple of
matrices; the values of `g` words carry the invariant volume form of `SL₂(ℂ)^g`, and a
homomorphism of the surface group singles out the tuples which factor through it.

## Main definitions

* `FarTopology.SkeinFloer.SplittingMarking`: the markings.
* `FarTopology.SkeinFloer.factoringTuples`: the tuples factoring through a homomorphism.
* `FarTopology.SkeinFloer.wordVolume`: the volume form of `g` words.
-/

open Set
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

universe u

variable {Y : Type u} [TopologicalSpace Y]

/-- The homomorphism of fundamental groups induced by the inclusion of a subset in a larger
one. -/
def inclusionMap {A B : Set Y} (h : A ⊆ B) (z : A) :
    FundamentalGroup A z →* FundamentalGroup B ⟨z, h z.2⟩ :=
  FundamentalGroup.map (⟨Set.inclusion h, continuous_inclusion h⟩ : C(A, B)) z

/-- The class in the surface group of a word in the standard generators. -/
def surfaceClass (g : ℕ) :
    FreeGroup (Fin g ⊕ Fin g) →*
      PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) :=
  PresentedGroup.mk _

/-- Marking data of a genus `g` splitting `(U₀, U₁)` with a base point on the common surface:
standard generators `aᵢ, bᵢ` of the group of the surface, with the single relation
`∏ [aᵢ, bᵢ] = 1`, and for each handlebody `g` words in them whose images form a free basis of its
fundamental group.

See more: abouzaid-manolescu-sheaf-theoretic-model p.17
See more: abouzaid-manolescu-sheaf-theoretic-model p.18
Convention: the words need not be generators, as the source's `bᵢ` are for the first handlebody; their free bases give the invariant volume forms; the splitting is asked where the data are used; the generators need not agree with an orientation of the surface, so the form built from them is fixed up to sign. -/
structure SplittingMarking (g : ℕ) (U₀ U₁ : Set Y) where
  /-- The base point, on the surface. -/
  base : ↥(U₀ ∩ U₁)
  /-- The standard generators of the group of the surface. -/
  surfaceGroup : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
    FundamentalGroup ↥(U₀ ∩ U₁) base
  /-- Words which give a free basis of the group of the first handlebody. -/
  fstWord : Fin g → FreeGroup (Fin g ⊕ Fin g)
  /-- Words which give a free basis of the group of the second handlebody. -/
  sndWord : Fin g → FreeGroup (Fin g ⊕ Fin g)
  /-- The first words give a free basis. -/
  fst_basis : Function.Bijective (FreeGroup.lift fun j =>
    inclusionMap inter_subset_left base (surfaceGroup (surfaceClass g (fstWord j))))
  /-- The second words give a free basis. -/
  snd_basis : Function.Bijective (FreeGroup.lift fun j =>
    inclusionMap inter_subset_right base (surfaceGroup (surfaceClass g (sndWord j))))

variable {g : ℕ}

/-- The tuples of the neighbourhood which come from representations of a group under a
homomorphism from the surface group. -/
def factoringTuples {π : Type u} [Group π]
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π) :
    Set (SurfaceTuple g) :=
  {x | x ∈ twistedNeighbourhood g ∧ ∃ ρ : π →* SL(2, ℂ),
    ∀ s, matrixAt x s = (ρ (ι (PresentedGroup.of s))).1}

/-- The value of a word at a tuple, as an array of numbers, inverses being written as
adjugates. -/
def wordArray (w : FreeGroup (Fin g ⊕ Fin g)) (x : SurfaceTuple g) : Fin 2 → Fin 2 → ℂ :=
  (w.toWord.map fun a => bif a.2 then matrixAt x a.1 else (matrixAt x a.1).adjugate).prod

/-- The coordinates `00`, `01`, `10` of a traceless matrix. -/
def tracelessCoord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Fin 3 → ℂ :=
  LinearMap.pi ![Matrix.entryLinearMap ℂ ℂ 0 0, Matrix.entryLinearMap ℂ ℂ 0 1,
    Matrix.entryLinearMap ℂ ℂ 1 0]

/-- The coordinates of the right logarithmic derivatives of the values of `g` words, as a linear
map of the tangent vector. -/
def wordDeriv (w : Fin g → FreeGroup (Fin g ⊕ Fin g)) (x : SurfaceTuple g) :
    SurfaceTuple g →ₗ[ℂ] Fin (g * 3) → ℂ :=
  LinearMap.pi fun r => LinearMap.proj (finProdFinEquiv.symm r).2 ∘ₗ tracelessCoord ∘ₗ
    LinearMap.mulRight ℂ
        (Matrix.of (wordArray (w (finProdFinEquiv.symm r).1) x)).adjugate ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ
      (fderiv ℂ (wordArray (w (finProdFinEquiv.symm r).1)) x).toLinearMap

/-- The invariant volume form of `SL₂(ℂ)^g` read through the values of `g` words: the determinant
of the coordinates of the right logarithmic derivatives of the values. -/
def wordVolume (w : Fin g → FreeGroup (Fin g ⊕ Fin g)) (x : SurfaceTuple g) :
    SurfaceTuple g [⋀^Fin (g * 3)]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (wordDeriv w x)

/-- The value of a word is continuously differentiable in the tuple. -/
theorem contDiff_wordArray (w : FreeGroup (Fin g ⊕ Fin g)) : ContDiff ℂ 1 (wordArray w) := by
  have h : ∀ (l : List ((Fin g ⊕ Fin g) × Bool)) (i j : Fin 2), ContDiff ℂ 1 fun x =>
      (l.map fun a => bif a.2 then matrixAt x a.1 else (matrixAt x a.1).adjugate).prod i j := by
    intro l
    induction l with
    | nil => exact fun i j => contDiff_const
    | cons a l ih =>
      intro i j
      have ha : ∀ p q : Fin 2, ContDiff ℂ 1 fun x : SurfaceTuple g =>
          (bif a.2 then matrixAt x a.1 else (matrixAt x a.1).adjugate) p q := by
        intro p q
        obtain ⟨s, b⟩ := a
        have e : ∀ p q : Fin 2, ContDiff ℂ 1 fun x : SurfaceTuple g => matrixAt x s p q :=
          fun p q => contDiff_apply_apply ℂ ℂ p q |>.comp (contDiff_apply ℂ _ s)
        cases b <;> fin_cases p <;> fin_cases q <;>
          simp only [cond_false, cond_true, Matrix.adjugate_fin_two] <;>
          first | exact e _ _ | exact (e _ _).neg
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact ContDiff.sum fun r _ => (ha i r).mul (ih r j)
  exact contDiff_pi.2 fun i => contDiff_pi.2 fun j => h w.toWord i j

/-- The volume form of `g` words is continuous. -/
theorem continuous_wordVolume (w : Fin g → FreeGroup (Fin g ⊕ Fin g)) :
    Continuous fun p : SurfaceTuple g × (Fin (g * 3) → SurfaceTuple g) => wordVolume w p.1 p.2 := by
  refine Continuous.matrix_det (continuous_pi fun j => continuous_pi fun r => ?_)
  refine (LinearMap.continuous_of_finiteDimensional
    ((LinearMap.proj (finProdFinEquiv.symm r).2 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
      tracelessCoord)).comp ?_
  show Continuous fun p : SurfaceTuple g × (Fin (g * 3) → SurfaceTuple g) =>
    Matrix.of (fderiv ℂ (wordArray (w (finProdFinEquiv.symm r).1)) p.1 (p.2 j)) *
      (Matrix.of (wordArray (w (finProdFinEquiv.symm r).1) p.1)).adjugate
  refine Continuous.matrix_mul ?_ ?_
  · exact (((contDiff_wordArray _).continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
      ((continuous_apply j).comp continuous_snd)
  · exact Continuous.matrix_adjugate ((contDiff_wordArray _).continuous.comp continuous_fst)

end FarTopology.SkeinFloer

end
