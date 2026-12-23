import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.FrobeniusCartan
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Core
import Mathlib.RingTheory.GradedAlgebra.Basic


noncomputable section

open scoped DirectSum

namespace QuantumGroup.DrinfeldJimbo

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

def freeGradedPiece (μ : ι → ℤ) :
    Submodule (RatFunc k) (FreeAlgebra (RatFunc k) (Generator ι ι)) :=
  Submodule.span _ {x | ∃ l : List (Generator ι ι), (l.map Generator.degree).sum = μ ∧
    x = (l.map fun g => FreeAlgebra.ι (RatFunc k) (g : Generator ι ι)).prod}

instance freeGradedPiece.gradedMonoid :
    SetLike.GradedMonoid (freeGradedPiece k (ι := ι)) where
  one_mem := Submodule.subset_span ⟨[], by simp only [List.map_nil, List.sum_nil],
    by simp only [List.map_nil, List.prod_nil]⟩
  mul_mem := by
    intro μ ν x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    simp only [freeGradedPiece, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨l, rfl, rfl⟩, _, ⟨l', rfl, rfl⟩, rfl⟩
    exact ⟨l ++ l', by simp only [List.map_append, List.sum_append],
      by simp only [List.map_append, List.prod_append]⟩

variable (A P C : Matrix ι ι ℤ)

section Homogeneous

variable {k}

omit [Fintype ι] in
theorem generators_mem_freeGradedPiece (i : ι) (μ : ι → ℤ) :
    (FreeAlgebra.ι (RatFunc k) (.E i : Generator ι ι)) ∈ freeGradedPiece k (Pi.single i 1) ∧
      (FreeAlgebra.ι (RatFunc k) (.F i : Generator ι ι)) ∈
          freeGradedPiece k (-Pi.single i 1) ∧
      (FreeAlgebra.ι (RatFunc k) (.K μ : Generator ι ι)) ∈ freeGradedPiece k 0 :=
  ⟨Submodule.subset_span ⟨[.E i], by simp [Generator.degree], by simp⟩,
    Submodule.subset_span ⟨[.F i], by simp [Generator.degree], by simp⟩,
    Submodule.subset_span ⟨[.K μ], by simp [Generator.degree], by simp⟩⟩

omit [Fintype ι] in
theorem mem_freeGradedPiece_of_eq {μ ν : ι → ℤ} {x : FreeAlgebra (RatFunc k) (Generator ι ι)}
    (hx : x ∈ freeGradedPiece k μ) (h : μ = ν) : x ∈ freeGradedPiece k ν :=
  h ▸ hx

omit [Fintype ι] in
theorem serre_mem_freeGradedPiece {X : ι → FreeAlgebra (RatFunc k) (Generator ι ι)}
    {δ : ι → ι → ℤ} (hX : ∀ i, X i ∈ freeGradedPiece k (δ i)) (i j : ι) :
    serre k A X i j ∈
      freeGradedPiece k ((1 - 2 * A i j / A i i).toNat • δ i + δ j) := by
  unfold serre
  refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
  have hr' : r ≤ (1 - 2 * A i j / A i i).toNat := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  refine mem_freeGradedPiece_of_eq (SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (SetLike.pow_mem_graded _ (hX i)) (hX j)) (SetLike.pow_mem_graded r (hX i))) ?_
  rw [add_right_comm, ← add_smul, Nat.sub_add_cancel hr']

theorem rel_mem_freeGradedPiece {x y : FreeAlgebra (RatFunc k) (Generator ι ι)}
    (h : Rel k A P C x y) : ∃ μ, x ∈ freeGradedPiece k μ ∧ y ∈ freeGradedPiece k μ := by
  have hE : ∀ i : ι, (FreeAlgebra.ι (RatFunc k) (.E i : Generator ι ι)) ∈
      freeGradedPiece k (Pi.single i 1) := fun i =>
    (generators_mem_freeGradedPiece i 0).1
  have hF : ∀ i : ι, (FreeAlgebra.ι (RatFunc k) (.F i : Generator ι ι)) ∈
      freeGradedPiece k (-Pi.single i 1) := fun i =>
    (generators_mem_freeGradedPiece i 0).2.1
  have hK : ∀ μ : ι → ℤ, (FreeAlgebra.ι (RatFunc k) (.K μ : Generator ι ι)) ∈
      freeGradedPiece k 0 := fun μ =>
    Submodule.subset_span ⟨[.K μ], by simp [Generator.degree], by simp⟩
  cases h with
  | K_zero => exact ⟨0, hK 0, SetLike.one_mem_graded _⟩
  | K_add μ ν =>
    exact ⟨0, mem_freeGradedPiece_of_eq (SetLike.mul_mem_graded (hK μ) (hK ν)) (add_zero 0),
      hK (μ + ν)⟩
  | K_E μ i =>
    exact ⟨Pi.single i 1, mem_freeGradedPiece_of_eq (SetLike.mul_mem_graded (hK μ) (hE i))
      (zero_add _), Submodule.smul_mem _ _ (mem_freeGradedPiece_of_eq
        (SetLike.mul_mem_graded (hE i) (hK μ)) (add_zero _))⟩
  | K_F μ i =>
    exact ⟨-Pi.single i 1, mem_freeGradedPiece_of_eq (SetLike.mul_mem_graded (hK μ) (hF i))
      (zero_add _), Submodule.smul_mem _ _ (mem_freeGradedPiece_of_eq
        (SetLike.mul_mem_graded (hF i) (hK μ)) (add_zero _))⟩
  | E_F i j =>
    refine ⟨Pi.single i 1 + -Pi.single j 1, Submodule.sub_mem _
      (SetLike.mul_mem_graded (hE i) (hF j))
      (mem_freeGradedPiece_of_eq (SetLike.mul_mem_graded (hF j) (hE i)) (add_comm _ _)), ?_⟩
    split_ifs with hij
    · subst hij
      exact Submodule.smul_mem _ _ (mem_freeGradedPiece_of_eq
        (Submodule.sub_mem _ (hK _) (hK _)) (add_neg_cancel _).symm)
    · exact zero_mem _
  | serre_E i j _ => exact ⟨_, serre_mem_freeGradedPiece A hE i j, zero_mem _⟩
  | serre_F i j _ => exact ⟨_, serre_mem_freeGradedPiece A hF i j, zero_mem _⟩

end Homogeneous


def counitChar : DrinfeldJimbo k A P C →ₐ[RatFunc k] RatFunc k :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) fun
    | .E _ => 0 | .F _ => 0 | .K _ => 1, by
    intro a b h
    induction h with
    | _ => simp [serre, map_sum, map_smul, map_mul, map_pow, apply_ite]⟩

theorem counitChar_generators (i : ι) (μ : ι → ℤ) :
    counitChar k A P C (E i) = 0 ∧ counitChar k A P C (F i) = 0 ∧
      counitChar k A P C (K μ) = 1 :=
  ⟨(RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

end QuantumGroup.DrinfeldJimbo
