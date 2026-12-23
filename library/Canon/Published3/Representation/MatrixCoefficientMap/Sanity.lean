/-
Tests for the matrix coefficient map.
-/
import Canon.ClassicalLanglands.Representation.Regular
import Canon.Published3.Hopf.MatrixCoefficient
import Canon.Published3.Representation.MatrixCoefficientMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.Bialgebra.Convolution

namespace Published3

open scoped DirectSum TensorProduct

open Module

universe u v w x

section

variable {k : Type u} {G : Type v} {V : Type w} [CommRing k] [Monoid G] [AddCommGroup V]
  [Module k V] (ρ : Representation k G V)

/-- The matrix coefficient of a covector and a vector. -/
theorem matrixCoefficientMap_tmul (f : Dual k V) (v : V) (g : G) :
    matrixCoefficientMap ρ (f ⊗ₜ v) g = f (ρ g v) := by
  simp [matrixCoefficientMap]

/-- In a basis the matrix coefficients are the entries of the matrices of the representation. -/
theorem matrixCoefficientMap_basis {ι : Type x} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
    (i j : ι) (g : G) :
    matrixCoefficientMap ρ (b.coord i ⊗ₜ b j) g = LinearMap.toMatrix b b (ρ g) i j := by
  rw [matrixCoefficientMap_tmul, LinearMap.toMatrix_apply, Basis.coord_apply]

/-- The map is one of bimodules: the action on the vector is a right translation of functions, and
the action on the covector a left translation. -/
theorem matrixCoefficientMap_translate (f : Dual k V) (v : V) (g h : G) :
    matrixCoefficientMap ρ (f ⊗ₜ ρ h v) g = matrixCoefficientMap ρ (f ⊗ₜ v) (g * h) ∧
      matrixCoefficientMap ρ ((f ∘ₗ ρ h) ⊗ₜ v) g = matrixCoefficientMap ρ (f ⊗ₜ v) (h * g) := by
  simp [matrixCoefficientMap_tmul]

/-- The character is the value at the canonical element of `V* ⊗ V`. -/
theorem matrixCoefficientMap_character {ι : Type x} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) :
    matrixCoefficientMap ρ (∑ i, b.coord i ⊗ₜ b i) = fun g => LinearMap.trace k V (ρ g) := by
  ext g
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => matrixCoefficientMap_basis ρ b i i g

/-- The matrix coefficients of the group algebra, at the elements of the group. -/
theorem matrixCoefficient_asAlgebraHom (f : Dual k V) (v : V) (g : G) :
    matrixCoefficient ρ.asAlgebraHom f v (MonoidAlgebra.of k G g) =
      matrixCoefficientMap ρ (f ⊗ₜ v) g := by
  rw [matrixCoefficientMap_tmul]
  simp [matrixCoefficient]

/-- Every linear form on the operators gives a matrix coefficient of a finite-dimensional
representation. -/
theorem exists_matrixCoefficientMap_eq [Module.Free k V] [Module.Finite k V]
    (φ : Dual k (End k V)) : ∃ x, ∀ g, matrixCoefficientMap ρ x g = φ (ρ g) := by
  classical
  let b := Module.Free.chooseBasis k V
  refine ⟨∑ i, ∑ j, φ (LinearMap.toSpanSingleton k V (b i) ∘ₗ b.coord j) • (b.coord i ⊗ₜ b j),
    fun g => ?_⟩
  have h : ρ g = ∑ i, ∑ j, b.coord i (ρ g (b j)) •
      (LinearMap.toSpanSingleton k V (b i) ∘ₗ b.coord j) := b.ext fun l => by
    simp [Finsupp.single_apply, b.sum_repr]
  conv_rhs => rw [h]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, matrixCoefficientMap_tmul,
    smul_eq_mul, mul_comm]

end

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The group of points of an affine group scheme acts on its representations. -/
noncomputable def comodPointRep (M : FDComod k H) : Representation k (WithConv (H →ₐ[k] k)) M where
  toFun x := FDComod.act x.ofConv.toLinearMap M
  map_one' := FDComod.act_counit M
  map_mul' x y := by
    refine Eq.trans ?_ (FDComod.act_comp_act x.ofConv.toLinearMap y.ofConv.toLinearMap M).symm
    congr 1

/-- On the points of an affine group scheme the matrix coefficients of a representation have the
values of its coefficient functions. -/
theorem matrixCoefficientMap_comodPointRep (M : FDComod k H) (t : Dual k M ⊗[k] M)
    (x : WithConv (H →ₐ[k] k)) : matrixCoefficientMap (comodPointRep M) t x =
      x.ofConv (Comod.Hom.toLinearMap (FDComod.matrixCoefficientHom M) t) :=
  LinearMap.congr_fun (f := LinearMap.proj x ∘ₗ matrixCoefficientMap (comodPointRep M))
    (g := x.ofConv.toLinearMap ∘ₗ FDComod.matrixCoefficient M) (TensorProduct.ext' fun f v =>
      (matrixCoefficientMap_tmul (comodPointRep M) f v x).trans (FDComod.apply_act M f _ v)) t

/-- On one summand the coefficient functions of a family of representations are those of its
member. -/
theorem matrixCoefficientMap_sum {ι : Type u} [DecidableEq ι] (V : ι → FDComod k H) (i : ι)
    (t : Dual k (V i) ⊗[k] V i) (x : WithConv (H →ₐ[k] k)) :
    x.ofConv (Comod.Hom.toLinearMap (FDComod.matrixCoefficientSum V)
      (DirectSum.lof k ι (fun i => Dual k (V i) ⊗[k] V i) i t)) =
        matrixCoefficientMap (comodPointRep (V i)) t x := by
  rw [matrixCoefficientMap_comodPointRep]
  exact congrArg x.ofConv
    (DirectSum.toModule_lof (φ := fun i => FDComod.matrixCoefficient (V i)) k i t)

end Points

/-- The matrix coefficients of the vector representation of the monoid of matrices are the
entries. -/
theorem matrixCoefficientMap_matrix {k : Type u} [CommRing k] {n : ℕ} (i j : Fin n)
    (A : Matrix (Fin n) (Fin n) k) :
    matrixCoefficientMap (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).toMonoidHom
      (LinearMap.proj i ⊗ₜ Pi.single j 1) A = A i j := by
  rw [matrixCoefficientMap_tmul]
  simp

end Published3
