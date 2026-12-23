import Canon.Published3.CompactGroup.RepresentativeAlgebra
import Canon.Lie.Complexification.Sanity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Tests of the algebra of representative functions

The members are the matrix coefficients of the continuous finite-dimensional representations. For
a compact group with a faithful representation they are dense in the continuous functions, and on
the circle they are the Laurent polynomials, which are not all continuous functions.
-/

namespace Published3.RepresentativeAlgebraSanity

open Matrix

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A matrix coefficient of a representation is a representative function, if it is continuous. -/
theorem mem_of_matrixCoefficient {d : ℕ} (π : G →* Matrix (Fin d) (Fin d) ℂ) (v w : Fin d → ℂ)
    {f : C(G, ℂ)} (hf : ∀ g, f g = w ⬝ᵥ π g *ᵥ v) : f ∈ representativeAlgebra G := by
  refine isRepresentativeFunction_of_forall_mem f.continuous
    (S := Submodule.span ℂ (Set.range fun (p : Fin d × Fin d) (x : G) => π x p.1 p.2))
    (Submodule.fg_span (Set.finite_range _)) fun g => ?_
  have h : (fun x => f (x * g)) =
      ∑ p : Fin d × Fin d, (w p.1 * (π g *ᵥ v) p.2) • fun x => π x p.1 p.2 := by
    funext x
    rw [hf, map_mul, ← mulVec_mulVec, Finset.sum_apply, Fintype.sum_prod_type, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [h]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- The representative functions are the matrix coefficients of the continuous finite-dimensional
representations: for the converse, the group acts on the span of the translates. -/
theorem mem_iff_matrixCoefficient [ContinuousMul G] (f : C(G, ℂ)) :
    f ∈ representativeAlgebra G ↔ ∃ (d : ℕ) (π : G →* Matrix (Fin d) (Fin d) ℂ) (v w : Fin d → ℂ),
      Continuous π ∧ ∀ g, f g = w ⬝ᵥ π g *ᵥ v := by
  refine ⟨fun ⟨_, hfin⟩ => ?_, fun ⟨d, π, v, w, _, h⟩ => mem_of_matrixCoefficient π v w h⟩
  set W := Submodule.span ℂ (Set.range fun g : G => fun x : G => f (x * g))
  have hmem (g : G) : ∀ w ∈ W, Continuous w ∧ (fun x => w (x * g)) ∈ W := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact ⟨f.continuous.comp (continuous_mul_const k),
        Submodule.subset_span ⟨g * k, funext fun x => by simp only [mul_assoc]⟩⟩
    | zero => exact ⟨continuous_const, zero_mem _⟩
    | add u v _ _ hu hv => exact ⟨hu.1.add hv.1, add_mem hu.2 hv.2⟩
    | smul c u _ hu => exact ⟨hu.1.const_smul c, Submodule.smul_mem _ c hu.2⟩
  let R : G →* Module.End ℂ W :=
    { toFun := fun g =>
        { toFun := fun w => ⟨fun x => w.1 (x * g), (hmem g w.1 w.2).2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := LinearMap.ext fun w => Subtype.ext (funext fun x => congrArg w.1 (mul_one x))
      map_mul' := fun g k => LinearMap.ext fun w =>
        Subtype.ext (funext fun x => congrArg w.1 (mul_assoc x g k).symm) }
  have hR (w : W) : Continuous fun g => R g w :=
    Continuous.subtype_mk (continuous_pi fun x =>
      (hmem 1 w.1 w.2).1.comp (continuous_const_mul x)) _
  let b := Module.finBasis ℂ W
  let f₀ : W := ⟨f, Submodule.subset_span ⟨1, funext fun x => congrArg f (mul_one x)⟩⟩
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp R, b.repr f₀, fun i => (b i).1 1,
    continuous_matrix fun i j => ?_, fun g => ?_⟩
  · exact ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (hR (b j))).congr fun g =>
      (LinearMap.toMatrixAlgEquiv_apply b (R g) i j).symm
  · have h1 : (LinearMap.toMatrixAlgEquiv b (R g)) *ᵥ b.repr f₀ = b.repr (R g f₀) :=
      LinearMap.toMatrix_mulVec_repr b b (R g) f₀
    have h2 : (R g f₀).1 1 = f g := congrArg f (one_mul g)
    have h3 := congrArg (fun w : W => w.1 1) (b.sum_repr (R g f₀))
    change f g = (fun i => (b i).1 1) ⬝ᵥ (LinearMap.toMatrixAlgEquiv b (R g)) *ᵥ b.repr f₀
    rw [h1, ← h2]
    refine h3.symm.trans ?_
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- For a compact group with a faithful continuous matrix representation the representative
functions are dense in the continuous functions. -/
theorem topologicalClosure_eq_top [CompactSpace G] {d : ℕ} (π : G →* Matrix (Fin d) (Fin d) ℂ)
    (hπ : Continuous π) (hinj : Function.Injective π) :
    (representativeAlgebra G).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    fun x y hxy => ?_
  obtain ⟨i, j, hij⟩ : ∃ i j, π x i j ≠ π y i j := by
    by_contra! h
    exact hxy (hinj (Matrix.ext h))
  refine ⟨_, ⟨⟨fun g => π g i j, hπ.matrix_elem i j⟩, ?_, rfl⟩, hij⟩
  exact mem_of_matrixCoefficient π (Pi.single j 1) (Pi.single i 1) fun g => by simp

/-- The coordinate of the circle is representative: its translates are its multiples. -/
theorem coordinate_mem : ⟨fun z => z, continuous_subtype_val⟩ ∈ representativeAlgebra Circle :=
  mem_of_matrixCoefficient (d := 1) ((scalar (Fin 1)).toMonoidHom.comp Circle.coeHom) 1 1
    fun z => by simp; rfl

/-- The point `2` does not lie on the circle. -/
theorem two_sub_ne_zero (z : Circle) : 2 - (z : ℂ) ≠ 0 := fun h => by
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [Circle.norm_coe] at h1
  norm_num at h1

/-- The function `1 / (2 - z)` on the circle. -/
noncomputable def geometric : C(Circle, ℂ) :=
  ⟨fun z => (2 - (z : ℂ))⁻¹, (continuous_const.sub continuous_subtype_val).inv₀ two_sub_ne_zero⟩

open ComplexificationSanity in
/-- The continuous function `1 / (2 - z)` on the circle is not representative, since it is no
Laurent polynomial. -/
theorem geometric_not_mem : geometric ∉ representativeAlgebra Circle := fun h => by
  obtain ⟨p, hp⟩ := exists_eval_eq h
  have h1 : (LaurentPolynomial.C 2 - LaurentPolynomial.T 1) * p = (1 : Laurent) := by
    refine toPoints_injective (funext fun z => ?_)
    have h2 : eval z p = (2 - (z : ℂ))⁻¹ := congrFun hp z
    have h3 : eval z (LaurentPolynomial.C 2) = 2 := by
      refine (eval_single z 0 2).trans ?_
      rw [zpow_zero, mul_one]
    have h4 : eval z (LaurentPolynomial.T 1) = z := by
      refine (eval_single z 1 1).trans ?_
      rw [zpow_one, one_mul]
    change eval z (_ * p) = eval z 1
    rw [map_mul, map_one, map_sub, h2, h3, h4, mul_inv_cancel₀ (two_sub_ne_zero z)]
  have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)) h1
  rw [map_mul, map_sub, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T] at h2
  simp at h2

/-- So the representative functions on the circle are dense and not all continuous functions. -/
theorem representativeAlgebra_circle_ne_top : representativeAlgebra Circle ≠ ⊤ := fun h =>
  geometric_not_mem (h ▸ StarSubalgebra.mem_top)

end Published3.RepresentativeAlgebraSanity
