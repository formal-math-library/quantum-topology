/-
Tests for the weighted counts of holomorphic disks and triangles.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.FloerAnalysis.TriangleMap.Sanity
import Canon.Lemmas.Links2.WeightedCounts.Bigon
import Canon.Lemmas.Links2.WeightedCounts.Quarter
import Canon.Lemmas.Links2.WeightedCounts.Sums
import Canon.Published2.WeightedCounts

/-!
# Tests for the weighted counts

* The weight of a class with multiplicities `n_1, …, n_k` is `U_1^{n_1} ⋯ U_k^{n_k}`; for the
  variables of a polynomial ring it is the monomial with these exponents, and for zeros it tells
  whether the class avoids the basepoints.  A class has at most one exponent.
* The coefficients of `HeegaardFloer.minusDifferential` are the counts of disks for the variables.
* The bigon between a line and a circle is counted with the product of the variables of the
  basepoints inside it.
* The count of triangles is the sum of the weights of the rigid triangles.  For zeros it is the
  coefficient of `FloerAnalysis.triangleMap`, and for one variable its coefficients are those of
  `FloerAnalysis.triangleLevelCount`.
* The triangle of the quarter disc is counted with the product of the variables of the basepoints
  inside it.
-/

namespace Published2.WeightedCounts
namespace Sanity

open scoped Manifold ContDiff TensorProduct
open HeegaardFloer FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ} {R : Type*} [CommSemiring R]
  {a b c : Fin d → Set S} {w : Fin k → S} {U : Fin k → R} {x y v : SymmetricProductSpace S d}

/-! ### Weights -/

section Weights

variable {φ : WhitneyClass (torus a) (torus b) x y} {Tα Tβ Tγ : Set (SymmetricProductSpace S d)}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- The weight of a class of disks with the multiplicities `n`. -/
theorem discWeight_value {n : Fin k → ℕ}
    (h : ∀ i m, IsClassMultiplicity a b (w i) φ m ↔ m = n i) :
    discWeight a b w U φ = ∏ i, U i ^ n i :=
  discWeight_eq h

/-- A class of disks with a negative multiplicity at a basepoint has weight zero. -/
theorem discWeight_eq_zero {i : Fin k} {m : ℤ} (hm : m < 0)
    (h : IsClassMultiplicity a b (w i) φ m) : discWeight a b w U φ = 0 := by
  refine dif_neg ?_
  rintro ⟨n, hn⟩
  have := (hn i m).1 h
  omega

/-- A class of triangles has at most one exponent. -/
theorem exponent_unique {n n' : Fin k →₀ ℕ} (h : IsTriangleExponent w ψ n)
    (h' : IsTriangleExponent w ψ n') : n = n' :=
  isTriangleExponent_unique h h'

/-- The class avoids the basepoints exactly when its exponent is zero. -/
theorem isTriangleExponent_zero : IsTriangleExponent w ψ 0 ↔ IsWFreeTriangle w ψ := by
  simp [IsTriangleExponent, IsWFreeTriangle]

/-- The weight of a class of triangles with the exponent `n`. -/
theorem triangleWeight_value {n : Fin k →₀ ℕ} (h : IsTriangleExponent w ψ n) :
    triangleWeight w U ψ = ∏ i, U i ^ n i :=
  triangleWeight_eq h

/-- A class of triangles with a negative multiplicity at a basepoint has weight zero. -/
theorem triangleWeight_eq_zero {i : Fin k} {m : ℤ} (hm : m < 0)
    (h : IsTriangleMultiplicity (w i) ψ m) : triangleWeight w U ψ = 0 := by
  refine dif_neg ?_
  rintro ⟨n, hn⟩
  have := (hn i m).1 h
  omega

/-- For the variables of the polynomial ring the weight is a monomial. -/
theorem triangleWeight_X {n : Fin k →₀ ℕ} (h : IsTriangleExponent w ψ n) :
    triangleWeight w (MvPolynomial.X : Fin k → MvPolynomial (Fin k) (ZMod 2)) ψ =
      MvPolynomial.monomial n 1 := by
  rw [triangleWeight_eq h, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
  exact fun i => pow_zero _

/-- For zeros the weight tells whether the class avoids the basepoints. -/
theorem triangleWeight_zero [Decidable (IsWFreeTriangle w ψ)] :
    triangleWeight w (0 : Fin k → R) ψ = if IsWFreeTriangle w ψ then 1 else 0 := by
  by_cases hex : ∃ n, IsTriangleExponent w ψ n
  · obtain ⟨n, hn⟩ := hex
    have hiff : IsWFreeTriangle w ψ ↔ n = 0 :=
      isTriangleExponent_zero.symm.trans
        ⟨fun h => isTriangleExponent_unique hn h, fun h => h ▸ hn⟩
    rw [triangleWeight_eq hn]
    split_ifs with h
    · simp [hiff.1 h]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (mt hiff.2 h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
  · rw [triangleWeight, dif_neg hex, if_neg]
    exact fun h => hex ⟨0, isTriangleExponent_zero.2 h⟩

end Weights

/-! ### Disks -/

section Disks

open Complex Bigon

/-- The coefficients of the differential over the polynomial ring. -/
theorem minusDifferential_coefficient [RiemannSurface S] [Nonempty S]
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus a ∩ torus b)] (x y : ↥(torus a ∩ torus b))
    (hfin : {φ : WhitneyClass (torus a) (torus b) x.1 y.1 |
      (∀ μ, IsMaslovIndex a b φ μ ↔ μ = 1) ∧ ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a)
        (torus b) x.1 y.1 φ).ncard : ZMod 2) ≠ 0}.Finite) :
    minusDifferential a b w J (Finsupp.single x 1) y =
      discCount a b w (MvPolynomial.X : Fin k → MvPolynomial (Fin k) (ZMod 2)) J x y :=
  minusDifferential_single_apply x y hfin

/-- The bigon is counted with the variables of the basepoints inside it. -/
theorem discCount_bigon [Algebra (ZMod 2) R] {w : Fin k → ℂ}
    (hw : ∀ i, ‖w i‖ < 1 ∧ (w i).im ≠ 0 ∨ 1 < ‖w i‖ ∧ (w i).im ≠ 0) :
    discCount line arc w U (complexStructurePath (SymmetricProductSpace ℂ 1)) (point (-1))
      (point 1) = ∏ i, if ‖w i‖ < 1 ∧ 0 < (w i).im then U i else 1 := by
  classical
  unfold discCount
  rw [finsum_eq_single _ bigon, finsum_eq_if, if_pos (isMaslovIndex_iff _),
    ncard_unparametrizedModuli, if_pos rfl, Nat.cast_one, one_smul, discWeight_eq
      (n := fun i => if ‖w i‖ < 1 ∧ 0 < (w i).im then 1 else 0)]
  · exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  · intro i m
    split_ifs with h
    · simpa using isClassMultiplicity_inside h.1 h.2 m
    · simpa using isClassMultiplicity_outside ((hw i).imp_left fun h' =>
        ⟨h'.1, lt_of_le_of_ne (not_lt.1 fun h0 => h ⟨h'.1, h0⟩) h'.2⟩) m
  · intro φ hφ
    rw [ncard_unparametrizedModuli, if_neg hφ, Nat.cast_zero, zero_smul, finsum_zero]

end Disks

/-! ### Triangles -/

section Triangles

variable [RiemannSurface S] [Nonempty S] [Algebra (ZMod 2) R]
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The count is the sum of the weights of the rigid triangles. -/
theorem triangleCount_sum
    (hfin : (rigidTriangles a b c (Fin.elim0 : Fin 0 → S) J x y v).Finite) :
    triangleCount a b c w U J x y v =
      ∑ᶠ p : {p : TriangleClass (torus a) (torus b) (torus c) x y v ×
          C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) //
        (∀ μ, IsTriangleIndex a b c p.1 μ ↔ μ = 0) ∧ p.2 ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J p.1},
        triangleWeight w U p.1.1 :=
  triangleCount_eq_finsum hfin

/-- For zeros it is the number modulo two of the rigid triangles that avoid the basepoints. -/
theorem triangleCount_zero
    (hfin : (rigidTriangles a b c (Fin.elim0 : Fin 0 → S) J x y v).Finite) :
    triangleCount a b c w (0 : Fin k → ZMod 2) J x y v =
      (rigidTriangles a b c w J x y v).ncard := by
  classical
  exact map_triangleCount hfin (AddMonoidHom.id _) fun ψ => triangleWeight_zero

/-- For zeros the map is the triangle map of the hat complexes. -/
theorem triangleMap_zero
    (hfin : ∀ x y v, (rigidTriangles a b c (Fin.elim0 : Fin 0 → S) J x y v).Finite) :
    triangleMap a b c w (0 : Fin k → ZMod 2) J = FloerAnalysis.triangleMap a b c w J := by
  unfold triangleMap FloerAnalysis.triangleMap
  simp only [triangleCount_zero (hfin _ _ _)]

/-- For one variable the coefficients of the count are the counts of triangles by multiplicity. -/
theorem coeff_triangleCount (z : S)
    (hfin : (rigidTriangles a b c (Fin.elim0 : Fin 0 → S) J x y v).Finite) (n : ℕ) :
    (triangleCount a b c (fun _ : Fin 1 => z)
      (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) J x y v).coeff
        (Finsupp.single 0 n) = triangleLevelCount a b c z J x y v n := by
  classical
  refine (map_triangleCount hfin (MvPolynomial.lcoeff (ZMod 2) (Finsupp.single 0 n)).toAddMonoidHom
    (Q := fun ψ => ∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) fun ψ => ?_).trans ?_
  · have hone : (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ↔
        IsTriangleExponent (fun _ : Fin 1 => z) ψ (Finsupp.single 0 n) := by
      simp [IsTriangleExponent, Fin.forall_fin_one]
    change MvPolynomial.coeff _ (triangleWeight _ _ ψ) = _
    by_cases hex : ∃ e, IsTriangleExponent (fun _ : Fin 1 => z) ψ e
    · obtain ⟨e, he⟩ := hex
      rw [triangleWeight_X he, MvPolynomial.coeff_monomial]
      refine if_congr ?_ rfl rfl
      exact ⟨fun h => hone.2 (h ▸ he), fun h => isTriangleExponent_unique he (hone.1 h)⟩
    · rw [triangleWeight, dif_neg hex, MvPolynomial.coeff_zero, if_neg fun h => hex ⟨_, hone.1 h⟩]
  · unfold triangleLevelCount
    congr 3
    ext u
    exact exists_congr fun ψ => by tauto

/-- The coefficients of the map are the weighted counts of triangles. -/
theorem triangleMap_coefficient [Finite ↥(torus a ∩ torus c)] (x : ↥(torus a ∩ torus b))
    (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) :
    triangleMap a b c w U J (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      triangleCount a b c w U J x y v := by
  classical
  have := Fintype.ofFinite ↥(torus a ∩ torus c)
  rw [triangleMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single v (fun v' _ h => Finsupp.single_eq_of_ne' h)
      (fun h => absurd (Finset.mem_univ v) h), Finsupp.single_eq_same]

end Triangles

/-! ### The quarter disc -/

section Quarter

open Complex Metric QuarterDisc TriangleModel TriangleMapSanity
open HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk

/-- The triangle of the quarter disc is counted with the variables of the basepoints inside it. -/
theorem triangleCount_quarter [Algebra (ZMod 2) R] {w : Fin k → ℂ}
    (hw : ∀ i, w i ∈ openQuarter ∨ w i ∈ outside) [∀ i, Decidable (w i ∈ openQuarter)] :
    triangleCount (single realArc) (single imagArc) (single roundArc) w U complexFamily (pt 0)
      (pt I) (pt 1) = ∏ i, if w i ∈ openQuarter then U i else 1 := by
  classical
  unfold triangleCount
  rw [finsum_eq_single _ Quarter.triangle, finsum_eq_if, if_pos (isTriangleIndex_iff _),
    Quarter.ncard_triangleModuli, if_pos rfl, Nat.cast_one, one_smul,
    triangleWeight_eq (n := Finsupp.equivFunOnFinite.symm fun i => if w i ∈ openQuarter then 1
      else 0)]
  · exact Finset.prod_congr rfl fun i _ => by
      rw [Finsupp.equivFunOnFinite_symm_apply_apply]; split_ifs <;> simp
  · intro i m
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with hi
    · exact Quarter.isTriangleMultiplicity_inside hi m
    · exact Quarter.isTriangleMultiplicity_outside ((hw i).resolve_left hi) m
  · intro ψ hψ
    rw [Quarter.ncard_triangleModuli, if_neg hψ, Nat.cast_zero, zero_smul, finsum_zero]

/-- With two basepoints inside and one outside, the map sends `0 ⊗ i` to `U_1 U_3 · 1`. -/
theorem triangleMap_quarter :
    triangleMap (single realArc) (single imagArc) (single roundArc)
        ![(1 / 4 + 1 / 4 * I : ℂ), 2 + 2 * I, 1 / 3 + 1 / 3 * I]
        (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) (ZMod 2)) complexFamily
        (Finsupp.single ⟨pt 0, pt_mem.1⟩ 1 ⊗ₜ Finsupp.single ⟨pt I, pt_mem.2.1⟩ 1) =
      Finsupp.single ⟨pt 1, pt_mem.2.2⟩ (MvPolynomial.X 0 * MvPolynomial.X 2) := by
  classical
  have := subsingleton_output
  refine Finsupp.ext fun v => ?_
  have h0 : (1 / 4 + 1 / 4 * I : ℂ) ∈ openQuarter :=
    ⟨(norm_add_le _ _).trans_lt (by simp; norm_num), by simp, by simp⟩
  have h1 : (2 + 2 * I : ℂ) ∉ openQuarter := fun h =>
    exists_outside.1 (Or.inl (Or.inl (Or.inl ⟨h.1.le, h.2.1.le, h.2.2.le⟩)))
  have h2 : (1 / 3 + 1 / 3 * I : ℂ) ∈ openQuarter :=
    ⟨(norm_add_le _ _).trans_lt (by simp; norm_num), by simp, by simp⟩
  rw [Subsingleton.elim v ⟨pt 1, pt_mem.2.2⟩, triangleMap_coefficient, Finsupp.single_eq_same,
    triangleCount_quarter, Fin.prod_univ_three]
  · simp only [Matrix.cons_val, h0, h1, h2, if_true, if_false, mul_one]
  · intro i
    fin_cases i
    exacts [Or.inl h0, Or.inr exists_outside.1, Or.inl h2]

end Quarter

end Sanity
end Published2.WeightedCounts
