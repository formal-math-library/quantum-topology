import Canon.Lemmas.Links3.Braid.EdgeVectors
import Canon.Published3.Braid.EdgeVectors

/-!
# Tests of the vectors of the cells of pairs of points on the edges

* The map `j_*` takes the vectors to the classes of the cells.
* Multiples of the cells close up: they are the images of classes of the homology of the covering
  space, and the vectors are these classes, divided by the factor.
* The vectors are not zero, and the half twists about the edges act on them by the formulas of the
  Lawrence–Krammer representation.
-/

namespace Published3.LawrenceKrammer

open Braid Set TensorProduct

variable {n : ℕ} (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]

/-- Property. The map `j_*` takes the vector of an edge to the class of the triangle. -/
theorem toRelative_triangleVector (a : Fin (n - 1)) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    (toRelative _ _ 2).baseChange F (triangleVector F a) = 1 ⊗ₜ edgeTriangle a hε :=
  (existsUnique_triangleVector F a).choose_spec.1 ε hε

/-- Property. The map `j_*` takes the vector of two edges to the class of the rectangle. -/
theorem toRelative_rectangleVector {a b : Fin (n - 1)} (hab : a < b) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    (toRelative _ _ 2).baseChange F (rectangleVector F hab) = 1 ⊗ₜ edgeRectangle hab hε :=
  (existsUnique_rectangleVector F hab).choose_spec.1 ε hε

/-- If a linear map `f` takes a vector over the field of fractions to the class of `c`, then it
takes a multiple of the vector, without fractions, to the same multiple of `c`. -/
theorem exists_smul_eq_tmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) M]
    [Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) N]
    (f : M →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] N)
    {v : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] M} {c : N}
    (h : f.baseChange F v = 1 ⊗ₜ c) :
    ∃ (l : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (z : M), l ≠ 0 ∧ l • v = 1 ⊗ₜ z ∧
      f z = l • c := by
  let S := nonZeroDivisors (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
  have hM := (isLocalizedModule_iff_isBaseChange S F
    (TensorProduct.mk (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F M 1)).2
    (TensorProduct.isBaseChange _ M F)
  have hN := (isLocalizedModule_iff_isBaseChange S F
    (TensorProduct.mk (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F N 1)).2
    (TensorProduct.isBaseChange _ N F)
  obtain ⟨⟨z, s⟩, hs⟩ := hM.surj v
  have h1 : (1 : F) ⊗ₜ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] f z = 1 ⊗ₜ (s • c) := by
    calc _ = f.baseChange F (1 ⊗ₜ z) := (LinearMap.baseChange_tmul ..).symm
      _ = f.baseChange F (s • v) := congrArg _ hs.symm
      _ = s • f.baseChange F v := LinearMap.map_smul_of_tower ..
      _ = s • (1 ⊗ₜ c) := congrArg _ h
      _ = _ := (TensorProduct.tmul_smul (s : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) 1 c).symm
  obtain ⟨t, ht⟩ := hN.exists_of_eq h1
  refine ⟨t * s, (t : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) • z,
    nonZeroDivisors.ne_zero (t * s).2, ?_, ?_⟩
  · rw [mul_smul, TensorProduct.tmul_smul]
    exact congrArg _ hs
  · rw [map_smul, mul_smul]
    exact ht

/-- Property. A multiple of the triangle closes up: it is the image of a class of the homology of
the covering space, and the vector is this class, divided by the factor. -/
theorem exists_smul_triangleVector (a : Fin (n - 1)) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    ∃ (l : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (z : coverHomology (standardPunctures n) 2),
      l ≠ 0 ∧ l • triangleVector F a = 1 ⊗ₜ z ∧ toRelative _ _ 2 z = l • edgeTriangle a hε :=
  exists_smul_eq_tmul F _ (toRelative_triangleVector F a hε)

/-- Property. A multiple of the rectangle closes up in the same way. -/
theorem exists_smul_rectangleVector {a b : Fin (n - 1)} (hab : a < b) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    ∃ (l : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (z : coverHomology (standardPunctures n) 2),
      l ≠ 0 ∧ l • rectangleVector F hab = 1 ⊗ₜ z ∧ toRelative _ _ 2 z = l • edgeRectangle hab hε :=
  exists_smul_eq_tmul F _ (toRelative_rectangleVector F hab hε)

/-- Link. The vector of an edge is the translate by `q ^ ⌈n / 2⌉` of the vector of the triangle cell
in the proof of the theorem on the Lawrence–Krammer representation. -/
theorem triangleVector_eq (a : Fin (n - 1)) :
    triangleVector F a = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
      (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • LKCover.triVec F n a :=
  (baseChange_edgeTriangle_iff F a _).1 (existsUnique_triangleVector F a).choose_spec.1

/-- Link. The same for the vector of two edges. -/
theorem rectangleVector_eq {a b : Fin (n - 1)} (hab : a < b) :
    rectangleVector F hab = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
      (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • LKCover.sqVec F n hab :=
  (baseChange_edgeRectangle_iff F hab _).1 (existsUnique_rectangleVector F hab).choose_spec.1

/-- Property. The vector of an edge is not zero. -/
theorem triangleVector_ne_zero (a : Fin (n - 1)) : triangleVector F a ≠ 0 := by
  rw [triangleVector_eq]
  exact fun h => LKCover.triVec_ne_zero F a (((Group.isUnit _).map
    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)))).smul_eq_zero.1 h)

/-- Property. The vector of two neighbouring edges is not zero. -/
theorem rectangleVector_ne_zero {a b : Fin (n - 1)} (hab : a < b) (h : (b : ℕ) = a + 1) :
    rectangleVector F hab ≠ 0 := by
  obtain ⟨b, hb⟩ := b
  obtain rfl : b = a + 1 := h
  rw [rectangleVector_eq]
  exact fun h => sqVec_succ_ne_zero F a (by omega) (((Group.isUnit _).map
    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)))).smul_eq_zero.1 h)

/-- Value. The half twist about an edge multiplies the vector of the edge by `-t q²`. -/
theorem halfTwist_triangleVector (a : Fin (n - 1)) :
    (coverHomologyRep (standardPunctures n) 2 (QuotientGroup.mk (halfTwist n a))).val.baseChange F
        (triangleVector F a) =
      -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (2, 1)) •
        triangleVector F a) := by
  have h (c : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      (v : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2) :
      (-algebraMap _ F c) • v = -(c • v) :=
    (neg_smul (algebraMap _ F c) v).trans (congrArg Neg.neg (algebraMap_smul F c v))
  rw [triangleVector_eq, LinearMap.map_smul_of_tower, smul_comm]
  refine Eq.trans ?_ (smul_neg _ _)
  rw [← h]
  exact congrArg _ ((LKCover.halfTwist_smul_triVec_self F a).trans
    (congrArg (fun c => (-c) • LKCover.triVec F n a) (LKCover.algebraMap_of_ofAdd F 2)).symm)

/-- Value. The half twist about the next edge takes the vector of an edge to the sum of this vector,
of the vector of the next edge and of the vector of the two edges. -/
theorem halfTwist_succ_triangleVector {a b : Fin (n - 1)} (hab : a < b) (h : (b : ℕ) = a + 1) :
    (coverHomologyRep (standardPunctures n) 2 (QuotientGroup.mk (halfTwist n b))).val.baseChange F
        (triangleVector F a) = triangleVector F a + rectangleVector F hab + triangleVector F b := by
  obtain ⟨b, hb⟩ := b
  obtain rfl : b = a + 1 := h
  rw [triangleVector_eq, triangleVector_eq, rectangleVector_eq, LinearMap.map_smul_of_tower,
    ← smul_add, ← smul_add]
  exact congrArg _ (LKCover.halfTwist_smul_triVec_succ F a (by omega))

end Published3.LawrenceKrammer
