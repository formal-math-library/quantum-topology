/-
Tests for Lê's cutting-based quantum trace.
-/
import Canon.QuantumTrace.CuttingTrace
import Canon.QuantumTrace.ReducedTrace.Sanity
import Canon.QuantumTrace.TriangleTrace
import Canon.Lemmas.QuantumTrace.BonahonWongEqLe
import Canon.Lemmas.QuantumTrace.Naturality.Triangle
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Lemmas.QuantumTrace.TriangleCornerTensor
import Canon.Lemmas.Skein.Closure.CutDecomposition
import Canon.Lemmas.Surface.EdgeGluingCut

/-!
# Tests for Lê's cutting-based quantum trace

* The quantum torus of the triangle has the relations `y_a y_b = q y_b y_a` in counterclockwise
  order, `q = (w⁻¹)²`.
* The homomorphism `φ` has Lê's values, also written with the generators and the normalisation
  `[x^ε y^ε'] = q^(εε'/2) x^ε y^ε'` of his display (54); it is the only such map, it reverses
  the stacking product, and no map that keeps it has these values unless `q² = 1`, because
  relation (41) `B A = q A B` holds for stacking; such a map exists exactly when `q = 1`, and is
  then `φ`; so over `ℚ` at `w = 2` there is none, while into
  the reversed torus `q y_a y_b = y_b y_a` the same values give a map that keeps stacking; it agrees
  with the triangle trace of the stated quantum trace and with the quantum trace of the triangle.
* An arc with both ends on one side goes to the scalar of Bonahon and Wong.
* The cutting trace of a triangle read on itself is `φ`; on the square cut by a diagonal it is
  the state sum over the two states at the crossing point with the diagonal.
* Cutting along one edge first changes nothing, and the cutting trace is the sum over the lifts
  to the surface cut along that edge, as in Lê's condition (56).
* The map `Y(Δ) → Y(F̃)` sends an edge to the Weyl normalised product of its lifts, is injective,
  and extends the embedding of the balanced algebras; the cutting trace lands in its image.  On
  the square it gives `y_b ⊗ 1` on a boundary edge and `y_a ⊗ y_a` on the diagonal.
* `φ` commutes with the rotations of the triangle.
-/

namespace Skein.CuttingTraceSanity

open scoped Manifold ContDiff TensorProduct
open MulOpposite Surface Surface.IdealTriangulation IsQuantumTrace QuantumTraceSanity

noncomputable section

universe u

/-! ### The triangle -/

section Triangle

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {K : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ : D × ℝ} {ε ε' : ℤˣ} {k : Fin 3}

/-- The edge form of the generators of two sides of a triangle that follow each other. -/
theorem edgeForm_succ {E : Type*} [DecidableEq E] (side : Unit → Fin 3 → E) (hs : Function.Injective (side ()))
    (k : Fin 3) :
    Surface.edgeForm side (Pi.single (side () (k + 1)) (1 : ℤ)) (Pi.single (side () k) 1) = 1 := by
  rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ (), Fin.sum_univ_three]
  fin_cases k <;> simp [hs.eq_iff]

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] in
open Classical in
/-- **The quantum torus of the triangle**: `y_a y_b = q y_b y_a` when `b` follows `a`
counterclockwise, with `q^(1/2) = w⁻¹`. -/
theorem gen_mul_gen_next (w : Rˣ) (τ : IdealTriangulation D Unit (Fin 3)) (k : Fin 3) :
    (ChekhovFock.gen w τ.side (τ.side () k) : ChekhovFock R w τ.side) *
        ChekhovFock.gen w τ.side (τ.side () (k + 1)) =
      ((w⁻¹ ^ 2 : Rˣ) : R) • ((ChekhovFock.gen w τ.side (τ.side () (k + 1)) :
          ChekhovFock R w τ.side) * ChekhovFock.gen w τ.side (τ.side () k)) := by
  rw [ChekhovFock.gen_mul_gen, Surface.edgeForm_antisymm,
    edgeForm_succ τ.side (side_unit_injective τ), mul_neg, mul_one, zpow_neg, inv_pow, zpow_ofNat]

/-- **The values of `φ`.** -/
theorem cuttingTriangleMap_arc (hτ : τ.IsSmooth (𝓡∂ 2) o') (hK : K.IsVerticalArc p₁ p₂ ε ε')
    (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1))) (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    (cuttingTriangleMap w hτ).1 (op (StatedSkein.mk o' R w⁻¹ K)) =
      cornerValue w τ.side () k ε ε' :=
  (existsUnique_algHom_op_cornerValue w hτ).choose_spec.1 k ε ε' K p₁ p₂ hK h₁ h₂

/-- **The arc with the states `(-, +)` goes to `0`.** -/
theorem cuttingTriangleMap_neg_pos (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hK : K.IsVerticalArc p₁ p₂ (-1) 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    (cuttingTriangleMap w hτ).1 (op (StatedSkein.mk o' R w⁻¹ K)) = 0 :=
  (cuttingTriangleMap_arc hτ hK h₁ h₂).trans (cornerValue_neg_pos w τ.side () k)

open Classical in
/-- **Lê's display (54).**  The other arcs from `c` to `b` go to `q^(εε'/2) y_c^ε y_b^ε'`. -/
theorem cuttingTriangleMap_arc_gen (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) (h : ¬ (ε = -1 ∧ ε' = 1)) :
    (cuttingTriangleMap w hτ).1 (op (StatedSkein.mk o' R w⁻¹ K)) =
      ((w⁻¹ ^ ((ε : ℤ) * ε') : Rˣ) : R) •
        (((ChekhovFock.gen w τ.side (τ.side () (k + 1)) ^ (ε : ℤ) :
            (ChekhovFock R w τ.side)ˣ) : ChekhovFock R w τ.side) *
          ((ChekhovFock.gen w τ.side (τ.side () k) ^ (ε' : ℤ) :
            (ChekhovFock R w τ.side)ˣ) : ChekhovFock R w τ.side)) := by
  rw [cuttingTriangleMap_arc hτ hK h₁ h₂, cornerValue, if_neg h]
  convert ChekhovFock.monomial_single_add_single w τ.side (τ.side () (k + 1)) (τ.side () k)
    (ε : ℤ) (ε' : ℤ) using 1
  · congr <;> exact Subsingleton.elim _ _
  · rw [edgeForm_succ τ.side (side_unit_injective τ), mul_one, inv_zpow, zpow_neg]

/-- Over a nontrivial ring these values are not `0`. -/
theorem cuttingTriangleMap_arc_ne_zero [Nontrivial R] (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) (h : ¬ (ε = -1 ∧ ε' = 1)) :
    (cuttingTriangleMap w hτ).1 (op (StatedSkein.mk o' R w⁻¹ K)) ≠ 0 := by
  rw [cuttingTriangleMap_arc hτ hK h₁ h₂]
  exact cornerValue_ne_zero w τ.side () k ε ε' h

/-- **Returning arcs.**  An arc with both ends on one side, the higher end first along the
boundary, goes to a scalar: `0` for equal states, `-w⁻⁵` for `(+, -)` and `w⁻¹` for `(-, +)`. -/
theorem cuttingTriangleMap_returnArc (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (hh : p₂.2 < p₁.2) {t₁ t₂ : ℝ}
    (h₁ : τ.IsSidePoint () k t₁ p₁.1) (h₂ : τ.IsSidePoint () k t₂ p₂.1) (ht : t₁ < t₂) :
    (cuttingTriangleMap w hτ).1 (op (StatedSkein.mk o' R w⁻¹ K)) =
      algebraMap R (ChekhovFock R w τ.side) (returnValue w ε ε') := by
  rw [StatedSkein.mk_returnArc o' τ hτ () (side_unit_injective τ) w k ε ε' K p₁ p₂ hK hh
    ⟨t₁, t₂, h₁, h₂, ht⟩]
  exact (cuttingTriangleMap w hτ).1.commutes _

/-- **`φ` is the only algebra map with these values.** -/
theorem eq_cuttingTriangleMap (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (f : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ.side)
    (hf : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      f (op (StatedSkein.mk o' R w⁻¹ K)) = cornerValue w τ.side () k ε ε') :
    f = (cuttingTriangleMap w hτ).1 :=
  (existsUnique_algHom_op_cornerValue w hτ).choose_spec.2 f hf

/-- **`φ` reverses stacking**: the value of the lower factor stands on the left. -/
theorem cuttingTriangleMap_mul (hτ : τ.IsSmooth (𝓡∂ 2) o') (x y : StatedSkein o' R w⁻¹) :
    (cuttingTriangleMap w hτ).1 (op (x * y)) =
      (cuttingTriangleMap w hτ).1 (op y) * (cuttingTriangleMap w hτ).1 (op x) := by
  rw [op_mul, map_mul]

open Classical in
/-- The value of an arc around a corner with both states `+`. -/
theorem cornerValue_one_one {E : Type*} (w : Rˣ) (side : Unit → Fin 3 → E) (k : Fin 3) :
    cornerValue (R := R) w side () k 1 1 =
      ChekhovFock.monomial w side (Pi.single (side () (k + 1)) 1 + Pi.single (side () k) 1) := by
  rw [cornerValue, if_neg fun h => absurd h.1 (by decide), Units.val_one]

/-- The products of the values of two corner arcs with all states `+` in a triangle. -/
theorem cornerValue_succ_mul {E : Type*} (w : Rˣ) (side : Unit → Fin 3 → E)
    (hs : Function.Injective (side ())) :
    cornerValue (R := R) w side () (0 + 1) 1 1 * cornerValue w side () 0 1 1 =
      ((w ^ 2 : Rˣ) : R) •
        (cornerValue (R := R) w side () 0 1 1 * cornerValue w side () (0 + 1) 1 1) := by
  classical
  rw [cornerValue_one_one, cornerValue_one_one, ChekhovFock.monomial_mul_monomial,
    ChekhovFock.monomial_mul_monomial, smul_smul, ← Units.val_mul, ← zpow_natCast w 2,
    ← zpow_add, add_comm (Pi.single (side () (0 + 1 + 1)) _ + Pi.single (side () (0 + 1)) _)]
  congr 3
  rw [Surface.edgeForm_apply, Surface.edgeForm_apply, Fintype.sum_subsingleton _ (),
    Fintype.sum_subsingleton _ (), Fin.sum_univ_three, Fin.sum_univ_three]
  simp [hs.eq_iff]

/-- **The product has to be reversed.**  An algebra map on the stated skein algebra itself, with
the first factor above, has the values of `φ` only if `q² = 1`: its values on the arcs around
two corners, all states `+`, contradict relation (41) otherwise. -/
theorem pow_four_eq_one_of_algHom_cornerValue (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (g : StatedSkein o' R w⁻¹ →ₐ[R] ChekhovFock R w τ.side)
    (hg : ∀ (k : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ 1 1 → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      g (StatedSkein.mk o' R w⁻¹ K) = cornerValue w τ.side () k 1 1) :
    (w : R) ^ 4 = 1 := by
  obtain ⟨ψ, hψ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o' τ hτ ()
    (side_unit_injective τ) R w⁻¹
  obtain ⟨A, a₁, a₂, hA, hA₁, hA₂⟩ := exists_isVerticalArc_mem_edgeSet hτ 0 1 1
  obtain ⟨B, b₁, b₂, hB, hB₁, hB₂⟩ := exists_isVerticalArc_mem_edgeSet hτ (0 + 1) 1 1
  have h := congrArg (fun z => g (ψ z))
    (TriangleAlgebra.gen_mul_gen_exchange (R := R) (r := w⁻¹) 0 1 1 1 1)
  simp only [TriangleAlgebra.cup_self, mul_zero, zero_smul, sub_zero, map_mul, map_smul] at h
  rw [hψ 0 1 1 A a₁ a₂ hA hA₁ hA₂, hψ (0 + 1) 1 1 B b₁ b₂ hB hB₁ hB₂, hg 0 A a₁ a₂ hA hA₁ hA₂,
    hg (0 + 1) B b₁ b₂ hB hB₁ hB₂, cornerValue_succ_mul w τ.side (side_unit_injective τ)] at h
  classical
  simp only [cornerValue_one_one, ChekhovFock.monomial_mul_monomial, smul_smul,
    ← Units.val_mul] at h
  have key : ∀ (v : Fin 3 → ℤ) (c d : R),
      c • ChekhovFock.monomial w τ.side v = d • ChekhovFock.monomial w τ.side v → c = d := by
    intro v c d e
    simpa [ChekhovFock.monomial_eq_e, QuantumTorus.coeff_e, Finsupp.single_apply] using
      congrArg (fun x => QuantumTorus.coeff w (Surface.edgeForm τ.side) x v) e
  have hu := mul_right_cancel (Units.ext (key _ _ _ h))
  rw [← Units.val_pow_eq_pow_val, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  nth_rewrite 2 [hu]
  rw [inv_pow, mul_inv_cancel, Units.val_one]

/-- **`φ` is Lê's homomorphism whenever that exists.**  An algebra map on the stated skein algebra
itself, with the first factor above, that has Lê's values is `φ`, and then `q = 1`. -/
theorem eq_cuttingTriangleMap_of_algHom (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (ψ : StatedSkein o' R w⁻¹ →ₐ[R] ChekhovFock R w τ.side)
    (hψ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      ψ (StatedSkein.mk o' R w⁻¹ K) = cornerValue w τ.side () k ε ε') :
    w ^ 2 = 1 ∧ ∀ x, ψ x = (cuttingTriangleMap w hτ).1 (op x) :=
  (cuttingTriangleMap w hτ).2.2 ψ fun K p₁ p₂ ε ε' k hK h₁ h₂ => hψ k ε ε' K p₁ p₂ hK h₁ h₂

/-- **With the first factor above Lê's values define an algebra map exactly when `q = 1`**, that
is when the quantum torus of the triangle is commutative. -/
theorem exists_algHom_cornerValue_iff (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    (∃ ψ : StatedSkein o' R w⁻¹ →ₐ[R] ChekhovFock R w τ.side,
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        ψ (StatedSkein.mk o' R w⁻¹ K) = cornerValue w τ.side () k ε ε') ↔ w ^ 2 = 1 := by
  refine ⟨fun ⟨ψ, hψ⟩ => (eq_cuttingTriangleMap_of_algHom hτ ψ hψ).1, fun hw => ?_⟩
  have key : ∀ v : Rˣ, v = w⁻¹ → ∃ ψ : StatedSkein o' R w⁻¹ →ₐ[R] ChekhovFock R v τ.side,
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        ψ (StatedSkein.mk o' R w⁻¹ K) = cornerValue v τ.side () k ε ε' := by
    rintro _ rfl
    obtain ⟨g, hg⟩ := exists_algHom_cornerValue (R := R) w⁻¹ hτ
    exact ⟨(ChekhovFock.balanced w⁻¹ τ.side).val.comp g, hg⟩
  exact key w (eq_inv_of_mul_eq_one_left (by rw [← pow_two, hw]))

/-- **Lê's relation (41) at the states `+` holds in the stated skein algebra**, whose first
factor is above: for the arcs `A`, `B` around two corners that follow each other counterclockwise
one has `B A = q A B`. -/
theorem mul_arc_succ_arc (hτ : τ.IsSmooth (𝓡∂ 2) o') {r : Rˣ} {k : Fin 3}
    {A B : StatedSurfaceTangle (𝓡∂ 2) D} {a₁ a₂ b₁ b₂ : D × ℝ}
    (hA : A.IsVerticalArc a₁ a₂ 1 1) (hA₁ : a₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (hA₂ : a₂.1 ∈ τ.edgeSet (τ.side () k))
    (hB : B.IsVerticalArc b₁ b₂ 1 1) (hB₁ : b₁.1 ∈ τ.edgeSet (τ.side () (k + 1 + 1)))
    (hB₂ : b₂.1 ∈ τ.edgeSet (τ.side () (k + 1))) :
    StatedSkein.mk o' R r B * StatedSkein.mk o' R r A =
      ((r ^ 2 : Rˣ) : R) • (StatedSkein.mk o' R r A * StatedSkein.mk o' R r B) := by
  obtain ⟨ψ, hψ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o' τ hτ ()
    (side_unit_injective τ) R r
  have h := congrArg ψ
    (TriangleAlgebra.gen_mul_gen_exchange (R := R) (r := r) k 1 1 1 1)
  simp only [TriangleAlgebra.cup_self, mul_zero, zero_smul, sub_zero, map_mul, map_smul] at h
  rwa [hψ k 1 1 A a₁ a₂ hA hA₁ hA₂, hψ (k + 1) 1 1 B b₁ b₂ hB hB₁ hB₂] at h

open Classical in
/-- **The same map with the first factor above lands in the reversed torus** of Costantino–Lê's
display (137), `q y_a y_b = y_b y_a`: read there, `φ` is an algebra map on the stated skein
algebra itself, with the same values on the arcs. -/
theorem exists_algHom_reversed_torus (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    (∀ k : Fin 3,
      ((w⁻¹ ^ 2 : Rˣ) : R) • ((ChekhovFock.gen w⁻¹ τ.side (τ.side () k) :
          ChekhovFock R w⁻¹ τ.side) * ChekhovFock.gen w⁻¹ τ.side (τ.side () (k + 1))) =
        (ChekhovFock.gen w⁻¹ τ.side (τ.side () (k + 1)) : ChekhovFock R w⁻¹ τ.side) *
          ChekhovFock.gen w⁻¹ τ.side (τ.side () k)) ∧
    ∃ g : StatedSkein o' R w⁻¹ →ₐ[R] ChekhovFock R w⁻¹ τ.side,
      (∀ x, g x = unop (ChekhovFock.transposeOp w τ.side ((cuttingTriangleMap w hτ).1 (op x)))) ∧
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        g (StatedSkein.mk o' R w⁻¹ K) = cornerValue w⁻¹ τ.side () k ε ε' := by
  refine ⟨fun k => ?_, AlgHom.unop ((ChekhovFock.transposeOp w τ.side).comp
    (cuttingTriangleMap w hτ).1), fun _ => rfl, fun k ε ε' K p₁ p₂ hK h₁ h₂ => ?_⟩
  · rw [gen_mul_gen_next w⁻¹ τ k, smul_smul, ← Units.val_mul, inv_inv, ← mul_pow,
      inv_mul_cancel, one_pow, Units.val_one, one_smul]
  · change unop (ChekhovFock.transposeOp w τ.side ((cuttingTriangleMap w hτ).1 (op _))) = _
    rw [cuttingTriangleMap_arc hτ hK h₁ h₂, ChekhovFock.transposeOp_cornerValue, unop_op]

/-- **Link with the stated quantum trace**: `φ` has the values that
`Skein.IsStatedQuantumTrace` asks of the trace of the triangle. -/
theorem triangleValues_cuttingTriangleMap (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    IsStatedQuantumTrace.TriangleValues w τ
      fun K => (cuttingTriangleMap w hτ).1 (op (StatedSkein.mk o' R w⁻¹ K)) :=
  fun _ _ _ _ _ _ hK h₁ h₂ => cuttingTriangleMap_arc hτ hK h₁ h₂

/-- **Link with the quantum trace of the triangle.**  Read in the Chekhov–Fock algebra at `w⁻¹`,
which is opposite to the one at `w`, the map `φ` is the quantum trace of the triangle. -/
theorem transposeOp_cuttingTriangleMap (hτ : Surface.IsIdealTriangle o' τ)
    (x : StatedSkein o' R w⁻¹) :
    unop (ChekhovFock.transposeOp w τ.side ((cuttingTriangleMap w hτ.2.2).1 (op x))) =
      (triangleQuantumTrace w⁻¹ hτ x : ChekhovFock R w⁻¹ τ.side) := by
  have key : (ChekhovFock.balanced (R := R) w⁻¹ τ.side).val.comp (triangleQuantumTrace w⁻¹ hτ) =
      AlgHom.unop (AlgHom.comp (ChekhovFock.transposeOp w τ.side)
        (cuttingTriangleMap w hτ.2.2).1) := by
    refine algHom_ext_of_cornerArcs hτ.2.2 fun i L q₁ q₂ ε h₁ h₂ => ?_
    have h₁' : q₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
    have hch := ((existsUnique_algHom_triangleValues (R := R) w⁻¹ hτ.2.2).choose_spec.1
      i L q₁ q₂ ε h₁ h₂)
    refine ⟨fun hL => ?_, fun hL => ?_⟩
    · change (triangleQuantumTrace w⁻¹ hτ (StatedSkein.mk o' R w⁻¹ L) :
          ChekhovFock R w⁻¹ τ.side) =
        unop (ChekhovFock.transposeOp w τ.side ((cuttingTriangleMap w hτ.2.2).1 (op _)))
      rw [cuttingTriangleMap_neg_pos hτ.2.2 hL h₁' h₂, map_zero, unop_zero, triangleQuantumTrace,
        hch.1 hL]
      rfl
    · change (triangleQuantumTrace w⁻¹ hτ (StatedSkein.mk o' R w⁻¹ L) :
          ChekhovFock R w⁻¹ τ.side) =
        unop (ChekhovFock.transposeOp w τ.side ((cuttingTriangleMap w hτ.2.2).1 (op _)))
      rw [cuttingTriangleMap_arc hτ.2.2 hL h₁' h₂, cornerValue_self, triangleQuantumTrace,
        hch.2 hL, ChekhovFock.transposeOp_monomial, unop_op]
  exact (DFunLike.congr_fun key x).symm

/-- **`φ` commutes with the rotation.**  Let `b` be an embedding of the triangle into itself that
takes every side `k` into the side `k + r`, and `B` the map that it induces on the stated skein
algebra.  Then `φ ∘ B` is `φ` followed by the rotation of the quantum torus by `r`. -/
theorem cuttingTriangleMap_rotate (hτ : τ.IsSmooth (𝓡∂ 2) o') {b : D → D}
    (hb : IsMarkedEmbedding o' o' ((𝓡∂ 2).boundary D) ((𝓡∂ 2).boundary D) b) (r : Fin 3)
    (hside : ∀ (k : Fin 3) (y : D), y ∈ τ.edgeSet (τ.side () k) →
      b y ∈ τ.edgeSet (τ.side () (k + r)))
    (hs : Function.Bijective (τ.side ()))
    {B : StatedSkein o' R w⁻¹ →ₐ[R] StatedSkein o' R w⁻¹}
    (hB : ∀ T : StatedSurfaceTangle (𝓡∂ 2) D,
      B (StatedSkein.mk o' R w⁻¹ T) = StatedSkein.mk o' R w⁻¹ (T.mapEmbedding hb))
    (x : StatedSkein o' R w⁻¹) :
    (cuttingTriangleMap w hτ).1 (op (B x)) =
      ChekhovFock.rotate w hs r ((cuttingTriangleMap w hτ).1 (op x)) := by
  have key : (cuttingTriangleMap w hτ).1.comp (AlgHom.op B) =
      (ChekhovFock.rotate w hs r).comp (cuttingTriangleMap w hτ).1 := by
    apply AlgHom.opComm.symm.injective
    refine algHom_ext_of_cornerArcs hτ fun i L p₁ p₂ ε h₁ h₂ => ?_
    have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
    have step : ∀ ε₁ ε₂ : ℤˣ, L.IsVerticalArc p₁ p₂ ε₁ ε₂ →
        (cuttingTriangleMap w hτ).1 (op (B (StatedSkein.mk o' R w⁻¹ L))) =
          ChekhovFock.rotate w hs r
            ((cuttingTriangleMap w hτ).1 (op (StatedSkein.mk o' R w⁻¹ L))) := by
      intro ε₁ ε₂ hL
      have g₁ := hside (i + 1 + 1) p₁.1 h₁'
      rw [add_right_comm (i + 1) 1 r] at g₁
      rw [hB, cuttingTriangleMap_arc hτ (StatedTangle.IsVerticalArc.mapEmbedding hb hL) g₁
        (hside (i + 1) p₂.1 h₂), cuttingTriangleMap_arc hτ hL h₁' h₂, rotate_cornerValue]
    exact ⟨fun hL => unop_injective (step _ _ hL), fun hL => unop_injective (step _ _ hL)⟩
  exact DFunLike.congr_fun key (op x)

/-- The cutting trace is the tensor power of `φ` after any triangular decomposition: which one is
taken does not matter. -/
theorem cuttingTrace_eq {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹}
    (hρ : IsTriangularDecomposition lam τ ρ) (x : StatedSkein o R w⁻¹) :
    cuttingTrace w h hτ (op x) =
      PiTensorProduct.map (fun _ : F =>
        (cuttingTriangleMap w hτ).1.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap) (ρ x) := by
  rw [(existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ).unique hρ
    (Classical.choose_spec (existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ)).1]
  rfl

/-- **One triangle.**  For a triangle read on itself the cutting trace is `φ`. -/
theorem cuttingTrace_self (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (ρ : StatedSkein o' R w⁻¹ →ₐ[R] ⨂[R] _ : Unit, StatedSkein o' R w⁻¹)
    (hρ : IsTriangularDecomposition τ τ ρ) (x : StatedSkein o' R w⁻¹) :
    cuttingTrace w hτ hτ (op x) =
      PiTensorProduct.tprod R fun _ => (cuttingTriangleMap w hτ).1 (op x) := by
  have e := DFunLike.congr_fun ((SplittingSanity.isTriangularDecomposition_self_iff hτ ρ).1 hρ) x
  rw [cuttingTrace_eq hτ hτ hρ]
  rw [e,
    PiTensorProduct.singleAlgHom_apply, SplittingSanity.mulSingle_unit, PiTensorProduct.map_tprod]
  rfl

/-- On a triangle read on itself an arc around a corner has the value of Lê's display (54). -/
theorem cuttingTrace_arc (hτ : τ.IsSmooth (𝓡∂ 2) o') (hK : K.IsVerticalArc p₁ p₂ ε ε')
    (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1))) (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    cuttingTrace w hτ hτ (op (StatedSkein.mk o' R w⁻¹ K)) =
      PiTensorProduct.tprod R fun _ => cornerValue w τ.side () k ε ε' := by
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isTriangularDecomposition (R := R) (r := w⁻¹) hτ hτ
  rw [cuttingTrace_self hτ ρ hρ, cuttingTriangleMap_arc hτ hK h₁ h₂]

/-- On a triangle read on itself a returning arc has its scalar as value. -/
theorem cuttingTrace_returnArc (hτ : τ.IsSmooth (𝓡∂ 2) o') (hK : K.IsVerticalArc p₁ p₂ ε ε')
    (hh : p₂.2 < p₁.2) {t₁ t₂ : ℝ} (h₁ : τ.IsSidePoint () k t₁ p₁.1)
    (h₂ : τ.IsSidePoint () k t₂ p₂.1) (ht : t₁ < t₂) :
    cuttingTrace w hτ hτ (op (StatedSkein.mk o' R w⁻¹ K)) =
      algebraMap R (⨂[R] _ : Unit, ChekhovFock R w τ.side) (returnValue w ε ε') := by
  rw [StatedSkein.mk_returnArc o' τ hτ () (side_unit_injective τ) w k ε ε' K p₁ p₂ hK hh
    ⟨t₁, t₂, h₁, h₂, ht⟩]
  exact (cuttingTrace w hτ hτ).commutes _

/-- The value on an element that the decomposition sends to a product over the faces. -/
theorem cuttingTrace_of_tprod {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} {lam : Surface.IdealTriangulation S F E}
    (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹}
    (hρ : IsTriangularDecomposition lam τ ρ)
    {x : StatedSkein o R w⁻¹} {t : F → StatedSkein o' R w⁻¹}
    (h : ρ x = PiTensorProduct.tprod R t) :
    cuttingTrace w hρ.1 hτ (op x) =
      PiTensorProduct.tprod R fun f => (cuttingTriangleMap w hτ).1 (op (t f)) := by
  rw [cuttingTrace_eq hρ.1 hτ hρ]
  rw [h, PiTensorProduct.map_tprod]
  rfl

/-! ### Cutting along one edge -/

section Splitting

variable {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {F E E₁ : Type*} {lam : IdealTriangulation S F E}
  {lam₁ : IdealTriangulation S₁ F E₁} {a b : Set S₁} {pr : S₁ → S} {e : E}
  {θ : StatedSkein o R w⁻¹ →ₐ[R] StatedSkein o₁ R w⁻¹}

/-- **Cutting along one edge first** changes nothing: if `pr` glues two boundary edges of `S₁` to
the edge `e` of `S` and takes the triangles of `S₁` to those of `S`, the cutting trace of `S` is
the splitting homomorphism followed by the cutting trace of `S₁`. -/
theorem cuttingTrace_splitting (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (hface : ∀ f x, pr (lam₁.faceMap f x) = lam.faceMap f x)
    (he : ¬ lam.IsBoundaryEdge e) (ha : pr '' a = lam.edgeSet e) (hθ : IsSplittingHom a b pr θ)
    (x : StatedSkein o R w⁻¹) :
    cuttingTrace w h hτ (op x) = cuttingTrace w h₁ hτ (op (θ x)) := by
  have := hθ.1.t2Space
  have := hθ.1.secondCountableTopology
  have := hθ.1.t2Space_source
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ
  obtain ⟨ρ₁, hρ₁, -⟩ := existsUnique_isTriangularDecomposition (R := R) w⁻¹ h₁ hτ
  obtain ⟨χ, hχ⟩ := lam₁.exists_isFaceMapFamily τ
  rw [cuttingTrace_eq h hτ hρ, cuttingTrace_eq h₁ hτ hρ₁]
  exact congrArg _ (hρ.apply_eq_apply_of_isCutMap hρ₁ (χ := fun f d => pr (χ f d))
    (fun f x => (congrArg pr (hχ f x)).trans (hface f x)) hχ hθ.1.isCutMap (fun _ _ => rfl)
    (A := {e}) (fun e' he' => by rwa [Set.mem_singleton_iff.1 he']) (by rw [ha]; simp)
    (θ := θ.toLinearMap)
    (fun T hT => hθ.2 T ((StatedTangle.isWallTransverse_iff hθ.1.isPreconnected_image T).1 hT)) x)

/-- **Lê's condition (56)**, which with the values on a triangle characterises the quantum trace:
the cutting trace of a stated tangle that is vertically transverse to the edge is the sum of the
cutting traces of its lifts to the cut surface. -/
theorem cuttingTrace_eq_finsum_lifts (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (hface : ∀ f x, pr (lam₁.faceMap f x) = lam.faceMap f x)
    (he : ¬ lam.IsBoundaryEdge e) (ha : pr '' a = lam.edgeSet e) (hθ : IsSplittingHom a b pr θ)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsVerticallyTransverse (pr '' a)) :
    cuttingTrace w h hτ (op (StatedSkein.mk o R w⁻¹ T)) =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts pr T,
        cuttingTrace w h₁ hτ (op (StatedSkein.mk o₁ R w⁻¹ T₁)) := by
  rw [cuttingTrace_splitting hτ h h₁ hface he ha hθ, hθ.2 T hT]
  exact ((cuttingTrace w h₁ hτ).toLinearMap ∘ₗ
    (opLinearEquiv R).toLinearMap).toAddMonoidHom.map_finsum_mem _
      (IsSplittingHom.finite_lifts pr T)

end Splitting

end Triangle

/-! ### Examples -/

section Examples

open Surface.IdealRealization ReducedTraceSanity
open GluingSanity (squareSide square)

variable {R : Type*} [CommRing R]

/-- **A real triangle**: it has an arc with each pair of states, and `φ` sends it to `0` exactly
for the states `(-, +)`. -/
theorem exists_arc_cuttingTriangleMap [Nontrivial R] (w : Rˣ) (k : Fin 3) (ε ε' : ℤˣ) :
    ∃ K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide),
      (cuttingTriangleMap w triangle_isSmooth).1 (op (StatedSkein.mk _ R w⁻¹ K)) =
          cornerValue w triangle.side () k ε ε' ∧
        ((cuttingTriangleMap w triangle_isSmooth).1 (op (StatedSkein.mk _ R w⁻¹ K)) = 0 ↔
          ε = -1 ∧ ε' = 1) := by
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, -⟩ := exists_isElementaryValue_corner (R := R) w k ε ε'
  refine ⟨K, cuttingTriangleMap_arc _ hK s₁.mem_edgeSet s₂.mem_edgeSet, fun h => ?_, ?_⟩
  · by_contra hne
    exact cuttingTriangleMap_arc_ne_zero _ hK s₁.mem_edgeSet s₂.mem_edgeSet hne h
  · rintro ⟨rfl, rfl⟩
    exact cuttingTriangleMap_neg_pos _ hK s₁.mem_edgeSet s₂.mem_edgeSet

/-- Every side of the real triangle has returning arcs with each pair of states, and `φ` takes the
listed scalars on them. -/
theorem exists_returnArc_cuttingTriangleMap (w : Rˣ) (k : Fin 3) (ε ε' : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' ∧ triangle.IsSidePoint () k (1 / 3) p₁.1 ∧
        triangle.IsSidePoint () k (2 / 3) p₂.1 ∧ p₂.2 < p₁.2 ∧
        (cuttingTriangleMap w triangle_isSmooth).1 (op (StatedSkein.mk _ R w⁻¹ K)) =
          algebraMap R (ChekhovFock R w triangle.side)
            (if ε = ε' then 0 else if ε = 1 then -((w⁻¹ ^ 5 : Rˣ) : R) else ((w⁻¹ : Rˣ) : R)) := by
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, hh, -⟩ := exists_isElementaryValue_return (R := R) w k ε ε'
  exact ⟨K, p₁, p₂, hK, s₁, s₂, hh,
    cuttingTriangleMap_returnArc triangle_isSmooth hK hh s₁ s₂ (by norm_num)⟩

/-- **Over `ℚ` at `q^(1/2) = 1/2` the printed torus excludes the stacking product**: no algebra
map on the stated skein algebra of the real triangle, first factor above, has Lê's values in the
torus with `y_a y_b = q y_b y_a`. -/
theorem not_exists_algHom_cornerValue (w : ℚˣ) (hw : (w : ℚ) = 2) :
    ¬ ∃ g : StatedSkein (IdealRealization.orientation (side := triangleSide)) ℚ w⁻¹ →ₐ[ℚ]
        ChekhovFock ℚ w triangle.side,
      ∀ (k : Fin 3) (ε ε' : ℤˣ)
        (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
        (p₁ p₂ : IdealRealization triangleSide × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ triangle.edgeSet (triangle.side () (k + 1)) →
        p₂.1 ∈ triangle.edgeSet (triangle.side () k) →
        g (StatedSkein.mk _ ℚ w⁻¹ K) = cornerValue w triangle.side () k ε ε' := by
  rintro ⟨g, hg⟩
  have h := pow_four_eq_one_of_algHom_cornerValue triangle_isSmooth g
    fun k K p₁ p₂ hK h₁ h₂ => hg k 1 1 K p₁ p₂ hK h₁ h₂
  rw [hw] at h
  norm_num at h

/-- **Two faces: a state sum.**  The cutting trace of the square sends the arc across the
diagonal to the sum over the two states `μ` at the diagonal of the products of the values of
`φ` on the two pieces. -/
theorem cuttingTrace_squareArc (w : Rˣ) (ε₁ ε₂ : ℤˣ) :
    cuttingTrace w (o := IdealRealization.orientation (side := squareSide))
      (o' := IdealRealization.orientation (side := triangleSide)) square_isSmooth triangle_isSmooth
      (op (StatedSkein.mk _ R w⁻¹ (squareArc ε₁ ε₂))) =
      PiTensorProduct.tprod R
          ![cornerValue w triangle.side () 0 ε₁ 1, cornerValue w triangle.side () 0 ε₂ 1] +
        PiTensorProduct.tprod R
          ![cornerValue w triangle.side () 0 ε₁ (-1), cornerValue w triangle.side () 0 ε₂ (-1)] := by
  classical
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isTriangularDecomposition (R := R) (r := w⁻¹)
    (o := IdealRealization.orientation (side := squareSide))
    (o' := IdealRealization.orientation (side := triangleSide)) square_isSmooth triangle_isSmooth
  have hlift := (SplittingSanity.isTriangularDecomposition_iff_of_isFaceMapFamily
    isFaceMapFamily_squareFace hρ.1 hρ.2.1 ρ).1 hρ (squareArc ε₁ ε₂)
    (squareArc_isJointlyVerticallyTransverse ε₁ ε₂)
  have hne : (![lowerPiece ε₁ 1, upperPiece ε₂ 1] :
      Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) ≠
        ![lowerPiece ε₁ (-1), upperPiece ε₂ (-1)] :=
    fun e => lowerPiece_ne ε₁ (congrFun e 0)
  have hsum := finsum_eq_sum_of_support_subset
    (fun K₀ : Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) =>
      ∑ᶠ _ : StatedTangle.IsFaceLift squareFace (squareArc ε₁ ε₂) K₀,
        PiTensorProduct.tprod R fun f => StatedSkein.mk IdealRealization.orientation R w⁻¹ (K₀ f))
    (s := {![lowerPiece ε₁ 1, upperPiece ε₂ 1], ![lowerPiece ε₁ (-1), upperPiece ε₂ (-1)]})
    (fun K₀ hK => by
      by_contra hmem
      refine hK ((finsum_eq_dif _).trans (dif_neg fun h => hmem ?_))
      obtain ⟨μ, rfl⟩ := (isFaceLift_squareArc_iff ε₁ ε₂ K₀).1 h
      rcases Int.units_eq_one_or μ with rfl | rfl <;> simp)
  rw [Finset.sum_pair hne, finsum_eq_dif,
    dif_pos ((isFaceLift_squareArc_iff ε₁ ε₂ _).2 ⟨1, rfl⟩), finsum_eq_dif,
    dif_pos ((isFaceLift_squareArc_iff ε₁ ε₂ _).2 ⟨-1, rfl⟩)] at hsum
  replace hlift := hlift.trans hsum
  rw [cuttingTrace_eq square_isSmooth triangle_isSmooth hρ]
  rw [hlift, map_add, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
  have hterm : ∀ μ : ℤˣ,
      (fun f : Fin 2 => ((cuttingTriangleMap w hρ.2.1).1.toLinearMap ∘ₗ
          (opLinearEquiv R).toLinearMap)
        (StatedSkein.mk IdealRealization.orientation R w⁻¹
          ((![lowerPiece ε₁ μ, upperPiece ε₂ μ] :
            Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) f))) =
        ![cornerValue w triangle.side () 0 ε₁ μ, cornerValue w triangle.side () 0 ε₂ μ] := by
    intro μ
    obtain ⟨p₁, p₂, -, -, hK, h₁, h₂⟩ := lowerPiece_isVerticalArc ε₁ μ
    obtain ⟨q₁, q₂, -, -, hL, k₁, k₂⟩ := upperPiece_isVerticalArc ε₂ μ
    funext f
    fin_cases f
    · exact cuttingTriangleMap_arc hρ.2.1 hK h₁ h₂
    · exact cuttingTriangleMap_arc hρ.2.1 hL k₁ k₂
  rw [hterm 1, hterm (-1)]

end Examples

/-! ### The map `Y(Δ) → Y(F̃)` -/

section Tori

variable {R : Type*} [CommRing R] {S D : Type*} [TopologicalSpace S] [TopologicalSpace D]
  {F E : Type*} [Fintype F] [DecidableEq F] {lam : IdealTriangulation S F E}
  {τ : IdealTriangulation D Unit (Fin 3)}

omit [Fintype F] [DecidableEq F] in
/-- The exponent that a weight gives on a side of a face. -/
theorem facePullback_side (k : E → ℤ) (f : F) (i : Fin 3) :
    Surface.facePullback lam.side τ.side f k (τ.side () i) = k (lam.side f i) :=
  Surface.facePullback_side lam.side (side_unit_injective τ) f k i

open Classical in
/-- **An edge with one side over it** goes to the generator of that side, in the factor of its
face. -/
theorem toFaceTori_gen (w : Rˣ) (f₀ : F) (i₀ : Fin 3)
    (h : ∀ f i, lam.side f i = lam.side f₀ i₀ → f = f₀ ∧ i = i₀) :
    ChekhovFock.toFaceTori w lam τ
        (ChekhovFock.gen w lam.side (lam.side f₀ i₀) : ChekhovFock R w lam.side) =
      PiTensorProduct.tprod R (Function.update (1 : F → ChekhovFock R w τ.side) f₀
        (ChekhovFock.gen w τ.side (τ.side () i₀) : ChekhovFock R w τ.side)) := by
  rw [ChekhovFock.coe_gen, ChekhovFock.toFaceTori, ChekhovFock.faceSplit_monomial]
  refine congrArg _ (funext fun f => ?_)
  rcases eq_or_ne f f₀ with rfl | hf
  · rw [Function.update_self, ChekhovFock.coe_gen]
    refine congrArg _ (funext fun e => ?_)
    obtain ⟨i, rfl⟩ := ReducedTraceSanity.side_unit_surjective τ e
    rw [facePullback_side, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · rw [(h f i e).2]
    · rw [side_unit_injective τ e]
  · rw [Function.update_of_ne hf, Pi.one_apply, ← ChekhovFock.monomial_zero w τ.side]
    refine congrArg _ (funext fun e => ?_)
    obtain ⟨i, rfl⟩ := ReducedTraceSanity.side_unit_surjective τ e
    rw [facePullback_side, Pi.single_apply, if_neg fun e => hf (h f i e).1]
    rfl

open Classical in
/-- **An edge with two sides over it in different faces** goes to the Weyl normalised product
of their generators, which commute. -/
theorem toFaceTori_gen_two (w : Rˣ) {f₁ f₂ : F} (hne : f₁ ≠ f₂) (i₁ i₂ : Fin 3)
    (he : lam.side f₂ i₂ = lam.side f₁ i₁)
    (h : ∀ f i, lam.side f i = lam.side f₁ i₁ → (f = f₁ ∧ i = i₁) ∨ (f = f₂ ∧ i = i₂)) :
    ChekhovFock.toFaceTori w lam τ
        (ChekhovFock.gen w lam.side (lam.side f₁ i₁) : ChekhovFock R w lam.side) =
      PiTensorProduct.tprod R (Function.update (Function.update (1 : F → ChekhovFock R w τ.side)
        f₁ (ChekhovFock.gen w τ.side (τ.side () i₁) : ChekhovFock R w τ.side))
        f₂ (ChekhovFock.gen w τ.side (τ.side () i₂) : ChekhovFock R w τ.side)) := by
  rw [ChekhovFock.coe_gen, ChekhovFock.toFaceTori, ChekhovFock.faceSplit_monomial]
  refine congrArg _ (funext fun f => ?_)
  rcases eq_or_ne f f₂ with rfl | hf₂
  · rw [Function.update_self, ChekhovFock.coe_gen]
    refine congrArg _ (funext fun e => ?_)
    obtain ⟨i, rfl⟩ := ReducedTraceSanity.side_unit_surjective τ e
    rw [facePullback_side, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · rcases h f i e with ⟨e', -⟩ | ⟨-, e'⟩
      · exact absurd e'.symm hne
      · rw [e']
    · rw [side_unit_injective τ e, he]
  rw [Function.update_of_ne hf₂]
  rcases eq_or_ne f f₁ with rfl | hf₁
  · rw [Function.update_self, ChekhovFock.coe_gen]
    refine congrArg _ (funext fun e => ?_)
    obtain ⟨i, rfl⟩ := ReducedTraceSanity.side_unit_surjective τ e
    rw [facePullback_side, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · rcases h f i e with ⟨-, e'⟩ | ⟨e', -⟩
      · rw [e']
      · exact absurd e' hne
    · rw [side_unit_injective τ e]
  · rw [Function.update_of_ne hf₁, Pi.one_apply, ← ChekhovFock.monomial_zero w τ.side]
    refine congrArg _ (funext fun e => ?_)
    obtain ⟨i, rfl⟩ := ReducedTraceSanity.side_unit_surjective τ e
    rw [facePullback_side, Pi.single_apply, if_neg fun e => ?_]
    · rfl
    · rcases h f i e with ⟨e', -⟩ | ⟨e', -⟩
      · exact hf₁ e'
      · exact hf₂ e'

open Classical in
/-- **A folded edge**: an edge whose two sides follow each other in one face goes to the Weyl
normalised product `q^(1/2) y'' y'` of the two generators in the factor of that face, `y''` being
that of the later side. -/
theorem toFaceTori_gen_folded (w : Rˣ) (f₀ : F) (i₀ : Fin 3)
    (he : lam.side f₀ (i₀ + 1) = lam.side f₀ i₀)
    (h : ∀ f i, lam.side f i = lam.side f₀ i₀ → f = f₀ ∧ (i = i₀ ∨ i = i₀ + 1)) :
    ChekhovFock.toFaceTori w lam τ
        (ChekhovFock.gen w lam.side (lam.side f₀ i₀) : ChekhovFock R w lam.side) =
      PiTensorProduct.tprod R (Function.update (1 : F → ChekhovFock R w τ.side) f₀
        (((w⁻¹ : Rˣ) : R) • ((ChekhovFock.gen w τ.side (τ.side () (i₀ + 1)) :
            ChekhovFock R w τ.side) * ChekhovFock.gen w τ.side (τ.side () i₀)))) := by
  rw [ChekhovFock.coe_gen, ChekhovFock.toFaceTori, ChekhovFock.faceSplit_monomial]
  refine congrArg _ (funext fun f => ?_)
  rcases eq_or_ne f f₀ with rfl | hf
  · rw [Function.update_self]
    have hm := ChekhovFock.monomial_single_add_single (R := R) w τ.side (τ.side () (i₀ + 1))
      (τ.side () i₀) 1 1
    rw [edgeForm_succ τ.side (side_unit_injective τ), mul_one, mul_one, zpow_neg_one,
      zpow_one, zpow_one] at hm
    rw [← hm]
    refine congrArg _ (funext fun e => ?_)
    obtain ⟨i, rfl⟩ := ReducedTraceSanity.side_unit_surjective τ e
    rw [facePullback_side, Pi.add_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
    simp only [(side_unit_injective τ).eq_iff]
    have hne : i₀ + 1 ≠ i₀ := by simp
    by_cases hi : lam.side f i = lam.side f i₀
    · rcases (h f i hi).2 with rfl | rfl
      · simp [hne.symm]
      · simp [he]
    · have h1 : i ≠ i₀ := fun e => hi (by rw [e])
      have h2 : i ≠ i₀ + 1 := fun e => hi (by rw [e, he])
      simp [hi, h1, h2]
  · rw [Function.update_of_ne hf, Pi.one_apply, ← ChekhovFock.monomial_zero w τ.side]
    refine congrArg _ (funext fun e => ?_)
    obtain ⟨i, rfl⟩ := ReducedTraceSanity.side_unit_surjective τ e
    rw [facePullback_side, Pi.single_apply, if_neg fun e => hf (h f i e).1]
    rfl

omit [DecidableEq F] in
/-- **The Chekhov–Fock algebra is a subalgebra of the tensor product.** -/
theorem toFaceTori_injective (w : Rˣ) :
    Function.Injective (ChekhovFock.toFaceTori (R := R) w lam τ) :=
  ChekhovFock.faceSplit_injective w lam.side (side_unit_injective τ) lam.side_surjective

omit [DecidableEq F] in
/-- **Link with the embedding of the balanced algebras**: on a balanced monomial the map is
`Skein.IsStatedQuantumTrace.faceHom`, read in the whole tori. -/
theorem toFaceTori_balanced_monomial (w : Rˣ) {k : E → ℤ} (hk : k ∈ balancedExponents lam.side) :
    PiTensorProduct.map (fun _ : F => (ChekhovFock.balanced (R := R) w τ.side).val.toLinearMap)
        (IsStatedQuantumTrace.faceHom w lam τ ⟨ChekhovFock.monomial w lam.side k,
          ChekhovFock.monomial_mem_balanced w lam.side hk⟩) =
      ChekhovFock.toFaceTori w lam τ (ChekhovFock.monomial w lam.side k) := by
  rw [ReducedTraceSanity.faceHom_monomial hk, PiTensorProduct.map_tprod, ChekhovFock.toFaceTori,
    ChekhovFock.faceSplit_monomial]
  refine congrArg _ (funext fun f => ?_)
  change ChekhovFock.monomial w τ.side _ = _
  refine congrArg _ (funext fun e => ?_)
  obtain ⟨i, rfl⟩ := ReducedTraceSanity.side_unit_surjective τ e
  rw [facePullback_side]
  exact ReducedTraceSanity.faceWeight_side f ⟨k, hk⟩ i

end Tori

/-! ### The map `Y(Δ) → Y(F̃)` of the square -/

section SquareTori

open Surface.IdealRealization ReducedTraceSanity
open GluingSanity (squareSide square)

variable {R : Type*} [CommRing R]

open Classical in
/-- **The ideal square**, with the sides `(0, 1, 2)` and `(0, 3, 4)` of its faces read on one
triangle with the sides `a, b, c`: the boundary edge `1` goes to `y_b ⊗ 1`, the diagonal `0` to
`y_a ⊗ y_a`, the product of its two lifts, and their images keep the relation
`y_0 y_1 = q y_1 y_0` of the corner. -/
theorem toFaceTori_square (w : Rˣ) :
    let Y := ChekhovFock R w triangle.side
    let y := fun i => (ChekhovFock.gen w triangle.side (triangle.side () i) : Y)
    let x := fun e => ChekhovFock.toFaceTori w square triangle
      (ChekhovFock.gen w square.side e : ChekhovFock R w square.side)
    x (square.side 0 1) = PiTensorProduct.tprod R (![y 1, 1] : Fin 2 → Y) ∧
      x (square.side 0 0) = PiTensorProduct.tprod R (![y 0, y 0] : Fin 2 → Y) ∧
      x (square.side 0 0) * x (square.side 0 1) =
        ((w⁻¹ ^ 2 : Rˣ) : R) • (x (square.side 0 1) * x (square.side 0 0)) := by
  intro Y y x
  have h₁ : x (square.side 0 1) = PiTensorProduct.tprod R (![y 1, 1] : Fin 2 → Y) := by
    convert toFaceTori_gen (lam := square) (τ := triangle) (R := R) w 0 1
      (show ∀ f i, squareSide f i = squareSide 0 1 → f = 0 ∧ i = 1 by decide) using 3
    · congr!
    · funext f
      fin_cases f <;> rfl
  have h₂ : x (square.side 0 0) = PiTensorProduct.tprod R (![y 0, y 0] : Fin 2 → Y) := by
    convert toFaceTori_gen_two (lam := square) (τ := triangle) (R := R) w
      (by decide : (0 : Fin 2) ≠ 1) 0 0 rfl
      (show ∀ f i, squareSide f i = squareSide 0 0 → (f = 0 ∧ i = 0) ∨ (f = 1 ∧ i = 0) by
        decide) using 3
    · congr!
    · funext f
      fin_cases f <;> rfl
  refine ⟨h₁, h₂, ?_⟩
  rw [h₁, h₂, PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod]
  have e : (![y 0, y 0] : Fin 2 → Y) * ![y 1, 1] =
      Function.update ((![y 1, 1] : Fin 2 → Y) * ![y 0, y 0]) 0
        (((w⁻¹ ^ 2 : Rˣ) : R) • (y 1 * y 0)) := by
    funext f
    fin_cases f
    · exact gen_mul_gen_next w triangle 0
    · exact (mul_one (y 0)).trans (one_mul (y 0)).symm
  rw [e, MultilinearMap.map_update_smul]
  exact congrArg _ (congrArg _ (Function.update_eq_self 0 ((![y 1, 1] : Fin 2 → Y) * ![y 0, y 0])))

end SquareTori

/-! ### The cutting trace lands in the Chekhov–Fock algebra -/

/-- **The image of `κ` on the algebra of Bonahon and Wong lies in `Y(Δ)`.** -/
theorem cuttingTrace_mem_range_toFaceTori {R : Type*} [CommRing R] (w : Rˣ) {S D : Type u}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}
    {τ : IdealTriangulation D Unit (Fin 3)} (hτ : τ.IsSmooth (𝓡∂ 2) o') {F E : Type u}
    [Fintype F] {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (x : CoarseStatedSkein o R (w⁻¹ ^ 2)) :
    cuttingTrace w h hτ (op (StatedSkein.ofTangleSkein o R w⁻¹ x)) ∈
      (ChekhovFock.toFaceTori (R := R) w lam τ).range := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_isQuantumTrace (R := R) w
  have hρ := (Classical.choose_spec
    (existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ)).1
  obtain ⟨trT, htr, -⟩ := IsStatedQuantumTrace.existsUnique_triangleValues (R := R) w hτ
  refine ⟨(Tr S o F E lam h (op x) : ChekhovFock R w lam.side), ?_⟩
  have key := congrArg (PiTensorProduct.map
      fun _ : F => (ChekhovFock.balanced (R := R) w τ.side).val.toLinearMap)
    (hTr.faceHom_apply_eq_map_triangularDecomposition h hρ htr x)
  rw [IsStatedQuantumTrace.map_val_faceHom, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp] at key
  refine key.trans ?_
  rw [cuttingTrace_eq h hτ hρ]
  rw [← eq_cuttingTriangleMap hτ ((ChekhovFock.balanced w τ.side).val.comp trT)
    fun k ε ε' K p₁ p₂ hK h₁ h₂ => htr K p₁ p₂ ε ε' k hK h₁ h₂]
  rfl

end

end Skein.CuttingTraceSanity
