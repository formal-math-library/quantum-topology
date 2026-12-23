/-
Tests for the actions and the quantum Frobenius embedding of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding
import Canon.QuantumGroup.QuantumQuiver.Action.Sanity
import Canon.QuantumGroup.QuantumQuiver.MomentMap.Sanity
import Canon.Models.FurtherNotions.QuantumQuiver.ChangeOfBasis
import Canon.Lemmas.FurtherNotions.QuantumQuiver.DividedPowers
import Canon.Lemmas.FurtherNotions.QuantumQuiver.FullEquivariance
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Centre
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Assembly
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.InjectiveSingle
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeIndependence
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LoopEquivariant
import Canon.Lemmas.ChainFactorization.Quiver.FramedEmbedding
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the quantum Frobenius embedding

The action on `D_q(Mat(Q, d))°` is the only standard one.  Its values are computed for an arrow
between lines, for an arrow from a plane to a line, whose generators are vectors and covectors, and
for a loop at a plane.  The action on `O(M_fr(Q, d)°)` is natural, with the same values at `q = 1`,
and it is the derivative of the action of the group `GL_d` on the points by change of basis.  The
embedding is the only map with its values.  At a primitive root of odd order it is injective,
central and, given the laws of quantum Frobenius for `GL_N`, equivariant through it, as in
Theorem 5.31.  Between lines and for a loop on a line it takes the coordinates to powers; the
scalar character of the reflection equation algebra with value `s` takes `C` to `s^ℓ`.
-/

noncomputable section

namespace QuantumGroup.FrobeniusEmbeddingSanity

open SourceTargetQuiver QuiverFrobenius ReductiveDatum FurtherNotions FurtherTheory.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- The action is the only standard one. -/
theorem action_unique {q : ℂˣ}
    (ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d))
    (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ) (w : Q.I₀) (h a) :
    (ρ.fullAtVertex w).act h a =
      ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex w).act h a := by
  have key : actionHom (ρ.fullAtVertex w) =
      actionHom ((DetLocalizedQuantumQuiverAlgebra.action Q d q).fullAtVertex w) :=
    DetLocalizedQuantumQuiverAlgebra.algHom_ext fun x i j =>
      WithConv.ext (LinearMap.ext fun h => by
        rw [actionHom_apply, actionHom_apply, fullAct_gen_eq hρ,
          fullAct_gen_eq (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q)])
  rw [← actionHom_apply, key, actionHom_apply]

variable [Fintype Q.I₁]

omit [LinearOrder Q.I₁] in
/-- The classical action is the natural one. -/
theorem action_natural :
    IsNaturalAction (FramedCoordinateRing.gen ℂ Q d) (FramedCoordinateRing.action Q d) :=
  isNaturalAction_framedAction

/-! ### Values of the action on `D_q(Mat(Q, d))°` -/

section Quantum

variable (q : ℂˣ)

/-- **Weights.** For an arrow between lines `K_μ` scales the generator `x` by `q ^ μ(ε)` at the
start of the arrow and by `q ^ (-μ(ε))` at its end, and `∂` the other way round. -/
theorem action_weight (μ : (Fin 1 → ℤ) →+ ℤ) :
    let x := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0
    let y := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0
    let K := fun v : Fin 2 => ((DetLocalizedQuantumQuiverAlgebra.action oneArrow (fun _ => 1)
      q).atVertex v).act (.K (gl 1).latticeDatum ℂ q μ)
    (K 0 x = (q : ℂ) ^ μ 1 • x ∧ K 1 x = (q : ℂ) ^ (-μ 1) • x) ∧
      K 0 y = (q : ℂ) ^ (-μ 1) • y ∧ K 1 y = (q : ℂ) ^ μ 1 • y := by
  have hσ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow (fun _ => 1) q
  have h1 : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = 1 := by
    funext i; fin_cases i; simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [vertexWeight, h1] using hσ.act_K 0 (.inl 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_K 1 (.inl 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_K 0 (.inr 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_K 1 (.inr 0) 0 0 μ

/-- The generators `x₀`, `x₁` of `D_q` of an arrow from a plane to a line. -/
abbrev quantumX (i : Fin 2) : DetLocalizedQuantumQuiverAlgebra q oneArrow ![2, 1] :=
  DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] (.inl 0) i (0 : Fin 1)

/-- The generators `∂₀`, `∂₁`, those of the reversed arrow. -/
abbrev quantumD (i : Fin 2) : DetLocalizedQuantumQuiverAlgebra q oneArrow ![2, 1] :=
  DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] (.inr 0) (0 : Fin 1) i

/-- The operator of an element of the quantum group of `GL₂`, at the plane. -/
abbrev planeOperator (h : RestrictedUq (gl 2).latticeDatum ℂ q) :
    Module.End ℂ (DetLocalizedQuantumQuiverAlgebra q oneArrow ![2, 1]) :=
  ((DetLocalizedQuantumQuiverAlgebra.action oneArrow ![2, 1] q).atVertex (0 : Fin 2)).act h

/-- **Vectors.** For an arrow from a plane to a line the quantum group of `GL₂` moves the generators
`x₀`, `x₁` as the basis of its vector representation: `E x₁ = x₀`, `F x₀ = x₁`, and `K_μ` scales
`x_i` by `q ^ μ(ε_i)`. -/
theorem action_vector (μ : (Fin 2 → ℤ) →+ ℤ) :
    (planeOperator q (.E _ ℂ q 0 1) (quantumX q 1) = quantumX q 0 ∧
      planeOperator q (.E _ ℂ q 0 1) (quantumX q 0) = 0) ∧
    (planeOperator q (.F _ ℂ q 0 1) (quantumX q 0) = quantumX q 1 ∧
      planeOperator q (.F _ ℂ q 0 1) (quantumX q 1) = 0) ∧
    ∀ i, planeOperator q (.K _ ℂ q μ) (quantumX q i) =
      (q : ℂ) ^ μ (Pi.single i 1) • quantumX q i := by
  have hσ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow ![2, 1] q
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun i => ?_⟩
  · have := hσ.act_E 0 (.inl 0) (1 : Fin 2) (0 : Fin 1) (0 : Fin 1)
    simp [vertexWeight] at this
    exact this
  · have := hσ.act_E 0 (.inl 0) (0 : Fin 2) (0 : Fin 1) (0 : Fin 1)
    simp at this
    exact this
  · have := hσ.act_F 0 (.inl 0) (0 : Fin 2) (0 : Fin 1) (0 : Fin 1)
    simp at this
    exact this
  · have := hσ.act_F 0 (.inl 0) (1 : Fin 2) (0 : Fin 1) (0 : Fin 1)
    simp at this
    exact this
  · have := hσ.act_K 0 (.inl 0) (i : Fin 2) (0 : Fin 1) μ
    simp [vertexWeight] at this
    exact this

/-- **Covectors.** The generators `∂₀`, `∂₁` of the reversed arrow are the dual basis:
`E ∂₀ = -q⁻¹ ∂₁`, `F ∂₁ = -q ∂₀`, and `K_μ` scales `∂_i` by `q ^ (-μ(ε_i))`. -/
theorem action_covector (μ : (Fin 2 → ℤ) →+ ℤ) :
    (planeOperator q (.E _ ℂ q 0 1) (quantumD q 0) = -(q : ℂ)⁻¹ • quantumD q 1 ∧
      planeOperator q (.E _ ℂ q 0 1) (quantumD q 1) = 0) ∧
    (planeOperator q (.F _ ℂ q 0 1) (quantumD q 1) = -(q : ℂ) • quantumD q 0 ∧
      planeOperator q (.F _ ℂ q 0 1) (quantumD q 0) = 0) ∧
    ∀ i, planeOperator q (.K _ ℂ q μ) (quantumD q i) =
      (q : ℂ) ^ (-μ (Pi.single i 1)) • quantumD q i := by
  have hσ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow ![2, 1] q
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun i => ?_⟩
  · have := hσ.act_E 0 (.inr 0) (0 : Fin 1) (0 : Fin 2) (0 : Fin 1)
    simp at this
    exact this
  · have := hσ.act_E 0 (.inr 0) (0 : Fin 1) (1 : Fin 2) (0 : Fin 1)
    simp at this
    exact this
  · have := hσ.act_F 0 (.inr 0) (0 : Fin 1) (1 : Fin 2) (0 : Fin 1)
    simp [vertexWeight] at this
    exact this
  · have := hσ.act_F 0 (.inr 0) (0 : Fin 1) (0 : Fin 2) (0 : Fin 1)
    simp at this
    exact this
  · have := hσ.act_K 0 (.inr 0) (0 : Fin 1) (i : Fin 2) μ
    simp [vertexWeight] at this
    rw [zpow_neg]
    exact this

/-- **Products.** There `x₁ x₀ = q x₀ x₁`, and the divided powers of `E` and `F` act on the powers
of `x₁` and `x₀` by Gaussian binomial coefficients. -/
theorem action_powers (r s : ℕ) :
    quantumX q 1 * quantumX q 0 = (q : ℂ) • (quantumX q 0 * quantumX q 1) ∧
      planeOperator q (.E _ ℂ q 0 r) (quantumX q 1 ^ s) =
        qBinomial q s r • (quantumX q 0 ^ r * quantumX q 1 ^ (s - r)) ∧
      planeOperator q (.F _ ℂ q 0 r) (quantumX q 0 ^ s) =
        qBinomial q s r • (quantumX q 0 ^ (s - r) * quantumX q 1 ^ r) := by
  have hσ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow ![2, 1] q
  have hfam := (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneArrow)
    (d := ![2, 1])).edge 0 (show (0 : Fin 2) ≠ 1 by decide)
  have hyx : quantumX q 1 * quantumX q 0 = (q : ℂ) • (quantumX q 0 * quantumX q 1) :=
    exch_same_col hfam.xx (show (0 : Fin 2) < 1 by decide) (0 : Fin 1)
  have hE : ∀ n, planeOperator q (.E _ ℂ q 0 (n + 2)) (quantumX q 1) = 0 := by
    rintro (_ | n)
    · have := hσ.act_E_two 0 (.inl 0) (1 : Fin 2) (0 : Fin 1) (0 : Fin 1)
      simp at this
      exact this
    · exact (hσ.act_high 0 (.inl 0) (1 : Fin 2) (0 : Fin 1) (0 : Fin 1) _ (by omega)).1
  have hF : ∀ n, planeOperator q (.F _ ℂ q 0 (n + 2)) (quantumX q 0) = 0 := by
    rintro (_ | n)
    · have := hσ.act_F_two 0 (.inl 0) (0 : Fin 2) (0 : Fin 1) (0 : Fin 1)
      simp at this
      exact this
    · exact (hσ.act_high 0 (.inl 0) (0 : Fin 2) (0 : Fin 1) (0 : Fin 1) _ (by omega)).2
  have hc := ActionSanity.coroot_two
  rw [← latticeDatum_gl_root] at hc
  have hK : ∀ (μ : (Fin 2 → ℤ) →+ ℤ) (i : Fin 2) (n : ℤ) (c : ℂ), μ (Pi.single i 1) = n →
      (q : ℂ) ^ n = c → planeOperator q (.K _ ℂ q μ) (quantumX q i) = c • quantumX q i := by
    rintro μ i _ _ rfl rfl
    exact (action_vector q μ).2.2 i
  exact ⟨hyx, QuantumQuiver.act_E_pow (v := q) (by simp [cartan_d_gl]) hyx
      (hK _ 0 1 _ hc.1 (zpow_one _)) (hK _ 1 (-1) _ hc.2 (by simp)) (action_vector q 0).1.1 hE r s,
    QuantumQuiver.act_F_pow (v := q) (by simp [cartan_d_gl]) hyx
      (hK _ 0 (-1) _ (congrArg Neg.neg hc.1) (by simp)) (action_vector q 0).2.1.1 hF r s⟩

/-- **Loops.** For a loop at a plane with matrices `A` and `D` the quantum group acts by quantum
conjugation: `E` and `F` kill the quantum trace `q² A₀₀ + A₁₁`, and `E²` takes `A₁₀` to
`-(1 + q⁻²) A₀₁`. -/
theorem action_loop :
    let A := fun i j : Fin 2 =>
      DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) i j
    let act := ((DetLocalizedQuantumQuiverAlgebra.action oneLoop (fun _ => 2) q).atVertex
      (0 : Fin 1)).act
    act (.E (gl 2).latticeDatum ℂ q 0 1) ((q : ℂ) ^ 2 • A 0 0 + A 1 1) = 0 ∧
      act (.F (gl 2).latticeDatum ℂ q 0 1) ((q : ℂ) ^ 2 • A 0 0 + A 1 1) = 0 ∧
      act (.E (gl 2).latticeDatum ℂ q 0 1) (act (.E (gl 2).latticeDatum ℂ q 0 1) (A 1 0)) =
        -(1 + (q : ℂ)⁻¹ ^ 2) • A 0 1 := by
  have hσ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneLoop (fun _ => 2) q
  have h := ActionSanity.quantum_trace q _ _ hσ
  exact ⟨h.1, h.2.1, ActionSanity.act_E_act_E q _ _ hσ⟩

end Quantum

/-! ### Values of the action on `O(M_fr(Q, d)°)` -/

section Classical

/-- For an arrow between lines `h_μ` scales the coordinate `x` by `μ(ε)` at the start of the arrow
and by `-μ(ε)` at its end, and that of the reversed arrow the other way round. -/
theorem framed_weight (μ : (Fin 1 → ℤ) →+ ℤ) :
    let x := FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0
    let y := FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0
    let h := fun v : Fin 2 => ((FramedCoordinateRing.action oneArrow fun _ => 1).atVertex v).act
      (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl 1) ℂ μ))
    (h 0 x = (μ 1 : ℂ) • x ∧ h 1 x = (-μ 1 : ℂ) • x) ∧
      h 0 y = (-μ 1 : ℂ) • y ∧ h 1 y = (μ 1 : ℂ) • y := by
  have hσ := action_natural (Q := oneArrow) (d := fun _ => 1)
  have h1 : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = 1 := by
    funext i; fin_cases i; simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [vertexWeight, h1] using hσ.act_h 0 (.inl 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_h 1 (.inl 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_h 0 (.inr 0) 0 0 μ
  · simpa [vertexWeight, h1] using hσ.act_h 1 (.inr 0) 0 0 μ

/-- The operator of an element of `𝔤𝔩₂` on the functions of an arrow from a plane to a line, at the
plane. -/
abbrev framedOperator (u : (gl 2).lieAlgebra ℂ) :
    Module.End ℂ (FramedCoordinateRing ℂ oneArrow ![2, 1]) :=
  ((FramedCoordinateRing.action oneArrow ![2, 1]).atVertex (0 : Fin 2)).act
    (envelopingAlgebra.ι _ ℂ u)

/-- For an arrow from a plane to a line `𝔤𝔩₂` moves the coordinates `x₀`, `x₁` as the basis of `ℂ²`,
`e x₁ = x₀` and `f x₀ = x₁`, and those of the reversed arrow as the dual basis, `e y₀ = -y₁` and
`f y₁ = -y₀`. -/
theorem framed_vector :
    let x := fun i : Fin 2 => FramedCoordinateRing.gen ℂ oneArrow ![2, 1] (.inl 0) i (0 : Fin 1)
    let y := fun i : Fin 2 => FramedCoordinateRing.gen ℂ oneArrow ![2, 1] (.inr 0) (0 : Fin 1) i
    (framedOperator (.e _ ℂ 0) (x 1) = x 0 ∧ framedOperator (.e _ ℂ 0) (x 0) = 0) ∧
      (framedOperator (.f _ ℂ 0) (x 0) = x 1 ∧ framedOperator (.f _ ℂ 0) (x 1) = 0) ∧
      (framedOperator (.e _ ℂ 0) (y 0) = -y 1 ∧ framedOperator (.e _ ℂ 0) (y 1) = 0) ∧
      framedOperator (.f _ ℂ 0) (y 1) = -y 0 ∧ framedOperator (.f _ ℂ 0) (y 0) = 0 := by
  have hσ := action_natural (Q := oneArrow) (d := ![2, 1])
  have he := fun x i j => hσ.act_e 0 x i j (0 : Fin 1)
  have hf := fun x i j => hσ.act_f 0 x i j (0 : Fin 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have := he (.inl 0) (1 : Fin 2) (0 : Fin 1)
    simp at this
    exact this
  · have := he (.inl 0) (0 : Fin 2) (0 : Fin 1)
    simp at this
    exact this
  · have := hf (.inl 0) (0 : Fin 2) (0 : Fin 1)
    simp at this
    exact this
  · have := hf (.inl 0) (1 : Fin 2) (0 : Fin 1)
    simp at this
    exact this
  · have := he (.inr 0) (0 : Fin 1) (0 : Fin 2)
    simp at this
    exact this
  · have := he (.inr 0) (0 : Fin 1) (1 : Fin 2)
    simp at this
    exact this
  · have := hf (.inr 0) (0 : Fin 1) (1 : Fin 2)
    simp at this
    exact this
  · have := hf (.inr 0) (0 : Fin 1) (0 : Fin 2)
    simp at this
    exact this

end Classical

/-! ### The action of the group `GL_d` on the points of `M_fr(Q, d)°` -/

section Group

omit [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- Invertible matrices of numbers exchange with the R-matrix at `q = 1`. -/
theorem isExchangeFamily_basis (g : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ) :
    IsExchangeFamily d (1 : ℂˣ) (fun v => (g v)⁻¹.1.transpose) fun v => (g v).1.transpose := by
  refine ⟨fun v => ?_, fun v => ?_, fun u v => ?_⟩
  · rw [← Matrix.transpose_mul]; simp
  · rw [← Matrix.transpose_mul]; simp
  · have h1 : vertexRMatrix (B := ℂ) (1 : ℂˣ) d u v = 1 := by
      by_cases h : u = v
      · subst h
        rw [vertexRMatrix_self]
        ext x y
        by_cases hxy : x = y
        · subst hxy
          simp [rMat, glRMatrix]
        · simp [rMat, glRMatrix, hxy, Ne.symm hxy]
      · exact vertexRMatrix_ne _ _ h
    rw [h1, Matrix.one_mul, Matrix.mul_one]
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, mul_comm]

/-- The representation of the double of `Q` at a point of `M_fr(Q, d)°`. -/
def pointRep (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) : Q.MatrixFamily d ℂ :=
  fun a => (FramedCoordinateRing.gen ℂ Q d a).map x

omit [LinearOrder Q.I₁] in
/-- `GL_d` acts on the points of `M_fr(Q, d)°` by change of basis. -/
theorem exists_pointRep_eq (g : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ)
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    ∃ y : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, pointRep y = changeOfBasis g (pointRep x) := by
  have hS := isExchangeFamily_basis g
  have e : changeOfBasis g (pointRep x) =
      gaugeFamily (fun v => (g v)⁻¹.1.transpose) (fun v => (g v).1.transpose) (pointRep x) := by
    funext a
    simp [changeOfBasis, gaugeFamily, Matrix.transpose_mul, Matrix.mul_assoc]
  have hu : ∀ v (M : Matrix (Fin (d v)) (Fin (d v)) ℂ), IsUnit M →
      IsUnit ((g v)⁻¹.1.transpose * M * (g v).1.transpose) := fun v M hM =>
    ((IsUnit.of_mul_eq_one _ (hS.mul_inv v)).mul hM).mul (IsUnit.of_mul_eq_one _ (hS.inv_mul v))
  have hx := ShortProofs.QuiverFinite.isUnit_framedFactors (Q := Q) (d := d)
  have hs : ∀ a, IsUnit (sourceFactor (1 : ℂ) (changeOfBasis g (pointRep x)) a) := fun a => by
    rw [e, sourceFactor_gauge hS]
    refine hu _ _ ?_
    have := (hx a).1.map x.mapMatrix
    rwa [AlgHom.mapMatrix_apply, map_sourceFactor] at this
  have ht : ∀ a, IsUnit (targetFactor (1 : ℂ) (changeOfBasis g (pointRep x)) a) := fun a => by
    rw [e, targetFactor_gauge hS]
    refine hu _ _ ?_
    have := (hx a).2.map x.mapMatrix
    rwa [AlgHom.mapMatrix_apply, map_targetFactor] at this
  exact ⟨framedHom _ hs ht, funext fun a => Matrix.ext fun i j => framedHom_gen _ hs ht a i j⟩

omit [LinearOrder Q.I₁] in
/-- The value of a polynomial at a point. -/
theorem point_toFramed (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (f : QuiverCoordinateRing ℂ Q d) :
    x (toFramed f) = value (pointRep x) f := by
  have h : (x.comp toFramed : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] ℂ) = value (pointRep x) :=
    MvPolynomial.algHom_ext fun e => (value_gen (pointRep x) e.1 e.2.1 e.2.2).symm
  exact DFunLike.congr_fun h f

omit [LinearOrder Q.I₁] in
/-- A function on `M_fr(Q, d)°` is a quotient of polynomials, the second without zeros there. -/
theorem exists_quotient (z : FramedCoordinateRing ℂ Q d) :
    ∃ f s : QuiverCoordinateRing ℂ Q d, z * toFramed s = toFramed f ∧
      ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, x (toFramed s) ≠ 0 := by
  obtain ⟨⟨f, s⟩, h⟩ := IsLocalization.surj (M := Submonoid.powers (framedDeterminant ℂ Q d))
    (S := Localization.Away (framedDeterminant ℂ Q d)) z
  exact ⟨f, s.1, h, fun x => ((IsLocalization.map_units
    (Localization.Away (framedDeterminant ℂ Q d)) s).map x).ne_zero⟩

omit [LinearOrder Q.I₁] in
/-- The derivative of a function along the curve of the points `exp (-t B) • x`. -/
theorem hasDerivAt_point (w : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ)
    (x : ℂ → FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ)
    (hx : ∀ t, pointRep (x t) = changeOfBasis
      (Function.update 1 w (expGL (t • lieVectorRep (d w) u)))⁻¹ (pointRep (x 0)))
    (z : FramedCoordinateRing ℂ Q d) :
    HasDerivAt (fun t => x t z) (x 0 (((FramedCoordinateRing.action Q d).atVertex w).act
      (envelopingAlgebra.ι _ ℂ u) z)) 0 := by
  let B := actingFamily w (lieVectorRep (d w) u)
  have hx' : ∀ t, pointRep (x t) = changeOfBasis (fun v => expGL (t • B v))⁻¹ (pointRep (x 0)) :=
    fun t => by rw [hx t, ActionSanity.update_expGL]
  let D := ((FramedCoordinateRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ u)
  have hD : ∀ f : QuiverCoordinateRing ℂ Q d,
      HasDerivAt (fun t => x t (toFramed f)) (x 0 (D (toFramed f))) 0 := by
    intro f
    have h1 := hasDerivAt_value B (pointRep (x 0)) f
    simp only [← hx', ← point_toFramed] at h1
    refine h1.congr_deriv ((point_toFramed (x 0) _).symm.trans (congrArg (x 0) ?_))
    refine Eq.trans ?_ (framedAction_toFramed w _ f).symm
    exact congrArg toFramed (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _
      (naturalDerivation w) u f).symm
  obtain ⟨f, s, h, hs⟩ := exists_quotient z
  have h1 : (fun t => x t z) = fun t => x t (toFramed f) / x t (toFramed s) := by
    funext t
    rw [eq_div_iff (hs _), ← map_mul, h]
  have h2 : D z * toFramed s + z * D (toFramed s) = D (toFramed f) := by
    rw [← h]
    exact (ActionSanity.act_ι_mul _ w u z (toFramed s)).symm
  rw [h1]
  refine ((hD f).div (hD s) (hs _)).congr_deriv ?_
  rw [div_eq_iff (pow_ne_zero 2 (hs _)), ← h2, ← h]
  simp only [map_add, map_mul]
  ring

omit [LinearOrder Q.I₁] in
/-- **The action is the derivative of the action of the group.** Let `B` be the matrix of an element
`u` of `𝔤𝔩_(d w)`.  The element `exp (-t B)` of `GL_(d w)` takes a point `x₀` of `M_fr(Q, d)°` to a
point `x t`, and for every function `z` on `M_fr(Q, d)°` the derivative of `z (x t)` at `t = 0` is
the value of `u · z` at `x₀`. -/
theorem framed_action_derivative (w : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ)
    (x₀ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    ∃ x : ℂ → FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ t, pointRep (x t) = changeOfBasis
        (Function.update 1 w (expGL (t • lieVectorRep (d w) u)))⁻¹ (pointRep x₀)) ∧
      ∀ z, HasDerivAt (fun t => x t z) (x₀ (((FramedCoordinateRing.action Q d).atVertex w).act
        (envelopingAlgebra.ι _ ℂ u) z)) 0 := by
  choose x hx using fun t : ℂ => exists_pointRep_eq
    (Function.update 1 w (expGL (t • lieVectorRep (d w) u)))⁻¹ x₀
  have h0 : x 0 = x₀ := by
    have h := hx 0
    have h1 : Function.update (1 : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ) w 1 = 1 :=
      Function.update_eq_self w 1
    rw [zero_smul, expGL_zero, h1, inv_one, changeOfBasis_one] at h
    exact framed_algHom_ext fun a i j => congrFun (congrFun (congrFun h a) i) j
  subst h0
  exact ⟨x, hx, hasDerivAt_point w u x hx⟩

end Group

/-! ### The embedding -/

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

include hℓ hℓ1 hq in
omit [Fintype Q.I₁] in
/-- The images of the coordinates are central. -/
theorem powers_mem_center (x : Q.I₁ ⊕ Q.I₁) (i j) :
    powerMatrices Q d q ℓ x i j ∈ Subalgebra.center ℂ (LocalizedQuantumQuiverAlgebra q Q d) :=
  frobMatrix_mem_center hℓ hℓ1 hq (isLoopCentral_reflectionCoeff hq hℓ hℓ1) x i j

/-- The embedding is the lift of the matrices of powers. -/
theorem eq_lift : frobeniusEmbedding Q d hℓ hℓ1 hq =
    (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).toAlgHom.comp
      (framedLift (powerMatrices Q d q ℓ) (powers_mem_center hℓ hℓ1 hq)
        (fun e => (isUnit_powerMatrices_factors hℓ hℓ1 hq e).1)
        (fun e => (isUnit_powerMatrices_factors hℓ hℓ1 hq e).2)) := by
  refine framed_algHom_ext fun x i j => (frobeniusEmbedding_gen hℓ hℓ1 hq x i j).trans
    (congrArg (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d) ?_)
  exact ((framedLift_toFramed _ (powers_mem_center hℓ hℓ1 hq)
    (fun e => (isUnit_powerMatrices_factors hℓ hℓ1 hq e).1)
    (fun e => (isUnit_powerMatrices_factors hℓ hℓ1 hq e).2)
    (QuiverCoordinateRing.gen ℂ Q d x i j)).trans
      (centralLift_gen _ (powers_mem_center hℓ hℓ1 hq) x i j)).symm

/-- On an arrow between different vertices the coordinates go to the powers of the generators. -/
theorem value_arrow (e : Q.I₁) (he : Q.s e ≠ Q.t e) (i : Fin (d (Q.s e))) (j : Fin (d (Q.t e))) :
    frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d (.inl e) i j) =
        ((q : ℂ) - ↑q⁻¹) ^ ℓ • DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ ∧
      frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d (.inr e) j i) =
        DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e) j i ^ ℓ :=
  (isFramedPowerMap_frobeniusEmbedding Q d hℓ hℓ1 hq).1 e he i j

/-- The image is central. -/
theorem mem_center (z : FramedCoordinateRing ℂ Q d) :
    frobeniusEmbedding Q d hℓ hℓ1 hq z ∈
      Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z

/-- It is injective. -/
theorem injective : Function.Injective (frobeniusEmbedding Q d hℓ hℓ1 hq) := by
  rw [eq_lift hℓ hℓ1 hq]
  exact (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).injective.comp
    (framedLift_injective (powerMatrices Q d q ℓ)
      (powers_mem_center hℓ hℓ1 hq)
      (fun e => (isUnit_powerMatrices_factors hℓ hℓ1 hq e).1)
      (fun e => (isUnit_powerMatrices_factors hℓ hℓ1 hq e).2) (injective_frobeniusHom hℓ hℓ1 hq
      (fun _ _ _ _ => isLoopCentral_reflectionCoeff hq hℓ hℓ1)
      (injective_single hℓ hℓ1 hq (powersIndependent_oneArrow hℓ hℓ1 hq)) Q d _
      fun e => centralLift_gen _ _ e.1 e.2.1 e.2.2))

/-- Scalars with the same multiple of a nonzero element of an algebra are equal. -/
theorem eq_of_smul_eq {A : Type*} [Ring A] [Algebra ℂ A] {x : A} (hx : x ≠ 0) {a b : ℂ}
    (h : a • x = b • x) : a = b :=
  smul_left_injective ℂ hx h

include hℓ hℓ1 hq in
/-- For an arrow between lines the generator `x` is not zero, so `q ^ μ(ε)` is the only scalar by
which `K_μ` can act on it at the start of the arrow, and `q ^ (-μ(ε))` at its end. -/
theorem action_weight_unique (μ : (Fin 1 → ℤ) →+ ℤ) (c : ℂ) :
    let x := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0
    let K := fun v : Fin 2 => ((DetLocalizedQuantumQuiverAlgebra.action oneArrow (fun _ => 1)
      q).atVertex v).act (.K (gl 1).latticeDatum ℂ q μ)
    (K 0 x = c • x ↔ c = (q : ℂ) ^ μ 1) ∧ (K 1 x = c • x ↔ c = (q : ℂ) ^ (-μ 1)) := by
  intro x K
  have hx : x ≠ 0 := by
    intro h
    have h1 := (value_arrow hℓ hℓ1 hq (Q := oneArrow) (d := fun _ => 1) (0 : Fin 1)
      (show (0 : Fin 2) ≠ 1 by decide) (0 : Fin 1) (0 : Fin 1)).1
    have h2 : frobeniusEmbedding oneArrow (fun _ => 1) hℓ hℓ1 hq
        (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) (0 : Fin 1) (0 : Fin 1)) =
          frobeniusEmbedding oneArrow (fun _ => 1) hℓ hℓ1 hq 0 := by
      refine h1.trans ?_
      rw [map_zero]
      have h3 : x ^ ℓ = 0 := by rw [h, zero_pow (by omega)]
      exact (congrArg (((q : ℂ) - ↑q⁻¹) ^ ℓ • ·) h3).trans (smul_zero _)
    have h3 := toFramed_injective ((injective hℓ hℓ1 hq h2).trans (map_zero toFramed).symm)
    exact MvPolynomial.X_ne_zero _ h3
  have h := (action_weight q μ).1
  exact ⟨⟨fun e => eq_of_smul_eq hx (e.symm.trans h.1), fun e => e ▸ h.1⟩,
    ⟨fun e => eq_of_smul_eq hx (e.symm.trans h.2), fun e => e ▸ h.2⟩⟩

/-- It is equivariant through quantum Frobenius for the two actions, given the laws of quantum
Frobenius for the sizes of the vertices. -/
theorem equivariant [Fintype Q.I₀]
    (hgl : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q)) :
    IsFrobeniusEquivariant (FramedCoordinateRing.action Q d)
      (DetLocalizedQuantumQuiverAlgebra.action Q d q) (frobeniusEmbedding Q d hℓ hℓ1 hq) := by
  refine QuantumQuiver.isFrobeniusEquivariant_frobeniusEmbedding hℓ hℓ1 hq fun w => ?_
  obtain rfl : ℓ = orderOf q := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf
  exact (hgl w).isLusztigFrobenius hℓ fun _ => Nat.coprime_one_right _

/-- It is the only map that raises the coordinates to the power `ℓ`. -/
theorem embedding_unique
    (φ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d) :
    IsFramedPowerMap ℓ φ ↔ φ = frobeniusEmbedding Q d hℓ hℓ1 hq :=
  ⟨fun h => framed_algHom_ext fun x i j => ((isFramedPowerMap_iff hℓ hℓ1 hq φ).1 h x i j).trans
    (frobeniusEmbedding_gen hℓ hℓ1 hq x i j).symm,
    fun h => h ▸ isFramedPowerMap_frobeniusEmbedding Q d hℓ hℓ1 hq⟩

omit hℓ hℓ1 hq in
/-- For one generator `l` the matrix of `ℓ`-th powers is `l ^ ℓ`. -/
theorem reflectionCoeff_one (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    reflectionCoeff q 1 ℓ 0 0 = reflGen q 1 0 0 ^ ℓ := by
  have h := row_mul_pow hq hℓ hℓ1 (z := (1 : Matrix (Fin 1) (Fin 1) (ReflectionAlgebra q 1)))
    (fun j l h => absurd h (by omega)) (AlgHom.id ℂ _) (σ := true)
    (by
      refine Matrix.ext fun a b => ?_
      obtain rfl : a = (0, 0) := Subsingleton.elim _ _
      obtain rfl : b = (0, 0) := Subsingleton.elim _ _
      simp [Matrix.mul_apply, Fintype.sum_prod_type, crossR, glRMatrix, rMat, Matrix.map_apply,
        Algebra.algebraMap_eq_smul_one, smul_smul])
    0
  simpa using h.symm

/-- For a loop on a line both coordinates go to their `ℓ`-th powers. -/
theorem value_loop (x : Fin 1 ⊕ Fin 1) :
    frobeniusEmbedding oneLoop (fun _ => 1) hℓ hℓ1 hq
        (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 1) x 0 0) =
      DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) x 0 0 ^ ℓ := by
  refine (frobeniusEmbedding_gen hℓ hℓ1 hq (Q := oneLoop) (d := fun _ => 1) x (0 : Fin 1)
    (0 : Fin 1)).trans ?_
  rcases x with e | e <;> obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _ <;>
    simp [powerMatrices, frobMatrix, reflectionCoeff_one hℓ hℓ1 hq, loopHomLeft, loopHomRight,
      reflectionLift_gen, loopLeft, loopRight,
      DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen]

omit hℓ hℓ1 hq in
/-- The scalar character with value `s` takes the matrix `C` to `s^ℓ`. -/
theorem scalar_point {N : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (χ : ReflectionAlgebra q N →ₐ[ℂ] ℂ) (s : ℂ)
    (hχ : ∀ i j, χ (reflGen q N i j) = if i = j then s else 0) (i j : Fin N) :
    χ (reflectionCoeff q N ℓ i j) = if i = j then s ^ ℓ else 0 := by
  let f := (Algebra.ofId ℂ (PlaneAlgebra q N)).comp χ
  have hM : (reflGen q N).map f = s • (1 : Matrix (Fin N) (Fin N) (PlaneAlgebra q N)) := by
    ext a b
    simp [f, hχ, Matrix.one_apply, apply_ite (algebraMap ℂ (PlaneAlgebra q N)),
      Algebra.algebraMap_eq_smul_one, Algebra.ofId_apply]
  have hc : IsCross q true (planeGen q N) ((reflGen q N).map f) := by
    rw [hM, IsCross]
    have hR : (crossR q N true).map (algebraMap ℂ (PlaneAlgebra q N)) * rMat q N = 1 := by
      simpa [crossR, rMat] using rMat_inv_mul (B := PlaneAlgebra q N) q N
    have hs : ∀ n, legOne (s • (1 : Matrix (Fin N) (Fin N) (PlaneAlgebra q N))) n =
        s • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) (PlaneAlgebra q N)) := fun n => by
      rw [legOne, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    simp only [hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, hR]
  have e := row_mul_pow hq hℓ hℓ1 (isPlane_planeGen q) f hc j
  rw [hM, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_pow] at e
  have e' := DFunLike.congr_fun (congrArg (planeCoord q) e) (Pi.single i ℓ)
  have hsum : ∀ a, planeGen q N 0 a ^ ℓ * f (reflectionCoeff q N ℓ a j) =
      χ (reflectionCoeff q N ℓ a j) • planeGen q N 0 a ^ ℓ := fun a => by
    simp [f, Algebra.ofId_apply, Algebra.smul_def, Algebra.commutes]
  simp only [hsum, map_sum, map_smul, planeCoord_gen_pow, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at e'
  have hinj : ∀ a b : Fin N, (Pi.single a ℓ : Fin N → ℕ) = Pi.single b ℓ ↔ a = b := fun a b =>
    ⟨fun h => by
      by_contra hne
      have := congrFun h a
      simp [Pi.single_eq_of_ne hne] at this
      omega, fun h => h ▸ rfl⟩
  simpa [hinj, eq_comm] using e'.symm

end QuantumGroup.FrobeniusEmbeddingSanity

end
