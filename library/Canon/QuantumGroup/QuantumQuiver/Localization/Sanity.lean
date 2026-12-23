/-
Tests for the localisation of the algebra of a quiver at quantum determinants.
-/
import Canon.QuantumGroup.QuantumQuiver.Localization
import Canon.QuantumGroup.QuantumQuiver.Sanity
import Canon.Lemmas.ChainFactorization.QuiverLocalization
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RankOne
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for `D_q(Mat(Q, d))°`

On lines the inverted elements are `1 + (q - q⁻¹) x ∂`, `1 + (q - q⁻¹) ∂ x` and, for a loop, `a d`;
The homomorphisms out of the localisation are those of
the families satisfying the relations on which these elements are units, and the localisation is
the algebra presented by inverse matrices.  For a loop on a line at `q = 1` its points are the
pairs of nonzero numbers, and a point of an arrow from a plane to a line is left out.  The
generators of an arrow obey Lemmas 5.7 and 5.17 of [ganev-jordan-safronov] in every size, those of
a loop give the algebra of the punctured torus, and the localisation does not depend on the order
or the orientation of the arrows.
-/

noncomputable section

open Matrix

namespace QuantumGroup.LocalizationSanity

open SourceTargetQuiver BraidedCopies QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B]

/-- The quantum determinant in rank one is the entry. -/
theorem qDet_one (q : kˣ) (A : Matrix (Fin 1) (Fin 1) B) : reflectionQDet q A = A 0 0 := by
  have h0 : inversions (id : Fin 1 → Fin 1) = 0 := by decide
  simp [reflectionQDet, braidedProduct, braidedCopy, onLeg, List.finRange_succ, h0]

/-- For an arrow between lines the inverted elements are `1 + (q - q⁻¹) x ∂` at the source and
`1 + (q - q⁻¹) ∂ x` at the target. -/
theorem arrow_lines (G : oneArrow.MatrixFamily (fun _ => 1) B) :
    factorQDet q G (.inl 0) = 1 + ((q : k) - ↑q⁻¹) • (G (.inl 0) 0 0 * G (.inr 0) 0 0) ∧
      factorQDet q G (.inr 0) = 1 + ((q : k) - ↑q⁻¹) • (G (.inr 0) 0 0 * G (.inl 0) 0 0) := by
  simp [factorQDet, qDet_one, sourceFactor, targetFactor, Matrix.mul_apply]

/-- For a loop on a line both are the product `a d`. -/
theorem loop_line (G : oneLoop.MatrixFamily (fun _ => 1) B) :
    factorQDet q G (.inl 0) = G (.inl 0) 0 0 * G (.inr 0) 0 0 ∧
      factorQDet q G (.inr 0) = G (.inl 0) 0 0 * G (.inr 0) 0 0 := by
  simp [factorQDet, qDet_one, sourceFactor, targetFactor]

/-- At the point `x₀ = 1`, `∂₀ = q / (1 - q²)` of an arrow from a plane to a line both inverted
elements vanish, so the point does not extend to the localisation. -/
theorem plane_line_source_value (q : ℂˣ) (hq : (q : ℂ) ^ 2 ≠ 1) :
    let G : oneArrow.MatrixFamily ![2, 1] ℂ := fun x => match x with
      | .inl _ => (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)
      | .inr _ => (!![(q : ℂ) / (1 - (q : ℂ) ^ 2), 0] : Matrix (Fin 1) (Fin 2) ℂ)
    factorQDet q G (.inl 0) = 0 ∧ factorQDet q G (.inr 0) = 0 := by
  intro G
  have hne : (1 : ℂ) - (q : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 fun e => hq e.symm
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hp : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h0 : inversions (id : Fin 2 → Fin 2) = 0 := by decide
  have h1 : inversions (⇑(Equiv.swap (0 : Fin 2) 1)) = 1 := by decide
  have hs : ∀ F : (Fin 2 → Fin 2) → ℂ, ∑ r, F r = ∑ i, ∑ j, F ![i, j] := fun F => by
    rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have key : 1 + ((q : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) / (1 - (q : ℂ) ^ 2)) = 0 := by
    field_simp
    ring
  constructor
  · show reflectionQDet q⁻¹ (((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((q : ℂ) - ↑q⁻¹) •
      ((!![(1 : ℂ); 0] : Matrix (Fin 2) (Fin 1) ℂ) * (!![(q : ℂ) / (1 - (q : ℂ) ^ 2), 0] : Matrix (Fin 1) (Fin 2) ℂ))).submatrix
        Fin.rev Fin.rev) = 0
    rw [reflectionQDet, hu, Finset.sum_pair hp]
    simp [braidedProduct, braidedCopy, braiding, onLeg, onLegPair, glRMatrix, List.finRange_succ,
      Matrix.mul_apply, hs, Fin.sum_univ_two, h0, h1, Fin.forall_fin_two, Fin.rev, key,
      Matrix.one_apply, funext_iff]
  · show reflectionQDet q ((1 : Matrix (Fin 1) (Fin 1) ℂ) + ((q : ℂ) - ↑q⁻¹) •
      ((!![(q : ℂ) / (1 - (q : ℂ) ^ 2), 0] : Matrix (Fin 1) (Fin 2) ℂ) * (!![(1 : ℂ); 0] : Matrix (Fin 2) (Fin 1) ℂ))) = 0
    simp [qDet_one, key]

/-- The values on a complex loop on a line. -/
theorem loop_line_complex : ∀ (q : ℂˣ) (G : oneLoop.MatrixFamily (fun _ => 1) ℂ),
    factorQDet q G (.inl 0) = G (.inl 0) 0 0 * G (.inr 0) 0 0 ∧
      factorQDet q G (.inr 0) = G (.inl 0) 0 0 * G (.inr 0) 0 0 :=
  fun q G => loop_line q G

/-- The element at the source of an arrow from a plane to a line at `x = (1, 1)`, `∂ = (1, 0)`:
with `c = q - q⁻¹` it is `(1 + c) (1 - (1 - q²) c)`. -/
theorem plane_line_element : ∀ (q : ℂˣ),
    factorQDet q (Q := oneArrow) (d := ![2, 1]) (fun x => match x with
        | .inl _ => (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ)
        | .inr _ => (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ)) (.inl 0) =
      (1 + ((q : ℂ) - ↑q⁻¹)) * (1 - (1 - (q : ℂ) ^ 2) * ((q : ℂ) - ↑q⁻¹)) := by
  intro q
  show reflectionQDet q⁻¹ (((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((q : ℂ) - ↑q⁻¹) •
    ((!![(1 : ℂ); 1] : Matrix (Fin 2) (Fin 1) ℂ) *
      (!![(1 : ℂ), 0] : Matrix (Fin 1) (Fin 2) ℂ))).submatrix Fin.rev Fin.rev) = _
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hp : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h0 : inversions (id : Fin 2 → Fin 2) = 0 := by decide
  have h1 : inversions (⇑(Equiv.swap (0 : Fin 2) 1)) = 1 := by decide
  have hs : ∀ F : (Fin 2 → Fin 2) → ℂ, ∑ r, F r = ∑ i, ∑ j, F ![i, j] := fun F => by
    rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have hne : (q : ℂ) ≠ 0 := q.ne_zero
  rw [reflectionQDet, hu, Finset.sum_pair hp]
  simp [braidedProduct, braidedCopy, braiding, onLeg, onLegPair, glRMatrix, List.finRange_succ,
    Matrix.mul_apply, hs, Fin.sum_univ_two, h0, h1, Fin.forall_fin_two, Fin.rev,
    Matrix.one_apply, funext_iff]
  field_simp
  ring

variable {Q : SourceTargetQuiver} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

variable [LinearOrder Q.I₁]

/-- Homomorphisms out of the localisation are the families which satisfy the relations and make
the inverted elements units. -/
theorem universal (G : Q.MatrixFamily d B) :
    (∃! φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B,
      ∀ x i j, φ (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) = G x i j) ↔
      (∀ a b, QuiverRelation q G a b → a = b) ∧ ∀ x, IsUnit (factorQDet q G x) := by
  rw [quiverRelation_forall]
  constructor
  · rintro ⟨φ, hφ, -⟩
    have e : (fun x => (DetLocalizedQuantumQuiverAlgebra.gen q Q d x).map φ) = G := by
      funext x
      ext i j
      exact hφ x i j
    refine ⟨e ▸ (quiverRelation_map_iff φ).1 fun a b r => congrArg φ
      ((quiverRelation_forall q _).2 DetLocalizedQuantumQuiverAlgebra.isQuiverFamily_gen a b r),
      fun x => ?_⟩
    rw [← e, ← map_factorQDet]
    exact (DetLocalizedQuantumQuiverAlgebra.isUnit_factorQDet x).map φ
  · rintro ⟨hG, hu⟩
    exact ⟨DetLocalizedQuantumQuiverAlgebra.lift G hG hu,
      fun x i j => DetLocalizedQuantumQuiverAlgebra.lift_gen G hG hu x i j, fun φ hφ =>
      DetLocalizedQuantumQuiverAlgebra.algHom_ext fun x i j => by
        rw [hφ, DetLocalizedQuantumQuiverAlgebra.lift_gen]⟩

/-- It is the algebra presented by inverse matrices of the factors. -/
theorem inverse_matrices (q : kˣ) :
    ∃ φ : LocalizedQuantumQuiverAlgebra q Q d ≃ₐ[k] DetLocalizedQuantumQuiverAlgebra q Q d,
      ∀ x i j, φ (LocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
        DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j :=
  ⟨_, fun x i j => DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j⟩

/-- The inverted elements become units under every homomorphism. -/
theorem two_sided (φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B) (x : Q.I₁ ⊕ Q.I₁) :
    IsUnit (φ (factorQDet q (DetLocalizedQuantumQuiverAlgebra.gen q Q d) x)) :=
  (DetLocalizedQuantumQuiverAlgebra.isUnit_factorQDet x).map φ

/-- For a loop on a line at `q = 1` the points are the pairs of nonzero numbers. -/
theorem loop_points (a b : ℂ) :
    (∃ φ : DetLocalizedQuantumQuiverAlgebra (1 : ℂˣ) oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (DetLocalizedQuantumQuiverAlgebra.gen (1 : ℂˣ) oneLoop (fun _ => 1) (.inl 0) 0 0) = a ∧
        φ (DetLocalizedQuantumQuiverAlgebra.gen (1 : ℂˣ) oneLoop (fun _ => 1) (.inr 0) 0 0) = b) ↔
      a ≠ 0 ∧ b ≠ 0 := by
  let G : oneLoop.MatrixFamily (fun _ => 1) ℂ :=
    fun x => Matrix.of fun _ _ => Sum.elim (fun _ => a) (fun _ => b) x
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    have h := two_sided (1 : ℂˣ) φ (.inl 0)
    rw [(loop_line _ _).1, map_mul, IsUnit.mul_iff] at h
    exact ⟨h.1.ne_zero, h.2.ne_zero⟩
  · rintro ⟨ha, hb⟩
    have hrel : ∀ u v, QuiverRelation (1 : ℂˣ) G u v → u = v := by
      rintro u v (⟨e, h, r⟩ | ⟨e, h, -⟩ | ⟨x, y, hxy, -⟩)
      · rcases r with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
          obtain rfl : i = (0, 0) := Subsingleton.elim _ _ <;>
          obtain rfl : j = (0, 0) := Subsingleton.elim _ _ <;>
          simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, G, mul_comm]
      · exact absurd rfl h
      · exact absurd hxy (by simp [Fin.fin_one_eq_zero])
    have hu : ∀ x, IsUnit (factorQDet (1 : ℂˣ) G x) := by
      rintro (e | e) <;> obtain rfl : e = 0 := Subsingleton.elim _ _ <;>
        simp [(loop_line (1 : ℂˣ) G).1, (loop_line (1 : ℂˣ) G).2, G, ha, hb]
    obtain ⟨φ, hφ, -⟩ := (universal (1 : ℂˣ) G).2 ⟨hrel, hu⟩
    exact ⟨φ, hφ _ _ _, hφ _ _ _⟩

/-- On a complex loop on a line the inverse is two-sided. -/
theorem loop_two_sided :
    ∀ (φ : DetLocalizedQuantumQuiverAlgebra (1 : ℂˣ) oneLoop (fun _ => 1) →ₐ[ℂ]
      Module.End ℂ (ℕ → ℂ)) (x : Fin 1 ⊕ Fin 1),
    IsUnit (φ (factorQDet (1 : ℂˣ)
      (DetLocalizedQuantumQuiverAlgebra.gen (1 : ℂˣ) oneLoop (fun _ => 1)) x)) :=
  fun φ x => two_sided (1 : ℂˣ) φ x

/-- The generators satisfy the relations of `D_q(Mat(Q, d))`. -/
theorem gen_relation (a b : DetLocalizedQuantumQuiverAlgebra q Q d)
    (r : QuiverRelation q (DetLocalizedQuantumQuiverAlgebra.gen q Q d) a b) : a = b :=
  (quiverRelation_forall q _).2 DetLocalizedQuantumQuiverAlgebra.isQuiverFamily_gen a b r

/-- For an arrow between lines `∂ x = q² x ∂ + q` (Lemma 5.7), and the inverted element
`u = 1 + (q - q⁻¹) x ∂` is `q`-central: `u x = q² x u` and `∂ u = q² u ∂`. -/
theorem arrow_values (q : kˣ) :
    let A := DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1)
    let x : A := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0
    let y : A := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0
    let u : A := factorQDet q (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1)) (.inl 0)
    y * x = (q : k) ^ 2 • (x * y) + (q : k) • 1 ∧
      u * x = (q : k) ^ 2 • (x * u) ∧ y * u = (q : k) ^ 2 • (u * y) := by
  intro A x y u
  have h : y * x = (q : k) ^ 2 • (x * y) + (q : k) • 1 :=
    QuantumQuiverSanity.edge_one q _ _ fun a b r =>
      gen_relation q a b (Or.inr (Or.inl ⟨0, by decide, r⟩))
  have hq : ((q : k) - ↑q⁻¹) * (q : k) = (q : k) ^ 2 - 1 := by
    rw [sub_mul, Units.inv_mul, pow_two]
  have hu : u = 1 + ((q : k) - ↑q⁻¹) • (x * y) := (arrow_lines q _).1
  refine ⟨h, ?_, ?_⟩
  · rw [hu, add_mul, one_mul, smul_mul_assoc, mul_assoc, h, mul_add, mul_smul_comm, mul_smul_comm,
      mul_one, mul_add, mul_one, mul_smul_comm, smul_add, smul_smul, smul_smul, hq]
    module
  · rw [hu, mul_add, mul_one, mul_smul_comm, ← mul_assoc, h, add_mul, add_mul, one_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, smul_add, smul_smul, smul_smul, hq]
    module

/-- For a loop on a line `a d = q² d a`. -/
theorem loop_value (q : kˣ) :
    let A := DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 1)
    let a : A := DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) (.inl 0) 0 0
    let b : A := DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) (.inr 0) 0 0
    a * b = (q : k) ^ 2 • (b * a) :=
  QuantumQuiverSanity.loop_one q _ _ fun a b r =>
    gen_relation q a b (Or.inl ⟨0, rfl, r⟩)

/-- For two parallel arrows between lines the coordinate of the later one passes the earlier
with `q²`. -/
theorem parallel_value (q : kˣ) :
    let Q : SourceTargetQuiver := ⟨Fin 2, Fin 2, fun _ => 0, fun _ => 1⟩
    let A := DetLocalizedQuantumQuiverAlgebra q Q (fun _ => 1)
    let x : Fin 2 → A := fun e => DetLocalizedQuantumQuiverAlgebra.gen q Q (fun _ => 1) (.inl e) 0 0
    (q : k) ^ 2 • (x 1 * x 0) = x 0 * x 1 := by
  intro Q A x
  exact QuantumQuiverSanity.braid_parallel q _ _ fun a b r =>
    gen_relation q a b (Or.inr (Or.inr ⟨.inl 0, .inl 1, by decide, r⟩))

/-- For a loop at a plane the cross relation of `A` and `D` has, in its first off-diagonal entry,
`q² d₀₀ a₀₁ + (q² - 1) d₀₁ a₁₁ = a₀₁ d₀₀`. -/
theorem loop_plane_value (q : kˣ) :
    let A : Matrix (Fin 2) (Fin 2) (DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 2)) :=
      DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0)
    let D : Matrix (Fin 2) (Fin 2) (DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 2)) :=
      DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inr 0)
    (q : k) ^ 2 • (D 0 0 * A 0 1) + ((q : k) ^ 2 - 1) • (D 0 1 * A 1 1) = A 0 1 * D 0 0 := by
  intro A D
  have h : ∀ a b, LoopRelation q A D a b → a = b := fun a b r =>
    gen_relation q a b (Or.inl ⟨0, rfl, r⟩)
  have h1 := h _ _ (Or.inr (Or.inr ⟨(0, 0), (0, 1), rfl, rfl⟩))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, smul_smul] at h1
  rw [sub_mul, Units.inv_mul] at h1
  simpa [pow_two] using h1

/-- An entry of the reflection equation at a plane, simplified. -/
theorem reflection_entry {C : Type*} [Ring C] [Algebra k C] (q : kˣ)
    (M : Matrix (Fin 2) (Fin 2) C)
    (e : ((q : k) * q) • (M 0 0 * M 0 1) + (((q : k) - ↑q⁻¹) * q) • (M 0 1 * M 1 1) =
      M 0 1 * M 0 0 + ((((q : k) - ↑q⁻¹) * q) • (M 0 0 * M 0 1) +
        (((q : k) - ↑q⁻¹) * ((q : k) - ↑q⁻¹)) • (M 0 1 * M 1 1))) :
    M 0 1 * M 0 0 = M 0 0 * M 0 1 + (1 - (↑q⁻¹ : k) ^ 2) • (M 0 1 * M 1 1) := by
  have hq := q.inv_mul
  rw [← sub_eq_iff_eq_add.2 e]
  match_scalars <;> grind

/-- For a loop at a plane both matrices satisfy the reflection equation: their entries obey
`a₀₁ a₀₀ = a₀₀ a₀₁ + (1 - q⁻²) a₀₁ a₁₁`. -/
theorem loop_plane_reflection (q : kˣ) :
    let G : Fin 1 ⊕ Fin 1 →
        Matrix (Fin 2) (Fin 2) (DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 2)) :=
      fun x => Matrix.of fun i j =>
        DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) x i j
    ∀ x, G x 0 1 * G x 0 0 = G x 0 0 * G x 0 1 + (1 - (↑q⁻¹ : k) ^ 2) • (G x 0 1 * G x 1 1) := by
  intro G x
  let A : Matrix (Fin 2) (Fin 2) (DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 2)) :=
    DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0)
  let D : Matrix (Fin 2) (Fin 2) (DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 2)) :=
    DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inr 0)
  have h : ∀ a b, LoopRelation q A D a b → a = b := fun a b r =>
    gen_relation q a b (Or.inl ⟨0, rfl, r⟩)
  have hA := h _ _ (Or.inl ⟨(0, 0), (0, 1), rfl, rfl⟩)
  have hD := h _ _ (Or.inr (Or.inl ⟨(0, 0), (0, 1), rfl, rfl⟩))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one, smul_smul] at hA hD
  have hq := q.inv_mul
  rcases x with e | e <;> obtain rfl : e = 0 := Subsingleton.elim _ _
  exacts [reflection_entry q A hA, reflection_entry q D hD]

/-- For an arrow from a plane to a line (Lemma 5.7): `x₁ x₀ = q x₀ x₁`, `∂₀ ∂₁ = q ∂₁ ∂₀`,
`∂₁ x₀ = q x₀ ∂₁` and `∂₀ x₀ = q² x₀ ∂₀ + q`. -/
theorem plane_values (q : kˣ) :
    let X : Matrix (Fin 2) (Fin 1) (DetLocalizedQuantumQuiverAlgebra q oneArrow ![2, 1]) :=
      DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] (.inl 0)
    let D : Matrix (Fin 1) (Fin 2) (DetLocalizedQuantumQuiverAlgebra q oneArrow ![2, 1]) :=
      DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] (.inr 0)
    X 1 0 * X 0 0 = (q : k) • (X 0 0 * X 1 0) ∧ D 0 0 * D 0 1 = (q : k) • (D 0 1 * D 0 0) ∧
      D 0 1 * X 0 0 = (q : k) • (X 0 0 * D 0 1) ∧
      D 0 0 * X 0 0 = (q : k) ^ 2 • (X 0 0 * D 0 0) + (q : k) • 1 := by
  intro X D
  have h : ∀ a b, EdgeRelation q X D a b → a = b := fun a b r =>
    gen_relation q a b (Or.inr (Or.inl ⟨0, by decide, r⟩))
  have h1 := h _ _ (Or.inr (Or.inr ⟨(0, 0), (0, 0), rfl, rfl⟩))
  have h3 := h _ _ (Or.inr (Or.inr ⟨(0, 0), (0, 1), rfl, rfl⟩))
  simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Algebra.algebraMap_eq_smul_one] at h1 h3
  refine ⟨(QuantumQuiverSanity.edge_two_one q X D h).1,
    (QuantumQuiverSanity.edge_two_one q X D h).2.symm, h3, ?_⟩
  have e := congrArg ((q : k) • ·) h1
  simp only [smul_add, smul_smul, Units.mul_inv, one_smul] at e
  simpa [pow_two] using e

/-- The point `x = (1, 0)`, `∂ = (q / (1 - q²), 0)` of an arrow from a plane to a line is no point
of the localisation. -/
theorem plane_line_not_point (q : ℂˣ) (hq : (q : ℂ) ^ 2 ≠ 1) :
    ¬ ∃ φ : DetLocalizedQuantumQuiverAlgebra q oneArrow ![2, 1] →ₐ[ℂ] ℂ,
      (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] (.inl 0)).map φ =
          (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ) ∧
        (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] (.inr 0)).map φ =
          (!![(q : ℂ) / (1 - (q : ℂ) ^ 2), 0] : Matrix (Fin 1) (Fin 2) ℂ) := by
  rintro ⟨φ, h0, h1⟩
  let G : oneArrow.MatrixFamily ![2, 1] ℂ := fun x => match x with
    | .inl _ => (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)
    | .inr _ => (!![(q : ℂ) / (1 - (q : ℂ) ^ 2), 0] : Matrix (Fin 1) (Fin 2) ℂ)
  have hG : (fun x => (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] x).map φ) = G := by
    funext x
    rcases x with e | e <;> obtain rfl : e = 0 := Subsingleton.elim _ _
    exacts [h0, h1]
  have hu := two_sided q φ (.inl 0)
  rw [map_factorQDet (Q := oneArrow), hG] at hu
  exact hu.ne_zero (plane_line_source_value q hq).1

/-- For a complex arrow between lines `1 + (q - q⁻¹) x ∂` is inverted. -/
theorem arrow_inverted_complex : ∀ q : ℂˣ,
    let A := DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1)
    let x : A := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0
    let y : A := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0
    IsUnit (1 + ((q : ℂ) - ↑q⁻¹) • (x * y)) :=
  fun q => by
    have h := two_sided q (AlgHom.id ℂ (DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1))
      (.inl 0)
    rw [AlgHom.id_apply, (arrow_lines q _).1] at h
    exact h

/-- The value on a complex loop on a line. -/
theorem loop_value_complex : ∀ q : ℂˣ,
    let A := DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 1)
    let a : A := DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) (.inl 0) 0 0
    let b : A := DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) (.inr 0) 0 0
    a * b = (q : ℂ) ^ 2 • (b * a) :=
  fun q => loop_value q

/-- The values on a complex arrow between lines. -/
theorem arrow_values_complex : ∀ q : ℂˣ,
    let A := DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1)
    let x : A := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0
    let y : A := DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0
    y * x = (q : ℂ) ^ 2 • (x * y) + (q : ℂ) • 1 :=
  fun q => (arrow_values q).1

/-- Two complex parallel arrows between lines pass each other with `q²`. -/
theorem parallel_value_complex : ∀ q : ℂˣ,
    let Q : SourceTargetQuiver := ⟨Fin 2, Fin 2, fun _ => 0, fun _ => 1⟩
    let A := DetLocalizedQuantumQuiverAlgebra q Q (fun _ => 1)
    let x : Fin 2 → A := fun e => DetLocalizedQuantumQuiverAlgebra.gen q Q (fun _ => 1) (.inl e) 0 0
    (q : ℂ) ^ 2 • (x 1 * x 0) = x 0 * x 1 :=
  fun q => parallel_value q

/-- The inverted elements of a complex arrow between lines are `1 + (q - q⁻¹) x ∂` and
`1 + (q - q⁻¹) ∂ x`, and a representation by `2 × 2` matrices makes both invertible. -/
theorem arrow_lines_complex :
    ∀ (q : ℂˣ) (G : oneArrow.MatrixFamily (fun _ => 1) (Matrix (Fin 2) (Fin 2) ℂ)),
      (factorQDet q G (.inl 0) = 1 + ((q : ℂ) - ↑q⁻¹) • (G (.inl 0) 0 0 * G (.inr 0) 0 0) ∧
        factorQDet q G (.inr 0) = 1 + ((q : ℂ) - ↑q⁻¹) • (G (.inr 0) 0 0 * G (.inl 0) 0 0)) ∧
      ∀ φ : DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1) →ₐ[ℂ]
          Matrix (Fin 2) (Fin 2) ℂ,
        (∀ x i j, φ (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) x i j) = G x i j) →
          IsUnit (1 + ((q : ℂ) - ↑q⁻¹) • (G (.inl 0) 0 0 * G (.inr 0) 0 0)) := by
  intro q G
  refine ⟨arrow_lines q G, fun φ hφ => ?_⟩
  have h := two_sided q φ (.inl 0)
  rw [(arrow_lines q _).1, map_add, map_one, map_smul, map_mul, hφ, hφ] at h
  exact h

/-- The element inverted at the source of an arrow from a plane to a line, at `x = (1, 1)`,
`∂ = (1, 0)`: with `c = q - q⁻¹` it is `(1 + c) (1 - (1 - q²) c)`. -/
theorem plane_line_value : ∀ (q : ℂˣ),
    factorQDet q (Q := oneArrow) (d := ![2, 1]) (fun x => match x with
        | .inl _ => (!![1; 1] : Matrix (Fin 2) (Fin 1) ℂ)
        | .inr _ => (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ)) (.inl 0) =
      (1 + ((q : ℂ) - ↑q⁻¹)) * (1 - (1 - (q : ℂ) ^ 2) * ((q : ℂ) - ↑q⁻¹)) ∧
    IsUnit (factorQDet q (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1]) (.inl 0)) :=
  fun q => ⟨plane_line_element q, DetLocalizedQuantumQuiverAlgebra.isUnit_factorQDet
    (q := q) (Q := oneArrow) (d := ![2, 1]) (.inl 0)⟩

/-- At `x = (1, 0)`, `∂ = (q / (1 - q²), 0)` both inverted elements of an arrow from a plane to a
line vanish, and this is no point of the localisation. -/
theorem plane_line_source : ∀ (q : ℂˣ), (q : ℂ) ^ 2 ≠ 1 →
    (let G : oneArrow.MatrixFamily ![2, 1] ℂ := fun x => match x with
      | .inl _ => (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)
      | .inr _ => (!![(q : ℂ) / (1 - (q : ℂ) ^ 2), 0] : Matrix (Fin 1) (Fin 2) ℂ)
    factorQDet q G (.inl 0) = 0 ∧ factorQDet q G (.inr 0) = 0) ∧
    ¬ ∃ φ : DetLocalizedQuantumQuiverAlgebra q oneArrow ![2, 1] →ₐ[ℂ] ℂ,
      (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] (.inl 0)).map φ =
          (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ) ∧
        (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![2, 1] (.inr 0)).map φ =
          (!![(q : ℂ) / (1 - (q : ℂ) ^ 2), 0] : Matrix (Fin 1) (Fin 2) ℂ) :=
  fun q hq => ⟨plane_line_source_value q hq, plane_line_not_point q hq⟩

section Edge

open Finset

variable {e : Q.I₁} (he : Q.s e ≠ Q.t e)
include he

/-- Lemma 5.7 of [ganev-jordan-safronov] for any arrow between different vertices, `x` having its
rows at the source of the arrow. -/
theorem coordinate_relations :
    let x := DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)
    let y := DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)
    (∀ i j, j < i → ∀ m n, x i m * x j n = (if m = n then (q : k) else 1) • (x j n * x i m) +
      (if m < n then (q : k) - ↑q⁻¹ else 0) • (x j m * x i n)) ∧
    (∀ i m n, n < m → x i m * x i n = (↑q⁻¹ : k) • (x i n * x i m)) ∧
    (∀ i j, j < i → ∀ m n, y i m * y j n = (if m = n then (q : k) else 1) • (y j n * y i m) +
      (if m < n then (q : k) - ↑q⁻¹ else 0) • (y j m * y i n)) ∧
    (∀ i m n, n < m → y i m * y i n = (↑q⁻¹ : k) • (y i n * y i m)) ∧
    ∀ (i n : Fin (d (Q.t e))) (j m : Fin (d (Q.s e))), y i m * x j n =
      ((if i = n then (q : k) else 1) * if j = m then (q : k) else 1) • (x j n * y i m) +
      (if i = n then (if j = m then (q : k) else 1) * ((q : k) - ↑q⁻¹) else 0) •
          ∑ p ∈ Ioi i, x j p * y p m +
      (if j = m then (q : k) ^ 2 - 1 else 0) • ∑ p ∈ Iio j, y i p * x p n +
      (if i = n ∧ j = m then (q : k) else 0) • 1 := by
  intro x y
  have h := (DetLocalizedQuantumQuiverAlgebra.isQuiverFamily_gen (q := q) (Q := Q) (d := d)).edge
    e he
  exact ⟨fun i j hij m n => exch_exchange h.xx hij m n,
    fun i m n hnm => exchange_symm (exch_same_row h.xx i hnm),
    fun i j hij m n => exch_exchange h.dd hij m n,
    fun i m n hnm => exchange_symm (exch_same_row h.dd i hnm), h.dx_exchange⟩

/-- Lemma 5.17: the powers of the coordinates in the localisation, within a matrix and mixed. -/
theorem coordinate_powers :
    let x := DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)
    let y := DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)
    let t : ℕ → k := fun r => (q : k) ^ (2 * r + 1) - ↑q⁻¹
    (∀ i j, j < i → ∀ m n r, x i m * x j n ^ (r + 1) =
      (if m = n then (q : k) ^ (r + 1) else 1) • (x j n ^ (r + 1) * x i m) +
        (if m < n then t r else 0) • (x j n ^ r * (x j m * x i n))) ∧
    (∀ i j, j < i → ∀ m n r, y i m ^ (r + 1) * y j n =
      (if m = n then (q : k) ^ (r + 1) else 1) • (y j n * y i m ^ (r + 1)) +
        (if m < n then t r else 0) • (y j m * y i n * y i m ^ r)) ∧
    (∀ i m n, n < m → ∀ r s, x i m ^ r * x i n ^ s =
      (↑q⁻¹ : k) ^ (r * s) • (x i n ^ s * x i m ^ r)) ∧
    (∀ i j m, j ≠ m → ∀ r, y i m * x j i ^ r = (q : k) ^ r • (x j i ^ r * y i m) +
      ((q : k) ^ r - (↑q⁻¹ : k) ^ r) • ∑ p ∈ Ioi i, x j i ^ (r - 1) * (x j p * y p m)) ∧
    (∀ i n, i ≠ n → ∀ j r, y i j * x j n ^ r = (q : k) ^ r • (x j n ^ r * y i j) +
      ((q : k) * ((q : k) ^ r - (↑q⁻¹ : k) ^ r)) •
        ∑ p ∈ Iio j, x j n ^ (r - 1) * (y i p * x p n)) ∧
    ∀ i j r, y i j * x j i ^ r = (q : k) ^ (2 * r) • (x j i ^ r * y i j) +
      ((q : k) ^ (2 * r) - 1) • ∑ p ∈ Ioi i, x j i ^ (r - 1) * (x j p * y p j) +
      ((q : k) ^ (2 * r) - 1) • ∑ p' ∈ Iio j, x j i ^ (r - 1) * (y i p' * x p' i) +
      ((q : k) * ∑ s ∈ range r, (q : k) ^ (2 * s)) • x j i ^ (r - 1) +
      (((q : k) ^ (2 * r) - 1) * (1 - (↑q⁻¹ : k) ^ (2 * (r - 1)))) •
        ∑ p ∈ Ioi i, ∑ p' ∈ Iio j, x j i ^ (r - 2) * (x j p * y p p' * x p' i) := by
  intro x y t
  have h := (DetLocalizedQuantumQuiverAlgebra.isQuiverFamily_gen (q := q) (Q := Q) (d := d)).edge
    e he
  exact ⟨fun i j hij m n r => exch_mul_pow h.xx hij m n r,
    fun i j hij m n r => exch_pow_mul h.dd hij m n r,
    fun i m n hnm r s => exch_pow_pow h.xx i hnm r s,
    fun i j m hjm r => h.d_mul_pow_x_row i hjm r, fun i n hin j r => h.d_mul_pow_x_col hin j r,
    h.d_mul_pow_x_both⟩

end Edge

/-- Remark 5.10 of [ganev-jordan-safronov]: for a loop the localisation is the algebra of the
punctured torus, with generators two invertible matrices subject to their reflection equations and
the cross relation. -/
theorem loop_universal {N : ℕ} (A D : Matrix (Fin N) (Fin N) B) :
    (∃! φ : DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => N) →ₐ[k] B,
      (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)).map φ = A ∧
        (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)).map φ = D) ↔
      IsLoopPair q A D ∧ IsUnit A ∧ IsUnit D := by
  let G : oneLoop.MatrixFamily (fun _ => N) B := fun x => match x with
    | .inl _ => A
    | .inr _ => D
  have hG : ∀ φ : DetLocalizedQuantumQuiverAlgebra q oneLoop (fun _ => N) →ₐ[k] B,
      (∀ x i j, φ (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) x i j) = G x i j) ↔
      (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)).map φ = A ∧
        (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)).map φ = D := by
    refine fun φ => ⟨fun h => ⟨Matrix.ext fun i j => h _ i j, Matrix.ext fun i j => h _ i j⟩,
      fun h x i j => ?_⟩
    rcases x with e | e <;> obtain rfl : e = 0 := Subsingleton.elim _ _
    exacts [congrFun (congrFun h.1 i) j, congrFun (congrFun h.2 i) j]
  simp only [← hG]
  rw [universal q G, quiverRelation_forall]
  have hf : IsQuiverFamily q G ↔ IsLoopPair q A D := by
    refine ⟨fun h => h.loop (0 : Fin 1) rfl, fun h => ⟨fun e _ => ?_, fun e he => absurd rfl he,
      fun x y hxy => absurd hxy ?_⟩⟩
    · obtain rfl : e = 0 := Subsingleton.elim _ _
      exact h
    · rcases x with e | e <;> rcases y with f | f <;> simp [Fin.fin_one_eq_zero]
  rw [hf]
  refine and_congr_right fun h => ?_
  have hu := isUnit_factors_iff (hf.2 h) (0 : Fin 1)
  simp only [sourceFactor, targetFactor] at hu
  refine ⟨fun hx => ?_, fun hx x => ?_⟩
  · exact hu.2 ⟨hx _, hx _⟩
  · rcases x with e | e <;> obtain rfl : e = 0 := Subsingleton.elim _ _
    exacts [(hu.1 hx).1, (hu.1 hx).2]

omit [LinearOrder Q.I₁] in
/-- Remark 5.16: two orders of the arrows give isomorphic localisations, compatibly with the
quantum moment maps. -/
theorem order_independent [Fintype Q.I₁] (o o' : LinearOrder Q.I₁) :
    ∃ φ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o ≃ₐ[k]
        @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o',
      ∀ v, (@DetLocalizedQuantumQuiverAlgebra.momentMap k _ q Q d _ o _ v).map φ.toAlgHom =
        @DetLocalizedQuantumQuiverAlgebra.momentMap k _ q Q d _ o' _ v :=
  exists_orderEquiv (q := q) (d := d) o o'

/-- Remark 5.16: two orientations of the arrows give isomorphic localisations, compatibly with the
quantum moment maps. -/
theorem orientation_independent [Fintype Q.I₁] (s' t' : Q.I₁ → Q.I₀)
    (h : ∀ e, (s' e = Q.s e ∧ t' e = Q.t e) ∨ (s' e = Q.t e ∧ t' e = Q.s e)) :
    ∃ φ : DetLocalizedQuantumQuiverAlgebra q (reoriented Q s' t') d ≃ₐ[k]
        DetLocalizedQuantumQuiverAlgebra q Q d,
      ∀ v, (DetLocalizedQuantumQuiverAlgebra.momentMap q (reoriented Q s' t') d v).map φ.toAlgHom =
        DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v :=
  exists_orientationEquiv (q := q) (d := d) (hor := h)

/-- The determinants are taken of reflection matrices: for an arrow between different vertices
`1 + (q - q⁻¹) D X` solves the reflection equation at `q` and `1 + (q - q⁻¹) X D`, with both
indices reversed, the one at `q⁻¹`, so each inverted element makes its matrix invertible. -/
theorem factors_reflection (q : kˣ) (e : Q.I₁) (he : Q.s e ≠ Q.t e) :
    let G := DetLocalizedQuantumQuiverAlgebra.gen q Q d
    IsReflection q⁻¹ ((sourceFactor ((q : k) - ↑q⁻¹) G e).submatrix Fin.rev Fin.rev) ∧
      IsReflection q (targetFactor ((q : k) - ↑q⁻¹) G e) ∧
      IsUnit (sourceFactor ((q : k) - ↑q⁻¹) G e) ∧ IsUnit (targetFactor ((q : k) - ↑q⁻¹) G e) := by
  intro G
  have hp := (DetLocalizedQuantumQuiverAlgebra.isQuiverFamily_gen (q := q) (Q := Q)
    (d := d)).edge e he
  refine ⟨?_, ?_, DetLocalizedQuantumQuiverAlgebra.isUnit_factors e⟩
  · rw [sourceFactor, dif_neg he]
    exact isReflection_rev_sourceFactor hp
  · rw [targetFactor, dif_neg he]
    exact isReflection_targetFactor hp

/-- At an odd primitive root the algebra of an arrow between lines is not zero. -/
theorem nontrivial_arrow {ℓ : ℕ} (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) :
    Nontrivial (DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1)) := by
  obtain ⟨φ, -⟩ := exists_oneArrow_point hq hℓ hℓ1 (a := 1) (b := 0) one_ne_zero (by simp)
  have : NeZero ℓ := ⟨by omega⟩
  have : Nontrivial (Module.End ℂ (ZMod ℓ → ℂ)) := inferInstance
  exact (φ.comp (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q oneArrow (fun _ => 1)).symm.toAlgHom).toRingHom.domain_nontrivial

end QuantumGroup.LocalizationSanity

end
