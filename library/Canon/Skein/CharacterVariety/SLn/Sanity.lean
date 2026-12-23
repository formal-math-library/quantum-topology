import Canon.Skein.CharacterVariety.SLn

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

section ArrowConj

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- Characterisation: `f : X → Y` is fixed by the induced action iff it is `G`-equivariant. -/
theorem arrowConjAction_fixed_iff (f : X → Y) :
    (∀ g : G, @SMul.smul G (X → Y) arrowConjAction.toSMul g f = f) ↔
      ∀ (g : G) (x : X), f (g • x) = g • f x := by
  constructor
  · intro h g x
    have hx := congrFun (h g) (g • x)
    change g • f (g⁻¹ • g • x) = f (g • x) at hx
    rw [inv_smul_smul] at hx
    exact hx.symm
  · intro h g
    funext x
    change g • f (g⁻¹ • x) = f x
    rw [← h, smul_inv_smul]

/-- For `G` acting on itself by left multiplication, `g ∗ id = id` (the identity is
equivariant; either one-sided action moves it). -/
theorem arrowConjAction_smul_id (g : G) :
    @SMul.smul G (G → G) arrowConjAction.toSMul g id = id := by
  funext x
  change g • (g⁻¹ • x) = x
  exact smul_inv_smul g x

/-- Degenerate case: when `G` acts trivially on `Y`, the induced action is Mathlib's `arrowAction`,
`(g ∗ f)(x) = f(g⁻¹ · x)`. -/
theorem arrowConjAction_eq_arrowAction (hY : ∀ (g : G) (y : Y), g • y = y) (g : G)
    (f : X → Y) :
    @SMul.smul G (X → Y) arrowConjAction.toSMul g f =
      @SMul.smul G (X → Y) arrowAction.toSMul g f := by
  funext x
  exact hY g (f (g⁻¹ • x))

end ArrowConj

namespace Skein

section Poly

variable {R : Type*} [CommRing R] {n : ℕ} {I : Type*}

/-- `diag(2, 1) ∈ GL₂(ℚ)`. -/
private def diagTwoOne : GL (Fin 2) ℚ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `diag(2, 1) ∗ x_{12} = x_{12}/2` on `P_2(pt)` over `ℚ`, as `x ↦ (A⁻¹ A_i A)_{12}`
prescribes (the opposite direction `A A_i A⁻¹` gives `2 x_{12}`, the trivial action `x_{12}`). -/
theorem polyConjAction_diag_X_zero_one :
    polyConjAction ℚ 2 Unit diagTwoOne (X ((), 0, 1)) = C (1 / 2) * X ((), 0, 1) := by
  simp only [polyConjAction, aeval_X, ← GeneralLinearGroup.map_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_two, genericMatrix, TraceAlgebra.genericMatrix, diagTwoOne,
    Units.inv_mk, MvPolynomial.algebraMap_eq]

/-- Agreement with Sikora's definition on functions: `(A ∗ p)(M) = p(A⁻¹ M A)` for every
`M ∈ M_n(R)^I`. -/
theorem aeval_polyConjAction (A : GL (Fin n) R) (M : I → Matrix (Fin n) (Fin n) R)
    (p : MvPolynomial (I × Fin n × Fin n) R) :
    aeval (fun x => M x.1 x.2.1 x.2.2) (polyConjAction R n I A p) =
      aeval (fun x => (((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * M x.1 *
        (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R) x.2.1 x.2.2) p := by
  refine DFunLike.congr_fun (f := (aeval fun x : I × Fin n × Fin n => M x.1 x.2.1 x.2.2).comp
    (polyConjAction R n I A)) (MvPolynomial.algHom_ext fun x => ?_) p
  simp only [AlgHom.comp_apply, polyConjAction, aeval_X, Matrix.mul_apply, map_sum, map_mul,
    ← GeneralLinearGroup.map_inv, GeneralLinearGroup.map_apply, genericMatrix,
    TraceAlgebra.genericMatrix, of_apply, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- Characterisation: the generic matrix `A_i` is fixed by the action on `M_n(P_n(I))`
(`A (A⁻¹ A_i A) A⁻¹ = A_i`). -/
theorem polyMatrixConjAction_genericMatrix (A : GL (Fin n) R) (i : I) :
    polyMatrixConjAction R n I A (genericMatrix R n I i) = genericMatrix R n I i := by
  have key : (genericMatrix R n I i).map (polyConjAction R n I A) =
      (((GeneralLinearGroup.map (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) A)⁻¹ :
        GL (Fin n) _) : Matrix (Fin n) (Fin n) _) * genericMatrix R n I i *
        (GeneralLinearGroup.map (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) A :
          Matrix (Fin n) (Fin n) _) := by
    ext j k
    simp only [map_apply, genericMatrix, TraceAlgebra.genericMatrix, of_apply, polyConjAction,
      aeval_X]
  simp only [polyMatrixConjAction]
  rw [key, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]

/-- Characterisation: on constant matrices the action is conjugation, `A ∗ M = A M A⁻¹`. -/
theorem polyMatrixConjAction_map_algebraMap (A : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    polyMatrixConjAction R n I A (M.map (algebraMap R (MvPolynomial (I × Fin n × Fin n) R))) =
      ((A : Matrix (Fin n) (Fin n) R) * M * ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)).map
        (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) := by
  have h1 : (M.map (algebraMap R (MvPolynomial (I × Fin n × Fin n) R))).map
      (polyConjAction R n I A) = M.map (algebraMap R _) := by
    ext j k; simp only [map_apply, AlgHom.commutes]
  simp only [polyMatrixConjAction]
  rw [h1, Matrix.map_mul, Matrix.map_mul, ← GeneralLinearGroup.map_inv]
  congr 2

variable (R n I) in
/-- Degenerate case: the identity of `GL_n(R)` acts trivially on `P_n(I)`. -/
theorem polyConjAction_one : polyConjAction R n I 1 = AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun x => ?_
  simp [polyConjAction, TraceAlgebra.genericMatrix]

end Poly

section Rep

variable {R : Type*} [CommRing R] {n : ℕ} {G : Type*} [Group G]

/-- `h_ρ(x^g_{ij}) = ρ(g)_{ij}`. -/
private theorem lift_universalRep_entry {S : Type*} [CommRing S] [Algebra R S]
    (ρ : G →* SL(n, S)) (g : G) (i j : Fin n) :
    SLRepRing.lift ρ ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j) =
      (ρ g : Matrix (Fin n) (Fin n) S) i j :=
  aeval_X (R := R) (fun y : G × Fin n × Fin n => (ρ y.1 : Matrix (Fin n) (Fin n) S) y.2.1 y.2.2)
    (g, i, j)

/-- `R`-algebra maps out of `Rep_n^R(G)` agreeing on the entries of `j_{G,n}` agree. -/
private theorem slRepRing_algHom_ext {S : Type*} [CommRing S] [Algebra R S]
    {f f' : SLRepRing R n G →ₐ[R] S}
    (h : ∀ g i j, f ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j) =
      f' ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j)) : f = f' :=
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun x => h x.1 x.2.1 x.2.2)

/-- `h_ρ ∘ f_A = h_{A⁻¹ ρ A}`. -/
private theorem lift_conjAction_eq {S : Type*} [CommRing S] [Algebra R S] (ρ : G →* SL(n, S))
    (A : GL (Fin n) R) (x : SLRepRing R n G) :
    SLRepRing.lift ρ (conjAction R n G A x) = SLRepRing.lift (conjRep A ρ) x := by
  refine DFunLike.congr_fun (slRepRing_algHom_ext (f := (SLRepRing.lift ρ).comp
    (conjAction R n G A)) fun g i j => ?_) x
  rw [AlgHom.comp_apply, conjAction, lift_universalRep_entry, lift_universalRep_entry]
  change SLRepRing.lift ρ (((((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A)⁻¹ :
      GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      ((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A : GL (Fin n) (SLRepRing R n G)) :
        Matrix (Fin n) (Fin n) (SLRepRing R n G))) i j) =
    ((((GeneralLinearGroup.map (algebraMap R S) A)⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
      (ρ g : Matrix (Fin n) (Fin n) S) *
      ((GeneralLinearGroup.map (algebraMap R S) A : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) i j
  simp only [← Matrix.GeneralLinearGroup.map_inv, Matrix.mul_apply, map_sum, map_mul,
    GeneralLinearGroup.map_apply, AlgHom.commutes, lift_universalRep_entry]

/-- Characterisation (Sikora: the image of `j_{G,n}` is invariant):
`A ∗ j_{G,n}(g) = j_{G,n}(g)`. -/
theorem matrixConjAction_universalRep (A : GL (Fin n) R) (g : G) :
    matrixConjAction R n G A (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) =
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) := by
  have key : (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).map
      (conjAction R n G A) =
      (((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A)⁻¹ :
        GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
        (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
        (GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A :
          Matrix (Fin n) (Fin n) (SLRepRing R n G)) := by
    ext i j
    rw [map_apply, conjAction, lift_universalRep_entry]
    rfl
  simp only [matrixConjAction]
  rw [key, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]

/-- Characterisation: on constant matrices the action is conjugation, `A ∗ M = A M A⁻¹`. -/
theorem matrixConjAction_map_algebraMap (A : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    matrixConjAction R n G A (M.map (algebraMap R (SLRepRing R n G))) =
      ((A : Matrix (Fin n) (Fin n) R) * M * ((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)).map
        (algebraMap R (SLRepRing R n G)) := by
  have h1 : (M.map (algebraMap R (SLRepRing R n G))).map (conjAction R n G A) =
      M.map (algebraMap R _) := by
    ext j k; simp only [map_apply, AlgHom.commutes]
  simp only [matrixConjAction]
  rw [h1, Matrix.map_mul, Matrix.map_mul, ← GeneralLinearGroup.map_inv]
  congr 2

variable (R n G) in
/-- Degenerate case: the identity of `GL_n(R)` acts trivially on `M_n(Rep_n^R(G))`. -/
theorem matrixConjAction_one (M : Matrix (Fin n) (Fin n) (SLRepRing R n G)) :
    matrixConjAction R n G 1 M = M := by
  have h : conjAction R n G 1 = AlgHom.id R _ :=
    slRepRing_algHom_ext fun g i j => by
      rw [conjAction, lift_universalRep_entry, AlgHom.id_apply]
      simp [conjRep]
      rfl
  simp [matrixConjAction, h]

/-- Non-instance of the representation variety: conjugate representations have the same point of
`X_n(G)`. -/
theorem SLnCharacterPoints.mk_conjRep (ρ : G →* SL(n, R)) (A : GL (Fin n) R) :
    SLnCharacterPoints.mk (conjRep A ρ) = SLnCharacterPoints.mk ρ := by
  ext x
  simp only [SLnCharacterPoints.mk, AlgHom.comp_apply, Subalgebra.coe_val]
  rw [← lift_conjAction_eq, (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 x.2 A),
    AlgHom.id_apply]

/-- Characterisation: the point of `ρ` evaluates the trace function of `g` to `tr ρ(g)`. -/
theorem SLnCharacterPoints.mk_characterTrace (ρ : G →* SL(n, R)) (g : G) :
    SLnCharacterPoints.mk ρ (characterTrace R n G g) = (ρ g : Matrix (Fin n) (Fin n) R).trace := by
  change SLRepRing.lift ρ
    (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace = _
  rw [AddMonoidHom.map_trace]
  congr 1
  ext i j
  exact lift_universalRep_entry ρ g i j

variable (R n) in
/-- Degenerate case: the trivial group has exactly one SL_n-character, `X_n(1) = pt`, over every
commutative ring `R` (since `Rep_n^R(1) = R`). -/
theorem SLnCharacterPoints.nonempty_unique_punit :
    Nonempty (Unique (SLnCharacterPoints R n PUnit)) := by
  have hid : (Algebra.ofId R (SLRepRing R n PUnit)).comp (SLRepRing.lift 1) = AlgHom.id R _ :=
    slRepRing_algHom_ext fun g i j => by
      obtain rfl : g = 1 := Subsingleton.elim _ _
      rw [AlgHom.comp_apply, lift_universalRep_entry, map_one, map_one, AlgHom.id_apply,
        Algebra.ofId_apply]
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
  refine ⟨{ default := SLnCharacterPoints.mk 1, uniq := fun χ => ?_ }⟩
  ext x
  have hx : x = algebraMap R (characterRing R n PUnit)
      (SLRepRing.lift 1 (x : SLRepRing R n PUnit)) :=
    Subtype.ext (DFunLike.congr_fun hid (x : SLRepRing R n PUnit)).symm
  rw [hx, AlgHom.commutes, AlgHom.commutes]

end Rep

end Skein
