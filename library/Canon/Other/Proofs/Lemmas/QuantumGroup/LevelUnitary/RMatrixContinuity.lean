import Canon.Other.Proofs.Lemmas.QuantumGroup.ParameterOne
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredConjugation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Specialisation
import Mathlib.Analysis.Complex.Basic

/-!
# Continuity of the R-matrix in the parameter

In the bases by global elements the R-matrix on two Weyl modules has coordinates given by Laurent
polynomials in `s`, so they vary continuously with `s`; at `s = 1` the R-matrix is the identity.

## Main statements

* `Canon.LusztigSpecialisation.exists_rMatrix_repr`
* `Canon.LusztigSpecialisation.IsRMatrixAction.continuous_repr`
* `Canon.LusztigSpecialisation.IsRMatrixAction.eq_id_of_eq_one`
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I}

/-- A Laurent polynomial is continuous in its complex value. -/
theorem continuous_evalLaurent {T : Type*} [TopologicalSpace T] {s : T → ℂˣ}
    (hs : Continuous fun t => (s t : ℂ)) (r : LaurentPolynomial ℚ) :
    Continuous fun t => evalLaurent (s t) r := by
  induction r using LaurentPolynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using ha.fun_add hb
  | C_mul_T n a =>
    simp only [map_mul, evalLaurent_T, Units.val_zpow_eq_zpow_val]
    simp only [evalLaurent, LaurentPolynomial.eval₂_C]
    exact continuous_const.mul (hs.zpow₀ n fun t => Or.inl (s t).ne_zero)

variable [Fintype I]

/-- The coordinates of the R-matrix on two Weyl modules in their bases by global elements are
Laurent polynomials in `s`, the same at every parameter. -/
theorem exists_rMatrix_repr (hD : D.IsFiniteType) (m n : I → ℕ) :
    ∃ Q : weylLabels D m × weylLabels D n → weylLabels D m × weylLabels D n →
        LaurentPolynomial ℚ,
      ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ) (word : List I)
        (R : WeylModule D ζ m ⊗[k] WeylModule D ζ n →ₗ[k]
          WeylModule D ζ m ⊗[k] WeylModule D ζ n),
        IsRMatrixAction D ζ s word (WeylModule D ζ m) (WeylModule D ζ n) R →
        ∀ p p', ((weylGlobalBasis D ζ m).tensorProduct (weylGlobalBasis D ζ n)).repr
            (R (weylGlobalBasis D ζ m p.1 ⊗ₜ weylGlobalBasis D ζ n p.2)) p' =
          evalLaurent s (Q p' p) := by
  classical
  suffices ∀ (g : Fin 2 → I → ℕ) (a b : Fin 2),
      ∃ Q : weylLabels D (g a) × weylLabels D (g b) → weylLabels D (g a) × weylLabels D (g b) →
        LaurentPolynomial ℚ,
      ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ) (word : List I)
        (R : WeylModule D ζ (g a) ⊗[k] WeylModule D ζ (g b) →ₗ[k]
          WeylModule D ζ (g a) ⊗[k] WeylModule D ζ (g b)),
        IsRMatrixAction D ζ s word (WeylModule D ζ (g a)) (WeylModule D ζ (g b)) R →
        ∀ p p', ((weylGlobalBasis D ζ (g a)).tensorProduct (weylGlobalBasis D ζ (g b))).repr
            (R (weylGlobalBasis D ζ (g a) p.1 ⊗ₜ weylGlobalBasis D ζ (g b) p.2)) p' =
          evalLaurent s (Q p' p) from this ![m, n] 0 1
  intro g a b
  have : ∀ j, Fintype (weylLabels D (g j)) := fun j =>
    have := finiteDimensional_weylModule (ζ := (qVar : (RatFunc ℚ)ˣ)) (n := g j) hD
    have := Module.Finite.finite_basis (weylGlobalBasis D qVar (g j))
    Fintype.ofFinite _
  obtain ⟨Q, hQ⟩ := exists_rMatrix_matrix g hD
  refine ⟨fun p' p => Q (⟨a, p'.1⟩, ⟨b, p'.2⟩) (⟨a, p.1⟩, ⟨b, p.2⟩),
    fun {k} _ _ ζ s word R hR p p' => ?_⟩
  have : ∀ j, FiniteDimensional k (WeylModule D ζ (g j)) := fun j => finiteDimensional_weylModule hD
  have hT := isTypeOne_pi fun j => isTypeOne_weylModule D ζ (g j)
  have hR' := isRMatrixAction_rMatrixOperator hD hR.2.1 hT hT hR.1
  let pr : ∀ j, (∀ j, WeylModule D ζ (g j)) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ (g j) :=
    fun j => LinearMap.proj j
  have hpr : ∀ c (x : weylLabels D (g c)) (q : (j : Fin 2) × weylLabels D (g j)),
      (weylGlobalBasis D ζ (g c)).repr (pr c (piGlobalBasis D g ζ q)) x =
        if q = ⟨c, x⟩ then 1 else 0 := by
    rintro c x ⟨j, z⟩
    rcases eq_or_ne j c with rfl | hjc
    · simp [pr, Pi.basis_apply, Finsupp.single_apply, -weylGlobalBasis_apply]
    · simp [pr, Pi.basis_apply, Ne.symm hjc, hjc]
  have hb : ∀ c (x : weylLabels D (g c)),
      pr c (piGlobalBasis D g ζ ⟨c, x⟩) = weylGlobalBasis D ζ (g c) x := fun c x => by
    simp [pr, Pi.basis_apply]
  have e := LinearMap.congr_fun (hR'.comp_map hR (pr a) (pr b))
    (piGlobalBasis D g ζ ⟨a, p.1⟩ ⊗ₜ piGlobalBasis D g ζ ⟨b, p.2⟩)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.coe_restrictScalars, hb,
    hQ ζ s word _ hR' (⟨a, p.1⟩, ⟨b, p.2⟩), map_sum, map_smul] at e
  obtain ⟨x, y⟩ := p'
  rw [e]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply, hpr, smul_eq_mul]
  simp [Fintype.sum_prod_type]

/-- Along a continuous family of parameters the coordinates of the R-matrix on two Weyl modules
are continuous. -/
theorem IsRMatrixAction.continuous_repr (hD : D.IsFiniteType) {m n : I → ℕ} {T : Type*}
    [TopologicalSpace T] {ζ s : T → ℂˣ} (hs : Continuous fun t => (s t : ℂ)) {word : T → List I}
    {R : ∀ t, WeylModule D (ζ t) m ⊗[ℂ] WeylModule D (ζ t) n →ₗ[ℂ]
      WeylModule D (ζ t) m ⊗[ℂ] WeylModule D (ζ t) n}
    (hR : ∀ t, IsRMatrixAction D (ζ t) (s t) (word t) (WeylModule D (ζ t) m)
      (WeylModule D (ζ t) n) (R t))
    (x : weylLabels D m) (y : weylLabels D n) (p : weylLabels D m × weylLabels D n) :
    Continuous fun t =>
      ((weylGlobalBasis D (ζ t) m).tensorProduct (weylGlobalBasis D (ζ t) n)).repr
        (R t (weylGlobalBasis D (ζ t) m x ⊗ₜ weylGlobalBasis D (ζ t) n y)) p := by
  obtain ⟨Q, hQ⟩ := exists_rMatrix_repr hD m n
  simp only [fun t => hQ _ _ _ _ (hR t) (x, y) p]
  exact continuous_evalLaurent hs _

/-- The R-matrix is the identity at `s = 1`. -/
theorem IsRMatrixAction.eq_id_of_eq_one {k : Type*} [Field k] [CharZero k] {ζ s : kˣ}
    {word : List I} {V W : Type*} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
    [IsScalarTower k (LusztigSpecialisation D ζ) W] {R : V ⊗[k] W →ₗ[k] V ⊗[k] W}
    (hD : D.IsFiniteType) (h : IsRMatrixAction D ζ s word V W R) (hs : s = 1) :
    R = LinearMap.id := by
  subst hs
  obtain rfl : ζ = 1 := h.1.symm.trans (one_pow _)
  rw [← one_smul k (LinearMap.id : V ⊗[k] W →ₗ[k] V ⊗[k] W)]
  exact h.eq_of_isFiniteType hD
    (isRMatrixAction_one h.2.2.1 h.2.2.2.1 h.1 h.2.1 fun μ ν _ _ => by simp)

end Canon.LusztigSpecialisation

end
