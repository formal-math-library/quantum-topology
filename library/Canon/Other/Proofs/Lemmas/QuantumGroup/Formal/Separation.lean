import Canon.Other.Proofs.Lemmas.Algebra.CompletedSeparation
import Canon.Other.Proofs.Lemmas.Algebra.TopologicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Completeness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Representation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series

/-!
# Separation in the quantum group over formal power series

Given elements which span modulo the constant terms of the relators and representations which are,
modulo `ℏ`, linearly independent on them, the representations detect membership in the ideal of
relations of every completed tensor power, and the elements give topological bases.

## Main results

* `Canon.FormalQuantumGroup.mem_relationIdeal_of_separates`: separation in tensor powers.
* `Canon.FormalQuantumGroup.isTopologicalBasis_of_separates`: topological bases.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {Λ : Type*} {size : Λ → ℕ} {σ : Type*} {b : σ → Free I k}

/-- `U_ℏ` is an `ℏ`-adically separated and complete module over `k[[ℏ]]`. -/
theorem isAdicComplete :
    IsAdicComplete (Ideal.span {(X : PowerSeries k)}) (FormalQuantumGroup a d) := by
  have hp : ∀ (N : ℕ) (y : FormalQuantumGroup a d),
      (X : PowerSeries k) ^ N • y = parameter a d ^ N * y := fun N y ↦ by
    rw [Algebra.smul_def, map_pow, parameter,
      show (X : PowerSeries (Free I k)) = scalarSeries (X : PowerSeries k) by
        rw [scalarSeries, map_X]]
    rfl
  refine isAdicComplete_of_separated_of_sums
    (fun x hx ↦ eq_zero_of_forall_parameter_pow x fun N ↦ ?_) fun z ↦ ?_
  · simpa only [hp] using hx N
  · simpa only [hp] using exists_parameter_sum z

/-- An element of a completed tensor power killed by all Kronecker products of a separating family
of representations lies in the ideal of relations. -/
theorem mem_relationIdeal_of_separates {n : ℕ}
    (hb : Submodule.span k (Set.range b) ⊔
      (TwoSidedIdeal.span (coeff 0 '' {r | Rel d a r})).asIdeal.restrictScalars k = ⊤)
    (φ : ∀ l, MatrixRep a d (size l))
    (hind : LinearIndependent k fun s (e : Σ l, Fin (size l) × Fin (size l)) ↦
      coeff 0 ((φ e.1).action (b s)) e.2.1 e.2.2)
    {x : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hx : ∀ l : Fin n → Λ, HAdic.extend (kroneckerRep (fun l ↦ (φ l).action) l) x = 0) :
    x ∈ relationIdeal d a n :=
  HAdic.mem_closedSpan_of_kronecker hb (fun l ↦ (φ l).action) (fun l ↦ (φ l).rel) hind hx

/-- An entry of a representation, as a functional on the quantum group. -/
def MatrixRep.entry {n : ℕ} (φ : MatrixRep a d n) (i j : Fin n) :
    FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k where
  toFun x := matrixEntry i j (φ.toHom x)
  map_add' x y := PowerSeries.ext fun m ↦ by simp [coeff_matrixEntry]
  map_smul' c x := by
    refine PowerSeries.ext fun m ↦ ?_
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
    change coeff m (matrixEntry i j (φ.toHom (c • FormalQuantumGroup.mk a d u))) = _
    rw [Algebra.smul_def]
    change coeff m (matrixEntry i j
        (φ.toHom (FormalQuantumGroup.mk a d (scalarSeries c) * FormalQuantumGroup.mk a d u))) = _
    rw [map_mul, φ.toHom_mk, φ.toHom_mk, HAdic.extend_scalarSeries, coeff_matrixEntry,
      coeff_scalarSeries_mul]
    simp only [RingHom.id_apply, smul_eq_mul, coeff_mul, Matrix.sum_apply, Matrix.smul_apply,
      coeff_matrixEntry]
    rfl

/-- If every element is a convergent combination of a family `B`, whose members have lifts with
constant terms `b s`, and a family of representations separates the `b s` modulo `ℏ`, then `B` is a
topological basis. -/
theorem isTopologicalBasis_of_separates {B : σ → FormalQuantumGroup a d}
    (hex : ∀ x, ∃ c : σ → PowerSeries k, ∀ N : ℕ, ∃ s : Finset σ,
      (∀ τ ∉ s, (X : PowerSeries k) ^ N ∣ c τ) ∧
        ∃ y, x - ∑ τ ∈ s, c τ • B τ = (X : PowerSeries k) ^ N • y)
    (hB : ∀ s, ∃ u, FormalQuantumGroup.mk a d u = B s ∧ coeff 0 u = b s)
    (φ : ∀ l, MatrixRep a d (size l))
    (hind : LinearIndependent k fun s (e : Σ l, Fin (size l) × Fin (size l)) ↦
      coeff 0 ((φ e.1).action (b s)) e.2.1 e.2.2) :
    IsTopologicalBasis (k := k) B := by
  refine IsTopologicalBasis.of_separates isAdicComplete hex
      (fun e : Σ l, Fin (size l) × Fin (size l) ↦ (φ e.1).entry e.2.1 e.2.2) ?_
  refine (iff_of_eq (congrArg (fun g : σ → (Σ l, Fin (size l) × Fin (size l)) → k ↦
    LinearIndependent k g) (funext fun s ↦ funext fun e ↦ ?_))).1 hind
  obtain ⟨u, hu, hu₀⟩ := hB s
  rw [← coeff_zero_eq_constantCoeff_apply, ← hu, ← hu₀]
  show coeff 0 ((φ e.1).action (coeff 0 u)) e.2.1 e.2.2 =
    coeff 0 (matrixEntry e.2.1 e.2.2 ((φ e.1).toHom (FormalQuantumGroup.mk a d u)))
  rw [coeff_matrixEntry, MatrixRep.toHom_mk, HAdic.coeff_zero_extend]

end Canon.FormalQuantumGroup

end
