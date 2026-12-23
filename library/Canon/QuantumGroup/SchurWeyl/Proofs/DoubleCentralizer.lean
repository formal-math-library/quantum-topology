/-
Proofs of the Hecke relations, the commutation and the double centraliser theorem.
-/
import Canon.QuantumGroup.SchurWeyl.Statements
import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Lemmas.Braid.Basic

/-!
# Jimbo's quantum Schur–Weyl duality: the commuting actions and their centralisers

In the basis of words both actions are the operators of `Canon.Lemmas.QuantumSchurWeyl`, where
the two centraliser theorems are proved.
-/

open scoped TensorProduct
open HeckeAlgebraB HeckeAlgebraB.TensorRep QuantumSchurWeyl

namespace QuantumGroup

section

variable {K : Type*} [Field K] (q : Kˣ) (N n : ℕ)

/-- The action of the Hecke algebra on the tensor power. -/
private noncomputable def heckeRep :
    HeckeAlgebraB K ((q : K) - ((q⁻¹ : Kˣ) : K)) 1 n →ₐ[K] Module.End K (⨂[K]^n (Fin N → K)) :=
  (toWords K N n).symm.toAlgHom.comp (wordHecke q N n)

variable {N n}

/-- Its value at a generator. -/
private theorem heckeRep_T (i : Fin (n - 1)) :
    heckeRep q N n (T _ _ i) =
      TensorPower.adjacentOperator K (Fin N → K) n i (jimboRMatrix q N) := by
  apply (toWords K N n).injective
  rw [conj_adjacentOperator]
  exact ((toWords K N n).apply_symm_apply _).trans (wordHecke_T q i)

/-- The image of an Artin generator in the Hecke algebra is the generator. -/
theorem braidHom_σ_eq {R : Type*} [CommRing R] (a : R) (i : Fin (n - 1)) :
    @braidHom R _ a 1 invertibleOne n (Braid.BraidGroup.σ i) = T a 1 i := by
  let := invertibleOne (α := R)
  simp [braidHom, braidUnitHom, Braid.BraidGroup.lift_σ, unitT]

/-- The value of the action at the image of an Artin generator. -/
private theorem heckeRep_σ (i : Fin (n - 1)) :
    heckeRep q N n (@braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
      TensorPower.adjacentOperator K (Fin N → K) n i (jimboRMatrix q N) := by
  rw [braidHom_σ_eq, heckeRep_T]

/-- The hypothesis on `q` for its powers in the field. -/
private theorem root_coe (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    ∀ m : ℕ, 0 < m → (q : K) ^ m ≠ 1 :=
  fun m hm h => hq m hm (Units.ext (by simpa using h))

variable (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)

/-- An operator is in the image of the quantum group when its matrix is in the algebra of the
first action. -/
private theorem mem_range_iff (x : Module.End K (⨂[K]^n (Fin N → K))) :
    x ∈ (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range ↔
      toWords K N n x ∈ actionAlgebra (q : K) := by
  rw [← map_range_tensorPowerRep q (hq 2 two_pos)]
  refine ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
  rintro ⟨y, hy, h⟩
  rwa [← (toWords K N n).injective h]

/-- An operator is in the image of the Hecke algebra when its matrix is in the exchange
algebra. -/
private theorem mem_range_heckeRep_iff (x : Module.End K (⨂[K]^n (Fin N → K))) :
    x ∈ (heckeRep q N n).range ↔ toWords K N n x ∈ exchangeAlgebra (q : K) := by
  rw [← range_wordHecke q]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, ((toWords K N n).apply_symm_apply _).symm⟩
  · rintro ⟨y, h⟩
    exact ⟨y, (congrArg (toWords K N n).symm h).trans ((toWords K N n).symm_apply_apply x)⟩

/-- The two images commute. -/
private theorem commute_heckeRep (x : Uq K q (glLattice N))
    (h : HeckeAlgebraB K ((q : K) - ((q⁻¹ : Kˣ) : K)) 1 n) :
    Commute (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n x) (heckeRep q N n h) := by
  apply (toWords K N n).injective
  rw [map_mul, map_mul]
  exact (mem_actionAlgebra_iff q.ne_zero (root_coe q hq)).1
    ((mem_range_iff q hq _).1 ⟨x, rfl⟩) _ ((mem_range_heckeRep_iff q _).1 ⟨h, rfl⟩)

end


/-- Jimbo's R-matrix satisfies the Hecke relations, and the representation of the braid group
factors through the Hecke algebra.

Route: the source lists these relations without proof and quotes them from books, where the braid
relation comes from the universal R-matrix.  Departure: no universal R-matrix is used.  In the basis
of words the operators are exchanges of letters (`QuantumSchurWeyl.conj_adjacentOperator`), through
which the Hecke algebra acts (`QuantumSchurWeyl.wordHecke_T`); their relations are proved case by
case on the letters (`HeckeAlgebraB.TensorRep.gen_quadratic`, `HeckeAlgebraB.TensorRep.gen_braid`,
`HeckeAlgebraB.TensorRep.gen_comm`). -/
theorem jimboRMatrix_hecke_proved {k : Type*} [Field k] (q : kˣ)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) :
    (∀ i, IsUnit (TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N))) ∧
    (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val →
      TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N) =
        TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) ∧
    (∀ i j : Fin (n - 1), i.val + 1 = j.val →
      TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) =
        TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N)) ∧
    (∀ i,
      (TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) - (q : k) • 1) *
        (TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) +
          ((q⁻¹ : kˣ) : k) • 1) = 0) ∧
    (∃! ρ : HeckeAlgebraB k ((q : k) - ((q⁻¹ : kˣ) : k)) 1 n →ₐ[k]
        Module.End k (⨂[k]^n (Fin N → k)),
      ∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) ∧
    (∃ β : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup k (⨂[k]^n (Fin N → k)),
      ∀ i, (β (Braid.BraidGroup.σ i) : Module.End k (⨂[k]^n (Fin N → k))) =
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) ∧
    ∀ (ρ : HeckeAlgebraB k ((q : k) - ((q⁻¹ : kˣ) : k)) 1 n →ₐ[k]
        Module.End k (⨂[k]^n (Fin N → k)))
      (β : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup k (⨂[k]^n (Fin N → k))),
      (∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) →
      (∀ i, (β (Braid.BraidGroup.σ i) : Module.End k (⨂[k]^n (Fin N → k))) =
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) →
      ∀ b, (β b : Module.End k (⨂[k]^n (Fin N → k))) =
        ρ (@HeckeAlgebraB.braidHom _ _ ((q : k) - ((q⁻¹ : kˣ) : k)) 1 invertibleOne n b) := by
  let := invertibleOne (α := k)
  simp only [← heckeRep_T]
  refine ⟨fun i => (unitT _ 1 n i).isUnit.map (heckeRep q N n), fun i j hij => ?_,
    fun i j hij => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · simp only [← map_mul]
    rcases hij with h | h
    · rw [T_comm _ _ i j h]
    · rw [T_comm _ _ j i h]
  · simp only [← map_mul]
    rw [T_braid _ _ i j hij.symm]
  · have h0 : (T ((q : k) - ((q⁻¹ : kˣ) : k)) 1 i - (q : k) • 1) *
        (T ((q : k) - ((q⁻¹ : kˣ) : k)) 1 i + ((q⁻¹ : kˣ) : k) • 1) =
        (0 : HeckeAlgebraB k ((q : k) - ((q⁻¹ : kˣ) : k)) 1 n) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, T_mul_self,
        Algebra.algebraMap_eq_smul_one]
      match_scalars <;> simp
    have h1 := congrArg (heckeRep q N n) h0
    simpa only [map_mul, map_sub, map_add, map_smul, map_one, map_zero] using h1
  · exact ⟨heckeRep q N n, fun i => by rw [braidHom_σ_eq],
      fun ρ hρ => algHom_ext _ _ fun i => by simpa only [braidHom_σ_eq] using hρ i⟩
  · refine ⟨(Units.map (heckeRep q N n).toMonoidHom).comp (braidUnitHom _ 1 n), fun i => ?_⟩
    simp [braidUnitHom, Braid.BraidGroup.lift_σ, unitT]
  · intro ρ β hρ hβ b
    obtain rfl : ρ = heckeRep q N n :=
      algHom_ext _ _ fun i => by simpa only [braidHom_σ_eq] using hρ i
    have hb : β = (Units.map (heckeRep q N n).toMonoidHom).comp (braidUnitHom _ 1 n) := by
      refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
      rw [hβ]
      simp [braidUnitHom, Braid.BraidGroup.lift_σ, unitT]
    rw [hb]
    rfl

/-- The Hecke algebra and the quantum group commute on the tensor powers of the vector
representation.

Route: the source states it without proof; the usual reason is that the universal R-matrix exchanges
the coproduct and its opposite.  Departure: no universal R-matrix is used; in the basis of words the
algebra of the first action is the centraliser of the exchanges
(`QuantumSchurWeyl.mem_actionAlgebra_iff`), and these generate the image of the Hecke algebra
(`QuantumSchurWeyl.range_wordHecke`). -/
theorem hecke_gl_commute_proved (q : ℂˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (∃ ρ : HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n →ₐ[ℂ]
        Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)),
      (∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ∀ (x : Uq ℂ q (glLattice N)) h,
        Commute (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n x) (ρ h)) ∧
    ∀ i, Hopf.IsRepHom (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n)
      (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n)
      (TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) := by
  refine ⟨⟨heckeRep q N n, heckeRep_σ q, commute_heckeRep q hq⟩, fun i x => ?_⟩
  rw [← heckeRep_T]
  exact (commute_heckeRep q hq x _).eq.symm

/-- Jimbo's quantum double centraliser theorem.

Route: the source states it without proof. The formulas for the generators come from the iterated
coproduct (`Hopf.tensorPowerRep_eq_sum_right`). Departure: the classical duality, the case `q = 1`,
is not used. The image of `U_q(gl_N)` is shown to be the centraliser directly, as a monotone word
generates, under that image, all vectors symmetric within its blocks
(`QuantumSchurWeyl.mem_actionAlgebra_iff`); the other equality then follows from the semisimplicity
of the Hecke algebra and the density theorem (`QuantumSchurWeyl.mem_exchangeAlgebra_iff`). -/
theorem hecke_gl_double_centralizer_proved (q : ℂˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (∀ a : Fin N,
      Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n
          (Uq.K ℂ q (glLattice N) (Pi.single a 1)) =
        PiTensorProduct.map fun _ : Fin n =>
          glVectorRep q N (hq 2 two_pos) (Uq.K ℂ q (glLattice N) (Pi.single a 1))) ∧
    (∀ i : Fin (N - 1),
      Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n (Uq.E ℂ q (glLattice N) i) =
        ∑ m : Fin n, PiTensorProduct.map fun j : Fin n =>
          if j < m then LinearMap.id
          else if j = m then glVectorRep q N (hq 2 two_pos) (Uq.E ℂ q (glLattice N) i)
          else glVectorRep q N (hq 2 two_pos)
            (Uq.K ℂ q (glLattice N)
              (Pi.single (Fin.castLE (Nat.sub_le N 1) i) 1 -
                Pi.single (⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin N) 1))) ∧
    (∀ i : Fin (N - 1),
      Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n (Uq.F ℂ q (glLattice N) i) =
        ∑ m : Fin n, PiTensorProduct.map fun j : Fin n =>
          if j < m then glVectorRep q N (hq 2 two_pos)
            (Uq.K ℂ q (glLattice N)
              (-(Pi.single (Fin.castLE (Nat.sub_le N 1) i) 1 -
                Pi.single (⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin N) 1)))
          else if j = m then glVectorRep q N (hq 2 two_pos) (Uq.F ℂ q (glLattice N) i)
          else LinearMap.id) ∧
    (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range =
      Algebra.adjoin ℂ (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n ''
        (Set.range (fun a : Fin N => Uq.K ℂ q (glLattice N) (Pi.single a 1)) ∪
          Set.range (Uq.E ℂ q (glLattice N)) ∪ Set.range (Uq.F ℂ q (glLattice N)))) ∧
    ∃ ρ : HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n →ₐ[ℂ]
        Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)),
      (∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ρ.range = Algebra.adjoin ℂ (Set.range fun i : Fin (n - 1) =>
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ρ.range = Subalgebra.centralizer ℂ
        ((Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range :
          Set (Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)))) ∧
      (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range =
        Subalgebra.centralizer ℂ (ρ.range : Set (Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)))) := by
  refine ⟨fun a => Hopf.tensorPowerRep_eq_map _ (comul_counit_K q _).1 (comul_counit_K q _).2,
    fun i => Hopf.tensorPowerRep_eq_sum_right _ (comul_counit_EF q i).1.1 (comul_counit_EF q i).1.2,
    fun i => Hopf.tensorPowerRep_eq_sum_left _ (comul_counit_EF q i).2.1 (comul_counit_EF q i).2.2
      (comul_counit_K q _).1 (comul_counit_K q _).2,
    range_tensorPowerRep q _, heckeRep q N n, heckeRep_σ q, ?_, ?_, ?_⟩
  · rw [← Algebra.map_top, ← adjoin_range_T, AlgHom.map_adjoin, ← Set.range_comp]
    congr 2
    exact funext (heckeRep_T q)
  · ext x
    rw [mem_range_heckeRep_iff, mem_exchangeAlgebra_iff q.ne_zero (root_coe q hq),
      Subalgebra.mem_centralizer_iff]
    constructor
    · intro h g hg
      apply (toWords ℂ N n).injective
      rw [map_mul, map_mul]
      exact (h _ ((mem_range_iff q hq g).1 hg)).symm
    · intro h y hy
      obtain ⟨g, rfl⟩ := (toWords ℂ N n).surjective y
      rw [← map_mul, ← map_mul, h g ((mem_range_iff q hq g).2 hy)]
  · ext x
    rw [mem_range_iff, mem_actionAlgebra_iff q.ne_zero (root_coe q hq),
      Subalgebra.mem_centralizer_iff]
    constructor
    · intro h g hg
      apply (toWords ℂ N n).injective
      rw [map_mul, map_mul]
      exact (h _ ((mem_range_heckeRep_iff q g).1 hg)).symm
    · intro h y hy
      obtain ⟨g, rfl⟩ := (toWords ℂ N n).surjective y
      rw [← map_mul, ← map_mul, h g ((mem_range_heckeRep_iff q g).2 hy)]

end QuantumGroup
