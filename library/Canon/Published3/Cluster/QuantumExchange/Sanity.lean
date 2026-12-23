/-
Tests of exchanges of toric frames and of the mutation of quantum seeds.
-/
import Canon.Lemmas.Links3.Cluster.QuantumExchange
import Canon.Lemmas.Links3.Cluster.RationalSeed
import Canon.Published3.Cluster.QuantumExchange

/-!
# Tests for exchanges of toric frames

* The mutation of a quantum seed consists of the mutated exchange matrix, the mutated form and the
  mutated frame, for both signs.  So does the mutation of a pair of a toric frame and an exchange
  matrix.
* For every exchange of a toric frame, the mutated frame is a toric frame with the mutated form; it
  has the exchange binomial and the other old variables as its variables, and it does not depend on
  the sign.
* An exchange on three indices with its matrices; no exchange exists for the form zero.
-/

noncomputable section

open Matrix

namespace Published3

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

namespace QuantumSeed

/-- The mutation of a quantum seed: the exchange matrix, the form and the toric frame of the
mutated seed. -/
theorem isMutation_iff (S S' : Cluster.QuantumSeed v F ex) (i : ex) (ε : ℤˣ) : S.IsMutation i S' ↔
    S'.B = Cluster.matrixMutation (fun j : ex => (j : ι)) S.B i ∧
      S'.Λ = (exchange S i).mutatedForm ε ∧ S'.M = (exchange S i).mutatedFrame ε v S.M := by
  rw [mutatedForm_exchange, mutatedFrame_exchange]
  constructor
  · intro h
    obtain rfl := h.eq_mutate
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hB, hΛ, hM⟩
    rw [Cluster.QuantumSeed.ext (y := S.mutate i) hB hΛ hM]
    exact S.isMutation_mutate i

/-- The quantum exchange relation: the new variable of the mutated seed is the exchange binomial. -/
theorem M_single_eq_binomial (S S' : Cluster.QuantumSeed v F ex) (i : ex)
    (h : S.IsMutation i S') : S'.M (Pi.single (i : ι) 1) = (exchange S i).binomial S.M :=
  h.2.2.2

/-- The exchange of the mutated seed at the same index gives the form and the frame back. -/
theorem mutatedFrame_mutatedFrame (S S' : Cluster.QuantumSeed v F ex) (i : ex) (ε : ℤˣ)
    (h : S.IsMutation i S') : (exchange S' i).mutatedForm ε = S.Λ ∧
      (exchange S' i).mutatedFrame ε v S'.M = S.M :=
  have h' := (isMutation_iff S' S i ε).1 h.symm
  ⟨h'.2.1.symm, h'.2.2.symm⟩

end QuantumSeed

namespace QuantumExchange

/-- For a pair of a toric frame and an exchange matrix, the column of an exchangeable index is an
exchange for the opposite of the form, and the frame of the mutated pair is the mutated frame. -/
theorem exists_mutatedFrame_eq_mutationFrame {L : Type*} [AddCommGroup L] [UniqueSums L]
    {ω : L →+ L →+ ℤ} (S : Cluster.ToricSeed.Labelling ω ι) (i : S.ex) :
    ∃ e : QuantumExchange (-S.frameMatrix) (i : ι), (∀ j, e.column j = S.B j i) ∧
      ∀ ε, e.mutatedFrame ε Cluster.ToricSeed.qHalf S.M = S.mutationFrame i ε := by
  have key (j : ι) : (-S.frameMatrix *ᵥ fun j => S.B j i) j = if j = i then S.d i else 0 := by
    rw [← single_one_dotProduct j (-S.frameMatrix *ᵥ _), neg_mulVec, dotProduct_neg,
      S.dotProduct_col]
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, Ne.symm hj]
  let e : QuantumExchange (-S.frameMatrix) (i : ι) := {
    column := fun j => S.B j i
    compatible := ⟨fun j l => congrArg Neg.neg (S.frameMatrix_skew j l), Unique.forall_iff.2
      ⟨((key i).trans (if_pos rfl)).trans_gt (S.d_pos i), fun j hj => (key j).trans (if_neg hj)⟩⟩ }
  refine ⟨e, fun _ => rfl, fun ε => ?_⟩
  have h (c : ι → ℤ) : e.frameSum ε Cluster.ToricSeed.qHalf S.M c = S.mutationSum i ε c := by
    rw [frameSum, key, if_pos rfl]
    rfl
  ext c
  rw [mutatedFrame, h, h]
  rfl

variable {i : ι}

/-- The mutated frame of a toric frame is a toric frame, the frame of a quantum seed, and its form
is the mutated form. -/
theorem exists_seed (T : Cluster.QuantumSeed v F ex) (e : QuantumExchange T.Λ i) :
    ∃ S : Cluster.QuantumSeed v F ({i} : Finset ι), ∀ ε,
      S.Λ = e.mutatedForm ε ∧ S.M = e.mutatedFrame ε v T.M :=
  let S := e.seed T.M_mul T.M_linearIndependent T.M_fractions
  let i' : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self i⟩
  ⟨S.mutate i', fun ε => ⟨(QuantumSeed.mutatedForm_exchange S i' ε).symm,
    (QuantumSeed.mutatedFrame_exchange S i' ε).symm⟩⟩

/-- The variables of the mutated frame: the one at `i` is the exchange binomial, and the others
are the old ones. -/
theorem mutatedFrame_single (T : Cluster.QuantumSeed v F ex) (e : QuantumExchange T.Λ i) (ε : ℤˣ)
    (j : ι) : e.mutatedFrame ε v T.M (Pi.single j 1) =
      if j = i then e.binomial T.M else T.M (Pi.single j 1) := by
  rw [e.mutatedFrame_eq T.M_mul T.M_linearIndependent T.M_fractions]
  by_cases hj : j = i
  · subst hj
    have h0 : Function.update (Pi.single j 1 : ι → ℤ) j 0 = 0 := by
      funext l
      by_cases hl : l = j <;> simp [hl]
    simp [h0, T.M_zero]
  · have h0 : Function.update (Pi.single j 1 : ι → ℤ) i 0 = Pi.single j 1 := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp [Ne.symm hj]
      · simp [hl]
    simp [h0, hj, Ne.symm hj]

/-- The mutated form and the mutated frame do not depend on the sign. -/
theorem mutated_eq_of_sign (T : Cluster.QuantumSeed v F ex) (e : QuantumExchange T.Λ i)
    (ε ε' : ℤˣ) : e.mutatedForm ε = e.mutatedForm ε' ∧
      e.mutatedFrame ε v T.M = e.mutatedFrame ε' v T.M :=
  let ⟨_, h⟩ := e.exists_seed T
  ⟨(h ε).1.symm.trans (h ε').1, (h ε).2.symm.trans (h ε').2⟩

/-- The mutated frame multiplies by the rule of the quantum torus of the mutated form. -/
theorem mutatedFrame_mul (T : Cluster.QuantumSeed v F ex) (e : QuantumExchange T.Λ i) (ε : ℤˣ)
    (α β : ι → ℤ) : e.mutatedFrame ε v T.M α * e.mutatedFrame ε v T.M β =
      v ^ (α ⬝ᵥ e.mutatedForm ε *ᵥ β) • e.mutatedFrame ε v T.M (α + β) := by
  obtain ⟨S, hS⟩ := e.exists_seed T
  rw [← (hS ε).1, ← (hS ε).2, S.M_mul]

/-! ### Examples -/

/-- An exchange at the first of three indices, and the matrices of its mutation. -/
theorem exists_exchange_three :
    ∃ e : QuantumExchange !![0, 1, 0; -1, 0, 0; 0, 0, 0] (0 : Fin 3), e.column = ![0, 1, -1] ∧
      e.exponentMatrix 1 = !![-1, 0, 0; 0, 1, 0; 1, 0, 1] ∧
        e.exponentMatrix (-1) = !![-1, 0, 0; 1, 1, 0; 0, 0, 1] ∧
          e.mutatedForm 1 = !![0, -1, 0; 1, 0, 0; 0, 0, 0] :=
  ⟨⟨![0, 1, -1], fun i j => by fin_cases i <;> fin_cases j <;> rfl,
    Unique.forall_iff.2 ⟨by decide, by decide⟩⟩, rfl, by decide, by decide, by decide⟩

omit [DecidableEq ι] in
/-- A form that vanishes has no exchange. -/
theorem isEmpty_exchange_zero (i : ι) : IsEmpty (QuantumExchange (0 : Matrix ι ι ℤ) i) :=
  ⟨fun e => by
    have h := (e.compatible.2 ⟨i, Finset.mem_singleton_self i⟩).1
    simp [QuantumSeed.compatDiagonal] at h⟩

/-- A quantum seed with one exchangeable and one frozen index: the new variable is
`M (-1, 1) + M (-1, 0)`, so its product with the old one is `v M (0, 1) + 1`, for `v = 2`. -/
theorem mul_mutatedFrame_seed (ε : ℤˣ) :
    RationalSeed.seed.M (Pi.single 0 1) *
      (QuantumSeed.exchange RationalSeed.seed ⟨0, Finset.mem_singleton_self 0⟩).mutatedFrame ε
        Cluster.LaurentFrame.two RationalSeed.seed.M (Pi.single 0 1) =
      Cluster.LaurentFrame.two • RationalSeed.seed.M (Pi.single 1 1) + 1 := by
  have h1 : ((QuantumSeed.exchange RationalSeed.seed ⟨0, Finset.mem_singleton_self 0⟩).column⁺ -
      Pi.single 0 1 : Fin 2 → ℤ) = ![-1, 1] := by decide
  have h2 : ((QuantumSeed.exchange RationalSeed.seed ⟨0, Finset.mem_singleton_self 0⟩).column⁻ -
      Pi.single 0 1 : Fin 2 → ℤ) = ![-1, 0] := by decide
  have h3 : (Pi.single 0 1 : Fin 2 → ℤ) ⬝ᵥ RationalSeed.seed.Λ *ᵥ ![-1, 1] = 1 := by decide
  have h4 : (Pi.single 0 1 : Fin 2 → ℤ) ⬝ᵥ RationalSeed.seed.Λ *ᵥ ![-1, 0] = 0 := by decide
  have h5 : (Pi.single 0 1 + ![-1, 1] : Fin 2 → ℤ) = Pi.single 1 1 := by decide
  have h6 : (Pi.single 0 1 + ![-1, 0] : Fin 2 → ℤ) = 0 := by decide
  rw [mutatedFrame_single, if_pos rfl, binomial, h1, h2, mul_add, RationalSeed.seed.M_mul,
    RationalSeed.seed.M_mul, h3, h4, h5, h6, zpow_one, zpow_zero, one_smul,
    RationalSeed.seed.M_zero]

end QuantumExchange

end Published3

end
