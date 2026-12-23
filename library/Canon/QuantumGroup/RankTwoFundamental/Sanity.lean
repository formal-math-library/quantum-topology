/-
Tests of the fundamental modules of `U_q(sp_4)` and of the seven-dimensional module of `U_q(g_2)`.
-/
import Canon.QuantumGroup.RankTwoFundamental
import Canon.QuantumGroup.GenericParameterFact
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators
import Canon.Lemmas.Skein.Spider.B2.Basis
import Canon.Lemmas.Skein.Spider.B2.Encode
import Canon.Lemmas.Skein.Spider.G2.Fullness
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Tests of the fundamental modules of rank two

* The dimensions are `4`, `5` and `7`, so the two modules of `U_q(sp_4)` are different.
* Each module has a highest weight vector, killed by both raising operators, on which the torus
  acts by the fundamental weight: `(q, 1)` for the short root, `(1, q ^ 2)` for the long root of
  `B₂` and `(q, 1)` for the short root of `G₂`; the other weights are those of the source.
* An arrow through the zero weight carries `[2]`.
* Each module is irreducible: the only non-zero invariant subspace is the whole space.
* Each module is self-dual: it carries a non-degenerate invariant bilinear form, that is one
  for which the adjoint of the action is the antipode.
* The spaces of maps that the spiders' generators span have their classical dimensions: one
  for `V₁ ⊗ V₁ → V₂` and for the invariants of `V₁ ⊗ V₁ ⊗ V₂` in `B₂`, and one for the
  invariants of `V ⊗ V` and of `V ⊗ V ⊗ V` in `G₂`.
* The field of rational functions with the variable as parameter is an instance.
-/

namespace QuantumGroup

namespace RankTwoSanity

open Matrix

/-- A non-zero subspace stable under a ladder of operators that lower, and one that raises, the
index of a basis is the whole space. -/
theorem eq_top_of_ladder {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (Fin (n + 1) → K)) (hW : W ≠ ⊥)
    (up down : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hup : ∀ (j : Fin n) (a b : Fin (n + 1)),
      up j a b ≠ 0 → (a : ℕ) < b)
    (hup' : ∀ j : Fin n, up j j.castSucc j.succ ≠ 0)
    (hdown : ∀ j : Fin n, ∃ c : K, c ≠ 0 ∧
      (down j).mulVec (Pi.single j.castSucc 1) = c • (Pi.single j.succ 1 : Fin (n + 1) → K))
    (hsu : ∀ (j : Fin n), ∀ v ∈ W, (up j).mulVec v ∈ W)
    (hsd : ∀ (j : Fin n), ∀ v ∈ W, (down j).mulVec v ∈ W) : W = ⊤ := by
  classical
  have key : ∀ (t : ℕ) (v : Fin (n + 1) → K), v ∈ W → (∀ a : Fin (n + 1), t < (a : ℕ) → v a = 0) →
      v ≠ 0 →
      Pi.single (0 : Fin (n + 1)) (1 : K) ∈ W := by
    intro t
    induction t with
    | zero =>
      intro v hv hs hne
      have h0 : v 0 ≠ 0 := fun h => hne (funext fun a => by
        rcases Nat.eq_zero_or_pos (a : ℕ) with ha | ha
        · rw [show a = 0 from Fin.ext ha]; exact h
        · exact hs a ha)
      have hv0 : v = v 0 • Pi.single (0 : Fin (n + 1)) (1 : K) := funext fun a => by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        · simp [ha, hs a (Nat.pos_of_ne_zero fun h => ha (Fin.ext h))]
      rw [hv0] at hv
      simpa [smul_smul, h0] using W.smul_mem (v 0)⁻¹ hv
    | succ t ih =>
      intro v hv hs hne
      by_cases ht : t < n
      · let j : Fin n := ⟨t, ht⟩
        by_cases hj : v j.succ = 0
        · refine ih v hv (fun a ha => ?_) hne
          rcases Nat.lt_or_ge (t + 1) a with h | h
          · exact hs a h
          · rw [show a = j.succ from Fin.ext (by simp [j]; omega)]; exact hj
        · refine ih _ (hsu j v hv) (fun a ha => ?_) fun h => ?_
          · show ∑ b, up j a b * v b = 0
            refine Finset.sum_eq_zero fun b _ => ?_
            by_contra hb
            obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hb
            have := hup j a b h1
            exact h2 (hs b (by omega))
          · have := congrFun h j.castSucc
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j.succ] at this
            · exact mul_ne_zero (hup' j) hj this
            · intro b _ hb
              by_contra hne'
              obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne'
              have := hup j _ b h1
              refine h2 (hs b ?_)
              rcases Nat.lt_or_ge (t + 1) b with h' | h'
              · exact h'
              · exact absurd (Fin.ext (by simp [j] at this ⊢; omega)) hb
            · simp
      · refine ih v hv (fun a ha => ?_) hne
        have := a.isLt
        omega
  obtain ⟨v, hv, hne⟩ := W.ne_bot_iff.1 hW
  have h0 := key n v hv (fun a ha => by have := a.isLt; omega) hne
  have hall : ∀ a : Fin (n + 1), Pi.single a (1 : K) ∈ W := by
    intro a
    induction a using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      obtain ⟨c, hc, hc'⟩ := hdown j
      have := hsd j _ ih
      rw [hc'] at this
      simpa [smul_smul, hc] using W.smul_mem c⁻¹ this
  refine eq_top_iff.2 fun x _ => ?_
  rw [pi_eq_sum_univ' x]
  exact W.sum_mem fun a _ => W.smul_mem _ (hall a)

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

include hq in
/-- The quantum integer `[2]` does not vanish. -/
theorem qInt_two_ne_zero : qInt q 2 ≠ 0 := by
  rw [qInt_two_eq]
  intro h
  refine hq.out 4 (by omega) (Units.ext ?_)
  have h1 : (q : K) ^ 2 = -1 := by
    have := congrArg (fun x => (q : K) * x) h
    simp only [mul_zero, mul_add, Units.mul_inv] at this
    linear_combination this
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  linear_combination ((q : K) ^ 2 - 1) * h1

/-- The action of `E i` on `V₁`. -/
theorem b2V₁_E_apply (i : Fin 2) (v : Fin 4 → K) :
    (B2Fundamental.V₁ q).ρ (Uq.E K q _ i) v = (B2Spin.E i).mulVec v := by
  change (B2Spin.rep q _ (Uq.E K q _ i)).mulVec v = _
  rw [B2Spin.rep_E]

/-- The action of `F i` on `V₁`. -/
theorem b2V₁_F_apply (i : Fin 2) (v : Fin 4 → K) :
    (B2Fundamental.V₁ q).ρ (Uq.F K q _ i) v = (B2Spin.F i).mulVec v := by
  change (B2Spin.rep q _ (Uq.F K q _ i)).mulVec v = _
  rw [B2Spin.rep_F]

/-- The action of `K i` on `V₁`. -/
theorem b2V₁_K_apply (i : Fin 2) (v : Fin 4 → K) :
    (B2Fundamental.V₁ q).ρ (Uq.K K q _ (Finsupp.single i 1)) v = (B2Spin.K q i).mulVec v := by
  change (B2Spin.rep q _ (Uq.K K q _ (Finsupp.single i 1))).mulVec v = _
  rw [B2Spin.rep_K]

/-- The action of `E i` on `V₂`. -/
theorem b2V₂_E_apply (i : Fin 2) (v : Fin 5 → K) :
    (B2Fundamental.V₂ q).ρ (Uq.E K q _ i) v = (B2Fundamental.e q i).mulVec v := by
  change (B2Fundamental.rep q (Uq.E K q _ i)).mulVec v = _
  rw [B2Fundamental.rep, weightRep]
  exact congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i)

/-- The action of `F i` on `V₂`. -/
theorem b2V₂_F_apply (i : Fin 2) (v : Fin 5 → K) :
    (B2Fundamental.V₂ q).ρ (Uq.F K q _ i) v = (B2Fundamental.f q i).mulVec v := by
  change (B2Fundamental.rep q (Uq.F K q _ i)).mulVec v = _
  rw [B2Fundamental.rep, weightRep]
  exact congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i)

/-- The action of `K i` on `V₂`. -/
theorem b2V₂_K_apply (i : Fin 2) (v : Fin 5 → K) :
    (B2Fundamental.V₂ q).ρ (Uq.K K q _ (Finsupp.single i 1)) v =
      (weightTorus CartanDatum.typeB2 q B2Fundamental.weight i).mulVec v := by
  change (B2Fundamental.rep q (Uq.K K q _ (Finsupp.single i 1))).mulVec v = _
  rw [B2Fundamental.rep, weightRep]
  exact congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i)

/-- The action of `E i` on `V`. -/
theorem g2V_E_apply (i : Fin 2) (v : Fin 7 → K) :
    (G2Fundamental.V q).ρ (Uq.E K q _ i) v = (G2Fundamental.e q i).mulVec v := by
  change (G2Fundamental.rep q (Uq.E K q _ i)).mulVec v = _
  rw [G2Fundamental.rep, weightRep]
  exact congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i)

/-- The action of `F i` on `V`. -/
theorem g2V_F_apply (i : Fin 2) (v : Fin 7 → K) :
    (G2Fundamental.V q).ρ (Uq.F K q _ i) v = (G2Fundamental.f q i).mulVec v := by
  change (G2Fundamental.rep q (Uq.F K q _ i)).mulVec v = _
  rw [G2Fundamental.rep, weightRep]
  exact congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i)

/-- The action of `K i` on `V`. -/
theorem g2V_K_apply (i : Fin 2) (v : Fin 7 → K) :
    (G2Fundamental.V q).ρ (Uq.K K q _ (Finsupp.single i 1)) v =
      (weightTorus CartanDatum.typeG2 q G2Fundamental.weight i).mulVec v := by
  change (G2Fundamental.rep q (Uq.K K q _ (Finsupp.single i 1))).mulVec v = _
  rw [G2Fundamental.rep, weightRep]
  exact congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i)

/-- `V₁` has dimension `4`. -/
theorem finrank_b2V₁ : Module.finrank K (B2Fundamental.V₁ q).V = 4 :=
  Module.finrank_fin_fun K

/-- `V₂` has dimension `5`. -/
theorem finrank_b2V₂ : Module.finrank K (B2Fundamental.V₂ q).V = 5 :=
  Module.finrank_fin_fun K

/-- The module of `U_q(g_2)` has dimension `7`. -/
theorem finrank_g2V : Module.finrank K (G2Fundamental.V q).V = 7 :=
  Module.finrank_fin_fun K

/-- The two fundamental modules of `U_q(sp_4)` are not isomorphic. -/
theorem isEmpty_b2V₁_linearEquiv_b2V₂ :
    IsEmpty ((B2Fundamental.V₁ q).V ≃ₗ[K] (B2Fundamental.V₂ q).V) :=
  ⟨fun e => by
    have := e.finrank_eq
    rw [finrank_b2V₁, finrank_b2V₂] at this
    omega⟩

/-- A highest weight vector of weight `z`, in fundamental weights: a non-zero vector that both
raising operators kill and on which `K i` is the scalar `(q ^ d i) ^ z i`. -/
def HasHighestWeight (C : CartanDatum (Fin 2))
    (M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice C))) (z : Fin 2 → ℤ) : Prop :=
  ∃ v : M.V, v ≠ 0 ∧ ∀ i, M.ρ (Uq.E K q _ i) v = 0 ∧
    M.ρ (Uq.K K q _ (Finsupp.single i 1)) v = (((q ^ C.d i) ^ z i : Kˣ) : K) • v

/-- `V₁` has highest weight `![1, 0]` in fundamental weights. -/
theorem hasHighestWeight_b2V₁ :
    HasHighestWeight q CartanDatum.typeB2 (B2Fundamental.V₁ q) ![1, 0] := by
  refine ⟨(Pi.single 0 1 : Fin 4 → K), ?_, fun i => ⟨?_, ?_⟩⟩
  · exact fun h => one_ne_zero (α := K)
      ((Pi.single_eq_same (M := fun _ : Fin 4 => K) 0 1).symm.trans (congrFun h (0 : Fin 4)))
  · rw [b2V₁_E_apply]
    show _ = (0 : Fin 4 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [B2Spin.E]
  · rw [b2V₁_K_apply]
    show _ = (_ : K) • (Pi.single 0 1 : Fin 4 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [B2Spin.K, CartanDatum.typeB2]

/-- `V₂` has highest weight `![0, 1]` in fundamental weights. -/
theorem hasHighestWeight_b2V₂ :
    HasHighestWeight q CartanDatum.typeB2 (B2Fundamental.V₂ q) ![0, 1] := by
  refine ⟨(Pi.single 0 1 : Fin 5 → K), ?_, fun i => ⟨?_, ?_⟩⟩
  · exact fun h => one_ne_zero (α := K)
      ((Pi.single_eq_same (M := fun _ : Fin 5 => K) 0 1).symm.trans (congrFun h (0 : Fin 5)))
  · rw [b2V₂_E_apply]
    show _ = (0 : Fin 5 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [B2Fundamental.e]
  · rw [b2V₂_K_apply]
    show _ = (_ : K) • (Pi.single 0 1 : Fin 5 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [weightTorus, B2Fundamental.weight, CartanDatum.typeB2]

/-- `V` has highest weight `![1, 0]` in fundamental weights. -/
theorem hasHighestWeight_g2V :
    HasHighestWeight q CartanDatum.typeG2 (G2Fundamental.V q) ![1, 0] := by
  refine ⟨(Pi.single 0 1 : Fin 7 → K), ?_, fun i => ⟨?_, ?_⟩⟩
  · exact fun h => one_ne_zero (α := K)
      ((Pi.single_eq_same (M := fun _ : Fin 7 => K) 0 1).symm.trans (congrFun h (0 : Fin 7)))
  · rw [g2V_E_apply]
    show _ = (0 : Fin 7 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [G2Fundamental.e]
  · rw [g2V_K_apply]
    show _ = (_ : K) • (Pi.single 0 1 : Fin 7 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [weightTorus, G2Fundamental.weight, CartanDatum.typeG2]

/-- `V₁` is irreducible. -/
theorem eq_top_of_invariant_b2V₁ (W : Submodule K (B2Fundamental.V₁ q).V) (hW : W ≠ ⊥)
    (h : ∀ a, ∀ v ∈ W, (B2Fundamental.V₁ q).ρ a v ∈ W) : W = ⊤ := by
  refine eq_top_of_ladder (n := 3) (K := K) W hW
    (fun j => B2Spin.E (![0, 1, 0] j)) (fun j => B2Spin.F (![0, 1, 0] j)) ?_ ?_ ?_ ?_ ?_
  · intro j a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [B2Spin.E]
  · intro j
    fin_cases j <;> simp [B2Spin.E]
  · intro j
    refine ⟨(fun _ => 1 : Fin 3 → K) j, ?_, ?_⟩
    · fin_cases j <;> simp
    · funext a
      fin_cases j <;> fin_cases a <;> simp [B2Spin.F]
  · intro j v hv
    have := h (Uq.E K q _ (![0, 1, 0] j)) v hv
    rw [b2V₁_E_apply] at this
    exact this
  · intro j v hv
    have := h (Uq.F K q _ (![0, 1, 0] j)) v hv
    rw [b2V₁_F_apply] at this
    exact this

/-- `V₂` is irreducible. -/
theorem eq_top_of_invariant_b2V₂ (W : Submodule K (B2Fundamental.V₂ q).V) (hW : W ≠ ⊥)
    (h : ∀ a, ∀ v ∈ W, (B2Fundamental.V₂ q).ρ a v ∈ W) : W = ⊤ := by
  refine eq_top_of_ladder (n := 4) (K := K) W hW
    (fun j => B2Fundamental.e q (![1, 0, 0, 1] j))
    (fun j => B2Fundamental.f q (![1, 0, 0, 1] j)) ?_ ?_ ?_ ?_ ?_
  · intro j a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [B2Fundamental.e]
  · intro j
    fin_cases j <;> simp [B2Fundamental.e, qInt_two_ne_zero]
  · intro j
    refine ⟨(![1, 1, qInt q 2, 1] : Fin 4 → K) j, ?_, ?_⟩
    · fin_cases j <;> simp [qInt_two_ne_zero]
    · funext a
      fin_cases j <;> fin_cases a <;> simp [B2Fundamental.f]
  · intro j v hv
    have := h (Uq.E K q _ (![1, 0, 0, 1] j)) v hv
    rw [b2V₂_E_apply] at this
    exact this
  · intro j v hv
    have := h (Uq.F K q _ (![1, 0, 0, 1] j)) v hv
    rw [b2V₂_F_apply] at this
    exact this

/-- `V` is irreducible. -/
theorem eq_top_of_invariant_g2V (W : Submodule K (G2Fundamental.V q).V) (hW : W ≠ ⊥)
    (h : ∀ a, ∀ v ∈ W, (G2Fundamental.V q).ρ a v ∈ W) : W = ⊤ := by
  refine eq_top_of_ladder (n := 6) (K := K) W hW
    (fun j => G2Fundamental.e q (![0, 1, 0, 0, 1, 0] j))
    (fun j => G2Fundamental.f q (![0, 1, 0, 0, 1, 0] j)) ?_ ?_ ?_ ?_ ?_
  · intro j a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [G2Fundamental.e]
  · intro j
    fin_cases j <;> simp [G2Fundamental.e, qInt_two_ne_zero]
  · intro j
    refine ⟨(![1, 1, 1, qInt q 2, 1, 1] : Fin 6 → K) j, ?_, ?_⟩
    · fin_cases j <;> simp [qInt_two_ne_zero]
    · funext a
      fin_cases j <;> fin_cases a <;> simp [G2Fundamental.f]
  · intro j v hv
    have := h (Uq.E K q _ (![0, 1, 0, 0, 1, 0] j)) v hv
    rw [g2V_E_apply] at this
    exact this
  · intro j v hv
    have := h (Uq.F K q _ (![0, 1, 0, 0, 1, 0] j)) v hv
    rw [g2V_F_apply] at this
    exact this

/-- The weights of `V₂` are those of the vector of `so₅`: `K 0` has the eigenvalues
`1, q ^ 2, 1, q ^ (-2), 1` on the basis. -/
theorem b2V₂_K_zero_diag (a : Fin 5) :
    (B2Fundamental.V₂ q).ρ (Uq.K K q _ (Finsupp.single 0 1)) (Pi.single a 1 : Fin 5 → K) =
      ((q ^ (![0, 2, 0, -2, 0] a : ℤ) : Kˣ) : K) • (Pi.single a 1 : Fin 5 → K) := by
  rw [b2V₂_K_apply]
  funext b
  fin_cases a <;> fin_cases b <;> simp [weightTorus, B2Fundamental.weight, CartanDatum.typeB2]

/-- The arrows through the zero weight of `V₂` carry `[2]` in all: `F 0` twice takes the weight
`2 ω₁ - ω₂` to `[2]` times its negative. -/
theorem b2V₂_F_zero_twice :
    (B2Fundamental.V₂ q).ρ (Uq.F K q _ 0) ((B2Fundamental.V₂ q).ρ (Uq.F K q _ 0)
        (Pi.single 1 1 : Fin 5 → K)) = qInt q 2 • (Pi.single 3 1 : Fin 5 → K) := by
  rw [b2V₂_F_apply, b2V₂_F_apply]
  funext a
  fin_cases a <;> simp [B2Fundamental.f, Matrix.mulVec, dotProduct,
    Matrix.single_apply, Fin.sum_univ_succ]

/-- The zero weight vector of the module of `U_q(g_2)` is carried by `F 0 ∘ E 0` to `[2]` times
itself, while `F 1 ∘ E 1` kills it. -/
theorem g2V_zero_weight :
    (G2Fundamental.V q).ρ (Uq.F K q _ 0) ((G2Fundamental.V q).ρ (Uq.E K q _ 0)
        (Pi.single 3 1 : Fin 7 → K)) = qInt q 2 • (Pi.single 3 1 : Fin 7 → K) ∧
      (G2Fundamental.V q).ρ (Uq.F K q _ 1) ((G2Fundamental.V q).ρ (Uq.E K q _ 1)
        (Pi.single 3 1 : Fin 7 → K)) = (0 : Fin 7 → K) := by
  rw [g2V_E_apply, g2V_F_apply, g2V_E_apply, g2V_F_apply]
  constructor <;> funext a <;> fin_cases a <;>
    simp [G2Fundamental.e, G2Fundamental.f, Matrix.mulVec, dotProduct, Matrix.single_apply,
      Fin.sum_univ_succ]

omit hq in
/-- An identity `(φ a)ᵀ J = J φ (S a)` on the generators holds on the whole quantum group. -/
theorem transpose_mul_eq_of_generators {n : ℕ} {C : CartanDatum (Fin 2)}
    (φ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin n) (Fin n) K)
    (J : Matrix (Fin n) (Fin n) K)
    (hE : ∀ i, (φ (Uq.E K q _ i))ᵀ * J * φ (Uq.K K q _ (Finsupp.single i 1)) =
      -(J * φ (Uq.E K q _ i)))
    (hF : ∀ i, (φ (Uq.F K q _ i))ᵀ * J =
      -(J * φ (Uq.K K q _ (Finsupp.single i 1)) * φ (Uq.F K q _ i)))
    (hK : ∀ i, (φ (Uq.K K q _ (Finsupp.single i 1)))ᵀ * J *
      φ (Uq.K K q _ (Finsupp.single i 1)) = J)
    (a : Uq K q (RootDatum.rootLattice C)) :
    (φ a)ᵀ * J = J * φ (HopfAlgebra.antipode K a) := by
  let R := RootDatum.rootLattice C
  obtain ⟨hS, hS'⟩ := (Uq.uniqueHopfAlgebra K q R).default.2.2
  have hEv : ∀ i, HopfAlgebra.antipode K (Uq.E K q R i) =
      -(Uq.E K q R i * Uq.K K q R (-R.root i)) := fun i => (hS' i).2.2.2.2.1
  have hFv : ∀ i, HopfAlgebra.antipode K (Uq.F K q R i) =
      -(Uq.K K q R (R.root i) * Uq.F K q R i) := fun i => (hS' i).2.2.2.2.2
  have hKv : ∀ μ, HopfAlgebra.antipode K (Uq.K K q R μ) = Uq.K K q R (-μ) :=
    fun μ => (hS μ).2.2
  have hroot : ∀ i, R.root i = Finsupp.single i 1 := fun i => rfl
  have hinv : ∀ μ, φ (Uq.K K q R μ) * φ (Uq.K K q R (-μ)) = 1 := fun μ => by
    rw [← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one]
  have hinv' : ∀ μ, φ (Uq.K K q R (-μ)) * φ (Uq.K K q R μ) = 1 := fun μ => by
    rw [← map_mul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, map_one]
  have hKn : ∀ i, (φ (Uq.K K q R (-Finsupp.single i 1)))ᵀ * J =
      J * φ (Uq.K K q R (Finsupp.single i 1)) := fun i => by
    conv_lhs => rw [← hK i]
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, hinv, Matrix.transpose_one, one_mul]
  have hKp : ∀ i, (φ (Uq.K K q R (Finsupp.single i 1)))ᵀ * J =
      J * φ (Uq.K K q R (-Finsupp.single i 1)) := fun i => by
    conv_rhs => rw [← hK i]
    rw [mul_assoc, hinv, mul_one]
  have ha : a ∈ (⊤ : Subalgebra K (Uq K q R)) := trivial
  rw [← Uq.adjoin_rootLattice_generators] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rw [hEv, map_neg, map_mul, hroot, mul_neg, ← mul_assoc, ← neg_mul, ← hE i, mul_assoc,
        hinv, mul_one]
    · rw [hFv, map_neg, map_mul, hroot, mul_neg, ← mul_assoc]
      exact hF i
    · rw [hKv]
      exact hKp i
    · rw [hKv, neg_neg]
      exact hKn i
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, HopfAlgebra.antipode_one, map_smul,
      map_one, Matrix.transpose_smul, Matrix.transpose_one, Algebra.smul_mul_assoc, one_mul,
      Algebra.mul_smul_comm, mul_one]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, Matrix.transpose_add, add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, Matrix.transpose_mul, mul_assoc, hx, ← mul_assoc, hy, mul_assoc, ← map_mul,
      ← HopfAlgebra.antipode_mul_antidistrib]

/-- The form that pairs the basis vector `a` with the opposite one, with the value `c a`. -/
def oppositeForm {n : ℕ} (c : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if b = a.rev then c a else 0

omit hq in
/-- Multiplying by the form on the right reverses the columns. -/
theorem mul_oppositeForm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : Fin n → K)
    (a b : Fin n) : (A * oppositeForm c) a b = A a b.rev * c b.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b.rev]
  · simp [oppositeForm]
  · intro j _ hj
    have : b ≠ j.rev := fun h => hj (by rw [h, Fin.rev_rev])
    simp [oppositeForm, this]
  · simp

omit hq in
/-- Multiplying by the form on the left reverses the rows. -/
theorem oppositeForm_mul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : Fin n → K)
    (a b : Fin n) : (oppositeForm c * A) a b = c a * A a.rev b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a.rev]
  · simp [oppositeForm]
  · intro j _ hj
    simp [oppositeForm, hj]
  · simp

omit hq in
/-- A matrix representation with such an invariant form is self-dual. -/
theorem exists_invariant_form {n : ℕ} {C : CartanDatum (Fin 2)}
    (φ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (hc : ∀ a, c a ≠ 0)
    (h : ∀ a, (φ a)ᵀ * oppositeForm c = oppositeForm c * φ (HopfAlgebra.antipode K a)) :
    ∃ b : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ a x y, b ((φ a).mulVec x) y = b x ((φ (HopfAlgebra.antipode K a)).mulVec y) := by
  refine ⟨Matrix.toLinearMap₂' K (oppositeForm c), fun x hx => ?_, fun a x y => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    refine ⟨Pi.single i.rev 1, ?_⟩
    rw [Matrix.toLinearMap₂'_apply', Matrix.mulVec_single_one, dotProduct,
      Finset.sum_eq_single i]
    · simpa [oppositeForm] using mul_ne_zero hi (hc i)
    · intro j _ hj
      simp [oppositeForm, Fin.rev_inj, Ne.symm hj]
    · simp
  · rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', Matrix.mulVec_mulVec, ← h a,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (v := x), Matrix.vecMul_transpose]

/-- The matrix of `E i`. -/
theorem rep_B2_E (i : Fin 2) : B2Fundamental.rep q (Uq.E K q _ i) = B2Fundamental.e q i := by
  rw [B2Fundamental.rep, weightRep]
  exact Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i

/-- The matrix of `F i`. -/
theorem rep_B2_F (i : Fin 2) : B2Fundamental.rep q (Uq.F K q _ i) = B2Fundamental.f q i := by
  rw [B2Fundamental.rep, weightRep]
  exact Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i

/-- The matrix of `K i`. -/
theorem rep_B2_K (i : Fin 2) :
    B2Fundamental.rep q (Uq.K K q _ (Finsupp.single i 1)) =
      weightTorus CartanDatum.typeB2 q B2Fundamental.weight i := by
  rw [B2Fundamental.rep, weightRep]
  exact Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i

/-- The matrix of `E i`. -/
theorem rep_G2_E (i : Fin 2) : G2Fundamental.rep q (Uq.E K q _ i) = G2Fundamental.e q i := by
  rw [G2Fundamental.rep, weightRep]
  exact Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i

/-- The matrix of `F i`. -/
theorem rep_G2_F (i : Fin 2) : G2Fundamental.rep q (Uq.F K q _ i) = G2Fundamental.f q i := by
  rw [G2Fundamental.rep, weightRep]
  exact Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i

/-- The matrix of `K i`. -/
theorem rep_G2_K (i : Fin 2) :
    G2Fundamental.rep q (Uq.K K q _ (Finsupp.single i 1)) =
      weightTorus CartanDatum.typeG2 q G2Fundamental.weight i := by
  rw [G2Fundamental.rep, weightRep]
  exact Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i

/-- The values of the invariant form of `V₁`. -/
def form_b2V₁ : Fin 4 → K :=
  ![1, -((q⁻¹ : Kˣ) : K), ((q⁻¹ : Kˣ) : K) ^ 3, -((q⁻¹ : Kˣ) : K) ^ 4]

omit hq in
/-- The invariance of the form of `V₁` under `E i`. -/
theorem form_b2V₁_E (i : Fin 2) :
    (B2Spin.E i)ᵀ * oppositeForm (form_b2V₁ q) * B2Spin.K q i =
      -(oppositeForm (form_b2V₁ q) * B2Spin.E i) := by
  fin_cases i <;> ext a b <;>
    simp only [Fin.mk_zero, Fin.mk_one, B2Spin.K, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_diagonal, Matrix.neg_apply, mul_oppositeForm_apply, oppositeForm_mul_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [B2Spin.E, form_b2V₁] <;> field_simp

omit hq in
/-- The invariance of the form of `V₁` under `F i`. -/
theorem form_b2V₁_F (i : Fin 2) :
    (B2Spin.F i)ᵀ * oppositeForm (form_b2V₁ q) =
      -(oppositeForm (form_b2V₁ q) * B2Spin.K q i * B2Spin.F i) := by
  fin_cases i <;> ext a b <;>
    simp only [Fin.mk_zero, Fin.mk_one, B2Spin.K, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.neg_apply, mul_oppositeForm_apply,
      oppositeForm_mul_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [B2Spin.F, form_b2V₁] <;> field_simp

omit hq in
/-- The invariance of the form of `V₁` under `K i`. -/
theorem form_b2V₁_K (i : Fin 2) :
    (B2Spin.K q i)ᵀ * oppositeForm (form_b2V₁ q) * B2Spin.K q i = oppositeForm (form_b2V₁ q) := by
  fin_cases i <;> ext a b <;>
    simp only [Fin.mk_zero, Fin.mk_one, B2Spin.K, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_diagonal, mul_oppositeForm_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [form_b2V₁, oppositeForm] <;> field_simp

/-- `V₁` is self-dual: an invariant form with non-zero values on opposite weights. -/
theorem exists_invariant_form_b2V₁ :
    ∃ b : (B2Fundamental.V₁ q).V →ₗ[K] (B2Fundamental.V₁ q).V →ₗ[K] K,
      (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ a x y, b ((B2Fundamental.V₁ q).ρ a x) y =
        b x ((B2Fundamental.V₁ q).ρ (HopfAlgebra.antipode K a) y) := by
  refine exists_invariant_form q
    (B2Spin.rep q fun h => hq.out 4 (by omega) (Units.ext (by simpa using h)))
    (form_b2V₁ q) ?_ (transpose_mul_eq_of_generators q _ _ ?_ ?_ ?_)
  · intro a
    fin_cases a <;> simp [form_b2V₁]
  all_goals intro i; simp only [B2Spin.rep_E, B2Spin.rep_F, B2Spin.rep_K]
  · exact form_b2V₁_E q i
  · exact form_b2V₁_F q i
  · exact form_b2V₁_K q i

/-- The values of the invariant form of `V₂`. -/
def form_b2V₂ : Fin 5 → K :=
  ![1, -((q⁻¹ : Kˣ) : K) ^ 2, qInt q 2 * ((q⁻¹ : Kˣ) : K) ^ 4, -((q⁻¹ : Kˣ) : K) ^ 4,
      ((q⁻¹ : Kˣ) : K) ^ 6]

omit hq in
/-- The invariance of the form of `V₂` under `E i`. -/
theorem form_b2V₂_E (i : Fin 2) :
    (B2Fundamental.e q i)ᵀ * oppositeForm (form_b2V₂ q) *
        weightTorus CartanDatum.typeB2 q B2Fundamental.weight i =
      -(oppositeForm (form_b2V₂ q) * B2Fundamental.e q i) := by
  fin_cases i <;> ext a b <;>
    simp only [weightTorus, Fin.mk_zero, Fin.mk_one,
      Matrix.mul_diagonal, Matrix.neg_apply, mul_oppositeForm_apply, oppositeForm_mul_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [B2Fundamental.e, B2Fundamental.weight, CartanDatum.typeB2, form_b2V₂,
      qInt_two_eq] <;>
    field_simp

omit hq in
/-- The invariance of the form of `V₂` under `F i`. -/
theorem form_b2V₂_F (i : Fin 2) :
    (B2Fundamental.f q i)ᵀ * oppositeForm (form_b2V₂ q) =
      -(oppositeForm (form_b2V₂ q) * weightTorus CartanDatum.typeB2 q B2Fundamental.weight i *
          B2Fundamental.f q i) := by
  fin_cases i <;> ext a b <;>
    simp only [weightTorus, Fin.mk_zero, Fin.mk_one,
      Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.neg_apply, mul_oppositeForm_apply,
      oppositeForm_mul_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [B2Fundamental.f, B2Fundamental.weight, CartanDatum.typeB2, form_b2V₂,
      qInt_two_eq] <;>
    field_simp

omit hq in
/-- The invariance of the form of `V₂` under `K i`. -/
theorem form_b2V₂_K (i : Fin 2) :
    (weightTorus CartanDatum.typeB2 q B2Fundamental.weight i)ᵀ * oppositeForm (form_b2V₂ q) *
        weightTorus CartanDatum.typeB2 q B2Fundamental.weight i =
      oppositeForm (form_b2V₂ q) := by
  fin_cases i <;> ext a b <;>
    simp only [weightTorus, Fin.mk_zero, Fin.mk_one,
      Matrix.mul_diagonal, mul_oppositeForm_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [B2Fundamental.weight, CartanDatum.typeB2, form_b2V₂, qInt_two_eq,
      oppositeForm] <;>
    field_simp

/-- `V₂` is self-dual: an invariant form with non-zero values on opposite weights. -/
theorem exists_invariant_form_b2V₂ :
    ∃ b : (B2Fundamental.V₂ q).V →ₗ[K] (B2Fundamental.V₂ q).V →ₗ[K] K,
      (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ a x y, b ((B2Fundamental.V₂ q).ρ a x) y =
        b x ((B2Fundamental.V₂ q).ρ (HopfAlgebra.antipode K a) y) := by
  refine exists_invariant_form q (B2Fundamental.rep q)
    (form_b2V₂ q) ?_ (transpose_mul_eq_of_generators q _ _ ?_ ?_ ?_)
  · intro a
    fin_cases a <;> simp [form_b2V₂, qInt_two_ne_zero]
  all_goals intro i; simp only [rep_B2_E, rep_B2_F, rep_B2_K]
  · exact form_b2V₂_E q i
  · exact form_b2V₂_F q i
  · exact form_b2V₂_K q i

/-- The values of the invariant form of `V`. -/
def form_g2V : Fin 7 → K :=
  ![1, -((q⁻¹ : Kˣ) : K), ((q⁻¹ : Kˣ) : K) ^ 4, -(qInt q 2 * ((q⁻¹ : Kˣ) : K) ^ 6),
      ((q⁻¹ : Kˣ) : K) ^ 6, -((q⁻¹ : Kˣ) : K) ^ 9, ((q⁻¹ : Kˣ) : K) ^ 10]

omit hq in
/-- The invariance of the form of `V` under `E i`. -/
theorem form_g2V_E (i : Fin 2) :
    (G2Fundamental.e q i)ᵀ * oppositeForm (form_g2V q) *
        weightTorus CartanDatum.typeG2 q G2Fundamental.weight i =
      -(oppositeForm (form_g2V q) * G2Fundamental.e q i) := by
  fin_cases i <;> ext a b <;>
    simp only [weightTorus, Fin.mk_zero, Fin.mk_one,
      Matrix.mul_diagonal, Matrix.neg_apply, mul_oppositeForm_apply, oppositeForm_mul_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [G2Fundamental.e, G2Fundamental.weight, CartanDatum.typeG2, form_g2V,
      qInt_two_eq] <;>
    field_simp

omit hq in
/-- The invariance of the form of `V` under `F i`. -/
theorem form_g2V_F (i : Fin 2) :
    (G2Fundamental.f q i)ᵀ * oppositeForm (form_g2V q) =
      -(oppositeForm (form_g2V q) * weightTorus CartanDatum.typeG2 q G2Fundamental.weight i *
          G2Fundamental.f q i) := by
  fin_cases i <;> ext a b <;>
    simp only [weightTorus, Fin.mk_zero, Fin.mk_one,
      Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.neg_apply, mul_oppositeForm_apply,
      oppositeForm_mul_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [G2Fundamental.f, G2Fundamental.weight, CartanDatum.typeG2, form_g2V,
      qInt_two_eq] <;>
    field_simp

omit hq in
/-- The invariance of the form of `V` under `K i`. -/
theorem form_g2V_K (i : Fin 2) :
    (weightTorus CartanDatum.typeG2 q G2Fundamental.weight i)ᵀ * oppositeForm (form_g2V q) *
        weightTorus CartanDatum.typeG2 q G2Fundamental.weight i =
      oppositeForm (form_g2V q) := by
  fin_cases i <;> ext a b <;>
    simp only [weightTorus, Fin.mk_zero, Fin.mk_one,
      Matrix.mul_diagonal, mul_oppositeForm_apply,
      Matrix.transpose_apply] <;>
    fin_cases a <;> fin_cases b <;>
    simp (decide := true) [G2Fundamental.weight, CartanDatum.typeG2, form_g2V, qInt_two_eq,
      oppositeForm] <;>
    field_simp

/-- `V` is self-dual: an invariant form with non-zero values on opposite weights. -/
theorem exists_invariant_form_g2V :
    ∃ b : (G2Fundamental.V q).V →ₗ[K] (G2Fundamental.V q).V →ₗ[K] K, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ a x y, b ((G2Fundamental.V q).ρ a x) y =
        b x ((G2Fundamental.V q).ρ (HopfAlgebra.antipode K a) y) := by
  refine exists_invariant_form q (G2Fundamental.rep q)
    (form_g2V q) ?_ (transpose_mul_eq_of_generators q _ _ ?_ ?_ ?_)
  · intro a
    fin_cases a <;> simp [form_g2V, qInt_two_ne_zero]
  all_goals intro i; simp only [rep_G2_E, rep_G2_F, rep_G2_K]
  · exact form_g2V_E q i
  · exact form_g2V_F q i
  · exact form_g2V_K q i

end

open CategoryTheory MonoidalCategory Skein.G2 in
/-- The invariants of `V ⊗ V ⊗ V` form a line. -/
theorem finrank_invariants_g2V_three {K : Type} [Field K] (q : Kˣ)
    [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    Module.finrank K (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      G2Fundamental.V q ⊗ (G2Fundamental.V q ⊗ (G2Fundamental.V q ⊗ 𝟙_ _))) = 1 := by
  refine (finrank_invariants q 3).trans (Nat.card_eq_one_iff_exists.2 ⟨⟨[0, 3, 6], ?_, rfl⟩, ?_⟩)
  · simp only [Fits]; decide
  · rintro ⟨π, h, hlen⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hlen
    have key : ∀ a b c : Label, Fits 0 [a, b, c] 0 → a = 0 ∧ b = 3 ∧ c = 6 := by
      simp only [Fits]; decide
    obtain ⟨rfl, rfl, rfl⟩ := key a b c h
    rfl

open CategoryTheory MonoidalCategory Skein.G2 in
/-- The invariants of `V ⊗ V` form a line. -/
theorem finrank_invariants_g2V_two {K : Type} [Field K] (q : Kˣ)
    [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    Module.finrank K (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
      G2Fundamental.V q ⊗ (G2Fundamental.V q ⊗ 𝟙_ _)) = 1 := by
  refine (finrank_invariants q 2).trans (Nat.card_eq_one_iff_exists.2 ⟨⟨[0, 6], ?_, rfl⟩, ?_⟩)
  · simp only [Fits]; decide
  · rintro ⟨π, h, hlen⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
    have key : ∀ a b : Label, Fits 0 [a, b] 0 → a = 0 ∧ b = 6 := by
      simp only [Fits]; decide
    obtain ⟨rfl, rfl⟩ := key a b h
    rfl

open CategoryTheory MonoidalCategory in
/-- The maps `V₁ ⊗ V₁ → V₂` form a line. -/
theorem finrank_intertwiners_b2 {K : Type} [Field K] (q : Kˣ)
    [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    Module.finrank K (B2Fundamental.V₁ q ⊗ B2Fundamental.V₁ q ⟶ B2Fundamental.V₂ q) = 1 :=
  Skein.B2.finrank_vertex_of_code Skein.B2.exists_code_nonElliptic

open CategoryTheory MonoidalCategory Skein.B2 in
/-- The invariants of `V₁ ⊗ V₁ ⊗ V₂` form a line. -/
theorem finrank_invariants_b2 {K : Type} [Field K] (q : Kˣ)
    [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    Module.finrank K (𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
      B2Fundamental.V₁ q ⊗ (B2Fundamental.V₁ q ⊗ (B2Fundamental.V₂ q ⊗ 𝟙_ _))) = 1 := by
  let x : List Strand := [.single, .single, .double]
  obtain ⟨-, hcard, hbij⟩ := basis_of_code (q := q) (exists_code_nonElliptic x)
  have e := (LinearEquiv.ofBijective
    ((interpretationFunctor q).mapLinearMap K :
      ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) →ₗ[K] _) hbij).trans (invariantEquiv x)
  exact e.finrank_eq.symm.trans (hcard.trans (by decide +kernel))

/-- Over `ℚ(q)` the three modules exist, with dimensions `4`, `5` and `7`. -/
theorem finrank_generic :
    Module.finrank (RatFunc ℚ) (B2Fundamental.V₁ (genericParameter ℚ)).V = 4 ∧
      Module.finrank (RatFunc ℚ) (B2Fundamental.V₂ (genericParameter ℚ)).V = 5 ∧
      Module.finrank (RatFunc ℚ) (G2Fundamental.V (genericParameter ℚ)).V = 7 :=
  ⟨finrank_b2V₁ _, finrank_b2V₂ _, finrank_g2V _⟩

end RankTwoSanity

end QuantumGroup
