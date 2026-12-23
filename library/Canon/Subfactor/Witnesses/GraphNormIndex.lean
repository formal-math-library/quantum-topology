import Canon.Subfactor.Amenable
import Canon.Subfactor.Witnesses.AlgebraicData
import Canon.Subfactor.Witnesses.TensorPowerModel
import Canon.Lemmas.Subfactor.TensorPowerRank
import Canon.Lemmas.Subfactor.PrincipalGraphUnique

/-!
# The principal graph of a subfactor has squared norm at most the index

For an inclusion `N ≤ M` of factors of type II₁ of finite index the ranks of the simple
sub-bimodules of the tensor powers `M ⊗_N ⋯ ⊗_N M` form a positive vector on the vertices of the
principal graph `Γ` that the adjacency matrix sends below its multiple by `√[M : N]`, and onto it
when `Γ` is finite.

## Main results

* `Subfactor.sq_graphNorm_le_jonesIndex_of_isPrincipalGraph`: `‖Γ‖² ≤ [M : N]`, with equality and
  amenability at finite depth.
-/

open scoped ENNReal

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v

/-- The index bound for the principal graph of an inclusion `N ≤ M` of factors of type II₁ of
index `r`, from the algebraic data of the inclusion: a bimodule map `E` of the algebra `M` onto
`N`, a finite dual basis of index `r`, a trace preserved by `E`, and the semisimplicity with
ranks of the tensor powers `M ⊗_N ⋯ ⊗_N M` as `N`-`N` bimodules. -/
theorem sq_graphNorm_le_jonesIndex_of_isRankedSemisimple {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) {r : ℝ} (hr : 0 < r)
    (hidx : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r)
    {E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra} {n : ℕ} (b bs : Fin n → ↥M.toSubalgebra)
    (tr : ↥M.toSubalgebra →ₗ[ℂ] ℂ)
    (hEN : ∀ x, E x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (hEl : ∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, E (x * a) = E x * a)
    (hb : ∀ x, ∑ j, b j * E (bs j * x) = x) (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
    (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : ↥M.toSubalgebra))
    (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
    (hX : ∀ k : ℕ, IsRankedSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) le_rfl
      (TensorPowerSucc.traceRestrict (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) tr)
      (TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k))
    (V : Type v) (Γ : PointedGraph V)
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) :
    Γ.graphNorm ^ 2 ≤ VonNeumannAlgebra.jonesIndex N M ∧
      (IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) →
        Γ.graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M ∧ IsAmenable N M) := by
  have key : ∀ {W : Type v} (Γ' : PointedGraph W),
      IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ' →
      Γ'.graphNorm ≤ ENNReal.ofReal (Real.sqrt r) ∧
        (Finite W → Γ'.graphNorm = ENNReal.ofReal (Real.sqrt r)) := fun Γ' hΓ' =>
    TensorPowerSucc.graphNorm_le_sqrt_of_isPrincipalGraph hEl hEr hEN b bs hb hbs hr hbr tr htr
      htrE hX Γ' hΓ'
  have key0 : ∀ {W : Type} (Γ' : PointedGraph W),
      IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ' →
      Γ'.graphNorm ≤ ENNReal.ofReal (Real.sqrt r) ∧
        (Finite W → Γ'.graphNorm = ENNReal.ofReal (Real.sqrt r)) := fun Γ' hΓ' =>
    TensorPowerSucc.graphNorm_le_sqrt_of_isPrincipalGraph hEl hEr hEN b bs hb hbs hr hbr tr htr
      htrE hX Γ' hΓ'
  have hsq : ENNReal.ofReal (Real.sqrt r) ^ 2 = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr.le]
  refine ⟨?_, fun hfd => ?_⟩
  · rw [hidx, ← hsq]
    exact pow_le_pow_left' (key Γ hΓ).1 2
  · obtain ⟨V', hfin, Γ', hΓ'⟩ := hfd
    obtain ⟨hMN, X, hX', hbase0⟩ := hΓ
    obtain ⟨-, X', hX'', hbase⟩ := hΓ'
    obtain ⟨e, -, -⟩ := hX'.exists_equiv hX''
    have hfinV : Finite V := Finite.of_equiv V' e.symm
    refine ⟨?_, hN, hM, hNM, ?_, V', Γ', ⟨hMN, X', hX'', hbase⟩, ?_⟩
    · rw [(key Γ ⟨hMN, X, hX', hbase0⟩).2 hfinV, hsq, hidx]
    · rw [hidx]
      exact ENNReal.ofReal_ne_top
    · rw [(key0 Γ' ⟨hMN, X', hX'', hbase⟩).2 hfin, hsq, hidx]

/-- For an inclusion `N ≤ M` of factors of type II₁ of finite index and a principal graph `Γ`,
`‖Γ‖² ≤ [M : N]`; at finite depth there is equality and the inclusion is amenable. -/
theorem sq_graphNorm_le_jonesIndex_of_isPrincipalGraph {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) {V : Type v} {Γ : PointedGraph V}
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) :
    Γ.graphNorm ^ 2 ≤ VonNeumannAlgebra.jonesIndex N M ∧
      (IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) →
        Γ.graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M ∧ IsAmenable N M) := by
  obtain ⟨τ, E₀, n, b₀, r, hτ, hPP, hEstar, hr, hidx', hbr₀, E, b, bs, tr, hE, hbc, hbsc, htrτ,
    hEN, hEl, hEr, hb, hbs, hbr, htr, htrE⟩ := exists_algebraic_data N M hN hM hNM hidx
  have hPE := hPP.isConditionalExpectation
  have hPq := hPP.isQuasiBasis
  exact sq_graphNorm_le_jonesIndex_of_isRankedSemisimple N M hN hM hNM hr hidx' b bs tr hEN hEl
    hEr hb hbs hbr htr htrE (fun k => isRankedSemisimple_tensorPowerSucc (ψ := M.toSubalgebra.val)
      (N' := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) hN.1 hτ hPE.2.1 hPE.2.2 hPq
      hbr₀ hr.ne' Subtype.val_injective (fun _ => Iff.rfl) (fun x hx => ⟨⟨x, hNM hx⟩, rfl⟩) hEr
      hEN b bs hb hE hbc hbsc tr htrτ k) V Γ hΓ

end Subfactor
