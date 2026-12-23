import Canon.Subfactor.Witnesses.SchurSemisimple
import Canon.Subfactor.Witnesses.GapGrowth
import Canon.Lemmas.Subfactor.LabelGraph.Multiplicity

/-!
# The relative commutants and the closed walks in the principal graph

For an inclusion `N ≤ M` of factors of type II₁ of finite index the principal graph is bipartite
and locally finite, and `(T 0)' ∩ T k` of a Jones tower has as dimension the number of closed
walks of length `2 k` at the base vertex.

## Main results

* `Subfactor.exists_colour_of_isPrincipalGraph`: bipartite.
* `Subfactor.finite_neighbours_of_isPrincipalGraph`: locally finite.
* `Subfactor.Tower.finrank_relativeCommutant_eq_walkCount`: the dimensions.
-/

open Module

namespace Subfactor

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- The vertices of a principal graph have two colours, with the base coloured `true`, such that
no edge joins two vertices of the same colour. -/
theorem exists_colour_of_isPrincipalGraph {A : Type u} [Ring A] [Algebra ℂ A]
    {P : Subalgebra ℂ A} (hΓ : IsPrincipalGraph P Γ) :
    ∃ c : V → Bool, c Γ.base = true ∧ ∀ x y, c x = c y → Γ.adj x y = 0 := by
  obtain ⟨-, X, hL, hbase⟩ := hΓ
  exact ⟨fun x => (X x).isLeft, TensorPowerSucc.isLeft_base hbase,
    fun x y h => TensorPowerSucc.adj_eq_zero_of_isLeft_eq hL h⟩

/-- A principal graph has no loops. -/
theorem adj_self_of_isPrincipalGraph {A : Type u} [Ring A] [Algebra ℂ A]
    {P : Subalgebra ℂ A} (hΓ : IsPrincipalGraph P Γ) (x : V) : Γ.adj x x = 0 := by
  obtain ⟨c, -, hc⟩ := exists_colour_of_isPrincipalGraph hΓ
  exact hc x x rfl

/-- For a subfactor of finite index every vertex of the principal graph has finitely many
neighbours. -/
theorem finite_neighbours_of_isPrincipalGraph (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) (x : V) :
    {y | Γ.adj x y ≠ 0}.Finite := by
  obtain ⟨-, -, n, -, r, -, -, -, -, -, -, E, b, bs, tr, -, -, -, -, hEN, hEl, hEr, hb, hbs,
    -, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
  obtain ⟨hPN, hPM, -, -⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx
  obtain ⟨-, X, hL, -⟩ := hΓ
  exact TensorPowerSucc.finite_neighbours hEl hEr hEN b bs hb hbs hPN hPM hL x

/-- **The relative commutants count closed walks.** In a Jones tower of `N ≤ M` the dimension of
`(T 0)' ∩ T k` is the number of closed walks of length `2 k` at the base of the principal
graph. -/
theorem Tower.finrank_relativeCommutant_eq_walkCount {B : Type w} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hJ : IsJonesTower N M T e tr)
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) (k : ℕ) :
    finrank ℂ (relativeCommutant (T 0) (T k)) = Γ.walkCount (2 * k) Γ.base := by
  cases k with
  | zero =>
    rw [Nat.mul_zero, Γ.walkCount_zero_base]
    have h : relativeCommutant (T 0) (T 0) = ⊥ := eq_bot_iff.2 fun x hx => by
      obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mem_relativeCommutant hJ le_rfl hx
      exact (⊥ : StarSubalgebra ℂ B).smul_mem (one_mem _) c
    rw [h]
    have : Nontrivial B := nontrivial_of_ne _ _ hJ.isAlgebraic.one_ne_zero
    exact Subalgebra.finrank_bot
  | succ k =>
    have hN := hJ.isIIOneFactor_fst
    have hM := hJ.isIIOneFactor_snd
    have hNM := hJ.le
    have hidx := hJ.index_ne_top
    obtain ⟨-, -, n, -, r, -, -, -, -, -, -, E, b, bs, tr', -, -, -, -, hEN, hEl, hEr, hb, hbs,
      -, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
    obtain ⟨hPN, hPM, -, -⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx
    obtain ⟨-, X, hL, hbase⟩ := hΓ
    obtain ⟨-, h2, -⟩ := TowerCentralVectorsSanity.finite_towerCentralVectors hJ k.succPNat
    have h3 := TowerCentralVectorsSanity.finrank_towerCentralVectors_eq hJ k.succPNat
    have h4 := TensorPowerSucc.finrank_central_eq_walkCount hEl hEr hEN b bs hb hbs hPN hPM hL
      hbase k
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← h4]
    exact (h3.symm.trans h2).symm

end Subfactor
