import Canon.Lemmas.Subfactor.GapGrowth
import Canon.Subfactor.TowerCentralVectors.Sanity
import Canon.Subfactor.Witnesses.RelativeCommutantLattice

/-!
# Growth of the higher relative commutants at finite depth

For an inclusion `N ≤ M` of factors of type II₁ of finite depth and of index more than `4`, the
relative commutant `(T 0)' ∩ T k` of a Jones tower has dimension more than `4 ^ k` for some `k`
(`Subfactor.Tower.exists_lt_finrank_lattice_alg`). Jones's map `θ` identifies the relative
commutant with the central vectors of the tensor power of `M` over `N` with `k` factors, and
these grow like the powers of the index
(`Subfactor.TensorPowerSucc.exists_lt_rank_central`).
-/

open Module

namespace Subfactor

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For an inclusion of factors of type II₁ of finite depth and of index `r > 4`, some higher
relative commutant `(T 0)' ∩ T k` of a Jones tower has dimension more than `4 ^ k`. -/
theorem Tower.exists_lt_finrank_lattice_alg {N M : VonNeumannAlgebra H} {B : Type v} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfd : IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) {r : ℝ}
    (hidx : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r) (hr : 4 < r) :
    ∃ k, 4 ^ k < finrank ℂ ((Tower.lattice hJ).alg 0 k) := by
  have hidx0 : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofReal_ne_top
  obtain ⟨τ, E₀, n, b₀, r', hτ, hPP, hEstar, hr', hidx', hbr₀, E, b, bs, tr', hE, hbc, hbsc, htrτ,
    hEN, hEl, hEr, hb, hbs, hbr, htr, htrE⟩ := exists_algebraic_data N M hN hM hNM hidx0
  have hPE := hPP.isConditionalExpectation
  have hPq := hPP.isQuasiBasis
  have hrr : r' = r := by
    rw [hidx] at hidx'
    exact ((ENNReal.ofReal_eq_ofReal_iff (by linarith) hr'.le).1 hidx').symm
  subst hrr
  obtain ⟨k, hk⟩ := TensorPowerSucc.exists_lt_rank_central hEl hEr hEN b bs hb hbs hr hbr tr' htr
    htrE (fun k => isRankedSemisimple_tensorPowerSucc (ψ := M.toSubalgebra.val)
      (N' := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) hN.1 hτ hPE.2.1 hPE.2.2 hPq
      hbr₀ hr'.ne' Subtype.val_injective (fun _ => Iff.rfl) (fun x hx => ⟨⟨x, hNM hx⟩, rfl⟩) hEr
      hEN b bs hb hE hbc hbsc tr' htrτ k) hfd
  refine ⟨k + 1, ?_⟩
  have h1 : finrank ℂ ((Tower.lattice hJ).alg 0 (k + 1)) =
      finrank ℂ (relativeCommutant (T 0) (T (k + 1))) :=
    (Tower.latticeAlgEquiv hJ.isAlgebraic 0 (k + 1)).finrank_eq
  obtain ⟨hfin, h2, -⟩ := TowerCentralVectorsSanity.finite_towerCentralVectors hJ k.succPNat
  have h3 := TowerCentralVectorsSanity.finrank_towerCentralVectors_eq hJ k.succPNat
  obtain ⟨φ, hφ, hmap⟩ := TowerCentralVectorsSanity.exists_map_centralVectors_eq hJ
  have hfin' : Module.Finite ℂ
      (TensorPowerSucc.central (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) := by
    have h4 : (TensorPowerSucc.central (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        k).map (TensorPowerSucc.congr φ hφ k :
          TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k →ₗ[ℂ]
            TensorPowerSucc (baseLevel T) k) = TensorPowerSucc.central (baseLevel T) k :=
      hmap k.succPNat
    have hfin2 : Module.Finite ℂ ((TensorPowerSucc.central
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k).map
          (TensorPowerSucc.congr φ hφ k :
            TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k →ₗ[ℂ]
              TensorPowerSucc (baseLevel T) k)) := by
      rw [h4]
      exact hfin
    exact Module.Finite.equiv ((TensorPowerSucc.congr φ hφ k).submoduleMap
      (TensorPowerSucc.central (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k)).symm
  have h5 : finrank ℂ
      (TensorPowerSucc.central (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) =
      finrank ℂ (relativeCommutant (T 0) (T (k + 1))) := h3.symm.trans h2
  rw [← Module.finrank_eq_rank, Nat.cast_lt, h5] at hk
  rw [h1]
  exact hk

end Subfactor
