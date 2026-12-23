import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.FPdimCyclotomic
import Canon.Lemmas.Subfactor.IndexGap.RankFPdim
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower
import Canon.Subfactor.Witnesses.EvenBimodFusion

/-!
# The index of a subfactor of finite depth is cyclotomic

For factors `N ≤ M` of type II₁ of finite index and finite depth the even bimodules form a fusion
category in which the bimodule `M` has Frobenius–Perron dimension `[M : N]`, so the index lies in
the maximal cyclotomic subfield of `ℂ`.

## Main results

* `SmallIndexSubfactors.toReal_jonesIndex_mem_maxCyclotomic`: from finite depth.
* `SmallIndexSubfactors.sq_modulus_mem_maxCyclotomic`: from a finite graph of a lattice.
-/

open CategoryTheory MonoidalCategory

universe u w

namespace SmallIndexSubfactors

open Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **The index of a subfactor of finite depth is cyclotomic.** -/
theorem toReal_jonesIndex_mem_maxCyclotomic (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (hfd : IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :
    ((VonNeumannAlgebra.jonesIndex N M).toReal : ℂ) ∈ maxCyclotomic ℂ := by
  set A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra
  have hfus := isFusion_evenBimod_of_isFiniteDepth N M hN hM hNM hidx hfd
  obtain ⟨τ, E₀, n, b₀, r, hτ, hPP, -, hr, hindex, hbr₀, E, b, bs, tr, hE, hbc, hbsc, htrτ,
    hEN, hEl, hEr, hb, hbs, hbr, htr, htrE⟩ := exists_algebraic_data N M hN hM hNM hidx
  have hPE := hPP.isConditionalExpectation
  have hX : ∀ k : ℕ, IsRankedSemisimple A le_rfl (TensorPowerSucc.traceRestrict A tr)
      (TensorPowerSucc A k) := fun k =>
    isRankedSemisimple_tensorPowerSucc (ψ := M.toSubalgebra.val) (N' := A) hN.1 hτ hPE.2.1
      hPE.2.2 hPP.isQuasiBasis hbr₀ hr.ne' Subtype.val_injective (fun _ => Iff.rfl)
      (fun x hx => ⟨⟨x, hNM hx⟩, rfl⟩) hEr hEN b bs hb hE hbc hbsc tr htrτ k
  have htr1 : tr 1 = 1 := by rw [htrτ]; exact hτ.map_one
  have := hfus
  let X : EvenBimod A := ⟨inclusionBimodule A, isEvenBimodule_inclusionBimodule A⟩
  have hτ' : ∀ a b : ↥A, TensorPowerSucc.traceRestrict A tr (a * b) =
      TensorPowerSucc.traceRestrict A tr (b * a) := fun a b => htr _ _
  have h1 := rightRank_eq_FPdim hEN hEr b bs hb hbr tr htr htrE htr1 hX hfus
    (𝟙_ (EvenBimod A) ⊗ X)
  have h2 := HasRightRank.tensor_inclusionBimodule hEN hEr b bs hb hbr tr htr htrE _
    (hasRightRank_unit (TensorPowerSucc.traceRestrict A tr))
  have h3 : TensorCat.FPdim (𝟙_ (EvenBimod A) ⊗ X) = r := by
    refine h1.symm.trans ((rightRank_eq hτ' h2).trans ?_)
    change ((r : ℂ) * tr ((1 : ↥A) : ↥M.toSubalgebra)).re = r
    rw [OneMemClass.coe_one, htr1, mul_one, Complex.ofReal_re]
  rw [hindex, ENNReal.toReal_ofReal hr.le, ← h3]
  exact FPdim_mem_maxCyclotomic _

/-- The index of a subfactor with a finite principal graph is cyclotomic. -/
theorem toReal_jonesIndex_mem_maxCyclotomic_of_isPrincipalGraph {V : Type w} [Finite V]
    {Γ : PointedGraph V} (h : N.IsPrincipalGraph M Γ) :
    ((VonNeumannAlgebra.jonesIndex N M).toReal : ℂ) ∈ maxCyclotomic ℂ := by
  obtain ⟨hN, hM, hNM, hidx, hΓ⟩ := h
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin V
  let Γ' : PointedGraph (Fin n) :=
    { adj := fun i j => Γ.adj (σ.symm i) (σ.symm j)
      adj_comm := fun i j => Γ.adj_comm _ _
      base := σ Γ.base }
  have hiso : Γ'.Isomorphic Γ := ⟨σ.symm, σ.symm_apply_apply _, fun _ _ => rfl⟩
  exact toReal_jonesIndex_mem_maxCyclotomic hN hM hNM hidx
    ⟨Fin n, inferInstance, Γ', (isPrincipalGraph_iff_isomorphic hΓ).2 hiso⟩

/-- The squared modulus of a lattice of finite depth of a subfactor, with the index as squared
modulus, is cyclotomic. -/
theorem sq_modulus_mem_maxCyclotomic {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice)
    (hmod : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (L.modulus ^ 2))
    (hfin : L.HasFiniteDepth) : ((L.modulus ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, -⟩ := id h
  have hfin' : Finite L.PrincipalVertex := hfin
  have hΓ := (isPrincipalGraph_iff_isomorphic_tower hT L.principalGraph).2
    (principalGraph_isomorphic_tower h hT)
  have hmem := toReal_jonesIndex_mem_maxCyclotomic_of_isPrincipalGraph hΓ
  rwa [hmod, ENNReal.toReal_ofReal (sq_nonneg _)] at hmem

end SmallIndexSubfactors
