import Canon.Lemmas.Subfactor.IndexGap.CommutantTrace
import Canon.Lemmas.Subfactor.IndexGap.RelativeCommutant
import Canon.Lemmas.Subfactor.EvenPartForm
import Canon.Lemmas.Subfactor.IndexGap.SpanIdempotents
import Canon.Subfactor.Extremal.Sanity
import Canon.Subfactor.Witnesses.EvenBimodFusion

/-!
# A subfactor of finite depth is extremal

For factors `N ≤ M` of type II₁ with `[M : N] < ∞` and finite principal graph, the inclusion is
extremal (`Subfactor.isExtremal_of_isFiniteDepth`): the trace of `M` and the normalised trace of
the commutant of `N` agree on `N' ∩ M`. The even bimodules form a fusion category
(`Subfactor.isFusion_evenBimod_of_isFiniteDepth`), on which the right rank over `N` is the
Frobenius–Perron dimension; for an idempotent `p` of `N' ∩ M` the bimodules `p M` and `M p` are
dual to each other, and the equality of their dimensions is the identity of the two traces at
`p` (`Subfactor.sum_mul_mul_eq_smul_one`). The relative commutant `N' ∩ M` is a
finite-dimensional algebra closed under adjoints, so that it is spanned by its idempotents.
-/

universe u

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A subfactor of finite index and finite depth is extremal.** For factors `N ≤ M` of type
II₁ with `[M : N] < ∞` whose principal graph is finite, the trace of `M` and the normalised
trace of the commutant of `N` agree on `N' ∩ M`. -/
theorem isExtremal_of_isFiniteDepth (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (hfd : IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :
    IsExtremal N M := by
  have hfus := isFusion_evenBimod_of_isFiniteDepth N M hN hM hNM hidx hfd
  obtain ⟨τ, E₀, n, b₀, r, hτ, hPP, -, hr, -, hbr₀, E, b, bs, tr, hE, hbc, hbsc, htrτ,
    hEN, hEl, hEr, hb, hbs, hbr, htr, htrE⟩ := exists_algebraic_data N M hN hM hNM hidx
  have hPE := hPP.isConditionalExpectation
  have hPq := hPP.isQuasiBasis
  have hX : ∀ k : ℕ, IsRankedSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      le_rfl
      (TensorPowerSucc.traceRestrict (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) tr)
      (TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) := fun k =>
    isRankedSemisimple_tensorPowerSucc (ψ := M.toSubalgebra.val)
      (N' := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) hN.1 hτ hPE.2.1 hPE.2.2 hPq
      hbr₀ hr.ne' Subtype.val_injective (fun _ => Iff.rfl) (fun x hx => ⟨⟨x, hNM hx⟩, rfl⟩) hEr
      hEN b bs hb hE hbc hbsc tr htrτ k
  have htr1 : tr 1 = 1 := by
    rw [htrτ]
    exact hτ.map_one
  have hcentre : ∀ z : ↥M.toSubalgebra, (∀ a : ↥M.toSubalgebra, a * z = z * a) →
      ∃ c : ℂ, z = c • (1 : ↥M.toSubalgebra) := by
    intro z hz
    have hcomm : (z : H →L[ℂ] H) ∈ M.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg
      exact congrArg (fun w : ↥M.toSubalgebra => (w : H →L[ℂ] H)) (hz ⟨g, hg⟩)
    obtain ⟨c, hcz⟩ := hM.1 _ z.2 hcomm
    exact ⟨c, Subtype.ext hcz⟩
  have hstarM : ∀ a ∈ M.toSubalgebra, star a ∈ M.toSubalgebra :=
    fun _ ha => star_mem (s := M) ha
  let _ : StarRing ↥M.toSubalgebra := starRingOfStarMem M.toSubalgebra hstarM
  have : StarModule ℂ ↥M.toSubalgebra := starModule_of_starMem M.toSubalgebra hstarM
  have : IsStarDefinite (H →L[ℂ] H) := isStarDefinite_continuousLinearMap
  have : IsStarDefinite ↥M.toSubalgebra := isStarDefinite_of_starMem M.toSubalgebra hstarM
  have := finiteDimensional_centralizer_of_isFusion hfus
  have hspan : ∀ x ∈ Subalgebra.centralizer ℂ
      ((Subalgebra.comap M.toSubalgebra.val N.toSubalgebra : Subalgebra ℂ ↥M.toSubalgebra) :
        Set ↥M.toSubalgebra),
      x ∈ Submodule.span ℂ {p : ↥M.toSubalgebra | p ∈ Subalgebra.centralizer ℂ
        ((Subalgebra.comap M.toSubalgebra.val N.toSubalgebra : Subalgebra ℂ ↥M.toSubalgebra) :
          Set ↥M.toSubalgebra) ∧ p * p = p} := fun x hx =>
    mem_span_idempotents_of_finiteDimensional _ (fun a ha => by
      rw [Subalgebra.mem_centralizer_iff] at ha ⊢
      intro g hg
      have hg' : star g ∈ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra :
          Subalgebra ℂ ↥M.toSubalgebra) := star_mem (s := N) (show (g : H →L[ℂ] H) ∈ N from hg)
      have h1 := congrArg star (ha (star g) hg')
      rw [star_mul, star_mul, star_star] at h1
      exact h1.symm) hx
  refine (isExtremal_iff_of_isQuasiBasis hN hM hτ hPE.2.1 hPE.2.2 hPq).mpr
    fun x hx hxN => ?_
  have hxc : (⟨x, hx⟩ : ↥M.toSubalgebra) ∈ Subalgebra.centralizer ℂ
      ((Subalgebra.comap M.toSubalgebra.val N.toSubalgebra : Subalgebra ℂ ↥M.toSubalgebra) :
        Set ↥M.toSubalgebra) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    exact Subtype.ext ((VonNeumannAlgebra.mem_commutant_iff.mp hxN) g hg)
  have key := sum_mul_mul_eq_smul_one hEN hEl hEr b bs hb hbs hbr tr htr htrE htr1 hX hfus
    hcentre hspan hxc
  have key' := congrArg (fun w : ↥M.toSubalgebra => (w : H →L[ℂ] H)) key
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, hbc, hbsc, Subalgebra.coe_smul,
    OneMemClass.coe_one, htrτ] at key'
  rw [key', hbr₀, smul_smul, mul_comm]

end Subfactor
