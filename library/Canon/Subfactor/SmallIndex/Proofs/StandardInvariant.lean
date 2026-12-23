import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Lemmas.LambdaLattice.CommutingSquaresMap
import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial
import Canon.Lemmas.LambdaLattice.DualShift
import Canon.Subfactor.Witnesses.RelativeCommutantTracial

/-!
# Existence of the standard invariant, and extremality

Every inclusion of factors of type II₁ of finite index has a standard invariant on an algebra of
the lowest universe. It carries a trace exactly when the inclusion is extremal, so extremal and
irreducible inclusions have standard tracial λ-lattices, extremality passes along isomorphisms
and to duals, and duality is symmetric for extremal inclusions.

## Main results

* `SmallIndexSubfactors.exists_standardInvariant`, `SmallIndexSubfactors.haveIsomorphic_refl`.
* `SmallIndexSubfactors.isExtremal_iff`, `isExtremal_congr`, `isExtremal_of_haveDual`,
  `haveDual_symm`.
* `SmallIndexSubfactors.exists_lambdaLattice_of_isExtremal`,
  `exists_lambdaLattice_of_isIrreducible`.
-/

open VonNeumannAlgebra (jonesIndex)

namespace SmallIndexSubfactors

universe u v w x

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} {R S : VonNeumannAlgebra L}

open Subfactor

section

variable {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {G : CommutingSquareLattice 𝔄}

/-- An inclusion is extremal exactly when its standard invariant carries a trace. -/
theorem isExtremal_iff (h : IsStandardInvariant N M G) :
    IsExtremal N M ↔ ∃ τ, G.IsTrace τ := by
  constructor
  · intro hext
    obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ⟩ := h
    have hrefl : IsStandardInvariant N M (Tower.lattice hT) :=
      ⟨Tower.lattice_isStandard hT, B, inferInstance, inferInstance, inferInstance, inferInstance,
        T, e, tr, hT, StarAlgEquiv.refl ℂ _, fun _ _ _ => Iff.rfl, fun _ => rfl,
        fun i j y _ hz => Tower.tr_lattice_condR_mul hT i j y hz, fun i => by
          obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hT.isAlgebraic i
          exact ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j y => Tower.lattice_condL hT hab j y⟩⟩
    exact (standardInvariant_isomorphic ⟨Tower.isStandard_of_realisation hT.isAlgebraic φ hφ.1,
      B, inferInstance, inferInstance, inferInstance, inferInstance, T, e, tr, hT, φ, hφ⟩
      hrefl).exists_isTrace.2 ⟨_, Tower.isTrace_lattice hT hext⟩
  · rintro ⟨τ, hτ⟩
    obtain ⟨Λ, rfl⟩ := G.exists_toCommutingSquareLattice_eq_iff.2 ⟨τ, hτ⟩
    obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ, hφe, hφR, -⟩ := h
    exact Tower.isExtremal_of_matching hT φ hφ hφe
      (Tower.tr_eq_of_realises_toCommutingSquareLattice hT φ hφR)

end

/-- Every inclusion of factors of type II₁ of finite index has a standard invariant on an algebra
of the lowest universe. -/
theorem exists_standardInvariant (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : jonesIndex N M ≠ ⊤) :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G := by
  obtain ⟨B, _, _, _, _, T, e, tr, hT⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM hfin
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG⟩ := (Tower.lattice hT).exists_isomorphic_type
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := hG.symm
  refine ⟨𝔄, i₁, i₂, i₃, i₄, G, hG.symm.isStandard (Tower.lattice_isStandard hT), B, inferInstance,
    inferInstance, inferInstance, inferInstance, T, e, tr, hT, φ, fun i j y => h₁ i j y,
    fun j => congrArg Subtype.val (h₂ j), fun i j y z hz => ?_, fun i => ?_⟩
  · rw [h₃ i j y ⟨φ y, (h₁ i (j + 1) y).1 y.2⟩ rfl]
    exact Tower.tr_lattice_condR_mul hT i j _ hz
  · obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hT.isAlgebraic i
    refine ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j y => ?_⟩
    rw [h₄ i j y ⟨φ y, (h₁ i j y).1 y.2⟩ rfl]
    exact Tower.lattice_condL hT hab j _

/-- Every inclusion of factors of type II₁ of finite index is related to itself. -/
theorem haveIsomorphic_refl (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : jonesIndex N M ≠ ⊤) : HaveIsomorphicStandardInvariants N M N M := by
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG⟩ := exists_standardInvariant hN hM hNM hfin
  exact ⟨𝔄, 𝔄, i₁, i₂, i₃, i₄, i₁, i₂, i₃, i₄, G, G, hG, hG, .refl _⟩

/-- Extremality depends only on the class of the standard invariant. -/
theorem isExtremal_congr (h : HaveIsomorphicStandardInvariants N M P Q) :
    IsExtremal N M ↔ IsExtremal P Q := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', e⟩ := h
  exact (isExtremal_iff hG).trans (e.exists_isTrace.trans (isExtremal_iff hG').symm)

/-- For an extremal inclusion duality is symmetric. -/
theorem haveDual_symm (h : HaveDualStandardInvariants N M P Q) (hext : IsExtremal N M) :
    HaveDualStandardInvariants P Q N M := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', hd⟩ := h
  obtain ⟨Λ, rfl⟩ := G.exists_toCommutingSquareLattice_eq_iff.2 ((isExtremal_iff hG).1 hext)
  exact ⟨𝔅, 𝔄, j₁, j₂, j₃, j₄, i₁, i₂, i₃, i₄, G', _, hG', hG, hd.symm_of_tracial⟩

/-- The dual of an extremal inclusion is extremal. -/
theorem isExtremal_of_haveDual (h : HaveDualStandardInvariants N M P Q) (hext : IsExtremal N M) :
    IsExtremal P Q := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', ψ, hψ, hmem, -, -, hR, hL⟩ := h
  obtain ⟨τ, hτ⟩ := (isExtremal_iff hG).1 hext
  refine (isExtremal_iff hG').2 ⟨τ.comp ψ.toAlgHom.toLinearMap, ?_, fun y z => ?_,
    fun y hy => ?_, fun i j y => ?_, fun i j y => ?_⟩
  · change τ (ψ 1) = 1
    rw [map_one, hτ.tr_one]
  · change τ (ψ (y * z)) = τ (ψ (z * y))
    rw [map_mul ψ, map_mul ψ, hτ.tr_mul_comm]
  · change ∃ r : ℝ, 0 < r ∧ τ (ψ (star y * y)) = r
    rw [map_mul ψ, map_star]
    exact hτ.tr_star_mul_self_pos _ fun h0 => hy (hψ (h0.trans (map_zero ψ).symm))
  · change τ (ψ (G'.condR i j y)) = τ (ψ y)
    rw [hR i j y ⟨ψ y, (hmem i (j + 1) y).1 y.2⟩ rfl, hτ.tr_condR]
  · change τ (ψ (G'.condL i j y)) = τ (ψ y)
    rw [hL i j y ⟨ψ y, (hmem i j y).1 y.2⟩ rfl, hτ.tr_condL]

/-- The standard invariant of an extremal inclusion is a standard tracial λ-lattice, on an algebra
of the lowest universe, whose modulus squares to the index. -/
theorem exists_lambdaLattice_of_isExtremal (h : IsExtremal N M) :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (L : LambdaLattice 𝔄), L.IsStandard ∧
        IsStandardInvariant N M L.toCommutingSquareLattice ∧
        jonesIndex N M = ENNReal.ofReal (L.modulus ^ 2) := by
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG⟩ := exists_standardInvariant h.1 h.2.1 h.2.2.1 h.2.2.2.1
  obtain ⟨L, rfl⟩ := G.exists_toCommutingSquareLattice_eq_iff.2 ((isExtremal_iff hG).1 h)
  refine ⟨𝔄, i₁, i₂, i₃, i₄, L, L.isStandard_toCommutingSquareLattice.1 hG.1, hG, ?_⟩
  rw [jonesIndex_eq_modulus_sq hG, L.toCommutingSquareLattice_modulus]

/-- An irreducible inclusion of factors of type II₁ of index `r` has as standard invariant a
standard tracial λ-lattice of modulus `√r` in which `A 0 1` is the scalars. -/
theorem exists_lambdaLattice_of_isIrreducible (h : IsIrreducible N M) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) {r : ℝ} (hr : 0 ≤ r) (hidx : jonesIndex N M = ENNReal.ofReal r) :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (L : LambdaLattice 𝔄), L.IsStandard ∧ L.alg 0 1 = ⊥ ∧ L.modulus = √r ∧
        IsStandardInvariant N M L.toCommutingSquareLattice := by
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, hL, heq⟩ :=
    exists_lambdaLattice_of_isExtremal (isExtremal_of_isIrreducible h hN hM (by simp [hidx]))
  refine ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, ?_, ?_, hL⟩
  · rw [← L.toCommutingSquareLattice_alg]
    exact (isIrreducible_iff hL).1 h
  · rw [hidx, ENNReal.ofReal_eq_ofReal_iff hr (sq_nonneg _)] at heq
    rw [heq, Real.sqrt_sq L.modulus_pos.le]

end SmallIndexSubfactors
