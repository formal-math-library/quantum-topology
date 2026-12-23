import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Character
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CharacterSymmetry
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.GaussInterpolation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.LatticeSum

/-!
# The quantum traces of the colours at the Cartan group-like elements

Each dominant weight `m` has a lattice representation with a highest weight vector whose weights
are given by the Weyl character. Its quantum trace at `K_{-2y}`, times the quantum dimension of the
colour `y`, is its quantum dimension times the value of the mirrored character of `y` at `m + ρ`.

## Main statements

* `Canon.FormalQuantumGroup.exists_colourRep`: the representation of a colour.
* `Canon.FormalQuantumGroup.LatticeRep.rootTrace_K_mul`: the traces.
-/

noncomputable section

open PowerSeries AddMonoidAlgebra

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

open QuantumGroup in
omit [DecidableEq I] [CharZero k] in
/-- The representation of a colour: a lattice in the simple module, with its highest weight
vector, whose weights are those of the Weyl character. -/
theorem exists_colourRep [CharZero k] (h : IsStandardData D d w) {m : I → ℤ}
    (hm : D.weightLattice.IsDominant m) :
    ∃ (n : ℕ) (Λ : LatticeRep D (1 : k) d n) (top : Fin n), Λ.IsHighest top m ∧
      IsSimpleLattice Λ m top ∧
      D.weylCharacter m = ∑ a, AddMonoidAlgebra.single (Λ.weight a) 1 := by
  classical
  have hD := h.isFiniteType
  have hd : ∀ i, (d i : k) = 1 * D.d i := fun i ↦ by rw [one_mul, h.coe_scaling]
  obtain ⟨n, Λ, e, top, htop, he, hgen, hspan⟩ := exists_latticeRep hD one_ne_zero hd hm
  have hq := laurentParam_pow_ne_one (one_ne_zero (α := k))
  have := finiteDimensional_dominantModule (D := D) (q := laurentParam (1 : k)) hm hq hD
  have hcard : ∀ μ, Module.finrank (LaurentSeries k)
      (weightSpace D (laurentParam (1 : k)) (DominantModule D (laurentParam (1 : k)) m) μ) =
        Nat.card {a // Λ.weight a = μ} :=
    finrank_weightSpace_eq_card (Module.Basis.ofEquivFun e) (Λ.basis_mem_weightSpace e he) hq
  refine ⟨n, Λ, top, ⟨htop, fun a ha ↦ ?_, Λ.exists_weight_eq_sub e he hD one_ne_zero hm, hspan⟩,
    ⟨e, he, hgen⟩, ?_⟩
  · obtain ⟨wl, hw⟩ := hD.exists_isLongestWord
    have hcard' := Λ.card_weight_eq_sub e he hD one_ne_zero hm hw (η := 0) fun i ↦ by
      simpa [CartanDatum.weightLattice] using hm i
    have h1 : Nat.card {m : Fin wl.length → ℕ // ∑ r, m r • D.wordRoot wl r = 0} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b ↦ Subtype.ext (((sum_wordRoot_nonneg hw.1 hD a.1).2 a.2).trans
        ((sum_wordRoot_nonneg hw.1 hD b.1).2 b.2).symm)⟩, ⟨0, by simp⟩⟩
    rw [h1, map_zero, sub_zero, Nat.card_eq_one_iff_unique] at hcard'
    exact congrArg Subtype.val
      (@Subsingleton.elim _ hcard'.1 (⟨a, ha⟩ : {t // Λ.weight t = m}) ⟨top, htop⟩)
  · rw [(isWeylCharacter_dominantModule hD hq hm).weylCharacter_eq]
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ ↦ ?_)
    rw [QuantumGroup.formalCharacter_coeff μ hq, hcard, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_boole,
      Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- The square of `v` is the parameter `q`. -/
theorem rootHalfParameter_sq : rootHalfParameter k ^ 2 = rootParameter k := by
  rw [rootHalfParameter, rootParameter, ← map_pow]
  congr 1
  rw [← zpow_natCast, ← QuantumGroup.formalExp_intCast_mul,
    show ((((2 : ℕ) : ℤ)) : k) = algebraMap ℚ k 2 by rw [map_ofNat]; norm_num, ← map_mul]
  norm_num

omit [Fintype I] [DecidableEq I] in
/-- The Weyl product of `v` at `ρ` is not zero. -/
theorem weylProduct_rootHalfParameter_ne_zero (hD : D.IsFiniteType) :
    D.weylProduct (rootHalfParameter k) D.weylVector ≠ 0 := by
  rw [hD.weylProduct_eq_prod, Finset.prod_ne_zero_iff]
  intro β hβ
  have hn := (CartanDatum.weightPairing_weylVector_pos (hD.finite_positiveRoots.mem_toFinset.1
      hβ)).ne'
  obtain ⟨u, hu⟩ := CartanDatum.IsFiniteType.exists_rootParameter_zpow_sub_one (k := k) hn
  intro h0
  have e : ((rootParameter k ^ D.weightPairing D.weylVector β : (PowerSeries k)ˣ) : PowerSeries k)
      - 1 = ((rootHalfParameter k ^ D.weightPairing D.weylVector β : (PowerSeries k)ˣ) :
        PowerSeries k) * (((rootHalfParameter k ^ D.weightPairing D.weylVector β :
        (PowerSeries k)ˣ) : PowerSeries k) - ((rootHalfParameter k ^
          (-D.weightPairing D.weylVector β) : (PowerSeries k)ˣ) : PowerSeries k)) := by
    rw [mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one, ← rootHalfParameter_sq, ← zpow_natCast, ← zpow_mul]
    congr 3
    push_cast
    ring
  rw [h0, mul_zero, hu] at e
  exact mul_ne_zero (pow_ne_zero 2 X_ne_zero) u.ne_zero e

namespace LatticeRep

variable {n : ℕ} {Λ : LatticeRep D (1 : k) d n} {m : I → ℤ}

omit [DecidableEq I] [CharZero k] in
/-- The quantum trace at `K_{-2y}` is a value of the Weyl character. -/
theorem rootTrace_K_eq_pairingValue (h : IsStandardData D d w)
    (hχ : D.weylCharacter m = ∑ a, AddMonoidAlgebra.single (Λ.weight a) 1) (y : I →₀ ℤ) :
    Λ.toMatrixRep.rootTrace w (rootLeg D.a d 0 (K D.a d (2 • (-y)))) =
      D.pairingValue (rootHalfParameter k)⁻¹ (2 • y + D.twoRho) (D.weylCharacter m) := by
  classical
  have hD := h.isFiniteType
  have hw := h.isLongestWord
  have hsum : ∑ r, D.wordRoot w r = D.twoRho := by
    rw [CartanDatum.twoRho, finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots,
      show hD.finite_positiveRoots.toFinset = Finset.univ.image (D.wordRoot w) from
        Finset.coe_injective (by simp [hw.range_wordRoot hD]),
      Finset.sum_image fun r _ r' _ e ↦ hw.1.wordRoot_injective hD e]
  rw [Λ.rootTrace_K h.coe_scaling, hχ, map_sum, hsum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [CartanDatum.pairingValue_single, Int.cast_one, one_mul, inv_zpow',
    show 2 • -y - D.twoRho = -(2 • y + D.twoRho) by rw [smul_neg]; abel, map_neg]

omit [DecidableEq I] in
/-- **The traces at `K_{-2y}`**, for a dominant `y` in the root lattice. -/
theorem rootTrace_K_mul (h : IsStandardData D d w) (hm : D.weightLattice.IsDominant m)
    (hχ : D.weylCharacter m = ∑ a, AddMonoidAlgebra.single (Λ.weight a) 1) {y : I →₀ ℤ}
    (hy : D.weightLattice.IsDominant (D.weightLattice.rootHom y)) :
    Λ.toMatrixRep.rootTrace w (rootLeg D.a d 0 (K D.a d (2 • (-y)))) *
        D.weightValue (rootParameter k) D.weylVector (D.rootCharacter (PowerSeries k) y) =
      Λ.toMatrixRep.rootTrace w 1 * cartanEval (fun i ↦ ((D.d i * m i : ℤ) : k))
        (D.cartanSeries k (CartanDatum.mirror (D.rootCharacter (PowerSeries k) y))) := by
  have hD := h.isFiniteType
  have e0 := rootTrace_K_eq_pairingValue h hχ (0 : I →₀ ℤ)
  simp only [neg_zero, smul_zero, zero_add, K_eq_mk] at e0
  have hK0 : FormalQuantumGroup.mk D.a d (expSeries (k := k)
      (cartanSymbol d (0 : I →₀ ℤ))) = 1 := by
    rw [show cartanSymbol d (0 : I →₀ ℤ) = 0 by simp [cartanSymbol], expSeries_zero_eq_one, map_one]
  rw [hK0, map_one] at e0
  have hv : D.weylProduct (rootHalfParameter k)⁻¹ D.weylVector ≠ 0 := by
    rw [hD.weylProduct_inv]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (weylProduct_rootHalfParameter_ne_zero hD)
  have hself : D.weightValue ((rootHalfParameter k)⁻¹ ^ 2) D.weylVector
      (D.rootCharacter (PowerSeries k) y) =
      D.weightValue (rootParameter k) D.weylVector (D.rootCharacter (PowerSeries k) y) := by
    have e1 := hD.weightValue_rootCharacter_mul_weylProduct (R := PowerSeries k) hy
      (rootHalfParameter k)⁻¹
    have e2 := hD.weightValue_rootCharacter_mul_weylProduct (R := PowerSeries k) hy
      (rootHalfParameter k)
    rw [hD.weylProduct_inv, hD.weylProduct_inv, mul_left_comm, ← e2, rootHalfParameter_sq] at e1
    exact mul_right_cancel₀ (weylProduct_rootHalfParameter_ne_zero hD)
      (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) e1)
  rw [CartanDatum.cartanEval_cartanSeries, CartanDatum.weightValue_mirror,
    rootTrace_K_eq_pairingValue h hχ, e0, ← hself]
  rw [hD.pairingValue_weylCharacter_mul hm hy _ hv, inv_pow, rootHalfParameter_sq]

end LatticeRep

end Canon.FormalQuantumGroup

end
