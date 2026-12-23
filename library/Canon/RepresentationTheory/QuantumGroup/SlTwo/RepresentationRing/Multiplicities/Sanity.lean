import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Multiplicities
import Canon.Lemmas.RepresentationRing.Classification
import Canon.Lemmas.RepresentationRing.ClebschGordan
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation.Sanity

/-!
# Tests for direct sums of representations of `U_h(sl₂)`

Being isomorphic is an equivalence relation, and `V_m` and `V_n` are isomorphic only for `m = n`.
The representations `V_1` and `V_0 ⊕ V_0` have the same rank and are not isomorphic.

Maps from a direct sum are given by maps from its summands.  Its rank is the sum of their ranks, and
multiplicities count the factors of a product.  Every finite-dimensional representation is
isomorphic to `⨁_k V_k^{c_k}` for exactly one `c`.  For `V_m ⊗ V_n` it is the one of the source.
-/

noncomputable section

open PowerSeries QuantumSl2

universe u v w

namespace ComparisonTheorems.RepresentationRing.MultiplicitiesSanity

/-! ### Isomorphic representations -/

/-- Every representation is isomorphic to itself. -/
theorem isIsomorphic_refl (V : FinRep.{u}) : IsIsomorphic V V :=
  ⟨.refl Uh V⟩

/-- The relation is symmetric. -/
theorem isIsomorphic_symm {V : FinRep.{u}} {W : FinRep.{v}} (h : IsIsomorphic V W) :
    IsIsomorphic W V :=
  h.map .symm

/-- The relation is transitive. -/
theorem isIsomorphic_trans {U : FinRep.{u}} {V : FinRep.{v}} {W : FinRep.{w}}
    (h : IsIsomorphic U V) (h' : IsIsomorphic V W) : IsIsomorphic U W :=
  h.elim fun Φ => h'.map Φ.trans

/-- Isomorphic representations have the same rank. -/
theorem finrank_eq {V : FinRep.{u}} {W : FinRep.{v}} (h : IsIsomorphic V W) :
    Module.finrank ℚ⟦X⟧ V = Module.finrank ℚ⟦X⟧ W :=
  h.elim fun Φ => (Φ.restrictScalars ℚ⟦X⟧).finrank_eq

/-- The rank of `V_n` is `n + 1`. -/
theorem finrank_irrep (n : ℕ) : Module.finrank ℚ⟦X⟧ (irrep n) = n + 1 :=
  Module.finrank_fin_fun ℚ⟦X⟧

/-- The representations `V_m` and `V_n` are isomorphic only for `m = n`. -/
theorem isIsomorphic_irrep_iff (m n : ℕ) : IsIsomorphic (irrep m) (irrep n) ↔ m = n :=
  ⟨fun h => Nat.succ.inj ((finrank_irrep m).symm.trans ((finrank_eq h).trans (finrank_irrep n))),
    fun h => h ▸ isIsomorphic_refl _⟩

/-- The irreducible representations of rank `n + 1` are those that are isomorphic to `V_n`. -/
theorem mem_irreducibleClass_iff (V : FinRep.{0}) (n : ℕ) :
    V ∈ irreducibleClass n ↔ IsIsomorphic V (irrep n) :=
  ⟨nonempty_equiv_irrep, fun ⟨Φ⟩ => IrreducibleClassSanity.mem_irreducibleClass_of_linearEquiv
    Φ.symm (irrep_mem_irreducibleClass n)⟩

/-! ### Direct sums -/

/-- Maps to a representation `W` from as many copies of the representations `V_k` as the
multiplicities say are the restrictions of exactly one map from the direct sum. -/
theorem existsUnique_linearMap {ι : Type v} [DecidableEq ι] (V : ι → FinRep.{u}) (c : ι →₀ ℕ)
    (W : FinRep.{w}) (f : (k : c.support) → Fin (c k) → V k →ₗ[Uh] W) :
    ∃! g : directSum V c →ₗ[Uh] W, ∀ k i v, g (Pi.single k (Pi.single i v)) = f k i v := by
  have key (k : c.support) (i : Fin (c k)) (v : V k) :
      LinearMap.lsum Uh (fun k : c.support => Fin (c k) → V k) ℕ (fun k =>
        LinearMap.lsum Uh (fun _ => V k) ℕ (f k)) (Pi.single k (Pi.single i v)) = f k i v :=
    (LinearMap.lsum_piSingle Uh _ ℕ _ k _).trans
      (LinearMap.lsum_piSingle Uh (fun _ => V k) ℕ (f k) i v)
  exact ⟨_, key, fun g hg => LinearMap.pi_ext' fun k => LinearMap.pi_ext fun i v =>
    (hg k i v).trans (key k i v).symm⟩

/-- The rank of `⨁_k V_k^{c_k}` is the sum of the `c_k rk V_k`. -/
theorem finrank_directSum {ι : Type v} (V : ι → FinRep.{u}) (c : ι →₀ ℕ) :
    Module.finrank ℚ⟦X⟧ (directSum V c) = c.sum fun k a => a * Module.finrank ℚ⟦X⟧ (V k) := by
  refine (Module.finrank_pi_fintype ℚ⟦X⟧).trans ?_
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support fun k => c k * Module.finrank ℚ⟦X⟧ (V k)]
  exact Finset.sum_congr rfl fun k _ => (Module.finrank_pi_fintype ℚ⟦X⟧).trans (by simp)

/-- The underlying module of `⨁_k V_k^{c_k}` is Mathlib's direct sum of modules. -/
theorem nonempty_equiv_directSum (V : ℕ → FinRep.{u}) (c : ℕ →₀ ℕ) :
    Nonempty (directSum V c ≃ₗ[Uh] DirectSum ℕ fun k => Fin (c k) → V k) :=
  ⟨((directSumEquivPi Uh (fun k => V k) c).trans
    (LinearEquiv.piCurry Uh fun (k : c.support) (_ : Fin (c k)) => V k)).symm⟩

/-- A finite product of representations `V_k` is their direct sum, in which the multiplicity of
`V_k` is the number of the factors `V_k`. -/
theorem isIsomorphic_of_pi {V : ℕ → FinRep.{u}} {W : FinRep.{v}} {ι : Type*} [Finite ι] {n : ι → ℕ}
    (Φ : W ≃ₗ[Uh] ((i : ι) → V (n i))) {c : ℕ →₀ ℕ} (hc : ∀ k, c k = Nat.card {i // n i = k}) :
    IsIsomorphic W (directSum V c) := by
  obtain ⟨d, hd, ⟨Ψ⟩⟩ := exists_pi_equiv_directSum Uh (fun k => V k) n
  obtain rfl : c = d := Finsupp.ext fun k => (hc k).trans (hd k).symm
  exact (nonempty_equiv_directSum V c).map fun Θ => (Φ.trans Ψ).trans Θ.symm

/-- The direct sum with the multiplicities of one representation `V_n` is `V_n`. -/
theorem isIsomorphic_directSum_single (V : ℕ → FinRep.{u}) (n : ℕ) :
    IsIsomorphic (V n) (directSum V (.single n 1)) := by
  refine isIsomorphic_of_pi (n := fun _ : Unit => n) (LinearEquiv.funUnique Unit Uh (V n)).symm
    fun k => ?_
  rcases eq_or_ne n k with rfl | h
  · simp
  · simp [h]

/-- The direct sum of two direct sums has the sums of their multiplicities. -/
theorem isIsomorphic_directSum_add (V : ℕ → FinRep.{u}) (c d : ℕ →₀ ℕ) :
    IsIsomorphic ⟨directSum V c × directSum V d⟩ (directSum V (c + d)) := by
  obtain ⟨Φ⟩ := nonempty_equiv_directSum V c
  obtain ⟨Ψ⟩ := nonempty_equiv_directSum V d
  let n : (Σ k : c.support, Fin (c k)) ⊕ (Σ k : d.support, Fin (d k)) → ℕ :=
    Sum.elim (fun i => i.1) fun i => i.1
  refine isIsomorphic_of_pi (n := n) (((Φ.trans (directSumEquivPi Uh (fun k => V k) c)).prodCongr
    (Ψ.trans (directSumEquivPi Uh (fun k => V k) d))).trans
      (LinearEquiv.sumPiEquivProdPi Uh _ _ fun i => V (n i)).symm) fun k => ?_
  rw [Finsupp.add_apply, ← card_factors c, ← card_factors d, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.subtypeSum (p := fun i => n i = k)).symm

/-! ### Decompositions -/

/-- Direct sums of the `V_k` with different multiplicities are not isomorphic. -/
theorem isIsomorphic_directSum_irrep_iff (c d : ℕ →₀ ℕ) :
    IsIsomorphic (directSum irrep c) (directSum irrep d) ↔ c = d := by
  refine ⟨fun ⟨Φ⟩ => ?_, fun h => h ▸ isIsomorphic_refl _⟩
  obtain ⟨Ψ⟩ := nonempty_equiv_directSum irrep c
  obtain ⟨Θ⟩ := nonempty_equiv_directSum irrep d
  exact multiplicities_unique Ψ (Φ.trans Θ)

/-- Every finite-dimensional representation is a direct sum of representations `V_k`, with unique
multiplicities. -/
theorem existsUnique_isIsomorphic (V : FinRep.{u}) :
    ∃! c, IsIsomorphic V (directSum irrep c) := by
  obtain ⟨c, ⟨Φ⟩⟩ := exists_equiv_directSum V
  have h := (nonempty_equiv_directSum irrep c).map fun Θ => Φ.trans Θ.symm
  exact ⟨c, h, fun d h' => (isIsomorphic_directSum_irrep_iff d c).1
    (isIsomorphic_trans (isIsomorphic_symm h') h)⟩

/-- The example of the source: `V_m ⊗ V_n` is the direct sum of `V_|m - n|`, `V_(|m - n| + 2)`, …,
`V_(m + n)`. -/
theorem isIsomorphic_tensor (m n : ℕ) : IsIsomorphic (tensor (irrep m) (irrep n))
    (directSum irrep (∑ j : Fin (min m n + 1), .single (Nat.dist m n + 2 * j) 1)) := by
  obtain ⟨Φ⟩ := clebschGordan m n
  refine isIsomorphic_of_pi (Φ.trans (DirectSum.linearEquivFunOnFintype Uh _ _)) fun k => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ => Finsupp.single_apply

/-- Value: `V_1 ⊗ V_1` is `V_0 ⊕ V_2`. -/
theorem isIsomorphic_tensor_one : IsIsomorphic (tensor (irrep 1) (irrep 1))
    (directSum irrep (.single 0 1 + .single 2 1)) := by
  have h : ∑ j : Fin (min 1 1 + 1), Finsupp.single (Nat.dist 1 1 + 2 * (j : ℕ)) 1 =
      .single 0 1 + .single 2 1 := Fin.sum_univ_two _
  exact h ▸ isIsomorphic_tensor 1 1

/-- Non-example: `V_1` is not `V_0 ⊕ V_0`, although both have rank two. -/
theorem not_isIsomorphic_irrep_one : ¬ IsIsomorphic (irrep 1) (directSum irrep (.single 0 2)) :=
  fun h => by
    simpa using DFunLike.congr_fun ((isIsomorphic_directSum_irrep_iff _ _).1
      (isIsomorphic_trans (isIsomorphic_symm (isIsomorphic_directSum_single irrep 1)) h)) 0

end ComparisonTheorems.RepresentationRing.MultiplicitiesSanity

end
