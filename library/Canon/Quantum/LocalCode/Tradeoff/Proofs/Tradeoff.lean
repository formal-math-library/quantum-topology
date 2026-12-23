import Canon.Lemmas.Quantum.Stabilizer.CodeDimension
import Canon.Lemmas.Quantum.SymplecticCode.PlaneTradeoff
import Canon.Quantum.LocalCode.Tradeoff.Statements

/-!
# The Bravyi–Poulin–Terhal bound `k d² = O(n)`

The proof passes to the bit patterns of Pauli operators, where the stabilizer group becomes a
subspace `W` contained in its orthogonal, of dimension `n - k`, and the distance becomes the least
weight of a vector orthogonal to `W` and outside it.
-/

namespace Quantum

open SymplecticCode in
/-- The Bravyi–Poulin–Terhal tradeoff for two-dimensional local stabilizer codes, with the constant
`2304 r ^ 4`.

Route: the geometric part of the source is followed: squares of side of order `d / r` are
correctable by repeated expansion (`SymplecticCode.correctable_square`), and the lattice splits
into two correctable unions of blocks and a set `C` of corners
(`SymplecticCode.mul_sq_le_mul_card`). Departure: for stabilizer codes the entropic error
correction identities and the Disentangling Lemma, with the decomposition for two commuting
projectors that it rests on, are replaced by linear algebra on bit patterns: the cleaning lemma
(`SymplecticCode.exists_eqOn_of_correctable`) of Bravyi and Terhal, the union lemma
(`SymplecticCode.correctable_of_separated`), the expansion lemma
(`SymplecticCode.Correctable.union_of_boundary`) and the pairing bound `k ≤ |C|`
(`SymplecticCode.finrank_orthogonal_le_add`). A shift of the pattern with few qubits in `C` is
chosen by averaging, as the set of qubits is arbitrary. -/
theorem bravyiPoulinTerhal_tradeoff_proved (r : ℕ) (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ Λ : Finset (ℤ × ℤ), Λ.Nonempty →
      ∀ (m : ℕ) (g : Fin m → unitary (QubitSpace Λ →L[ℂ] QubitSpace Λ)),
        IsStabilizerGroup (Subgroup.closure (Set.range g)) →
        (∀ i, ∃ a b : ℤ, ∀ p ∈ support (g i : QubitSpace Λ →L[ℂ] QubitSpace Λ),
          (p : ℤ × ℤ).1 ∈ Set.Ico a (a + r) ∧ (p : ℤ × ℤ).2 ∈ Set.Ico b (b + r)) →
        ∀ k : ℕ, 1 ≤ k →
          Module.finrank ℂ (stabilizerCodeSpace (Subgroup.closure (Set.range g))) = 2 ^ k →
          ∃ d : ℕ, stabilizerDistance (Subgroup.closure (Set.range g)) = d ∧
            (k : ℝ) * (d : ℝ) ^ 2 ≤ c * Λ.card := by
  refine ⟨2304 * (r : ℝ) ^ 4, by positivity, fun Λ _ m g hS hloc k hk hdim => ?_⟩
  set S := Subgroup.closure (Set.range g)
  have hgS : ∀ i, g i ∈ S := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  set W := bitsSubmodule S hS.le_pauliGroup with hWdef
  have hWspan : W = Submodule.span (ZMod 2)
      (Set.range fun i => pauliBits (g i : QubitSpace Λ →L[ℂ] QubitSpace Λ)) :=
    bitsSubmodule_closure_eq_span g hS.le_pauliGroup
  have hiso : W ≤ (pairing Λ).orthogonal W := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact (commute_iff_pauliBits (hS.le_pauliGroup ht) (hS.le_pauliGroup hs)).mp
      (hS.commute t ht s hs)
  have hrank := hS.finrank_bitsSubmodule_add hdim
  rw [← hWdef] at hrank
  -- a logical operator exists
  obtain ⟨v, hv, hvW⟩ : ∃ v ∈ (pairing Λ).orthogonal W, v ∉ W := by
    by_contra h
    have hle : (pairing Λ).orthogonal W ≤ W := fun v hv => by_contra fun h' => h ⟨v, hv, h'⟩
    have := Submodule.finrank_mono hle
    have := finrank_add_finrank_orthogonal W
    lia
  have hP : IsNontrivialLogical S (pauliOfBits v) :=
    (isNontrivialLogical_iff_pauliBits hS.le_pauliGroup (pauliOfBits_mem v)).mpr
      (by rw [pauliBits_pauliOfBits]; exact ⟨hv, hvW⟩)
  -- hence the distance is finite
  have htop : stabilizerDistance S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (iInf₂_le (pauliOfBits v) hP)
  refine ⟨(stabilizerDistance S).toNat, (ENat.natCast_toNat htop).symm, ?_⟩
  have hd : ∀ w ∈ (pairing Λ).orthogonal W, w ∉ W →
      (stabilizerDistance S).toNat ≤ {i | w i ≠ 0}.ncard := by
    intro w hw hwW
    have hlog : IsNontrivialLogical S (pauliOfBits w) :=
      (isNontrivialLogical_iff_pauliBits hS.le_pauliGroup (pauliOfBits_mem w)).mpr
        (by rw [pauliBits_pauliOfBits]; exact ⟨hw, hwW⟩)
    have hle : stabilizerDistance S ≤
        (weight (pauliOfBits w : QubitSpace Λ →L[ℂ] QubitSpace Λ) : ℕ∞) := iInf₂_le _ hlog
    rw [weight, support_eq_pauliBits (pauliOfBits_mem w), pauliBits_pauliOfBits] at hle
    exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  rw [hWspan] at hiso hd hrank
  have key := mul_sq_le_mul_card (ι := Λ) Subtype.val Subtype.val_injective _ hiso hr
    (fun a i j hi hj => ?_) hd (k := k) ((add_comm _ _).trans hrank)
  · rw [Fintype.card_coe] at key
    exact_mod_cast key
  · have hsupp := support_eq_pauliBits (hS.le_pauliGroup (hgS a))
    obtain ⟨a0, b0, hab⟩ := hloc a
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab i (hsupp.symm ▸ hi)
    obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hab j (hsupp.symm ▸ hj)
    constructor <;> rw [abs_sub_lt_iff] <;> constructor <;> linarith

end Quantum
