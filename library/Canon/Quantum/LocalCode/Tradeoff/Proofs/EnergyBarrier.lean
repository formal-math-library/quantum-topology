import Canon.Lemmas.Quantum.Stabilizer.BitSpace
import Canon.Lemmas.Quantum.SymplecticCode.StripBarrier
import Canon.Quantum.LocalCode.Tradeoff.Statements

/-!
# The Bravyi–Terhal bound on the energy barrier

The proof passes to the bit patterns of Pauli operators. A strip of bounded width carries a
nontrivial logical pattern, and switching on its qubits row by row excites only the generators
that meet the strip near the current row, or near the seam of a torus.
-/

namespace Quantum

/-- Two Pauli operators anticommute exactly when they do not commute. -/
theorem anticommute_iff_not_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : P ∈ pauliGroup ι)
    (hQ : Q ∈ pauliGroup ι) :
    (P : QubitSpace ι →L[ℂ] QubitSpace ι) * Q = -((Q : QubitSpace ι →L[ℂ] QubitSpace ι) * P) ↔
      ¬Commute P Q := by
  obtain ⟨a, x, z, hP⟩ := hP
  obtain ⟨a', x', z', hQ⟩ := hQ
  have h : (P : QubitSpace ι →L[ℂ] QubitSpace ι) * Q =
      bitSign (z ⬝ᵥ x' + z' ⬝ᵥ x) • ((Q : QubitSpace ι →L[ℂ] QubitSpace ι) * P) := by
    rw [hP, hQ, smul_mul_smul_comm, smul_mul_smul_comm]
    change _ • (pauliString x z * pauliString x' z') =
      _ • _ • (pauliString x' z' * pauliString x z)
    rw [pauliString_mul_comm, smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨fun ha hc => ?_, fun hn => ?_⟩
  · have h2 : (P : QubitSpace ι →L[ℂ] QubitSpace ι) * Q = Q * P := congrArg Subtype.val hc.eq
    have hsum := eq_neg_iff_add_eq_zero.mp (h2.symm.trans ha)
    have h0 : ((Q * P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
        QubitSpace ι →L[ℂ] QubitSpace ι) = 0 := by
      ext v w
      have h1 := congrArg (fun T : QubitSpace ι →L[ℂ] QubitSpace ι => (T v).ofLp w) hsum
      simp only [add_apply, WithLp.ofLp_add, Pi.add_apply, zero_apply, WithLp.ofLp_zero,
        Pi.zero_apply] at h1 ⊢
      rw [Submonoid.coe_mul]
      linear_combination h1 / 2
    have h3 := Unitary.coe_star_mul_self (Q * P)
    rw [h0, mul_zero] at h3
    have h4 := congrArg (fun O : QubitSpace ι →L[ℂ] QubitSpace ι =>
      (O (EuclideanSpace.single 0 1)).ofLp 0) h3
    simp at h4
  · rcases bit_eq_zero_or_one (z ⬝ᵥ x' + z' ⬝ᵥ x) with hb | hb
    · refine absurd (Subtype.ext ?_) hn
      rw [Submonoid.coe_mul, Submonoid.coe_mul, h, hb, bitSign_zero, one_smul]
    · rw [h, hb, bitSign_one]
      exact neg_one_smul ℂ ((Q : QubitSpace ι →L[ℂ] QubitSpace ι) * P)

open SymplecticCode in
/-- The Bravyi–Terhal bound on the energy barrier of two-dimensional local stabilizer codes, with
the constant `6 r ^ 2 m`.

Route: the source's proof of Theorem 2 is followed. Its Lemma 1 (cleaning) is
`SymplecticCode.exists_eqOn_of_correctable`, and the double centralizer used there is
`LinearMap.BilinForm.orthogonal_orthogonal`; its Proposition 1 (a logical operator in a strip) is
`SymplecticCode.exists_logical_in_strip`, applied to strips of width `r` on the plane and to
strips of width from `r` to below `3 r` on a torus; the row-by-row walk is
`SymplecticCode.exists_walk_of_height`, with the energy counted in `exists_walk_zmod`. Departures:
the strips of one parity form a correctable set by `SymplecticCode.correctable_of_separated`, so
the contradiction is the dimension count `SymplecticCode.not_correctable_of_cover` and not a
cleaned representative; a torus of side below `2 r` is bounded by counting all its generators. -/
theorem bravyiTerhal_energyBarrier_le_proved (r q m : ℕ) (hr : 1 ≤ r) (_hq : 1 ≤ q) (_hm : 1 ≤ m) :
    ∃ c : ℕ, ∀ (L : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] (pos : Q → ZMod L × ZMod L),
      (∀ x, {e | pos e = x}.ncard ≤ q) →
      ∀ (N : ℕ) (g : Fin N → unitary (QubitSpace Q →L[ℂ] QubitSpace Q)),
        (∀ i, IsSelfAdjoint (g i : QubitSpace Q →L[ℂ] QubitSpace Q)) →
        IsStabilizerGroup (Subgroup.closure (Set.range g)) →
        (∀ i, ∃ a b : ZMod L, ∀ e ∈ support (g i : QubitSpace Q →L[ℂ] QubitSpace Q),
          ∃ s t : ℕ, s < r ∧ t < r ∧ pos e = (a + s, b + t)) →
        (∀ x, {i | ∃ e ∈ support (g i : QubitSpace Q →L[ℂ] QubitSpace Q), pos e = x}.ncard ≤ m) →
        (∃ P, IsNontrivialLogical (Subgroup.closure (Set.range g)) P) →
        energyBarrier g ≤ 2 * c := by
  refine ⟨6 * r ^ 2 * m, fun L Q _ _ pos _ N g _ hS hbox hcount ⟨P, hP⟩ => ?_⟩
  set S := Subgroup.closure (Set.range g)
  have hgS : ∀ i, g i ∈ S := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hgP : ∀ i, g i ∈ pauliGroup Q := fun i => hS.le_pauliGroup (hgS i)
  set v : Fin N → Q → ZMod 2 × ZMod 2 := fun i =>
    pauliBits (g i : QubitSpace Q →L[ℂ] QubitSpace Q) with hvdef
  have hW : bitsSubmodule S hS.le_pauliGroup = Submodule.span (ZMod 2) (Set.range v) :=
    bitsSubmodule_closure_eq_span g hS.le_pauliGroup
  have hiso : Submodule.span (ZMod 2) (Set.range v) ≤
      (pairing Q).orthogonal (Submodule.span (ZMod 2) (Set.range v)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact mem_orthogonal_span_range fun i =>
      (commute_iff_pauliBits (hgP i) (hgP j)).mp (hS.commute _ (hgS i) _ (hgS j))
  obtain ⟨hP1, hP2⟩ := (isNontrivialLogical_iff_pauliBits hS.le_pauliGroup hP.1).mp hP
  rw [hW] at hP1 hP2
  obtain ⟨w, hw, hwW, p, hp0, hpn, hstep, hexc⟩ := exists_walk_zmod L pos v hiso hr
    (m := m) (fun i => by
      obtain ⟨a, b, hab⟩ := hbox i
      exact ⟨a, b, fun e he => hab e (by rw [support_eq_pauliBits (hgP i)]; exact he)⟩)
    (fun x => by
      refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun i => ?_)) (hcount x)
      simp only [Set.mem_ofPred_eq, support_eq_pauliBits (hgP i), hvdef]
      exact exists_congr fun e => and_comm)
    hP1 hP2
  -- the walk in the Pauli group, starting from the identity
  set γ : Fin (Fintype.card Q + 1) → unitary (QubitSpace Q →L[ℂ] QubitSpace Q) :=
    fun t => pauliOfBits (p t)
  refine le_trans (iInf₂_le (2 * (6 * r ^ 2 * m)) ⟨pauliOfBits w, Fintype.card Q, γ, ?_,
    ⟨?_, ?_, fun t => pauliOfBits_mem _, fun t => ?_⟩, fun t => ?_⟩) (by push_cast; rfl)
  · refine (isNontrivialLogical_iff_pauliBits hS.le_pauliGroup (pauliOfBits_mem w)).mpr ?_
    rw [pauliBits_pauliOfBits, hW]
    exact ⟨hw, hwW⟩
  · apply Subtype.ext
    simp only [γ, Fin.val_zero, hp0]
    exact pauliString_zero
  · simp [γ, hpn]
  · have hinv : (γ t.castSucc)⁻¹ ∈ pauliGroup Q :=
      (pauliGroup Q).inv_mem (pauliOfBits_mem _)
    rw [weight, support_eq_pauliBits ((pauliGroup Q).mul_mem hinv (pauliOfBits_mem (p t.succ))),
      pauliBits_mul hinv (pauliOfBits_mem _), pauliBits_inv (pauliOfBits_mem _),
      pauliBits_pauliOfBits, pauliBits_pauliOfBits]
    refine le_of_eq_of_le (congrArg Set.ncard (Set.ext fun i => ?_)) (hstep t)
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Fin.val_succ, Fin.val_castSucc]
    rw [← ZModModule.sub_eq_add, sub_ne_zero, ne_comm]
  · refine Nat.mul_le_mul_left 2
      (le_of_eq_of_le (congrArg Set.ncard (Set.ext fun i => ?_)) (hexc t))
    simp only [Set.mem_ofPred_eq, γ,
      anticommute_iff_not_commute (hgP i) (pauliOfBits_mem (p t)),
      commute_iff_pauliBits (hgP i) (pauliOfBits_mem (p t)), pauliBits_pauliOfBits, hvdef]

end Quantum
