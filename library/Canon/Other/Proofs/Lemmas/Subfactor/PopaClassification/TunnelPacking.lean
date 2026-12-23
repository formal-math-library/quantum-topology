import Canon.Other.Proofs.Lemmas.Subfactor.AmenableExtremal
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.RowPacking
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelTower

/-!
# Packing in the odd rows of a tunnel

The odd row `S n′ ∩ S (i + 1)`, `i` even, of the tunnel of a strongly amenable subfactor goes,
reversing products, onto an even region of its tower, where projections of total trace at most one
can be packed; so they can be packed in the tunnel.

## Main results

* `Canon.Subfactor.PopaClassification.IsTunnel.exists_packing`
-/

noncomputable section

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra PopaClassification

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- Projections of an odd row of total trace at most one can be packed in a later odd row. -/
theorem PopaClassification.IsTunnel.exists_packing {S : ℕ → Subfactor M} {e : ℕ → M}
    {lam : ℝ} (h : IsTunnel S e lam) (hs : (S 1).IsStronglyAmenable) :
    ∀ i, Even i → 2 ≤ i → ∀ n, i + 1 ≤ n → ∀ (r : ℕ) (P : Fin r → M),
      (∀ k, P k ∈ relComm S (i + 1) n ∧ IsStarProjection (P k)) → ∑ k, (tr (P k)).re ≤ 1 →
      ∀ δ > (0 : ℝ), ∃ N' ≥ n, ∃ w : Fin r → M,
        (∀ k, w k ∈ relComm S (i + 1) N' ∧ IsStarProjection (star (w k) * w k) ∧
          P k * (star (w k) * w k) = star (w k) * w k ∧
          (tr (P k)).re - (tr (star (w k) * w k)).re ≤ δ) ∧
        ∀ k k', k ≠ k' → star (w k) * w k' = 0 := by
  obtain ⟨-, -, hf, T, hnorm, hext, -⟩ := hs
  have hN : (S 1).IsExtremal := IsAmenable.isExtremal ⟨hf, T, hnorm⟩
  intro i hi _ n hn r P hP hsum δ hδ
  obtain ⟨f, hfi, -, hfm, hfs, hft, hfc, hfr, -⟩ := h.exists_regionMap hf hN T
  have hmono : ∀ {a b : ℕ}, a ≤ b → ∀ x : M, x ∈ relComm S (i + 1) a →
      x ∈ relComm S 0 b := fun hab x hx => mem_relComm_iff.2
    ⟨h.top x, fun z hz => (mem_relComm_iff.1 hx).2 z (h.subset hab hz)⟩
  have hlift : ∀ b, (hb : n ≤ b) → ∀ k,
      f b ⟨P k, hmono hb _ (hP k).1⟩ = f n ⟨P k, hmono le_rfl _ (hP k).1⟩ := fun b hb k => by
    induction b, hb using Nat.le_induction with
    | base => rfl
    | succ b hb ih => rw [hfc b ⟨P k, hmono hb _ (hP k).1⟩ _ rfl, ih]
  let Q : Fin r → T.Union := fun k => f n ⟨P k, hmono le_rfl _ (hP k).1⟩
  obtain ⟨L, hL, W, hW, horth⟩ := T.exists_packing_commutantRegion hN hext hδ
    (hi.add even_two) (show i + 2 ≤ n + 1 by omega) Q
    (fun k => ⟨(hfr n (i + 1) n hn le_rfl).subset
        ⟨⟨P k, hmono le_rfl _ (hP k).1⟩, (hP k).1, rfl⟩,
      ⟨show Q k * Q k = Q k by
          rw [← hfm]
          exact congrArg (f n) (Subtype.ext (hP k).2.isIdempotentElem.eq),
        show star (Q k) = Q k by
          rw [← hfs]
          exact congrArg (f n) (Subtype.ext (hP k).2.isSelfAdjoint.star_eq)⟩⟩)
    (by simpa only [Q, hft] using hsum)
  obtain ⟨b, rfl⟩ : ∃ b, L = b + 1 := ⟨L - 1, by omega⟩
  have hnb : n ≤ b := by omega
  choose w hwS hwW using fun k => (hfr b (i + 1) b (by omega) le_rfl).symm.subset
    (show star (W k) ∈ (T.commutantRegion (i + 1 + 1) (b + 1) : Set T.Union) from
      star_mem (hW k).1)
  have hww : ∀ k, f b (star (w k) * w k) = star (W k) * W k := fun k => by
    rw [hfm, hfs, hwW, star_star]
  have hsq : ∀ k, IsStarProjection (star (w k) * w k) := fun k =>
    ⟨hfi _ (by rw [hfm, hww]; exact (hW k).2.1.isIdempotentElem.eq),
      IsSelfAdjoint.star_mul_self _⟩
  refine ⟨b, hnb, fun k => w k, fun k => ⟨hwS k, ?_, ?_, ?_⟩, fun k k' hkk => ?_⟩
  · exact (hsq k).map (relComm S 0 b).subtype
  · refine congrArg Subtype.val (hfi b (a₁ := ⟨P k, hmono hnb _ (hP k).1⟩ *
      (star (w k) * w k)) (a₂ := star (w k) * w k) ?_)
    rw [hfm, hww, hlift _ hnb k]
    have h2 := congrArg star (hW k).2.2.1
    rw [star_mul, (hW k).2.1.isSelfAdjoint.star_eq] at h2
    rwa [show star (Q k) = Q k by
      rw [← hfs]; exact congrArg (f n) (Subtype.ext (hP k).2.isSelfAdjoint.star_eq)] at h2
  · have h2 := (hW k).2.2.2
    rw [← hww, hft] at h2
    simpa only [Q, hft, MulMemClass.coe_mul, StarMemClass.coe_star] using h2
  · refine congrArg Subtype.val (hfi b (a₁ := star (w k) * w k') (a₂ := 0) ?_)
    rw [hfm, hfs, hwW, hwW, star_star, horth k' k hkk.symm, map_zero]

end Canon.Subfactor

end
