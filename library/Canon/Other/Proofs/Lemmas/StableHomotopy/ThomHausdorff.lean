import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomClosed
import Mathlib.Topology.Separation.Regular

/-!
# Thom spaces are Hausdorff

The orbit of a point with finite vector is compact, so in the regular space of points it has a
neighbourhood apart from the points at infinity and from any other orbit. As classes of closed sets
are closed, these give neighbourhoods of classes.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open OnePoint Topology Set
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ThomDatum ι) {q : ℕ}

instance : T2Space (D.ThomSpace q) := by
  have key : ∀ a b : D.Point q, a.1.2.2 ≠ ∞ →
      (Quotient.mk _ a : D.ThomSpace q) ≠ Quotient.mk _ b →
      ∃ U V : Set (D.ThomSpace q), IsOpen U ∧ IsOpen V ∧ Quotient.mk _ a ∈ U ∧
        Quotient.mk _ b ∈ V ∧ Disjoint U V := by
    intro a b ha hab
    have : ContinuousSMul D.K (D.Point q) := ⟨D.continuous_smul_point₂⟩
    let A : Set (D.Point q) := (D.N : Set D.K) • {a}
    have hA : IsCompact A := D.isClosed_N.isCompact.smul_set isCompact_singleton
    have hB : IsClosed (Quotient.mk (D.thomSetoid q) ⁻¹' {Quotient.mk _ b}) :=
      (isClosed_singleton (X := D.ThomSpace q)).preimage continuous_quotient_mk'
    have hd : Disjoint A (Quotient.mk (D.thomSetoid q) ⁻¹' {Quotient.mk _ b}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨g, hg, _, rfl, rfl⟩ h
      exact hab ((Quotient.sound (s := D.thomSetoid q) (Or.inr ⟨g, hg, rfl⟩)).trans h)
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isClosed hA hB hd
    refine ⟨(Quotient.mk _ '' Uᶜ)ᶜ, (Quotient.mk _ '' Vᶜ)ᶜ,
      (D.isClosed_image_mk hU.isClosed_compl).isOpen_compl,
      (D.isClosed_image_mk hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨c, hc, e⟩
      rcases Quotient.exact (s := D.thomSetoid q) e.symm with ⟨h, -⟩ | ⟨g, hg, rfl⟩
      · exact ha h
      · exact hc (hAU ⟨g, hg, a, rfl, rfl⟩)
    · rintro ⟨c, hc, e⟩
      exact hc (hBV e)
    · rw [Set.disjoint_left]
      intro x hx hx'
      induction x using Quotient.inductionOn with
      | _ c =>
        exact Set.disjoint_left.1 hUV (not_not.1 fun h => hx ⟨c, h, rfl⟩)
          (not_not.1 fun h => hx' ⟨c, h, rfl⟩)
  refine ⟨fun x y hxy => ?_⟩
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      by_cases ha : a.1.2.2 = ∞
      · by_cases hb : b.1.2.2 = ∞
        · exact absurd (Quotient.sound (s := D.thomSetoid q) (Or.inl ⟨ha, hb⟩)) hxy
        · obtain ⟨U, V, hU, hV, h₁, h₂, h⟩ := key b a hb hxy.symm
          exact ⟨V, U, hV, hU, h₂, h₁, h.symm⟩
      · exact key a b ha hxy

end StableHomotopy

end Canon

end
