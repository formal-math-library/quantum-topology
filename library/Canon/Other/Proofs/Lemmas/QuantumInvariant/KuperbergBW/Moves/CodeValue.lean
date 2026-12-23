import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Simple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.CurveContraction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.Local
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.Slide

/-!
# Kuperberg's contraction as a value of crossing codes

For an involutory Hopf algebra of nonzero dimension the contraction is invariant under all moves,
and a handle and an empty circle of either family multiply it by the dimension. The moves of the
upper family are those of the lower family for the dual Hopf algebra.

## Main definitions

* `Kuperberg.codeValue k H`: the contraction as a `CodeValue`.
-/

noncomputable section

open Module

namespace Canon.Kuperberg

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The contraction of a code in a fixed basis. -/
def codeContraction {g g' n : ℕ} (c : CrossingCode g g' n) : k :=
  circleContraction k H (Module.finBasis k H) c.upper c.lower c.isPositive

/-- Exchanging the families of a simple code and replacing the Hopf algebra by its dual keeps the
contraction. -/
theorem codeContraction_dual {g g' n : ℕ} {c : CrossingCode g g' n} (h : c.IsSimple) :
    codeContraction k (DualHopf k H) c.swap = codeContraction k H c :=
  circleContraction_dual _ _ h.nodup_upper h.existsUnique_upper h.nodup_lower h.existsUnique_lower

theorem codeContraction_addEmptyLower {g g' n : ℕ} (c : CrossingCode g g' n) :
    codeContraction k H c.addEmptyLower = (finrank k H : k) * codeContraction k H c :=
  circleContraction_cons_nil_lower _

variable [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

theorem codeContraction_slideLower {g g' n n₁ : ℕ} {c : CrossingCode g g' n}
    {c₁ : CrossingCode g g' n₁} (h : c.IsSimple) (hs : c.IsSlide c₁) :
    codeContraction k H c₁ = codeContraction k H c := by
  obtain ⟨r, j, left, rev, old, mate, u, v, hrj, hbij, hr, hu, hlr, hl, hs₁, hs₂⟩ := hs
  exact circleContraction_slide_lower _ h.nodup_upper h.existsUnique_upper h.nodup_lower
    h.existsUnique_lower hrj left rev old mate hbij hr hu hlr hl hs₁ hs₂

/-- Kuperberg's contraction as an invariant value of crossing codes. -/
def codeValue : CodeValue k where
  value c := codeContraction k H c
  lowerFactor := (finrank k H : k)
  upperFactor := (finrank k H : k)
  handleFactor := (finrank k H : k)
  lowerFactor_ne_zero := NeZero.ne _
  upperFactor_ne_zero := NeZero.ne _
  handleFactor_ne_zero := NeZero.ne _
  value_equiv _ _ e σ τ _ hu hl hs := circleContraction_equiv _ e σ τ hu hl hs
  value_isRotated c c₁ _ hu hl hs := by
    unfold codeContraction
    rw [hs]
    exact circleContraction_isRotated _ hu hl
  value_reverseUpper c i h := circleContraction_reverse_upper _ h.existsUnique_upper i
  value_reverseLower c j h :=
    circleContraction_reverse_lower _ h.nodup_upper h.existsUnique_upper h.nodup_lower
      h.existsUnique_lower j
  value_bigon c c₁ _ _ _ hb := by
    obtain ⟨old, p, q, i, j, u, v, u', v', hbij, hi, hj, hi₁, hj₁, hu, hl, hs, hpq⟩ := hb
    exact circleContraction_bigon _ old p q hbij i j hi hj hi₁ hj₁ hu hl hs hpq
  value_slideLower _ _ h _ _ hs := codeContraction_slideLower k H h hs
  value_slideUpper c c₁ h _ _ hs := by
    rw [← codeContraction_dual k H h,
      ← codeContraction_dual k H (c := c₁) (hs.isSimple h.swap).swap]
    exact codeContraction_slideLower k (DualHopf k H) h.swap hs
  value_addHandle c σ _ := circleContraction_stab _ _ _ _ σ
  value_addEmptyLower c _ := codeContraction_addEmptyLower k H c
  value_addEmptyUpper c h := by
    rw [← codeContraction_dual k H h, ← codeContraction_dual k H h.swap.addEmptyLower.swap,
      show (finrank k H : k) = (finrank k (DualHopf k H) : k) by
        rw [DualHopf.toDual.finrank_eq, Subspace.dual_finrank_eq]]
    exact codeContraction_addEmptyLower k (DualHopf k H) c.swap

end Canon.Kuperberg
