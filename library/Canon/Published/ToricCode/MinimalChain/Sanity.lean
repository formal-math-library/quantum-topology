import Canon.Lemmas.Links.ToricCode.LinkBoundary
import Canon.Published.ToricCode.MinimalChain
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for boundaries of chains of links and chains of minimal weight

On the two lattices of the toric code the boundary is the boundary map of the combinatorial map. A
single site is no boundary. On a triangle the chain of minimal weight between two corners depends on
the weights of the sides. If the links suffer errors with given probabilities, the chains of minimal
weight for the weights `log ((1 - p) / p)` are the most probable ones.
-/

namespace Published.ToricCode.MinimalChainSanity

open CombinatorialMapB

section Torus

variable (L : ℕ) [NeZero L]

/-- On the square lattice on the torus the boundary map is that of the combinatorial map, and on the
dual lattice it is that of the dual map. -/
theorem linkBoundary_torus (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    linkBoundary (torusLattice L) c = (squareTorus L).boundary c ∧
      linkBoundary (dualTorusLattice L) c = (squareTorus L).dual.boundary c :=
  ⟨linkBoundary_torusLattice L c, linkBoundary_dualTorusLattice L c⟩

end Torus

section Triangle

/-- Value: the side from the corner `0` to the corner `1` of a triangle has these two corners as its
boundary. -/
theorem linkBoundary_triangle :
    linkBoundary (⟨ZMod 3, ZMod 3, id, (· + 1)⟩ : SourceTargetQuiver) (Pi.single 0 1) =
      Pi.single 0 1 + Pi.single 1 1 := by
  decide +kernel

/-- Value: with equal weights the side of the triangle is the chain of minimal weight between its
two corners, and the path along the other two sides is not. -/
theorem isMinimalChain_triangle (c : ZMod 3 → ZMod 2) :
    IsMinimalChain (⟨ZMod 3, ZMod 3, id, (· + 1)⟩ : SourceTargetQuiver) 1
      (Pi.single 0 1 + Pi.single 1 1) c ↔ c = Pi.single 0 1 := by
  have h : ∀ c, linkBoundary (⟨ZMod 3, ZMod 3, id, (· + 1)⟩ : SourceTargetQuiver) c =
      Pi.single 0 1 + Pi.single 1 1 ↔ c = Pi.single 0 1 ∨ c = Pi.single 1 1 + Pi.single 2 1 := by
    decide +kernel
  have h1 : ∑ e : ZMod 3 with (Pi.single 0 1 : ZMod 3 → ZMod 2) e = 1, (1 : ZMod 3 → ℝ) e = 1 := by
    have : (Finset.univ.filter fun e : ZMod 3 =>
        (Pi.single 0 1 : ZMod 3 → ZMod 2) e = 1).card = 1 := by
      decide +kernel
    simp [this]
  have h2 : ∑ e : ZMod 3 with (Pi.single 1 1 + Pi.single 2 1 : ZMod 3 → ZMod 2) e = 1,
      (1 : ZMod 3 → ℝ) e = 2 := by
    have : (Finset.univ.filter fun e : ZMod 3 =>
        (Pi.single 1 1 + Pi.single 2 1 : ZMod 3 → ZMod 2) e = 1).card = 2 := by
      decide +kernel
    simp only [Pi.one_apply, Finset.sum_const, this]
    norm_num
  constructor
  · rintro ⟨hb, hc⟩
    refine ((h c).1 hb).resolve_right ?_
    rintro rfl
    have h3 : (2 : ℝ) ≤ 1 := h2.symm.trans_le ((hc _ ((h _).2 (Or.inl rfl))).trans_eq h1)
    norm_num at h3
  · rintro rfl
    refine ⟨(h _).2 (Or.inl rfl), fun c' hc' => ?_⟩
    obtain rfl | rfl := (h c').1 hc'
    · exact le_rfl
    · exact h1.trans_le (one_le_two.trans_eq h2.symm)

end Triangle

section Probability

variable {Q : SourceTargetQuiver} [Fintype Q.I₁] [DecidableEq Q.I₀]

/-- There is no chain of minimal weight with a single site as its boundary. -/
theorem not_isMinimalChain_single [Fintype Q.I₀] (w : Q.I₁ → ℝ) (x : Q.I₀) (c : Q.I₁ → ZMod 2) :
    ¬ IsMinimalChain Q w (Pi.single x 1) c := by
  intro h
  have h1 := sum_linkBoundary Q c
  rw [h.boundary_eq] at h1
  simp at h1

/-- If each link `e` suffers an error with probability `p e`, independently of the others, then the
chains of minimal weight for the weights `log ((1 - p e) / p e)` are the most probable chains with
the given boundary. -/
theorem isMinimalChain_iff_probability {p : Q.I₁ → ℝ} (h0 : ∀ e, 0 < p e) (h1 : ∀ e, p e < 1)
    (b : Q.I₀ → ZMod 2) (c : Q.I₁ → ZMod 2) :
    IsMinimalChain Q (fun e => Real.log ((1 - p e) / p e)) b c ↔
      linkBoundary Q c = b ∧ ∀ c', linkBoundary Q c' = b →
        ∏ e, (if c' e = 1 then p e else 1 - p e) ≤ ∏ e, if c e = 1 then p e else 1 - p e := by
  have hpos : ∀ c : Q.I₁ → ZMod 2, 0 < ∏ e, (if c e = 1 then p e else 1 - p e) := fun c =>
    Finset.prod_pos fun e _ => by
      split_ifs
      exacts [h0 e, sub_pos.2 (h1 e)]
  have hlog : ∀ c : Q.I₁ → ZMod 2, Real.log (∏ e, (if c e = 1 then p e else 1 - p e)) =
      ∑ e, Real.log (1 - p e) - ∑ e with c e = 1, Real.log ((1 - p e) / p e) := fun c => by
    rw [Real.log_prod (fun e _ => by
      split_ifs
      exacts [(h0 e).ne', (sub_pos.2 (h1 e)).ne']), Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [Real.log_div (sub_pos.2 (h1 e)).ne' (h0 e).ne']
      ring
    · ring
  have h : ∀ c c' : Q.I₁ → ZMod 2,
      (∑ e with c e = 1, Real.log ((1 - p e) / p e) ≤
        ∑ e with c' e = 1, Real.log ((1 - p e) / p e)) ↔
      ∏ e, (if c' e = 1 then p e else 1 - p e) ≤ ∏ e, if c e = 1 then p e else 1 - p e :=
    fun c c' => by
      rw [← Real.log_le_log_iff (hpos c') (hpos c), hlog, hlog]
      constructor <;> intro h <;> linarith
  exact ⟨fun hc => ⟨hc.1, fun c' hc' => (h c c').1 (hc.2 c' hc')⟩,
    fun hc => ⟨hc.1, fun c' hc' => (h c c').2 (hc.2 c' hc')⟩⟩

end Probability

end Published.ToricCode.MinimalChainSanity
