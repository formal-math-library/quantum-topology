import Canon.Published3.Plumbing.ZhatTerm
import Canon.GPPV.QFunction.Sanity
import Canon.Lemmas.Plumbing.OneVertex
import Canon.Lemmas.Plumbing.ZhatSeries
import Mathlib.Tactic

/-!
# Tests for the terms of the lattice sum
-/

namespace Published3

open Plumbing

/-- Value.  For the graph with one vertex of weight `-1`, which gives the sphere, the terms at `0`,
`2` and `-2` are `-2 q ^ (-1/2)`, `q ^ (1/2)` and `q ^ (1/2)`, and all others are zero. -/
theorem zhatTerm_point (τ : ℂ) (l : ℤ) :
    zhatTerm (⟨⊥, fun _ => -1⟩ : Graph 1) τ (fun _ => l) =
      if l = 0 then -2 * Complex.exp (-(Real.pi * Complex.I * τ))
      else if l = 2 ∨ l = -2 then Complex.exp (Real.pi * Complex.I * τ) else 0 := by
  simp only [zhatTerm, Fin.prod_univ_one, degree_oneVertex, vertexCoeff_isolated,
    zhatExponent_oneVertex (show (-1 : ℤ) < 0 by simp)]
  by_cases h0 : l = 0
  · subst h0
    norm_num
    ring_nf
  by_cases h2 : l = 2 ∨ l = -2
  · rcases h2 with rfl | rfl <;>
    · norm_num
      ring_nf
  · obtain ⟨h2, h3⟩ := not_or.1 h2
    simp [h0, h2, h3]

/-- Property.  The terms at `l` and `-l` agree, so that `Ẑ` is the same for a label and its
opposite. -/
theorem zhatTerm_neg {s : ℕ} (Γ : Graph s) (τ : ℂ) (l : Fin s → ℤ) :
    zhatTerm Γ τ (-l) = zhatTerm Γ τ l := by
  have h := congrArg (fun x : ℚ => (x : ℂ)) (QFunctionTests.prod_vertexCoeff_neg Γ l)
  have he : Γ.zhatExponent (-l) = Γ.zhatExponent l := by
    have h1 : (fun v => (((-l) v : ℤ) : ℚ)) = -fun v => (l v : ℚ) := by ext v; simp
    rw [Graph.zhatExponent, Graph.zhatExponent, h1, Matrix.mulVec_neg, neg_dotProduct_neg]
  push_cast at h
  rw [zhatTerm, zhatTerm, he, ← h]

/-- Property.  For a negative definite graph the value of the q-series `Ẑ_a` at `τ` is the sum of
the terms at the vectors `a + 2 M n`, if they are summable. -/
theorem tsum_zhatTerm {s : ℕ} {Γ : Graph s} (h : Γ.IsNegativeDefinite) (a : Fin s → ℤ) (τ : ℂ)
    (hs : Summable fun n : Fin s → ℤ => zhatTerm Γ τ (a + 2 • Γ.linkingMatrix.mulVec n)) :
    ∑' n : Fin s → ℤ, zhatTerm Γ τ (a + 2 • Γ.linkingMatrix.mulVec n) = Γ.zhatFunction a τ := by
  let v : (Fin s → ℤ) → Fin s → ℤ := fun n => a + 2 • Γ.linkingMatrix.mulVec n
  let e : (Fin s → ℤ) → ℚ := fun n => Γ.zhatExponent (v n)
  rw [← (hs.hasSum.tsum_fiberwise e).tsum_eq, Graph.zhatFunction]
  refine tsum_congr fun c => ?_
  have h1 : ∀ n : e ⁻¹' {c}, zhatTerm Γ τ (v n) =
      ((∏ i, vertexCoeff (Γ.degree i) (v n i) : ℚ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * τ) := fun n => by
    rw [zhatTerm, show Γ.zhatExponent (v n) = c from n.2]
    push_cast
    rfl
  rw [tsum_congr h1, tsum_mul_right, Graph.zhatCoeff_eq h]
  congr 1
  have hf := Graph.finite_support_zhatSummand h a c
  rw [tsum_subtype (e ⁻¹' {c}) fun n => ((∏ i, vertexCoeff (Γ.degree i) (v n i) : ℚ) : ℂ),
    ← Rat.coe_castHom, map_finsum _ hf]
  refine Eq.trans (tsum_congr fun n => ?_) (tsum_eq_finsum (hf.subset fun n hn h0 => hn ?_))
  · by_cases hn : n ∈ e ⁻¹' {c}
    · rw [Set.indicator_of_mem hn, if_pos (show Γ.zhatExponent _ = c from hn)]
    · rw [Set.indicator_of_notMem hn, if_neg (show ¬ Γ.zhatExponent _ = c from hn), map_zero]
  · exact (congrArg (Rat.castHom ℂ) h0).trans (map_zero _)

end Published3
