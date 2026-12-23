import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Reparam
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Innermost
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Swap

/-!
# All redundant circles at once

Disjoint curves containing a maximal cut system have the value of the system times the
power of the factor counting the other curves.

## Main results

* `CodeValue.IsCurveValue.of_cutVertex_lower`, `of_cutVertex_upper`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

variable {k : Type u} [Field k] {E : CodeValue k}
  {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {g m m' : ℕ}
  {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F} {z : k}

/-- An innermost upper curve beside a maximal cut system multiplies the value by the
factor. -/
theorem IsCurveValue.snoc_upper (y : CutVertex g F) {e : Fin g → Fin m'}
    (hy : ∀ i, b (e i) = y.curve i) (hb : Pairwise (Disjoint on fun i => (b i).range))
    {c : SimpleClosedCurve (𝓡 2) F} (hc : ∀ i, Disjoint (b i).range c.range)
    {p : F} (hp : p ∈ (⋃ i, (y.curve i).range)ᶜ \ c.range)
    (hW : ∀ j, Disjoint (connectedComponentIn ((⋃ i, (y.curve i).range)ᶜ \ c.range) p) (b j).range)
    (ha : Pairwise (Disjoint on fun j => (a j).range))
    (hab : ∀ i j, (a j).IsTransverse (b i)) (hac : ∀ j, (a j).IsTransverse c)
    (hA : ContainsCutSystem a) (h : IsCurveValue E o a b z) :
    IsCurveValue E o a (Fin.snoc b c) (E.upperFactor * z) :=
  isCurveValue_swap_iff.1
    (h.swap.snoc_lower y hy hb hc hp hW ha (fun i j => (hab j i).symm) (fun i => (hac i).symm) hA :
      IsCurveValue E.swap (-o) (Fin.snoc b c) a (E.swap.lowerFactor * z))

/-- Lower curves beyond a maximal cut system multiply the value by the factor each. -/
theorem IsCurveValue.of_cutVertex_lower (x : CutVertex g F) {e : Fin g → Fin m}
    (hx : ∀ i, a (e i) = x.curve i) (ha : Pairwise (Disjoint on fun j => (a j).range))
    (hb : Pairwise (Disjoint on fun i => (b i).range))
    (hab : ∀ i j, (a j).IsTransverse (b i))
    (hB : ContainsCutSystem b) (h : IsCurveValue E o x.curve b z) :
    IsCurveValue E o a b (E.lowerFactor ^ (m - g) * z) := by
  refine x.redundant_induction (P := fun l a => (∀ i j, (a j).IsTransverse (b i)) →
    IsCurveValue E o a b (E.lowerFactor ^ (l - g) * z)) ?_ ?_ ?_ ha hx hab
  · intro l l' σ a' ha' htr
    obtain rfl : l = l' := by simpa using Fintype.card_congr σ
    exact (ha' fun i j => by simpa using htr i (σ.symm j)).comp_equiv σ (Equiv.refl _)
  · exact fun _ => by simpa using h
  · intro l a' c e' hx' ha' hc hp hind htr
    obtain ⟨p, hp, hW⟩ := hp
    have htr' : ∀ i j, (a' j).IsTransverse (b i) := fun i j => by simpa using htr i j.castSucc
    have hl : g ≤ l := by
      refine le_trans (le_of_eq (Fintype.card_fin g).symm)
        ((Fintype.card_le_of_injective e' fun i i' he => ?_).trans (Fintype.card_fin l).le)
      exact x.curve_injective ((hx' i).symm.trans (he ▸ hx' i'))
    rw [show l + 1 - g = l - g + 1 by omega, pow_succ', mul_assoc]
    exact (hind htr').snoc_lower x hx' ha' hc hp hW hb htr'
      (fun i => by simpa using htr i (Fin.last l)) hB

/-- Upper curves beyond a maximal cut system multiply the value by the factor each. -/
theorem IsCurveValue.of_cutVertex_upper (y : CutVertex g F) {e : Fin g → Fin m'}
    (hy : ∀ i, b (e i) = y.curve i) (ha : Pairwise (Disjoint on fun j => (a j).range))
    (hb : Pairwise (Disjoint on fun i => (b i).range))
    (hab : ∀ i j, (a j).IsTransverse (b i))
    (hA : ContainsCutSystem a) (h : IsCurveValue E o a y.curve z) :
    IsCurveValue E o a b (E.upperFactor ^ (m' - g) * z) := by
  refine y.redundant_induction (P := fun l b => (∀ i j, (a j).IsTransverse (b i)) →
    IsCurveValue E o a b (E.upperFactor ^ (l - g) * z)) ?_ ?_ ?_ hb hy hab
  · intro l l' σ b' hb' htr
    obtain rfl : l = l' := by simpa using Fintype.card_congr σ
    exact (hb' fun i j => by simpa using htr (σ.symm i) j).comp_equiv (Equiv.refl _) σ
  · exact fun _ => by simpa using h
  · intro l b' c e' hy' hb' hc hp hind htr
    obtain ⟨p, hp, hW⟩ := hp
    have htr' : ∀ i j, (a j).IsTransverse (b' i) := fun i j => by simpa using htr i.castSucc j
    have hl : g ≤ l := by
      refine le_trans (le_of_eq (Fintype.card_fin g).symm)
        ((Fintype.card_le_of_injective e' fun i i' he => ?_).trans (Fintype.card_fin l).le)
      exact y.curve_injective ((hy' i).symm.trans (he ▸ hy' i'))
    rw [show l + 1 - g = l - g + 1 by omega, pow_succ', mul_assoc]
    exact (hind htr').snoc_upper y hy' hb' hc hp hW ha htr'
      (fun j => by simpa using htr (Fin.last l) j) hA

end Canon.CodeValue
