import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Criterion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Probes from a non-degenerate pairing

When combinations of probes pair with links near the subset to the entries of a matrix of
non-zero determinant times the empty link, the rows of the inverse matrix give probes that tell
these links apart.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : ManifoldOrientation I M) {K : Type*} [Field K] {A : Kˣ}

/-- Links near the subset, one for each element of a finite set, which combinations of probes pair
to the entries of a matrix of non-zero determinant, are told apart by the probes. -/
theorem hasProbes_of_pairing {U₁ : TopologicalSpace.Opens M} {G Q : Set M}
    {P : ℕ → Set (FramedLink I U₁)} {D : ℕ → ℕ} {S : ℕ → Type*} [∀ N, Fintype (S N)]
    [∀ N, DecidableEq (S N)] (hD : ∀ N, Fintype.card (S N) = D N)
    (hQ : ∀ N, ∀ L ∈ P N, (pieceLink L).image ⊆ Q)
    (h : ∀ N, ∀ W : Set M, IsOpen W → G ⊆ W → ∃ (b : S N → FramedLink I U₁)
      (hd : ∀ L ∈ P N, ∀ t, Disjoint L.image (b t).image) (B : Matrix (S N) (S N) K),
      (∀ t, (pieceLink (b t)).image ⊆ W) ∧ B.det ≠ 0 ∧
      ∀ s, ∃ (n : ℕ) (l : Fin n → FramedLink I U₁) (hl : ∀ i, l i ∈ P N) (a : Fin n → K),
        ∀ t, ∑ i, a i • SkeinModule.mk (o.restrict U₁) K A
            ((l i).union (b t) (hd _ (hl i) t)) =
          B s t • SkeinModule.mk (o.restrict U₁) K A (.emptyLink I U₁)) :
    HasProbes o U₁ G Q A P D := by
  classical
  intro N W hW hGW
  obtain ⟨b, hd, B, hbW, hB, hl⟩ := h N W hW hGW
  choose n l hl a ha using hl
  set f : S N ≃ Fin (D N) := Fintype.equivFinOfCardEq (hD N)
  set g : (Σ s, Fin (n s)) ≃ Fin (Fintype.card (Σ s, Fin (n s))) := Fintype.equivFin _
  refine ⟨D N, fun k => b (f.symm k), fun L hL k => hd L hL _, fun t k => if t = k then 1 else 0,
    hQ N, fun k => hbW _, fun s => ⟨_, fun i => l _ (g.symm i).2, fun i => hl _ _,
      fun i => B⁻¹ (f.symm s) (g.symm i).1 * a _ (g.symm i).2, fun t => ?_⟩⟩
  have hv : ∀ i, (∑ k, ((B⁻¹ (f.symm s) (g.symm i).1 * a _ (g.symm i).2) *
      if t = k then 1 else 0) • SkeinModule.mk (o.restrict U₁) K A
        ((l _ (g.symm i).2).union (b (f.symm k)) (hd _ (hl _ _) _))) =
      B⁻¹ (f.symm s) (g.symm i).1 • a _ (g.symm i).2 • SkeinModule.mk (o.restrict U₁) K A
        ((l _ (g.symm i).2).union (b (f.symm t)) (hd _ (hl _ _) _)) := fun i => by
    rw [Finset.sum_eq_single t (fun k _ hk => by rw [if_neg (Ne.symm hk), mul_zero, zero_smul])
      (by simp), if_pos rfl, mul_one, mul_smul]
  rw [Finset.sum_congr rfl fun i _ => hv i]
  rw [g.symm.sum_comp (fun x : Σ s, Fin (n s) => B⁻¹ (f.symm s) x.1 • a x.1 x.2 •
    SkeinModule.mk (o.restrict U₁) K A ((l x.1 x.2).union (b (f.symm t)) (hd _ (hl _ _) _))),
    Fintype.sum_sigma]
  rw [Finset.sum_congr rfl fun x _ => (Finset.smul_sum (r := B⁻¹ (f.symm s) x)).symm]
  simp only [ha, ← mul_smul, ← Finset.sum_smul]
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB), Matrix.one_apply]
  simp only [f.symm.injective.eq_iff]
  split_ifs <;> simp

end Canon.Skein

end
