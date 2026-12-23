/-
The birth of a pair of indices one and two keeps the value of a node.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Value
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue

/-!
# Values at births of pairs of indices one and two

The number of the pair is multiplied by the factor of a 1-handle, and the link gains one 1-handle
and one circle.

## Main results

* `HandleCalculus.exists_hasNodeValue_of_isBirthOneTwo`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric Real
open scoped Manifold ContDiff
open Canon (SimpleClass qdim muegerCentre sphericalDim)

namespace HandleCalculus

open Cerf

universe w v u

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

open scoped Classical in
/-- **Births of indices one and two.** If a node has a value, some node isotopic to one born from
it has the same value, the dimension of the category times the transparent part of the weights
being the factor of a 1-handle. -/
theorem exists_hasNodeValue_of_isBirthOneTwo [T2Space M] [CompactSpace M]
    (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    {u : SimpleClass C → k} (hu : ∀ s, u (t s) = u s) {c r : k}
    (hr : sphericalDim k C *
      (∑ s : SimpleClass C with muegerCentre C s.rep, u s * qdim k s.rep) = r)
    (hr0 : r ≠ 0) {N N' : Cerf.Node M} (hN : N.IsRegular) (hN' : N'.IsRegular)
    (h : N.IsBirthOneTwo N') (o : Manifold.Orientation (𝓡 4) M) {z : k}
    (hz : HasNodeValue u c r N o z) :
    ∃ N'' : Cerf.Node M, N''.IsRegular ∧ N'.IsTubeIsotopy N'' ∧
      HasNodeValue u c r N'' o z := by
  obtain ⟨Y, j, T, F, K, e₀, hj, hT, hP, hzval⟩ := hz
  obtain ⟨N'', e, Y', j', T', D, L, hFD, hKL, e'', τD, G, V, δ, i₀, d, hN'', hiso, hj', hT', hP',
      -, hD, hf, hτD, -, -, -, -, -, hG, hτG, hδ, hδi, hδj, hδr, hδG, hL, hd, hLc, hLf⟩ :=
    exists_pairPresentation_of_isBirthOneTwo hN hN' h o hj hT hP
  refine ⟨N'', hN'', hiso, Y', j', T', F.join D hFD, K.join L hKL, e'', hj', hT', hP', ?_⟩
  obtain ⟨hpair, hcount₁⟩ := pairValue_join_meridian (k := k) t ht hu (isApart_of_disjoint hP.1)
    hFD hKL (isApart_of_disjoint hP'.1) hD hf hδ hδi hδj hδr
    (fun z _ => disjoint_left.1 hG (hδG z)) hτD.1 (fun i q => disjoint_left.1 hG
      (hτG i q ▸ mem_image_of_mem G (mem_closedBall_zero_iff.2 (norm_ringCoord_le q)))) hL
    one_pos hd (show (2 * π)⁻¹ ≠ 0 by positivity) i₀ hLc hLf
  have hcount : (N''.count : ℤ) = N.count + 1 := by
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    exact_mod_cast h1.symm
  rw [hzval, hpair, sum_qdim_mul_ring_mul_qdim, hr, hcount, hcount₁, Nat.cast_add, Nat.cast_one,
    add_sub_add_right_eq_sub, pow_succ, ← mul_assoc, mul_comm r, mul_div_mul_right _ _ hr0]

end HandleCalculus

end
