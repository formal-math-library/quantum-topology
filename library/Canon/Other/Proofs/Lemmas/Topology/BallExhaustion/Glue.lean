import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.FlatDisc
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Push

/-!
# Gluing two spaces exhausted by balls along a wall

Two closed sets exhausted by balls, whose intersection is a wall exhausted by discs and collared
on both sides, have a union exhausted by balls: the balls round the two parts of a compact set are
pushed off the wall until they meet in one disc of it, which lies in both frontier spheres by
invariance of domain, and two cylinders with a common bottom form a cylinder.

## Main results

* `Canon.IsBallExhausted.union`: the gluing, for 3-balls.
-/

noncomputable section

open Set Metric Topology Function TopologicalSpace
open scoped unitInterval

namespace Canon

variable {W : Type*} [TopologicalSpace W]

/-- A disc in the common wall lies in the frontier of a ball on one side of it. -/
theorem subset_image_sphere_of_wall {n : ℕ}
    (hW : ∀ x : W, ∃ (O : Set W) (ψ : W → EuclideanSpace ℝ (Fin n)),
      IsOpen O ∧ x ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O)
    {A B : Set W} {c : (A ∩ B : Set W) × I → W} (hc : Continuous c) (hci : Injective c)
    (hc0 : ∀ x, c (x, 0) = x) (hcB : range c ⊆ B)
    {b : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → W} (hb : IsEmbedding b)
    (hbA : range b ⊆ A) {D : Set W} (hDb : D ⊆ range b) (hD : D ⊆ A ∩ B) :
    D ⊆ b '' {v | ‖v.1‖ = 1} := by
  intro x hx
  obtain ⟨v, rfl⟩ := hDb hx
  refine ⟨v, le_antisymm (mem_closedBall_zero_iff.1 v.2) (not_lt.1 fun hv => ?_), rfl⟩
  have hA := mem_nhds_of_ball_image hW hb hbA v hv
  have hnear : ∀ᶠ t in 𝓝 (0 : I), c (⟨b v, hD hx⟩, t) ∈ A :=
    (hc.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
      (by simpa [hc0] using hA)
  have : (𝓝[{(0 : I)}ᶜ] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_compl_singleton]
    trivial
  obtain ⟨t, htA, ht⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set I)))).exists
  have hAB : c (⟨b v, hD hx⟩, t) ∈ A ∩ B := ⟨htA, hcB (mem_range_self _)⟩
  exact ht (congrArg Prod.snd (hci (hc0 ⟨_, hAB⟩).symm))

/-- The union of two sets exhausted by 3-balls along a common collared wall exhausted by discs is
exhausted by 3-balls. -/
theorem IsBallExhausted.union [MetrizableSpace W]
    (hW : ∀ x : W, ∃ (O : Set W) (ψ : W → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ x ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O)
    {A B : Set W} (hA : IsClosed A) (hB : IsClosed B) (hexA : IsBallExhausted 3 A)
    (hexB : IsBallExhausted 3 B) (hexP : IsBallExhausted 2 (A ∩ B))
    {cA cB : (A ∩ B : Set W) × I → W} (hcA : IsClosedEmbedding cA) (hcB : IsClosedEmbedding cB)
    (hcA0 : ∀ x, cA (x, 0) = x) (hcB0 : ∀ x, cB (x, 0) = x) (hcAA : range cA ⊆ A)
    (hcBB : range cB ⊆ B) (hcAO : ∃ O, IsOpen O ∧ O ∩ A = cA '' {q | q.2 < 1})
    (hcBO : ∃ O, IsOpen O ∧ O ∩ B = cB '' {q | q.2 < 1}) :
    IsBallExhausted 3 (A ∪ B) := by
  intro C hCAB hC
  have hP : IsClosed (A ∩ B) := hA.inter hB
  obtain ⟨d, hd, hdP, hCd⟩ := hexP (C ∩ (A ∩ B)) inter_subset_right (hC.inter_right hP)
  have hDc : IsCompact (range d) := isCompact_range hd.continuous
  have : Nonempty planeDisc := ⟨⟨0, by simp⟩⟩
  obtain ⟨bA, hbA, hbAA, hCA, hAP⟩ := hexA.exists_ball_inter_eq hA hcA hcA0 hcAA hcAO
    (hC.inter_right hA) inter_subset_right hDc (range_nonempty d) hdP
    ((inter_subset_inter_left _ inter_subset_left).trans hCd)
  obtain ⟨bB, hbB, hbBB, hCB, hBP⟩ := hexB.exists_ball_inter_eq hB hcB hcB0 hcBB hcBO
    (hC.inter_right hB) inter_subset_right hDc (range_nonempty d) hdP
    ((inter_subset_inter_left _ inter_subset_left).trans hCd)
  obtain ⟨HA, hHA, hHAr, hHA0⟩ := exists_cylinder_of_disc_in_frontier bA d hbA hd
    (subset_image_sphere_of_wall hW hcB.continuous hcB.injective hcB0 hcBB hbA hbAA
      (fun x hx => (hAP.ge hx).1) hdP)
  obtain ⟨HB, hHB, hHBr, hHB0⟩ := exists_cylinder_of_disc_in_frontier bB d hbB hd
    (subset_image_sphere_of_wall (A := B) (B := A)
      (c := cA ∘ Prod.map (inclusion (inter_comm B A).le) id) hW
      (hcA.continuous.comp ((continuous_inclusion _).prodMap continuous_id))
      (hcA.injective.comp ((inclusion_injective _).prodMap injective_id))
      (fun x => hcA0 _) ((range_comp_subset_range _ _).trans hcAA) hbB hbBB
      (fun x hx => (hBP.ge hx).1) (hdP.trans (inter_comm A B).le))
  -- the two cylinders glued along their bottoms
  let down : I → I := fun t => projIcc 0 1 zero_le_one (1 - 2 * t)
  let up : I → I := fun t => projIcc 0 1 zero_le_one (2 * t - 1)
  let G : planeDisc × I → W := fun q =>
    if (q.2 : ℝ) ≤ 1 / 2 then HA (q.1, down q.2) else HB (q.1, up q.2)
  have hGc : Continuous G := by
    refine continuous_if_le (by fun_prop) continuous_const
      (hHA.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp (by fun_prop)))).continuousOn
      (hHB.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp (by fun_prop)))).continuousOn fun q hq => ?_
    rw [show down q.2 = 0 from projIcc_of_le_left _ (by linarith),
      show up q.2 = 0 from projIcc_of_le_left _ (by linarith), hHA0, hHB0]
  have hvd : ∀ t : I, (t : ℝ) ≤ 1 / 2 → (down t : ℝ) = 1 - 2 * t := fun t ht => by
    simp [down, projIcc_of_mem zero_le_one (show 1 - 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 by
      constructor <;> linarith [t.2.1])]
  have hvu : ∀ t : I, 1 / 2 ≤ (t : ℝ) → (up t : ℝ) = 2 * t - 1 := fun t ht => by
    simp [up, projIcc_of_mem zero_le_one (show 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 by
      constructor <;> linarith [t.2.2])]
  have hmix : ∀ p q : planeDisc × I, HA p = HB q → p.2 = 0 ∧ q.2 = 0 ∧ p.1 = q.1 := by
    rintro ⟨x, s⟩ ⟨y, t⟩ h
    have h1 : HA (x, s) ∈ range bA := hHAr ▸ mem_range_self _
    have h2 : HA (x, s) ∈ range bB := h ▸ hHBr ▸ mem_range_self _
    have hAB : HA (x, s) ∈ A ∩ B := ⟨hbAA h1, hbBB h2⟩
    obtain ⟨z, hz⟩ := hAP.le ⟨h1, hAB⟩
    obtain ⟨-, hs⟩ := Prod.ext_iff.1 (hHA.injective ((hHA0 z).trans hz))
    obtain ⟨hy, ht⟩ := Prod.ext_iff.1 (hHB.injective ((hHB0 z).trans (hz.trans h)))
    obtain ⟨hx, -⟩ := Prod.ext_iff.1 (hHA.injective ((hHA0 z).trans hz))
    exact ⟨hs.symm, ht.symm, hx.symm.trans hy⟩
  have hGi : Injective G := fun p q h => by
    simp only [G] at h
    split_ifs at h with hp hq hq
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hHA.injective h)
      have h3 := congrArg Subtype.val h2
      rw [hvd _ hp, hvd _ hq] at h3
      exact Prod.ext h1 (Subtype.ext (by linarith))
    · obtain ⟨-, h2, -⟩ := hmix _ _ h
      have h3 : (up q.2 : ℝ) = 0 := congrArg Subtype.val h2
      rw [hvu _ (le_of_not_ge hq)] at h3
      linarith [not_le.1 hq]
    · obtain ⟨-, h2, -⟩ := hmix _ _ h.symm
      have h3 : (up p.2 : ℝ) = 0 := congrArg Subtype.val h2
      rw [hvu _ (le_of_not_ge hp)] at h3
      linarith [not_le.1 hp]
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hHB.injective h)
      have h3 := congrArg Subtype.val h2
      rw [hvu _ (le_of_not_ge hp), hvu _ (le_of_not_ge hq)] at h3
      exact Prod.ext h1 (Subtype.ext (by linarith))
  obtain ⟨Θ, -⟩ := exists_homeomorph_cylinder_closedBall
  have hGr : range bA ∪ range bB ⊆ range G := by
    rw [← hHAr, ← hHBr]
    rintro _ (⟨⟨x, s⟩, rfl⟩ | ⟨⟨x, s⟩, rfl⟩)
    · let t : I := ⟨(1 - s) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
      have ht : (t : ℝ) ≤ 1 / 2 := by simp only [t]; linarith [s.2.1]
      refine ⟨(x, t), ?_⟩
      simp only [G, if_pos ht]
      rw [show down t = s from Subtype.ext (by rw [hvd t ht]; simp only [t]; ring)]
    · rcases eq_or_lt_of_le s.2.1 with hs | hs
      · refine ⟨(x, ⟨1 / 2, by norm_num⟩), ?_⟩
        simp only [G, le_refl, if_true]
        rw [show down _ = 0 from projIcc_of_le_left _ (by norm_num), hHA0,
          show s = 0 from Subtype.ext hs.symm, hHB0]
      · let t : I := ⟨(1 + s) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
        have ht : ¬(t : ℝ) ≤ 1 / 2 := by simp only [t]; linarith
        refine ⟨(x, t), ?_⟩
        simp only [G, if_neg ht]
        rw [show up t = s from Subtype.ext (by
          rw [hvu t (le_of_not_ge ht)]; simp only [t]; ring)]
  refine ⟨G ∘ Θ.symm, (hGc.comp Θ.symm.continuous).isClosedEmbedding
    (hGi.comp Θ.symm.injective) |>.isEmbedding, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    simp only [comp_apply, G]
    split_ifs
    exacts [.inl (hbAA (hHAr ▸ mem_range_self _)), .inr (hbBB (hHBr ▸ mem_range_self _))]
  · rw [Θ.symm.surjective.range_comp]
    exact fun x hx => hGr ((hCAB hx).imp (fun h => hCA ⟨hx, h⟩) fun h => hCB ⟨hx, h⟩)

end Canon
