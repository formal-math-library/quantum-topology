import Canon.Other.Proofs.TQFT.Extended.Transport

/-!
# Signs are constant on connected pieces

Two signed submanifolds with the same points in an open set agree along every connected piece of
it on one point of which they agree.
-/

open Set Filter Topology

noncomputable section

namespace Canon.SignedSubmanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : Type*} [InvolutiveNeg ε]
  {d : ℕ} {M N : SignedSubmanifold ε d V} {U : Set V}

/-- Two signed submanifolds with the same points in an open set agree there, if every point lies
in a connected piece of theirs within the set containing a point with a common signed frame. -/
theorem agreeOn_of_isPreconnected (hU : IsOpen U)
    (hmem : ∀ q ∈ U, q ∈ M.carrier ↔ q ∈ N.carrier)
    (h : ∀ q ∈ U, q ∈ M.carrier → ∃ P, IsPreconnected P ∧ P ⊆ U ∩ M.carrier ∧ q ∈ P ∧
      ∃ q₀ ∈ P, ∃ v a, M.HasSign q₀ v a ∧ N.HasSign q₀ v a) : AgreeOn U M N := by
  refine agreeOn_of_hasSign hU hmem fun q hq hqM => ?_
  obtain ⟨P, hP, hPU, hqP, q₀, hq₀, hcommon⟩ := h q hq hqM
  set good : Set V := {y | ∃ v a, M.HasSign y v a ∧ N.HasSign y v a}
  -- near each point the signs of one continuous family of frames are constant for both
  have hloc : ∀ y ∈ U ∩ M.carrier, ∀ᶠ z in 𝓝[U ∩ M.carrier] y, (z ∈ good ↔ y ∈ good) := by
    rintro y ⟨hyU, hyM⟩
    obtain ⟨c, hc⟩ := M.isSubmanifold y hyM
    have hframe : ∀ z ∈ U ∩ M.carrier ∩ c.source, IsTangentFrame N.carrier z (c.frame z) :=
      fun z hz => (isTangentFrame_congr (mem_of_superset (hU.mem_nhds hz.1.1) hmem)).1
        (c.isTangentFrame_frame ⟨hz.1.2, hz.2⟩)
    obtain ⟨a, ha, -⟩ := M.existsUnique_hasSign (c.isTangentFrame_frame ⟨hyM, hc⟩)
    obtain ⟨b, hb, -⟩ := N.existsUnique_hasSign (hframe y ⟨⟨hyU, hyM⟩, hc⟩)
    have key : ∀ (L : SignedSubmanifold ε d V) (k : ε), L.HasSign y (c.frame y) k →
        (∀ z ∈ U ∩ M.carrier ∩ c.source, IsTangentFrame L.carrier z (c.frame z)) →
        ∀ᶠ z in 𝓝[U ∩ M.carrier ∩ c.source] y, L.HasSign z (c.frame z) k := fun L k hk hf => by
      have ht : Tendsto (fun z => (z, c.frame z)) (𝓝[U ∩ M.carrier ∩ c.source] y)
          (𝓝[{x : V × (Fin d → V) | IsTangentFrame L.carrier x.1 x.2}] (y, c.frame y)) :=
        tendsto_nhdsWithin_iff.2 ⟨continuousWithinAt_id.prodMk
          ((c.continuousOn_frame.mono fun z hz => ⟨hz.1.2, hz.2⟩) y ⟨⟨hyU, hyM⟩, hc⟩),
          eventually_nhdsWithin_of_forall hf⟩
      exact ht.eventually (L.eventually_hasSign hk)
    have hev := (key M a ha fun z hz => c.isTangentFrame_frame ⟨hz.1.2, hz.2⟩).and
      (key N b hb hframe)
    rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (c.isOpen_source.mem_nhds hc))]
      at hev
    have hgood : ∀ {z}, M.HasSign z (c.frame z) a → N.HasSign z (c.frame z) b →
        (z ∈ good ↔ a = b) := by
      intro z hza hzb
      refine ⟨?_, fun hab => ⟨_, a, hza, hab ▸ hzb⟩⟩
      rintro ⟨v, k, hk, hk'⟩
      obtain ⟨A, hA, rfl⟩ :=
        M.isSubmanifold.exists_frameComb (M.isTangentFrame hza) (M.isTangentFrame hk)
      rcases hA.lt_or_gt with hA | hA
      · exact neg_injective ((hasSign_unique (M.hasSign_of_det_neg hza hA) hk).trans
          (hasSign_unique hk' (N.hasSign_of_det_neg hzb hA)))
      · exact (hasSign_unique (M.hasSign_of_det_pos hza hA) hk).trans
          (hasSign_unique hk' (N.hasSign_of_det_pos hzb hA))
    filter_upwards [hev] with z hz
    rw [hgood hz.1 hz.2, hgood ha hb]
  by_contra hbad
  have hsub := hP.induction₂ (fun y z => y ∈ good ↔ z ∈ good)
    (fun y hy => ((hloc y (hPU hy)).filter_mono (nhdsWithin_mono y hPU)).mono fun z hz => hz.symm)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hq₀ hqP
  exact hbad (hsub.1 hcommon)

end Canon.SignedSubmanifold
