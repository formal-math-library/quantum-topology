import Canon.Topology.Knot.FiniteType.SingularKnot

namespace KnotDiagram

open scoped ContDiff

/-- A knot diagram is a diagram of at most one knot type: two lifts with the same projection and
the same overcrossings are joined by the straight-line isotopy of their heights, each member of
which is again an embedding.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.3 (unnumbered).
Catalogue: qt-con-tautological-knot-invariant-k-zk. -/
theorem isDiagramOf_unique (D : KnotDiagram) {K K' : KnotType} (h : D.IsDiagramOf K)
    (h' : D.IsDiagramOf K') : K = K' := by
  obtain ⟨k, rfl, hk, hko⟩ := h
  obtain ⟨k', rfl, hk', hko'⟩ := h'
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∃ g : ParametrizedKnot,
      ∀ z, g z = (1 - c) • k z + c • k' z := by
    intro c hc0 hc1
    have coord : ∀ z (i : Fin 3), ((1 - c) • k z + c • k' z) i = (1 - c) * k z i + c * k' z i :=
      fun z i => by simp
    have proj : ∀ z, ((1 - c) * k z 0 + c * k' z 0, (1 - c) * k z 1 + c * k' z 1) =
        D.toFun z := fun z => by
      have e := hk z
      have e' := hk' z
      rw [← e] at e'
      have e0 := congrArg Prod.fst e'
      have e1 := congrArg Prod.snd e'
      simp only at e0 e1
      rw [← e, e0, e1]
      ext <;> simp only <;> ring
    have hsm : ContDiff ℝ ∞ fun t => (1 - c) • k (Circle.exp t) + c • k' (Circle.exp t) :=
      (k.contDiff'.const_smul (1 - c)).add (k'.contDiff'.const_smul c)
    refine ⟨⟨fun z => (1 - c) • k z + c • k' z, ?_, hsm, ?_⟩, fun z => rfl⟩
    · intro z w hzw
      have hp : D.toFun z = D.toFun w := by
        rw [← proj z, ← proj w, ← coord z 0, ← coord z 1, ← coord w 0, ← coord w 1]
        simp only at hzw
        rw [hzw]
      by_contra hne
      have h2 := congrArg (· 2) hzw
      simp only at h2
      rw [coord, coord] at h2
      have pos : ∀ a b a' b' : ℝ, a < b → a' < b' → (1 - c) * a + c * a' < (1 - c) * b + c * b' :=
        fun a b a' b' hab hab' => by
          rcases hc1.lt_or_eq with hc | rfl
          · nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hab), mul_nonneg hc0 (sub_pos.2 hab').le]
          · simpa using hab'
      by_cases hz : z ∈ D.over
      · have a := hko z hz w (Ne.symm hne) hp.symm
        have b := hko' z hz w (Ne.symm hne) hp.symm
        exact absurd h2 (pos _ _ _ _ a b).ne'
      · have hw : w ∈ D.over := by
          by_contra hw
          exact hz ((D.over_iff' z w hne hp).2 hw)
        have a := hko w hw z hne hp
        have b := hko' w hw z hne hp
        exact absurd h2 (pos _ _ _ _ a b).ne
    · intro t h0
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
        (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
      have hd : HasDerivAt (fun t => (1 - c) • k (Circle.exp t) + c • k' (Circle.exp t))
          (deriv (fun t => (1 - c) • k (Circle.exp t) + c • k' (Circle.exp t)) t) t :=
        ((hsm.differentiable (by simp)) t).hasDerivAt
      have hL := (L.hasFDerivAt.comp_hasDerivAt t hd).deriv
      have hfun : (L ∘ fun t => (1 - c) • k (Circle.exp t) + c • k' (Circle.exp t)) =
          fun t => D.toFun (Circle.exp t) := by
        funext s
        rw [← proj (Circle.exp s), ← coord, ← coord]
        rfl
      rw [hfun] at hL
      apply D.deriv_ne_zero' t
      rw [hL]
      exact (congrArg L h0).trans (map_zero L)
  choose G hG using key
  have hcl : ∀ u : ℝ, 0 ≤ max 0 (min u 1) := fun u => le_max_left _ _
  have hcr : ∀ u : ℝ, max 0 (min u 1) ≤ 1 := fun u => max_le zero_le_one (min_le_right _ _)
  let F : ℝ → ParametrizedKnot := fun u => G (max 0 (min u 1)) (hcl u) (hcr u)
  have hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z, F u z = (1 - u) • k z + u • k' z := by
    intro u hu z
    simp only [F, hG, min_eq_left hu.2, max_eq_right hu.1]
  have hsmooth : IsSmoothCircleFamily (Set.Icc 0 1) fun u => ⇑(F u) := by
    refine ⟨Set.ordConnected_Icc, ?_⟩
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - p.1) • k (Circle.exp p.2) + p.1 • k' (Circle.exp p.2) :=
      ((contDiff_const.sub contDiff_fst).smul (k.contDiff'.comp contDiff_snd)).add
        (contDiff_fst.smul (k'.contDiff'.comp contDiff_snd))
    refine hg.contDiffOn.congr fun p hp => ?_
    exact hF p.1 (Set.mem_prod.1 hp).1 _
  have h0 : F 0 = k := DFunLike.ext _ _ fun z => by
    rw [hF 0 ⟨le_rfl, zero_le_one⟩]
    simp
  have h1 : F 1 = k' := DFunLike.ext _ _ fun z => by
    rw [hF 1 ⟨zero_le_one, le_rfl⟩]
    simp
  exact Quot.sound ⟨k, k', rfl, rfl,
    ⟨⟨Set.Icc 0 1, F, hsmooth, 0, ⟨le_rfl, zero_le_one⟩, h0⟩, 1, ⟨zero_le_one, le_rfl⟩, h1⟩⟩

end KnotDiagram
