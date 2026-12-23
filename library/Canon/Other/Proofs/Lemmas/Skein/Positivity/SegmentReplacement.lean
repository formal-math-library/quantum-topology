import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Coords
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Replace
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SegmentPosition

/-!
# Replacing a segment of a diagram by one in general position

In coordinates on a marked surface a piece of a curve of a diagram is replaced by a smooth path
with the same germs at the ends. After almost every small perturbation of the path inside, the new
piece is in general position with the rest of the diagram and with itself, so that a diagram
results. As this holds for almost every perturbation, finitely many diagrams can be treated by one
perturbation.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A replaced piece takes the values of the new path on the whole closed interval, when this path
has the old values at the ends. -/
lemma replacePiece_of_mem_Icc {A : Bool} {a b t : ℝ} {c q : ℝ → S.carrier} (hb : b < a + 1)
    (ha : q a = c a) (hb' : q b = c b) (ht : t ∈ Icc a b) : replacePiece A a b c q t = q t := by
  by_cases hI : t ∈ Ioo a b
  · simpa using replacePiece_of_mem (c := c) (q := q) hb.le (k := 0) (fun _ => rfl)
      (by simpa using hI)
  have ho : OffPiece A a b t := fun k hk hm => by
    have h1 : (-1 : ℝ) < k := by linarith [ht.2, hm.1]
    have h2 : (k : ℝ) < 1 := by linarith [ht.1, hm.2]
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    obtain rfl : k = 0 := by omega
    exact hI (by simpa using hm)
  rw [replacePiece_of_offPiece ho]
  rcases not_and_or.1 hI with h | h
  · rw [le_antisymm (not_lt.1 h) ht.1, ha]
  · rw [le_antisymm ht.2 (not_lt.1 h), hb']

/-- A piece of a curve of a diagram may be replaced by almost every perturbation of a smooth path
of coordinates that agrees with it outside a smaller interval, so that a diagram results. -/
theorem CurveDiagram.ae_isTransverseMulticurve_replacePiece (D : CurveDiagram S)
    (i : Fin D.numCurves) (κ : PlaneCoords S) (hκ : κ.target = univ)
    (hfree : κ.source ⊆ S.freePoints) {a a' b' b : ℝ} (ha : a < a') (hab : a' < b') (hb' : b' < b)
    (hb : b < a + 1) (hsub : Icc a b ⊆ innerDomain (D.isArc i))
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hq : ContDiff ℝ ∞ q)
    (hold : ∀ t ∈ Icc a b, t ∉ Ioo a' b' → D.curve i t = κ.invFun (q t))
    (μ : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, IsTransverseMulticurve S D.isArc (update D.curve i
      (replacePiece (D.isArc i) a b (D.curve i)
        fun t => κ.invFun (perturbedPath a' b' q θ t))) := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := D.isTransverse
  set A := D.isArc i
  set c₀ := D.curve i
  have hinv : ∀ z, κ.invFun z ∈ κ.source ∧ κ (κ.invFun z) = z := fun z =>
    ⟨κ.map_target (hκ ▸ trivial), κ.right_inv (hκ ▸ trivial)⟩
  set g : Fin D.numCurves → ℝ → EuclideanSpace ℝ (Fin 2) := fun j t => κ (D.curve j t)
  set J : Fin D.numCurves → Set ℝ := fun j => innerDomain (D.isArc j) ∩ D.curve j ⁻¹' κ.source
  have hJ : ∀ j, IsOpen (J j) := fun j =>
    ((h₂ j).continuousOn.mono (innerDomain_subset _)).isOpen_inter_preimage
      (isOpen_innerDomain _) κ.open_source
  have hg : ∀ j, ContDiffOn ℝ ∞ (g j) (J j) := fun j => contMDiffOn_iff_contDiffOn.1
    (κ.contMDiffOn_toFun.comp ((h₂ j).mono fun t ht => innerDomain_subset _ ht.1)
      fun t ht => ht.2)
  filter_upwards [ae_generic_perturbedPath (a := a') (b := b') μ hq hJ hg
    ((D.finite_crossingPoints.subset (inter_subset_left (t := κ.source))).image κ).countable]
    with θ hgen
  set p := perturbedPath a' b' q θ
  have hp : ContDiff ℝ ∞ p := contDiff_perturbedPath_right hq θ
  set q' : ℝ → S.carrier := fun t => κ.invFun (p t)
  have hq' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ q' univ :=
    κ.contMDiffOn_symm_comp hp.contDiffOn fun t _ => hκ ▸ trivial
  have hp0 : ∀ t ∈ Icc a b, t ∉ Ioo a' b' → p t = κ (c₀ t) ∧ q' t = c₀ t := by
    intro t ht hn
    have ep : p t = q t := perturbedPath_of_notMem θ hn
    exact ⟨by rw [ep, hold t ht hn, (hinv _).2], by simp [q', ep, hold t ht hn]⟩
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ > 0, δ ≤ a' - a ∧ δ ≤ b - b' :=
    ⟨min (a' - a) (b - b'), lt_min (sub_pos.2 ha) (sub_pos.2 hb'), min_le_left _ _,
      min_le_right _ _⟩
  have heq : ∀ u ∈ paramDomain A ∩ Ioo a b, u ∈ Ioo a (a + δ) ∪ Ioo (b - δ) b →
      q' u = c₀ u := fun u hu hu' => (hp0 u (Ioo_subset_Icc_self hu.2) fun h => by
    rcases hu' with h' | h' <;> linarith [h'.1, h'.2, h.1, h.2]).2
  have hab1 : b ≤ a + 1 := hb.le
  set c := replacePiece A a b c₀ q' with hcdef
  have hup : ∀ j, update D.curve i c j = if j = i then c else D.curve j := fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  -- a parameter carries the old point and velocity, or is one of a moved parameter
  have key : ∀ j, ∀ t ∈ paramDomain (D.isArc j),
      (update D.curve i c j t = D.curve j t ∧
        curveVelocityWithin S (D.isArc j) (update D.curve i c j) t =
          curveVelocityWithin S (D.isArc j) (D.curve j) t) ∨
      (j = i ∧ ∃ k : ℤ, IsShift A k ∧ t + k ∈ Ioo a' b' ∧
        update D.curve i c j t = q' (t + k) ∧
        κ.differential (q' (t + k)) (curveVelocityWithin S (D.isArc j) (update D.curve i c j) t) =
          deriv p (t + k)) := by
    intro j t ht
    by_cases hji : j = i
    swap
    · simp [hji]
    subst hji
    rw [update_self]
    rcases offPiece_or_exists A a b t with ho | ⟨k, hk, hm⟩
    · exact .inl ⟨replacePiece_of_offPiece ho,
        velocity_replacePiece_of_offPiece hab1 hδ (h₁ j) heq ho⟩
    have hP : t + k ∈ paramDomain A := add_mem_paramDomain hk ht
    have hv : κ.differential (q' (t + k)) (curveVelocityWithin S A c t) = deriv p (t + k) := by
      rw [hcdef, velocity_replacePiece_of_mem hab1 hk ht hm (hq'.mono (subset_univ _))]
      refine PlaneCoords.differential_velocity_eq (hq'.mono (subset_univ _)) hP (hinv _).1 ?_
      exact ((hp.differentiable (by simp) (t + k)).hasDerivAt.hasDerivWithinAt).congr
        (fun u _ => (hinv _).2) (hinv _).2
    have hval : c t = q' (t + k) := replacePiece_of_mem hab1 hk hm
    by_cases hM : t + k ∈ Ioo a' b'
    · exact .inr ⟨rfl, k, hk, hM, hval, hv⟩
    obtain ⟨-, e2⟩ := hp0 _ (Ioo_subset_Icc_self hm) hM
    have ec : c₀ (t + k) = c₀ t := by
      cases hA : A
      · simpa using (h₁ j hA).int_mul k t
      · simp [hk hA]
    have eV : curveVelocityWithin S A c₀ (t + k) = curveVelocityWithin S A c₀ t := by
      have := velocity_replacePiece_of_mem (c := c₀) (q := c₀) hab1 hk ht hm
        ((h₂ j).mono inter_subset_left)
      rw [show replacePiece A a b c₀ c₀ = c₀ from funext fun u => by
        rcases offPiece_or_exists A a b u with ho | ⟨l, hl, hlm⟩
        · exact replacePiece_of_offPiece ho
        · rw [replacePiece_of_mem hab1 hl hlm]
          cases hA : A
          · simpa using (h₁ j hA).int_mul l u
          · simp [hl hA]] at this
      exact this.symm
    refine .inl ⟨by rw [hval, e2, ec], ?_⟩
    rw [← eV]
    refine κ.injective_differential (x := q' (t + k)) (hinv _).1 (hv.trans ?_)
    -- on a side of the modified parameters the path is the old curve
    have hside : ∃ l u : ℝ, l < u ∧ t + k ∈ Icc l u ∧ Icc l u ⊆ Icc a b ∧
        ∀ x ∈ Icc l u, x ∉ Ioo a' b' := by
      rcases not_and_or.1 hM with h | h
      · exact ⟨a, a', ha, ⟨hm.1.le, not_lt.1 h⟩,
          Icc_subset_Icc_right (by linarith), fun x hx h' => absurd hx.2 h'.1.not_ge⟩
      · exact ⟨b', b, hb', ⟨not_lt.1 h, hm.2.le⟩,
          Icc_subset_Icc_left (by linarith), fun x hx h' => absurd hx.1 h'.2.not_ge⟩
    obtain ⟨l, u, hlu, hmem, hIsub, hoff⟩ := hside
    rw [e2]
    refine (uniqueDiffOn_Icc hlu _ hmem).eq_deriv _
      (hp.differentiable (by simp) (t + k)).hasDerivAt.hasDerivWithinAt
      (((PlaneCoords.hasDerivWithinAt_comp (h₂ j) hP
        (show c₀ (t + k) ∈ κ.source by rw [← e2]; exact (hinv _).1)).mono
        fun x hx => innerDomain_subset _ (hsub (hIsub hx))).congr
        (fun x hx => (hp0 x (hIsub hx) (hoff x hx)).1) (hp0 _ (hIsub hmem) (hoff _ hmem)).1)
  have inner : ∀ j, ∀ t ∈ innerDomain (D.isArc j), t ∈ paramDomain (D.isArc j) :=
    fun j t ht => innerDomain_subset _ ht
  -- an old point at a moved parameter
  have hpull : ∀ j, ∀ t ∈ innerDomain (D.isArc j), ∀ σ, q' σ = D.curve j t →
      t ∈ J j ∧ p σ = g j t := fun j t ht σ e =>
    ⟨⟨ht, show D.curve j t ∈ κ.source from e ▸ (hinv _).1⟩,
      (hinv _).2.symm.trans (congrArg κ e)⟩
  have hgd : ∀ j, ∀ t ∈ J j, κ.differential (D.curve j t)
      (curveVelocityWithin S (D.isArc j) (D.curve j) t) = deriv (g j) t := fun j t ht =>
    ((PlaneCoords.hasDerivWithinAt_comp (h₂ j) (inner j t ht.1) ht.2).hasDerivAt
      (mem_of_superset ((isOpen_innerDomain _).mem_nhds ht.1)
        (innerDomain_subset _))).deriv.symm
  have hnew : ∀ σ τ, q' σ = q' τ → p σ = p τ := fun σ τ e => by
    rw [← (hinv (p σ)).2, ← (hinv (p τ)).2]; exact congrArg κ e
  -- an end is never moved
  have hend : ∀ j β, D.isArc j = true → update D.curve i c j (endParam β) = D.curve j (endParam β) ∧
      endVelocity S (update D.curve i c j) β = endVelocity S (D.curve j) β := by
    intro j β hj
    rcases key j (endParam β) (by rw [hj]; exact endParam_mem_paramDomain β) with
      ⟨e, v⟩ | ⟨rfl, k, hk, hm, -⟩
    · refine ⟨e, ?_⟩
      rw [hj] at v
      simp only [endVelocity, v]
    · have hA : A = true := hj
      rw [hk hA, Int.cast_zero, add_zero] at hm
      have hI : endParam β ∈ Icc a b := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have := hsub hI
      rw [hA] at this
      cases β <;> simp [innerDomain, endParam] at this
  refine ⟨fun j hj => ?_, fun j => ?_, fun j t ht => ?_, fun j hj β => ?_, fun j t ht => ?_,
      fun j l s hs t ht hst hne => ?_, fun j l m r hr s hs t ht hrs hst => ?_,
      fun j l hj hl β β' hββ hne r hr => ?_⟩
  · rw [hup]
    split_ifs with hji
    · subst hji; exact periodic_replacePiece hab1 hj (h₁ j hj)
    · exact h₁ j hj
  · rw [hup]
    split_ifs with hji
    · subst hji
      exact contMDiffOn_replacePiece₁ hab1 hδ (h₁ j) (h₂ j) (hq'.mono (subset_univ _))
        heq
    · exact h₂ j
  · rcases key j t ht with ⟨-, v⟩ | ⟨-, k, -, hm, -, v⟩
    · exact v ▸ h₃ j t ht
    · intro h0
      rw [h0, map_zero] at v
      exact (hgen _ hm).1 v.symm
  · rw [(hend j β hj).1, (hend j β hj).2]
    exact h₄ j hj β
  · rcases key j t (inner j t ht) with ⟨e, -⟩ | ⟨-, k, -, -, e, -⟩
    · rw [e]; exact h₅ j t ht
    · rw [e]; exact hfree (hinv _).1
  · rcases key j s (inner j s hs) with ⟨ej, vj⟩ | ⟨rfl, k, hk, hm, ej, vj⟩ <;>
      rcases key l t (inner l t ht) with ⟨el, vl⟩ | ⟨rfl, k', hk', hm', el, vl⟩
    · rw [vj, vl]; exact h₆ j l s hs t ht (by rwa [ej, el] at hst) hne
    · rw [ej, el] at hst
      obtain ⟨hJs, hps⟩ := hpull j s hs _ hst.symm
      have hli := (hgen _ hm').2.2.1 j s hJs hps
      rw [← vl, ← hgd j s hJs, hst, ← PlaneCoords.linearIndependent_iff (hinv _).1] at hli
      rw [vj]
      exact LinearIndependent.pair_symm_iff.1 hli
    · rw [ej, el] at hst
      obtain ⟨hJt, hpt⟩ := hpull l t ht _ hst
      have hli := (hgen _ hm).2.2.1 l t hJt hpt
      rw [← vj, ← hgd l t hJt, ← hst, ← PlaneCoords.linearIndependent_iff (hinv _).1] at hli
      rwa [vl]
    · rw [ej, el] at hst
      have hli := (hgen _ hm).2.2.2.1 _ (fun e => hne ⟨rfl, k - k', by push_cast; linarith⟩)
        (hnew _ _ hst)
      rw [← vj, ← vl, ← hst, ← PlaneCoords.linearIndependent_iff (hinv _).1] at hli
      exact hli
  · have two : ∀ {j l : Fin D.numCurves} {s t : ℝ} (σ : ℝ), σ ∈ Ioo a' b' →
        s ∈ innerDomain (D.isArc j) → t ∈ innerDomain (D.isArc l) → q' σ = D.curve j s →
        q' σ = D.curve l t → j = l ∧ ∃ z : ℤ, t = s + z := by
      intro j l s t σ hσ hs ht e1 e2
      by_contra hne
      exact (hgen σ hσ).2.1 ⟨q' σ, ⟨⟨j, l, s, hs, t, ht, e1.symm, e2.symm, hne⟩, (hinv _).1⟩,
        (hinv _).2⟩
    have moved : ∀ {x y : ℝ} (σ τ : ℝ) (k k' : ℤ), σ = x + k → τ = y + k' → σ = τ →
        ∃ z : ℤ, y = x + z := fun σ τ k k' e e' h => ⟨k - k', by push_cast; linarith⟩
    rcases key j r (inner j r hr) with ⟨ej, -⟩ | ⟨rfl, k, hk, hm, ej, -⟩ <;>
      rcases key l s (inner l s hs) with ⟨el, -⟩ | ⟨rfl, k', hk', hm', el, -⟩ <;>
      rcases key m t (inner m t ht) with ⟨em, -⟩ | ⟨rfl, k'', hk'', hm'', em, -⟩
    · rw [ej, el] at hrs
      rw [el, em] at hst
      exact h₇ j l m r hr s hs t ht hrs hst
    · rw [ej, el] at hrs
      rw [el, em] at hst
      exact .inl (two _ hm'' hr hs (hst.symm.trans hrs.symm) hst.symm)
    · rw [ej, el] at hrs
      rw [el, em] at hst
      exact .inr (.inr (two _ hm' hr ht hrs.symm hst))
    · rw [ej, el] at hrs
      rw [el, em] at hst
      by_cases hd : (s + k' : ℝ) = t + k''
      · exact .inr (.inl ⟨rfl, moved _ _ k' k'' rfl rfl hd⟩)
      · obtain ⟨hJr, hpr⟩ := hpull j r hr _ hrs.symm
        exact absurd hpr.symm (((hgen _ hm').2.2.2.2 _ hm'' (Ne.symm hd) (hnew _ _ hst)).2 j r hJr)
    · rw [ej, el] at hrs
      rw [el, em] at hst
      exact .inr (.inl (two _ hm hs ht hrs (hrs.trans hst)))
    · rw [ej, el] at hrs
      rw [el, em] at hst
      by_cases hd : (r + k : ℝ) = t + k''
      · exact .inr (.inr ⟨rfl, moved _ _ k k'' rfl rfl hd⟩)
      · obtain ⟨hJs, hps⟩ := hpull l s hs _ hrs
        exact absurd hps.symm
          (((hgen _ hm).2.2.2.2 _ hm'' (Ne.symm hd) (hnew _ _ (hrs.trans hst))).2 l s hJs)
    · rw [ej, el] at hrs
      rw [el, em] at hst
      by_cases hd : (r + k : ℝ) = s + k'
      · exact .inl ⟨rfl, moved _ _ k k' rfl rfl hd⟩
      · obtain ⟨hJt, hpt⟩ := hpull m t ht _ (hrs.trans hst)
        exact absurd hpt.symm (((hgen _ hm).2.2.2.2 _ hm' (Ne.symm hd) (hnew _ _ hrs)).2 m t hJt)
    · rw [ej, el] at hrs
      rw [el, em] at hst
      by_cases hd : (r + k : ℝ) = s + k'
      · exact .inl ⟨rfl, moved _ _ k k' rfl rfl hd⟩
      by_cases hd' : (s + k' : ℝ) = t + k''
      · exact .inr (.inl ⟨rfl, moved _ _ k' k'' rfl rfl hd'⟩)
      by_cases hd'' : (r + k : ℝ) = t + k''
      · exact .inr (.inr ⟨rfl, moved _ _ k k'' rfl rfl hd''⟩)
      exact absurd (hnew _ _ (hrs.trans hst)).symm
        (((hgen _ hm).2.2.2.2 _ hm' (Ne.symm hd) (hnew _ _ hrs)).1 _ (Ne.symm hd'') (Ne.symm hd'))
  · rw [(hend j β hj).2, (hend l β' hl).2]
    rw [(hend j β hj).1, (hend l β' hl).1] at hββ
    exact h₈ j l hj hl β β' hββ hne r hr

end Canon.MarkedSurface

end
