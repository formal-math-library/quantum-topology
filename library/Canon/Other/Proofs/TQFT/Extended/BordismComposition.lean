import Canon.Other.Proofs.TQFT.Extended.MooreBordism

/-!
# Identities and composites of Moore bordisms

The identity of an object is its cylinder of length zero, and the composite of two bordisms
follows the first by the translate of the second.

## Main definitions

* `MooreBordism.id`, `MooreBordism.comp`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

/-- The translation of `ℝ × V` along the line by `a`, with its inverse. -/
def lineTranslation (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (a : ℝ) :
    SignedSubmanifold.Retractable (ℝ × V) (ℝ × V) where
  toFun q := (q.1 + a, q.2)
  invFun q := (q.1 - a, q.2)
  source := univ
  target := univ
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  contDiffOn_toFun := ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
  contDiffOn_invFun := ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
  map_source _ _ := trivial
  left_inv q _ := by simp

variable {ε : Type*} [InvolutiveNeg ε]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

theorem fderiv_lineTranslation_inv (a : ℝ) (q : ℝ × V) :
    fderiv ℝ (lineTranslation V a).invFun q = ContinuousLinearMap.id ℝ (ℝ × V) := by
  have h : HasFDerivAt (fun x : ℝ × V ↦ x - (a, (0 : V))) (ContinuousLinearMap.id ℝ (ℝ × V)) q :=
    (hasFDerivAt_id q).sub_const (a, (0 : V))
  have he : (lineTranslation V a).invFun = fun x ↦ x - (a, 0) := by
    funext x
    simp [lineTranslation, Prod.ext_iff]
  rw [he, h.fderiv]

/-- The translate of a signed submanifold of `ℝ × V` along the line by `a`. -/
def SignedSubmanifold.translate (M : SignedSubmanifold ε d (ℝ × V)) (a : ℝ) :
    SignedSubmanifold ε d (ℝ × V) :=
  M.map (lineTranslation V a) (subset_univ _)

theorem SignedSubmanifold.mem_translate (M : SignedSubmanifold ε d (ℝ × V)) (a : ℝ) (q : ℝ × V) :
    q ∈ (M.translate a).carrier ↔ (q.1 - a, q.2) ∈ M.carrier := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [lineTranslation] using hx
  · exact fun h ↦ ⟨_, h, by simp [lineTranslation]⟩

theorem SignedSubmanifold.hasSign_translate (M : SignedSubmanifold ε d (ℝ × V)) (a : ℝ)
    (q : ℝ × V) (v : Fin d → ℝ × V) (b : ε) :
    (M.translate a).HasSign q v b ↔ M.HasSign (q.1 - a, q.2) v b := by
  have hid : ∀ r : ℝ × V, fderiv ℝ (lineTranslation V a).invFun r ∘ v = v := fun r ↦ by
    rw [fderiv_lineTranslation_inv]
    rfl
  constructor
  · rintro ⟨x, -, rfl, -, hv⟩
    rw [hid] at hv
    simpa [lineTranslation] using hv
  · intro h
    have hq : (lineTranslation V a).toFun (q.1 - a, q.2) = q := by simp [lineTranslation]
    have hmem := (M.isTangentFrame h).1
    have hd : fderiv ℝ (lineTranslation V a).toFun (q.1 - a, q.2) ∘ v = v := by
      have he : (lineTranslation V a).toFun = fun x ↦ x + (a, 0) := by
        funext x
        simp [lineTranslation, Prod.ext_iff]
      have hf : HasFDerivAt (fun x : ℝ × V ↦ x + (a, (0 : V)))
          (ContinuousLinearMap.id ℝ (ℝ × V)) (q.1 - a, q.2) :=
        (hasFDerivAt_id _).add_const _
      rw [he, hf.fderiv]
      rfl
    refine ⟨_, hmem, hq.symm, ?_, by rwa [hid]⟩
    rw [← hq, (lineTranslation V a).isTangentFrame_iff (subset_univ _) hmem, hid]
    exact ⟨M.isTangentFrame h, hd⟩

theorem SignedSubmanifold.hasSign_translate_cylinder (M : SignedSubmanifold ε d V) (a : ℝ) :
    M.cylinder.translate a = M.cylinder := by
  have hframe : ∀ (s t : ℝ) (p : V) (w : Fin (d + 1) → ℝ × V),
      IsTangentFrame (univ ×ˢ M.carrier) (s, p) w →
        IsTangentFrame (univ ×ˢ M.carrier) (t, p) w := by
    intro s t p w hw
    obtain ⟨c, hc⟩ := M.isSubmanifold p hw.1.2
    obtain ⟨hA, he⟩ := c.frameComb_cylinderCoordMatrix ⟨hw.1.2, hc⟩ hw
    rw [he]
    have hf := (c.isTangentFrame_frame ⟨hw.1.2, hc⟩).cylinder t
    exact ⟨⟨trivial, hw.1.2⟩, linearIndependent_frameComb hf.2.1 hA,
      fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hf.2.2 j)⟩
  refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ⟨?_, fun v b ↦ ?_⟩
  · rw [mem_translate]
    exact ⟨fun h ↦ ⟨trivial, h.2⟩, fun h ↦ ⟨trivial, h.2⟩⟩
  · rw [hasSign_translate]
    exact and_congr_left fun _ ↦ ⟨hframe _ _ _ _, hframe _ _ _ _⟩

namespace MooreBordism

variable {W X Y Z : BordismPoints ε}

/-- The identity bordism: the cylinder, of length zero.


-/
protected def id (X : BordismPoints ε) : MooreBordism X X where
  length := 0
  toSubmanifold := X.toSubmanifold.cylinder
  length_nonneg := le_rfl
  isCompact_slab := by
    have h : (univ ×ˢ X.toSubmanifold.carrier) ∩ Icc (0 : ℝ) 0 ×ˢ univ =
        {(0 : ℝ)} ×ˢ X.toSubmanifold.carrier := by
      rw [prod_inter_prod, univ_inter, inter_univ, Icc_self]
    exact (show IsCompact _ from h ▸ isCompact_singleton.prod X.isCompact)
  exists_collar := ⟨1, one_pos, .refl _ _, .refl _ _⟩

theorem mem_iff_of_neg (M : MooreBordism X Y) {q : ℝ × BordismAmbient} (hq : q.1 ≤ 0) :
    (q ∈ M.toSubmanifold.carrier ↔ q ∈ X.toSubmanifold.cylinder.carrier) ∧
      ∀ v a, M.toSubmanifold.HasSign q v a ↔ X.toSubmanifold.cylinder.HasSign q v a := by
  obtain ⟨δ, hδ, h, -⟩ := M.exists_collar
  exact h q ⟨hq.trans_lt hδ, trivial⟩

theorem mem_iff_of_length_le (M : MooreBordism X Y) {q : ℝ × BordismAmbient}
    (hq : M.length ≤ q.1) :
    (q ∈ M.toSubmanifold.carrier ↔ q ∈ Y.toSubmanifold.cylinder.carrier) ∧
      ∀ v a, M.toSubmanifold.HasSign q v a ↔ Y.toSubmanifold.cylinder.HasSign q v a := by
  obtain ⟨δ, hδ, -, h⟩ := M.exists_collar
  exact h q ⟨by simp only [mem_Ioi]; linarith, trivial⟩

/-- Near a point at time at least the length of the first, the first and the translate of the
second of two composable bordisms both are the middle cylinder. -/
theorem exists_agreeOn (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    ∃ δ > 0, SignedSubmanifold.AgreeOn (Ioo (M.length - δ) (M.length + δ) ×ˢ univ)
      M.toSubmanifold (N.toSubmanifold.translate M.length) := by
  obtain ⟨δ, hδ, -, hM⟩ := M.exists_collar
  obtain ⟨δ', hδ', hN, -⟩ := N.exists_collar
  refine ⟨min δ δ', lt_min hδ hδ', fun q hq ↦ ?_⟩
  have h1 : q.1 - M.length < δ' := by linarith [hq.1.2, min_le_right δ δ']
  have h2 : M.length - δ < q.1 := by linarith [hq.1.1, min_le_left δ δ']
  have hN' := hN (q.1 - M.length, q.2) ⟨h1, trivial⟩
  have hM' := hM q ⟨h2, trivial⟩
  refine ⟨?_, fun v a ↦ ?_⟩
  · rw [hM'.1, N.toSubmanifold.mem_translate, hN'.1,
      ← Y.toSubmanifold.cylinder.mem_translate, Y.toSubmanifold.hasSign_translate_cylinder]
  · rw [hM'.2, N.toSubmanifold.hasSign_translate, hN'.2,
      ← Y.toSubmanifold.cylinder.hasSign_translate, Y.toSubmanifold.hasSign_translate_cylinder]

/-- The signed curve underlying a composite: the first bordism up to its length and the second,
translated by that length, from there on. -/
def compSubmanifold (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    SignedSubmanifold ε 1 (ℝ × BordismAmbient) :=
  SignedSubmanifold.ofLocal
    {q | q.1 ≤ M.length ∧ q ∈ M.toSubmanifold.carrier ∨
      M.length < q.1 ∧ (q.1 - M.length, q.2) ∈ N.toSubmanifold.carrier}
    (fun q v a ↦ q.1 ≤ M.length ∧ M.toSubmanifold.HasSign q v a ∨
      M.length < q.1 ∧ N.toSubmanifold.HasSign (q.1 - M.length, q.2) v a)
    (fun {_ _ _} h ↦ h.imp (fun h ↦ ⟨h.1, (M.toSubmanifold.isTangentFrame h.2).1⟩)
      (fun h ↦ ⟨h.1, (N.toSubmanifold.isTangentFrame h.2).1⟩))
    (by
      intro q _
      obtain ⟨δ, hδ, hMN⟩ := M.exists_agreeOn N
      rcases lt_or_ge q.1 (M.length + δ) with hq | hq
      · refine ⟨M.toSubmanifold, ?_⟩
        filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds hq)] with r hr
        rcases le_or_gt r.1 M.length with hr' | hr'
        · simp [hr', hr'.not_gt]
        · obtain ⟨h1, h2⟩ := hMN r ⟨⟨by linarith, hr⟩, trivial⟩
          simp only [hr'.not_ge, false_and, hr', true_and, false_or]
          exact ⟨((N.toSubmanifold.mem_translate _ r).symm.trans h1.symm),
            fun v a ↦ (N.toSubmanifold.hasSign_translate _ r v a).symm.trans (h2 v a).symm⟩
      · refine ⟨N.toSubmanifold.translate M.length, ?_⟩
        filter_upwards [continuous_fst.continuousAt.eventually
          (eventually_gt_nhds (show M.length < q.1 by linarith))] with r hr
        simp [hr.not_ge, hr, SignedSubmanifold.mem_translate, SignedSubmanifold.hasSign_translate])

/-- Composition of bordisms by concatenation, in the order of Mathlib: first `M`, then `N`.

-/
def comp (M : MooreBordism X Y) (N : MooreBordism Y Z) : MooreBordism X Z where
  length := M.length + N.length
  toSubmanifold := M.compSubmanifold N
  length_nonneg := add_nonneg M.length_nonneg N.length_nonneg
  isCompact_slab := by
    have key : (M.compSubmanifold N).carrier ∩ Icc 0 (M.length + N.length) ×ˢ univ =
        (M.toSubmanifold.carrier ∩ Icc 0 M.length ×ˢ univ) ∪
          (fun q : ℝ × BordismAmbient ↦ (q.1 + M.length, q.2)) ''
            (N.toSubmanifold.carrier ∩ Icc 0 N.length ×ˢ univ) := by
      ext ⟨t, u⟩
      constructor
      · rintro ⟨⟨h, hu⟩ | ⟨h, hu⟩, ⟨h0, h1⟩, -⟩
        · exact Or.inl ⟨hu, ⟨h0, h⟩, trivial⟩
        · exact Or.inr ⟨(t - M.length, u),
            ⟨hu, ⟨by simp only at h ⊢; linarith, by simp only at h1 ⊢; linarith⟩, trivial⟩,
            by simp⟩
      · rintro (⟨hu, ⟨h0, h1⟩, -⟩ | ⟨⟨s, u'⟩, ⟨hu, ⟨h0, h1⟩, -⟩, he⟩)
        · exact ⟨Or.inl ⟨h1, hu⟩, ⟨h0, h1.trans (le_add_of_nonneg_right N.length_nonneg)⟩, trivial⟩
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only at h0 h1
          refine ⟨?_, ⟨by simp only; linarith [M.length_nonneg], by simp only; linarith⟩, trivial⟩
          rcases h0.eq_or_lt with rfl | hs
          · obtain ⟨δ, hδ, hMN⟩ := M.exists_agreeOn N
            refine Or.inl ⟨by simp, ?_⟩
            rw [(hMN _ ⟨⟨by simp [hδ], by simp [hδ]⟩, trivial⟩).1,
              N.toSubmanifold.mem_translate]
            simpa using hu
          · exact Or.inr ⟨by simp only; linarith, by simpa using hu⟩
    rw [key]
    exact M.isCompact_slab.union (N.isCompact_slab.image (by fun_prop))
  exists_collar := by
    obtain ⟨δ₁, hδ₁, hX, -⟩ := M.exists_collar
    obtain ⟨δ₂, hδ₂, hN, hZ⟩ := N.exists_collar
    obtain ⟨δ, hδ, hMN⟩ := M.exists_agreeOn N
    refine ⟨min δ₁ (min δ₂ δ), lt_min hδ₁ (lt_min hδ₂ hδ), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · have hq1 : q.1 < δ₁ := (mem_Iio.1 hq.1).trans_le (min_le_left _ _)
      have hX' := hX q ⟨hq1, trivial⟩
      rcases le_or_gt q.1 M.length with h | h
      · simpa [compSubmanifold, SignedSubmanifold.ofLocal, h, h.not_gt] using hX'
      · have hδq : q.1 < M.length + δ := by
          linarith [mem_Iio.1 hq.1, M.length_nonneg, min_le_right δ₁ (min δ₂ δ),
            min_le_right δ₂ δ]
        obtain ⟨h1, h2⟩ := hMN q ⟨⟨by linarith, hδq⟩, trivial⟩
        simp only [compSubmanifold, SignedSubmanifold.ofLocal, mem_ofPred_eq, h.not_ge, false_and,
          h, true_and, false_or]
        exact ⟨(N.toSubmanifold.mem_translate _ q).symm.trans (h1.symm.trans hX'.1),
          fun v a ↦ (N.toSubmanifold.hasSign_translate _ q v a).symm.trans
            ((h2 v a).symm.trans (hX'.2 v a))⟩
    · have hq2 : N.length - δ₂ < q.1 - M.length := by
        linarith [mem_Ioi.1 hq.1, min_le_right δ₁ (min δ₂ δ), min_le_left δ₂ δ]
      obtain ⟨h1, h2⟩ := hZ (q.1 - M.length, q.2) ⟨hq2, trivial⟩
      rw [← Z.toSubmanifold.cylinder.mem_translate,
        Z.toSubmanifold.hasSign_translate_cylinder] at h1
      simp only [← Z.toSubmanifold.cylinder.hasSign_translate,
        Z.toSubmanifold.hasSign_translate_cylinder] at h2
      rcases le_or_gt q.1 M.length with h | h
      · have hδq : M.length - δ < q.1 := by
          linarith [mem_Ioi.1 hq.1, N.length_nonneg, min_le_right δ₁ (min δ₂ δ),
            min_le_right δ₂ δ]
        obtain ⟨h3, h4⟩ := hMN q ⟨⟨hδq, by linarith⟩, trivial⟩
        simp only [compSubmanifold, SignedSubmanifold.ofLocal, mem_ofPred_eq, h, true_and,
          h.not_gt, false_and, or_false]
        exact ⟨h3.trans ((N.toSubmanifold.mem_translate _ q).trans h1),
          fun v a ↦ (h4 v a).trans ((N.toSubmanifold.hasSign_translate _ q v a).trans (h2 v a))⟩
      · simp only [compSubmanifold, SignedSubmanifold.ofLocal, mem_ofPred_eq, h.not_ge, false_and,
          h, true_and, false_or]
        exact ⟨h1, h2⟩

end MooreBordism

end Canon
