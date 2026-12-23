import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Stability

/-!
# Families of replacements of the strands

A smooth family of replacements inside the cube that begins with the strands of a boxed tangle
and is constant near the free ends is a motion, and each of its stages is boxed.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- The velocity of a strand is smooth. -/
lemma contDiffOn_speed (G : Tangle κ Coupon) (e : G.Strand) :
    ContDiffOn ℝ ∞ (speed G e) (G.domain e) :=
  ((contDiffOn_curve G e).derivWithin (uniqueDiffOn_domain G e) le_rfl).congr
    fun t _ => speed_eq_derivWithin G e t

/-- An end of an arc is a parameter of it. -/
lemma end_mem_Icc (b : Fin 2) : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
  fin_cases b <;> simp

/-- The framing is to the left exactly when its height is zero and it turns the velocity
anticlockwise. -/
lemma isFramedLeft_iff (G : Tangle κ Coupon) (e : G.Strand) (t : ℝ) :
    IsFramedLeft (ribbonPointAt G e t) ↔ framing G e t 2 = 0 ∧
      0 < speed G e t 0 * framing G e t 1 - speed G e t 1 * framing G e t 0 :=
  Iff.rfl

/-- A smooth family of replacements inside the cube, beginning with the strands and constant near
the free ends. -/
structure IsReplacementFamily (G : Tangle κ Coupon) (p f : G.Strand → ℝ × ℝ → Space) : Prop where
  smooth : ∀ e, ContDiffOn ℝ ∞ (p e) (univ ×ˢ G.domain e)
  smooth_field : ∀ e, ContDiffOn ℝ ∞ (f e) (univ ×ˢ G.domain e)
  replacement : ∀ s, IsReplacement G (fun e t => p e (s, t)) fun e t => f e (s, t)
  zero : ∀ e, ∀ t ∈ G.domain e, p e (0, t) = G.curve e t ∧ f e (0, t) = framing G e t
  mem : ∀ s e, ∀ t ∈ interior (G.domain e), p e (s, t) ∈ modelBox
  free_eq : ∃ η > 0, ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
    |t - ((b : ℕ) : ℝ)| < η →
      p (Sum.inr i) (s, t) = G.curve (Sum.inr i) t ∧
        f (Sum.inr i) (s, t) = framing G (Sum.inr i) t

variable {p f : G.Strand → ℝ × ℝ → Space}

/-- A family of replacements is an isotopy relative to the free ends. -/
theorem IsReplacementFamily.relIsotopic (h : IsReplacementFamily G p f) {δ : ℝ}
    (hG : IsBoxed G δ) : RelIsotopic G (replace G _ _ (h.replacement 1)) :=
  Motion.relIsotopic
    { loop := fun i q => bundlePoint (p (Sum.inl i) q) (f (Sum.inl i) q)
      edge := fun i q => bundlePoint (p (Sum.inr i) q) (f (Sum.inr i) q)
      coupon := fun c q => G.coupon c q.2
      smooth_loop := fun i => contMDiffOn_univ.1 <| by
        rw [← univ_prod_univ]
        exact contMDiffOn_bundlePoint (h.smooth (Sum.inl i)) (h.smooth_field (Sum.inl i))
      smooth_edge := fun i =>
        contMDiffOn_bundlePoint (h.smooth (Sum.inr i)) (h.smooth_field (Sum.inr i))
      smooth_coupon := fun c => (G.smooth_coupon c).comp contDiff_snd.contMDiff
      exists_tangle := fun s => ⟨replace G _ _ (h.replacement s), rfl, Equiv.refl _, Equiv.refl _,
        Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl⟩
      loop_zero := fun i t => by
        obtain ⟨h1, h2⟩ := h.zero (Sum.inl i) t trivial
        exact congrArg₂ bundlePoint h1 h2
      edge_zero := fun i t ht => by
        obtain ⟨h1, h2⟩ := h.zero (Sum.inr i) t ht
        exact congrArg₂ bundlePoint h1 h2
      coupon_zero := fun _ _ _ => rfl
      numEnds_eq := rfl
      hasPieces_one := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      loop_mem := fun i s t => h.mem s (Sum.inl i) t (by simp [EmbeddedRibbonGraph.domain])
      edge_mem := fun i s t ht =>
        h.mem s (Sum.inr i) t (by simpa [EmbeddedRibbonGraph.domain] using ht)
      coupon_mem := fun c _ q hq => (hG.coupon_mem c q hq).1
      fixed_ends := by
        obtain ⟨η, hη, hfix⟩ := h.free_eq
        exact ⟨η, hη, fun i b hb s t ht htb =>
          congrArg₂ bundlePoint (hfix i b hb s t ht htb).1 (hfix i b hb s t ht htb).2⟩ }

/-- A stage of a family of replacements is boxed. -/
theorem IsReplacementFamily.exists_isBoxed (h : IsReplacementFamily G p f) {δ : ℝ}
    (hG : IsBoxed G δ) (s : ℝ) : ∃ δ' > 0, IsBoxed (replace G _ _ (h.replacement s)) δ' := by
  obtain ⟨η, hη, hfix⟩ := h.free_eq
  have hr := h.replacement s
  exact exists_isBoxed_replace hG hr
    ⟨hr.smooth, hr.smooth_field, hr.periodic, hr.periodic_field, hr.end_eq, hr.attached,
      ⟨η, hη, fun i b hb t ht htb => hfix i b hb s t ht htb⟩⟩ (h.mem s)

end Canon.Skein.RibbonTangle
