import Canon.Other.Proofs.Lemmas.Skein.Bullock.ShadowProduct
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces

/-!
# Pieces with an embedded shadow

Let the pieces of a family in a thickened surface be framed vertically, and let their shadows meet
only trivially. Then following the successors from a piece gives a simple closed curve in the
surface, and the skein of a link through all pieces is the skein of that curve times the skein of a
link through the pieces of the other cycles.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {ι : Type*} {succ : Equiv.Perm ι}
  {P : ι → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- A family of pieces that at the parameter `0` is vertically framed and has an embedded
shadow. -/
structure IsShadowFamily (succ : Equiv.Perm ι)
    (P : ι → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Prop where
  toIsPieceFamily : IsPieceFamily succ P
  vertical : ∀ p, ∀ τ ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), (P p (0, τ)).2 = ((0, k) : E × ℝ)
  shadow_injective : ∀ p q, ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
    (P p (0, σ)).proj.1 = (P q (0, τ)).proj.1 → p = q ∧ σ = τ

namespace IsShadowFamily

/-- The path in the surface that starts with the shadow of a piece and follows the successors, one
unit of time for each. -/
def shadowPath (succ : Equiv.Perm ι)
    (P : ι → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (r : ι) (v : ℝ) : F :=
  (P ((succ ^ ⌊v⌋) r) (0, Int.fract v)).proj.1

omit [IsManifold I ∞ F] in
/-- Later on, the path from a piece is the path from a later piece. -/
lemma shadowPath_add_intCast (r : ι) (v : ℝ) (j : ℤ) :
    shadowPath succ P r (v + j) = shadowPath succ P ((succ ^ j) r) v := by
  simp only [shadowPath, Int.floor_add_intCast, Int.fract_add_intCast, zpow_add,
    Equiv.Perm.mul_apply]

variable (h : IsShadowFamily succ P)
include h

/-- Near its first unit of time the path is the shadow of its first piece. -/
lemma shadowPath_eq (r : ι) {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ)) :
    shadowPath succ P r τ = (P r (0, τ)).proj.1 := by
  obtain ⟨h₁, h₂⟩ := hτ
  rcases lt_or_ge τ 0 with hneg | hpos
  · have hf : ⌊τ⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [shadowPath, Int.fract, hf, show τ - ((-1 : ℤ) : ℝ) = 1 + τ by push_cast; ring,
      h.toIsPieceFamily.next _ _ _ (abs_lt.2 ⟨h₁, by linarith⟩)]
    simp
  rcases lt_or_ge τ 1 with hlt | hge
  · simp [shadowPath, Int.floor_eq_zero_iff.2 (show τ ∈ Ico (0 : ℝ) 1 from ⟨hpos, hlt⟩),
      Int.fract_eq_self.2 (show 0 ≤ τ ∧ τ < 1 from ⟨hpos, hlt⟩)]
  · have hf : ⌊τ⌋ = 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [shadowPath, Int.fract, hf, show (P r (0, τ)) = P r (0, 1 + (τ - 1)) by ring_nf,
      h.toIsPieceFamily.next _ _ _ (abs_lt.2 ⟨by linarith, by linarith⟩)]
    simp

variable [Finite ι]

omit [Finite ι] in
/-- The path from a piece meets a point twice only after whole turns around its cycle. -/
lemma exists_eq_add_of_shadowPath_eq {r : ι} {v w : ℝ}
    (hvw : shadowPath succ P r v = shadowPath succ P r w) :
    ∃ m : ℤ, w = v + minimalPeriod succ r * m := by
  obtain ⟨hpq, hfr⟩ := h.shadow_injective _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hvw
  obtain ⟨q, hq⟩ : (minimalPeriod succ r : ℤ) ∣ ⌊w⌋ - ⌊v⌋ := by
    refine (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := succ) (b := r)).1 ?_
    rw [Equiv.Perm.smul_def, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← hpq,
      ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  refine ⟨q, ?_⟩
  have hq' : (⌊w⌋ : ℝ) - ⌊v⌋ = minimalPeriod succ r * q := by exact_mod_cast hq
  simp only [Int.fract] at hfr
  linarith

/-- The path from a piece, run through once in unit time, is a simple closed curve. -/
theorem exists_loopCurve (r : ι) : ∃ c : SimpleClosedCurve I F,
    ∀ t, c t = shadowPath succ P r (minimalPeriod succ r * t) := by
  have hp := h.toIsPieceFamily
  have hk : (minimalPeriod succ r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (IsPieceFamily.minimalPeriod_pos succ r).ne'
  have hb : ∀ s t, shadowPath succ P r (minimalPeriod succ r * s) =
      shadowPath succ P r (minimalPeriod succ r * t) → ∃ m : ℤ, t = s + m := fun s t e => by
    obtain ⟨m, hm⟩ := h.exists_eq_add_of_shadowPath_eq e
    exact ⟨m, mul_left_cancel₀ hk (by rw [hm, mul_add])⟩
  let L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    ⟨1, fun _ t => IsPieceFamily.loop succ P r (0, t),
      fun _ t => (hp.isBandAt_loop r 0 t).smooth, fun _ => IsPieceFamily.periodic_loop r 0,
      fun i j s t e => ⟨Subsingleton.elim i j, hb s t (congrArg Prod.fst e)⟩,
      fun _ t => (hp.isBandAt_loop r 0 t).independent⟩
  obtain ⟨c, hc, -⟩ := FramedLink.exists_simpleClosedCurves_of_isVerticallyFramed (L := L)
    (fun _ t => h.vertical _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    (fun i j s t e => ⟨Subsingleton.elim i j, hb s t e⟩)
  exact ⟨c 0, hc 0⟩

/-- The curve of a piece covers the shadows of the pieces of its cycle. -/
lemma range_loopCurve {r : ι} {c : SimpleClosedCurve I F}
    (hc : ∀ t, c t = shadowPath succ P r (minimalPeriod succ r * t)) :
    c.range = ⋃ q ∈ {q | succ.SameCycle r q}, (fun τ => (P q (0, τ)).proj.1) '' Icc 0 1 := by
  have hk : (minimalPeriod succ r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (IsPieceFamily.minimalPeriod_pos succ r).ne'
  refine subset_antisymm ?_ (iUnion₂_subset fun q ⟨j, hj⟩ => ?_)
  · rintro _ ⟨t, rfl⟩
    refine mem_iUnion₂.2 ⟨(succ ^ ⌊(minimalPeriod succ r : ℝ) * t⌋) r, ⟨_, rfl⟩,
      Int.fract ((minimalPeriod succ r : ℝ) * t),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    exact (hc t).symm
  · rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨(τ + j) / minimalPeriod succ r, ?_⟩
    show c _ = _
    rw [hc, mul_div_cancel₀ _ hk, shadowPath_add_intCast, hj,
      h.shadowPath_eq q ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]

variable {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  (hL : L.support = ⋃ p, (fun τ => P p (0, τ)) '' Icc 0 1)
include hL

omit [Finite ι] in
/-- A link through the pieces is vertically framed. -/
lemma isVerticallyFramed : L.IsVerticallyFramed := fun i t => by
  have hm : L.band i t ∈ L.support := mem_iUnion.2 ⟨i, t, rfl⟩
  rw [hL] at hm
  obtain ⟨p, τ, hτ, e⟩ := mem_iUnion.1 hm
  rw [← e]
  exact h.vertical p τ hτ

omit [Finite ι] in
/-- The shadow of a link through the pieces is embedded. -/
lemma injective_projection (i j : Fin L.numComponents) (s t : ℝ)
    (hst : (L.curve i s).1 = (L.curve j t).1) : i = j ∧ ∃ m : ℤ, t = s + m := by
  have hrep : ∀ i t, ∃ p, ∃ τ ∈ Ico (0 : ℝ) 1, L.band i t = P p (0, τ) := fun i t => by
    have hm : L.band i t ∈ L.support := mem_iUnion.2 ⟨i, t, rfl⟩
    rw [hL] at hm
    obtain ⟨p, τ, hτ, e⟩ := mem_iUnion.1 hm
    rcases hτ.2.lt_or_eq with h1 | rfl
    · exact ⟨p, τ, ⟨hτ.1, h1⟩, e.symm⟩
    · refine ⟨succ p, 0, by simp, e.symm.trans ?_⟩
      simpa using h.toIsPieceFamily.next p 0 0 (by norm_num)
  obtain ⟨p, σ, hσ, hx⟩ := hrep i s
  obtain ⟨q, τ, hτ, hy⟩ := hrep j t
  have h' : (L.band i s).proj.1 = (L.band j t).proj.1 := hst
  rw [hx, hy] at h'
  obtain ⟨rfl, rfl⟩ := h.shadow_injective p q σ hσ τ hτ h'
  exact L.isFramedLinkBand.injective i j s t (by rw [hx, hy])

/-- The skein of a link through the pieces is the skein of the curve of one piece times that of a
link over the shadows of the other cycles. -/
theorem exists_mk_eq_flatLift_mul [FiniteDimensional ℝ E] [T2Space F]
    (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) {r : ι}
    {c : SimpleClosedCurve I F}
    (hc : ∀ t, c t = shadowPath succ P r (minimalPeriod succ r * t)) :
    ∃ L₀ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L₀.IsVerticallyFramed ∧
      (∀ i j s t, (L₀.curve i s).1 = (L₀.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m) ∧
      L₀.shadowPoints =
        (⋃ q ∈ {q | ¬succ.SameCycle r q}, (fun τ => (P q (0, τ)).proj.1) '' Icc 0 1) ∧
      SkeinAlgebra.mk o R A L =
        SkeinAlgebra.mk o R A c.flatLift * SkeinAlgebra.mk o R A L₀ := by
  have hp := h.toIsPieceFamily
  let p : ι → Prop := fun q => ¬succ.SameCycle r q
  have hinv : ∀ q, p (succ q) ↔ p q := fun q => not_congr Equiv.Perm.sameCycle_apply_right
  let P₀ : {q // p q} → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun q => P q
  have h₀ : IsShadowFamily (succ.subtypePerm hinv) P₀ :=
    ⟨⟨fun q => hp.smooth q, fun q => hp.next q, fun q => hp.independent q,
        fun s q q' σ hσ τ hτ e => ⟨Subtype.ext (hp.injective s q q' σ hσ τ hτ e).1,
          (hp.injective s q q' σ hσ τ hτ e).2⟩⟩,
      fun q => h.vertical q,
      fun q q' σ hσ τ hτ e => ⟨Subtype.ext (h.shadow_injective q q' σ hσ τ hτ e).1,
        (h.shadow_injective q q' σ hσ τ hτ e).2⟩⟩
  obtain ⟨L₀, hL₀⟩ := h₀.toIsPieceFamily.exists_framedLink 0
  have hsh₀ : L₀.shadowPoints =
      ⋃ q ∈ {q | p q}, (fun τ => (P q (0, τ)).proj.1) '' Icc 0 1 := by
    rw [FramedLink.shadowPoints_eq_image, hL₀]
    simp only [image_iUnion, image_image, iUnion_subtype]
    rfl
  refine ⟨L₀, h₀.isVerticallyFramed hL₀, h₀.injective_projection hL₀, hsh₀, ?_⟩
  refine SkeinAlgebra.mk_eq_mul_of_shadowPoints_eq o R A (h.isVerticallyFramed hL)
    (h.injective_projection hL) (h₀.isVerticallyFramed hL₀) (h₀.injective_projection hL₀) c ?_ ?_
  · rw [hsh₀, h.range_loopCurve hc, Set.disjoint_left]
    simp only [mem_iUnion, mem_ofPred_eq]
    rintro x ⟨q, hq, σ, hσ, rfl⟩ ⟨q', hq', τ, hτ, e⟩
    have hrep : ∀ q, ∀ σ ∈ Icc (0 : ℝ) 1, ∃ q₁, succ.SameCycle q q₁ ∧
        ∃ σ₁ ∈ Ico (0 : ℝ) 1, P q (0, σ) = P q₁ (0, σ₁) := fun q σ hσ => by
      rcases hσ.2.lt_or_eq with h1 | rfl
      · exact ⟨q, .refl _ _, σ, ⟨hσ.1, h1⟩, rfl⟩
      · exact ⟨succ q, Equiv.Perm.sameCycle_apply_right.2 (.refl _ _), 0, by simp,
          by simpa using hp.next q 0 0 (by norm_num)⟩
    obtain ⟨q₁, hq₁, σ₁, hσ₁, e₁⟩ := hrep q σ hσ
    obtain ⟨q₂, hq₂, τ₁, hτ₁, e₂⟩ := hrep q' τ hτ
    simp only [e₁, e₂] at e
    obtain ⟨rfl, -⟩ := h.shadow_injective _ _ _ hτ₁ _ hσ₁ e
    exact hq' ((hq.trans hq₁).trans hq₂.symm)
  · rw [hsh₀, h.range_loopCurve hc, FramedLink.shadowPoints_eq_image, hL]
    simp only [image_iUnion, image_image]
    refine subset_antisymm (iUnion_subset fun q => ?_) (union_subset ?_ ?_)
    · by_cases hq : succ.SameCycle r q
      · exact subset_union_of_subset_left (subset_biUnion_of_mem (s := {q | succ.SameCycle r q})
          (u := fun q => (fun τ => (P q (0, τ)).proj.1) '' Icc 0 1) hq) _
      · exact subset_union_of_subset_right (subset_biUnion_of_mem (s := {q | p q})
          (u := fun q => (fun τ => (P q (0, τ)).proj.1) '' Icc 0 1) hq) _
    · exact iUnion₂_subset fun q _ => subset_iUnion_of_subset q subset_rfl
    · exact iUnion₂_subset fun q _ => subset_iUnion_of_subset q subset_rfl

end IsShadowFamily

end Canon

end
