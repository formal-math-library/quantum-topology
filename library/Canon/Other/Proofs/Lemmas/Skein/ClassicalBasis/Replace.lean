import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy

/-!
# Replacing a piece of a curve

On an interval of parameters of length at most one a curve is replaced by a path that agrees with
it near the ends of the interval; for a loop this is done in every period. The result is smooth,
also in families, and a diagram with one piece replaced is a diagram when the new piece is immersed,
injective and meets the rest transversally.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The admissible shifts of parameters: none for an arc, all integers for a loop. -/
def IsShift (isArc : Bool) (k : ℤ) : Prop := isArc = true → k = 0

open Classical in
/-- The curve `c` with the path `q` put in on `(a, b)` and on its admissible translates. -/
def replacePiece (isArc : Bool) (a b : ℝ) (c q : ℝ → S.carrier) (t : ℝ) : S.carrier :=
  if h : ∃ k, IsShift isArc k ∧ t + (k : ℤ) ∈ Ioo a b then q (t + (h.choose : ℤ)) else c t

/-- The parameter `t` lies off all admissible translates of `(a, b)`. -/
def OffPiece (isArc : Bool) (a b t : ℝ) : Prop :=
  ∀ k : ℤ, IsShift isArc k → t + k ∉ Ioo a b

variable {isArc : Bool} {a b : ℝ} {c q : ℝ → S.carrier} {t : ℝ}

lemma shift_unique (hab : b ≤ a + 1) {k l : ℤ} (hk : t + k ∈ Ioo a b) (hl : t + l ∈ Ioo a b) :
    k = l := by
  have h1 : ((k : ℝ) - l) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hk.1, hk.2, hl.1, hl.2]
  have h2 : (((-1 : ℤ)) : ℝ) < (k : ℝ) - l := by push_cast; linarith [hk.1, hk.2, hl.1, hl.2]
  rw [← Int.cast_sub, Int.cast_lt] at h1 h2
  omega

lemma replacePiece_of_mem (hab : b ≤ a + 1) {k : ℤ} (hk : IsShift isArc k)
    (h : t + k ∈ Ioo a b) : replacePiece isArc a b c q t = q (t + k) := by
  have he : ∃ k, IsShift isArc k ∧ t + (k : ℤ) ∈ Ioo a b := ⟨k, hk, h⟩
  rw [replacePiece, dif_pos he, shift_unique hab he.choose_spec.2 h]

lemma replacePiece_of_offPiece (h : OffPiece isArc a b t) :
    replacePiece isArc a b c q t = c t :=
  dif_neg fun ⟨k, hk, hm⟩ => h k hk hm

lemma isShift_of_eq_false (h : isArc = false) (k : ℤ) : IsShift isArc k := fun h' => by
  simp [h] at h'

/-- A parameter is off the piece or in exactly one translate of it. -/
lemma offPiece_or_exists (isArc : Bool) (a b t : ℝ) :
    OffPiece isArc a b t ∨ ∃ k : ℤ, IsShift isArc k ∧ t + k ∈ Ioo a b := by
  by_cases h : ∃ k : ℤ, IsShift isArc k ∧ t + k ∈ Ioo a b
  · exact .inr h
  · exact .inl fun k hk hm => h ⟨k, hk, hm⟩

lemma offPiece_add_one (hA : isArc = false) :
    OffPiece isArc a b (t + 1) ↔ OffPiece isArc a b t := by
  constructor <;> intro h k _ hm
  · exact h (k - 1) (isShift_of_eq_false hA _) (by push_cast; rwa [show t + 1 + (k - 1 : ℝ) = t + k
      by ring])
  · exact h (k + 1) (isShift_of_eq_false hA _) (by push_cast; rwa [show t + (k + 1 : ℝ) = t + 1 + k
      by ring])

/-- Replacing keeps the period of a loop. -/
lemma periodic_replacePiece (hab : b ≤ a + 1) (hA : isArc = false) (hc : Function.Periodic c 1) :
    Function.Periodic (replacePiece isArc a b c q) 1 := fun t => by
  rcases offPiece_or_exists isArc a b t with h | ⟨k, hk, hm⟩
  · rw [replacePiece_of_offPiece h, replacePiece_of_offPiece ((offPiece_add_one hA).2 h), hc t]
  · have e : t + 1 + ((k - 1 : ℤ) : ℝ) = t + k := by push_cast; ring
    rw [replacePiece_of_mem hab hk hm,
      replacePiece_of_mem (t := t + 1) hab (isShift_of_eq_false hA (k - 1)) (e ▸ hm), e]

/-- Near a parameter off the piece the new curve is the old one, when the new path agrees with it
near the ends. -/
lemma replacePiece_eq_of_offPiece (hab : b ≤ a + 1) {δ : ℝ}
    (ht : OffPiece isArc a b t) {t' : ℝ} (ht' : |t' - t| < δ)
    (heq : ∀ k : ℤ, IsShift isArc k → t' + k ∈ Ioo a (a + δ) ∪ Ioo (b - δ) b →
      t' + k ∈ Ioo a b → q (t' + k) = c t') :
    replacePiece isArc a b c q t' = c t' := by
  rcases offPiece_or_exists isArc a b t' with h | ⟨k, hk, hm⟩
  · exact replacePiece_of_offPiece h
  · rw [replacePiece_of_mem hab hk hm]
    refine heq k hk ?_ hm
    by_contra hne
    rw [Set.mem_union, not_or] at hne
    obtain ⟨h1, h2⟩ := abs_lt.1 ht'
    exact ht k hk ⟨by by_contra hc'; exact hne.1 ⟨hm.1, by linarith⟩,
      by by_contra hc'; exact hne.2 ⟨by linarith, hm.2⟩⟩

/-- The parameters of a curve are invariant under its admissible shifts. -/
lemma add_mem_paramDomain {k : ℤ} (hk : IsShift isArc k) (ht : t ∈ paramDomain isArc) :
    t + k ∈ paramDomain isArc := by
  cases isArc
  · trivial
  · simpa [hk rfl] using ht

/-- A family of paths put into a family of curves gives a smooth family of curves. -/
lemma contMDiffOn_replacePiece {c q : ℝ → ℝ → S.carrier} (hab : b ≤ a + 1) {δ : ℝ} (hδ : 0 < δ)
    (hper : isArc = false → ∀ s, Function.Periodic (c s) 1)
    (hc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => c p.1 p.2)
      (univ ×ˢ paramDomain isArc))
    (hq : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => q p.1 p.2)
      (univ ×ˢ (paramDomain isArc ∩ Ioo a b)))
    (heq : ∀ s, ∀ u ∈ paramDomain isArc ∩ Ioo a b, u ∈ Ioo a (a + δ) ∪ Ioo (b - δ) b →
      q s u = c s u) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => replacePiece isArc a b (c p.1) (q p.1) p.2)
      (univ ×ˢ paramDomain isArc) := by
  rintro ⟨s, t⟩ ⟨-, ht⟩
  rcases offPiece_or_exists isArc a b t with h | ⟨k, hk, hm⟩
  · refine (hc (s, t) ⟨trivial, ht⟩).congr_of_eventuallyEq ?_ (replacePiece_of_offPiece h)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_univ.prod (Metric.isOpen_ball (x := t) (ε := δ))).mem_nhds
        (show (s, t) ∈ univ ×ˢ Metric.ball t δ from ⟨trivial, Metric.mem_ball_self hδ⟩))]
      with p hp hp'
    refine replacePiece_eq_of_offPiece hab h (by simpa [Real.dist_eq] using hp'.2)
      fun l hl hu hu' => ?_
    rw [heq p.1 _ ⟨add_mem_paramDomain hl hp.2, hu'⟩ hu]
    cases hA : isArc
    · simpa using (hper hA p.1).int_mul l p.2
    · simp [hl hA]
  · have hsh : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => q p.1 (p.2 + k)) (univ ×ˢ (paramDomain isArc ∩ {u | u + k ∈ Ioo a b}))
        (s, t) :=
      (hq (s, t + k) ⟨trivial, add_mem_paramDomain hk ht, hm⟩).comp (s, t)
        (f := fun p : ℝ × ℝ => (p.1, p.2 + k))
        (contMDiffWithinAt_fst.prodMk ((((contDiff_id.add contDiff_const).contMDiff).comp
          contMDiff_snd) _).contMDiffWithinAt)
        fun p hp => ⟨trivial, add_mem_paramDomain hk hp.2.1, hp.2.2⟩
    have hmem : univ ×ˢ (paramDomain isArc ∩ {u | u + k ∈ Ioo a b}) ∈
        𝓝[univ ×ˢ paramDomain isArc] (s, t) := by
      rw [show univ ×ˢ (paramDomain isArc ∩ {u : ℝ | u + k ∈ Ioo a b}) =
        univ ×ˢ paramDomain isArc ∩ univ ×ˢ {u : ℝ | u + k ∈ Ioo a b} by
          rw [prod_inter_prod, inter_self]]
      exact inter_mem_nhdsWithin _ ((isOpen_univ.prod
        (isOpen_Ioo.preimage (by fun_prop))).mem_nhds ⟨trivial, hm⟩)
    refine (hsh.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_
      (replacePiece_of_mem hab hk hm)
    filter_upwards [hmem] with p hp
    exact replacePiece_of_mem hab hk hp.2.2

/-- A path put into a curve gives a smooth curve. -/
lemma contMDiffOn_replacePiece₁ (hab : b ≤ a + 1) {δ : ℝ} (hδ : 0 < δ)
    (hper : isArc = false → Function.Periodic c 1)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain isArc))
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ q (paramDomain isArc ∩ Ioo a b))
    (heq : ∀ u ∈ paramDomain isArc ∩ Ioo a b, u ∈ Ioo a (a + δ) ∪ Ioo (b - δ) b → q u = c u) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (replacePiece isArc a b c q) (paramDomain isArc) :=
  (contMDiffOn_replacePiece (c := fun _ => c) (q := fun _ => q) hab hδ (fun h _ => hper h)
    (hc.comp contMDiff_snd.contMDiffOn fun _ h => h.2)
    (hq.comp contMDiff_snd.contMDiffOn fun _ h => h.2) fun _ => heq).comp
      (f := fun t : ℝ => ((0 : ℝ), t)) (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun _ h => ⟨trivial, h⟩

/-- Off the piece the new curve has the velocity of the old one. -/
lemma velocity_replacePiece_of_offPiece (hab : b ≤ a + 1) {δ : ℝ} (hδ : 0 < δ)
    (hper : isArc = false → Function.Periodic c 1)
    (heq : ∀ u ∈ paramDomain isArc ∩ Ioo a b, u ∈ Ioo a (a + δ) ∪ Ioo (b - δ) b → q u = c u)
    (h : OffPiece isArc a b t) :
    curveVelocityWithin S isArc (replacePiece isArc a b c q) t =
      curveVelocityWithin S isArc c t := by
  have he : replacePiece isArc a b c q =ᶠ[𝓝[paramDomain isArc] t] c := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with u hu hu'
    refine replacePiece_eq_of_offPiece hab h (by simpa [Real.dist_eq] using hu')
      fun l hl hl1 hl2 => ?_
    rw [heq _ ⟨add_mem_paramDomain hl hu, hl2⟩ hl1]
    cases hA : isArc
    · simpa using (hper hA).int_mul l u
    · simp [hl hA]
  rw [curveVelocityWithin, curveVelocityWithin,
    he.mfderivWithin_eq (replacePiece_of_offPiece h)]
  rfl

/-- Near a parameter of the piece the new curve is the new path, shifted. -/
lemma velocity_replacePiece_of_mem (hab : b ≤ a + 1) {k : ℤ} (hk : IsShift isArc k)
    (ht : t ∈ paramDomain isArc) (hm : t + k ∈ Ioo a b)
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ q (paramDomain isArc ∩ Ioo a b)) :
    curveVelocityWithin S isArc (replacePiece isArc a b c q) t =
      curveVelocityWithin S isArc q (t + k) := by
  have hU : Ioo a b ∈ 𝓝 (t + k) := isOpen_Ioo.mem_nhds hm
  have hmem : paramDomain isArc ∩ Ioo a b ∈ 𝓝[paramDomain isArc] (t + k) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hU)
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) q (paramDomain isArc) (t + k) :=
    (((hq _ ⟨add_mem_paramDomain hk ht, hm⟩).mono_of_mem_nhdsWithin hmem)).mdifferentiableWithinAt
      (by simp)
  have he : replacePiece isArc a b c q =ᶠ[𝓝[paramDomain isArc] t] fun u => q (u + k) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((show Continuous fun u : ℝ => u + k by fun_prop
      ).continuousAt.preimage_mem_nhds hU)] with u hu
    exact replacePiece_of_mem hab hk hu
  rw [curveVelocityWithin, curveVelocityWithin, he.mfderivWithin_eq (replacePiece_of_mem hab hk hm)]
  have hf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + k) (paramDomain isArc) t
      (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      ((hasFDerivAt_id t).add_const _).hasFDerivWithinAt
  have h := (hd.hasMFDerivWithinAt.comp t hf fun u hu => add_mem_paramDomain hk hu).mfderivWithin
    (uniqueDiffOn_paramDomain isArc t ht).uniqueMDiffWithinAt
  exact DFunLike.congr_fun h (1 : ℝ)

/-- A smooth family of diagrams is an isotopy from its first member to its last. -/
lemma CurveDiagram.isIsotopic_of_family {D D' : CurveDiagram S}
    {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier} (hΦ : D.IsFamilyFrom Φ)
    (h : ⋃ i, Φ i 1 '' paramDomain (D.isArc i) = D'.image) : D.IsIsotopic D' :=
  .rel _ _ ⟨Φ, hΦ, h⟩

end Canon.MarkedSurface

end
