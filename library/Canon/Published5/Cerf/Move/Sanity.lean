/-
Tests of the moves between the attaching links in a four-manifold.
-/
import Canon.Lemmas.Published5.FramingIsotopy
import Canon.Lemmas.Published5.MappedLink
import Canon.Models.Published5.Cerf.RingFraming
import Canon.Published5.Cerf.HandleMove.Sanity
import Canon.Published5.Cerf.MorseLink.Sanity
import Canon.Published5.Cerf.Move

/-!
# Tests of the moves of attaching links
-/

namespace Published5.Cerf.MoveTests

open Set Metric Manifold AttachingLink
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {L L' : AttachingLink M}

/-! ### Isotopies of the manifold -/

/-- An isotopy of the manifold is a move: it carries each attaching link along, with the part below
the level. -/
theorem exists_isMove_of_isotopy (L : AttachingLink M) {ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M}
    (hψ : IsCompactlySupportedIsotopy (𝓡 4) ψ) :
    ∃ L' : AttachingLink M, L.IsMove L' ∧ L'.numTubes = L.numTubes ∧
      ∀ x, L'.cut (ψ 1 x) = L.cut x :=
  have h x : (L.map (ψ 1)).cut (ψ 1 x) = L.cut x := congrArg L.cut ((ψ 1).symm_apply_apply x)
  ⟨L.map (ψ 1), Or.inl ⟨ψ, hψ, fun x => by rw [h], Equiv.refl _, fun _ _ _ => rfl⟩, rfl, h⟩

/-- Of the function of an attaching link only the part below its zero level matters, and of a
parametrisation only the values on the solid torus. -/
theorem isMove_of_eqOn (h : ∀ x, L'.cut x ≤ 0 ↔ L.cut x ≤ 0)
    (σ : Fin L.numTubes ≃ Fin L'.numTubes)
    (hσ : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L'.tube (σ i) (t, w) = L.tube i (t, w)) : L.IsMove L' :=
  Or.inl ⟨fun _ => Diffeomorph.refl (𝓡 4) M ∞,
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, h, σ, fun i p hp => hσ i p.1 p.2 hp⟩

/-! ### Isotopies of the solid tori -/

/-- An isotopy of solid tori can be run backwards. -/
theorem isTubeIsotopic_symm (h : L.IsTubeIsotopic L') : L'.IsTubeIsotopic L := by
  obtain ⟨hc, T, σ, hs, hT, h⟩ := h
  refine ⟨hc.symm, fun s i => T (1 - s) (σ.symm i), σ.symm, fun i => ?_, fun s => ?_, fun i => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) ∞ fun p : ℝ × ℝ × ℂ => (1 - p.1, p.2) :=
      ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact (hs (σ.symm i)).comp h1
  · have h1 := hT (1 - s)
    refine ⟨fun i => h1.contMDiff _, fun i => h1.periodic _, fun i p => ?_,
      fun i => h1.mfderiv_injective _, fun i j s t w w' hw hw' h2 => ?_⟩
    · rw [hc]
      exact h1.apply_eq_zero _ p
    · obtain ⟨h3, h4⟩ := h1.injective _ _ s t w w' hw hw' h2
      exact ⟨σ.symm.injective h3, h4⟩
  · obtain ⟨h0, h1⟩ := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at h1
    simp only [sub_zero, sub_self]
    exact ⟨h1, h0⟩

/-- Moves turn solid tori and make them thinner. -/
theorem isMove_of_thinner (hc : L'.cut = L.cut) (σ : Fin L.numTubes ≃ Fin L'.numTubes)
    (θ r : Fin L.numTubes → ℝ) (hr : ∀ i, 0 < r i ∧ r i ≤ 1)
    (hσ : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L'.tube (σ i) (t, w) = L.tube i (t + θ i, r i • w)) :
    L.IsMove L' := by
  let ρ : Fin L.numTubes → ℝ → ℝ := fun i s => 1 - (1 - r i) * Real.smoothTransition s
  have hρ (i s) : 0 < ρ i s ∧ ρ i s ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    constructor <;> nlinarith [hr i]
  have hρw (i s) {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖ρ i s • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (hρ i s).1.le]
    exact mul_le_one₀ (hρ i s).2 (norm_nonneg w) hw
  have hρs (i) : ContDiff ℝ ∞ (ρ i) :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hm (i s) (p : ℝ × ℂ) : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun p : ℝ × ℂ => (p.1 + s * θ i, ρ i s • p.2)) p
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ρ i s • ContinuousLinearMap.snd ℝ ℝ ℂ)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((hasFDerivAt_fst.add_const _).prodMk
      (hasFDerivAt_snd.const_smul (ρ i s))).hasMFDerivAt
  refine Or.inr (Or.inl ⟨hc, fun s i p => L.tube i (p.1 + s * θ i, ρ i s • p.2), σ, fun i => ?_,
    fun s => ⟨fun i => ?_, fun i t w => ?_, fun i p => L.isTubeFamily.apply_eq_zero i _,
      fun i t w hw => ?_, fun i j t t' w w' hw hw' h => ?_⟩,
    fun i => ⟨fun p _ => ?_, fun p hp => ?_⟩⟩)
  · refine (L.isTubeFamily.contMDiff i).comp (ContMDiff.prodMk ?_ ?_)
    · exact (contMDiff_fst.comp contMDiff_snd).add (contMDiff_fst.mul contMDiff_const)
    · exact ((hρs i).contMDiff.comp contMDiff_fst).smul (contMDiff_snd.comp contMDiff_snd)
  · exact (L.isTubeFamily.contMDiff i).comp ((contMDiff_fst.add contMDiff_const).prodMk
      ((contDiff_const_smul (ρ i s)).contMDiff.comp contMDiff_snd))
  · show L.tube i (t + 2 * Real.pi + s * θ i, _) = _
    rw [add_right_comm]
    exact L.isTubeFamily.periodic i _ _
  · have h := ((L.isTubeFamily.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, w)
      (hm i s (t, w))
    refine h.mfderiv ▸ (L.isTubeFamily.mfderiv_injective i _ _ (hρw i s hw)).comp fun v v' hv => ?_
    have h1 := congrArg (Prod.fst : ℝ × ℂ → ℝ) hv
    have h2 := congrArg (Prod.snd : ℝ × ℂ → ℂ) hv
    exact Prod.ext h1 (smul_right_injective ℂ (hρ i s).1.ne' h2)
  · obtain ⟨rfl, h1, k, h2⟩ := L.isTubeFamily.injective i j _ _ _ _ (hρw i s hw) (hρw j s hw') h
    exact ⟨rfl, smul_right_injective ℂ (hρ i s).1.ne' h1, k, by linarith⟩
  · simp [ρ]
  · refine Eq.trans ?_ (hσ i p.1 p.2 hp).symm
    simp [ρ]

/-! ### Reflections -/

/-- The reflections of an attaching link of a Morse function are attaching links of it. -/
theorem isAttachingLinkOf_of_isReparametrisation [CompactSpace M] {f : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 4) x} (h : L.IsReparametrisation L')
    (hL : IsAttachingLinkOf f X L) : IsAttachingLinkOf f X L' := by
  obtain ⟨hc, σ, a, b, hσ⟩ := h
  obtain ⟨p, hp⟩ := hL.exists_equiv
  refine ⟨hL.isPseudoGradient, hc ▸ hL.pos, hc ▸ hL.neg_of_index_le_one,
    hc ▸ hL.pos_of_two_le_index, σ.symm.trans p, fun i => ?_⟩
  obtain ⟨e, he, δ, h1, h2, h3, h4, h5, h6⟩ :=
    MorseLinkTests.isAttachingTube_reflect (a (σ.symm i)) (b (σ.symm i)) (hp (σ.symm i))
  refine ⟨e, he, δ, h1, h2, h3, h4, h5, fun t w hw => ?_⟩
  have h7 := hσ (σ.symm i) (x := (t, w)) hw
  rw [Equiv.apply_symm_apply] at h7
  exact h7 ▸ h6 t w hw

/-- Reflections keep the framings: the parallels at the point one of the disc stay the same. -/
theorem range_parallel_eq (h : L.IsReparametrisation L') :
    ∃ σ : Fin L.numTubes ≃ Fin L'.numTubes, ∀ i,
      range (fun t : ℝ => L'.tube (σ i) (t, 1)) = range fun t : ℝ => L.tube i (t, 1) := by
  obtain ⟨-, σ, a, b, h⟩ := h
  refine ⟨σ, fun i => ?_⟩
  have h1 (t : ℝ) : L'.tube (σ i) (t, 1) = L.tube i (bif a i then -t else t, 1) := by
    refine (h i (x := (t, 1)) norm_one.le).trans ?_
    cases b i <;> simp
  simp only [h1]
  exact (show Function.Surjective fun t : ℝ => bif a i then -t else t from fun t =>
    ⟨bif a i then -t else t, by cases a i <;> simp⟩).range_comp fun t => L.tube i (t, 1)

/-! ### Moves -/

/-- A solid torus may be parametrised by a left-handed disc as well as by a right-handed one. -/
theorem isMove_of_conj (hc : L'.cut = L.cut) (σ : Fin L.numTubes ≃ Fin L'.numTubes)
    (h : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      L'.tube (σ i) (t, w) = L.tube i (t, (starRingEnd ℂ) w)) : L.IsMove L' :=
  Or.inr (Or.inr (Or.inl ⟨hc, σ, fun _ => false, fun _ => true, fun i p hp => h i p.1 p.2 hp⟩))

/-- A move changes the number of 2-handles by at most one. -/
theorem numTubes_of_isMove (h : L.IsMove L') : L'.numTubes = L.numTubes ∨
    L'.numTubes = L.numTubes + 1 ∨ L.numTubes = L'.numTubes + 1 := by
  have h1 {m n : ℕ} (e : Fin m ≃ Fin n) : n = m := by simpa using (Fintype.card_congr e).symm
  rcases h with ⟨-, -, -, σ, -⟩ | ⟨-, -, σ, -⟩ | ⟨-, σ, -⟩ | h | h | h | h | h
  · exact Or.inl (h1 σ)
  · exact Or.inl (h1 σ)
  · exact Or.inl (h1 σ)
  · exact Or.inl (HandleMoveSanity.cut_eq_and_numTubes_eq h).2
  · exact Or.inr (Or.inl (HandleMoveSanity.numTubes_eq_of_isBirthOneTwo h))
  · exact Or.inr (Or.inr (HandleMoveSanity.numTubes_eq_of_isBirthOneTwo h))
  · exact Or.inr (Or.inl (HandleMoveSanity.numTubes_eq_of_isBirthTwoThree h))
  · exact Or.inr (Or.inr (HandleMoveSanity.numTubes_eq_of_isBirthTwoThree h))

/-- A move that keeps the number of 2-handles keeps the part below the level up to homeomorphism. -/
theorem nonempty_homeomorph_of_isMove (h : L.IsMove L') (hn : L'.numTubes = L.numTubes) :
    Nonempty ({x // L.cut x ≤ 0} ≃ₜ {x // L'.cut x ≤ 0}) := by
  have h1 (h : L'.cut = L.cut) : Nonempty ({x // L.cut x ≤ 0} ≃ₜ {x // L'.cut x ≤ 0}) :=
    ⟨Homeomorph.subtype (Homeomorph.refl M) fun x => by rw [h]; rfl⟩
  rcases h with h | h | h | h | h | h | h | h
  · obtain ⟨ψ, -, h, -⟩ := h
    exact ⟨(ψ 1).toHomeomorph.subtype fun x => (h x).symm⟩
  · exact h1 h.1
  · exact h1 h.1
  · exact h1 (HandleMoveSanity.cut_eq_and_numTubes_eq h).1
  · exact absurd (HandleMoveSanity.numTubes_eq_of_isBirthOneTwo h) (by omega)
  · exact absurd (HandleMoveSanity.numTubes_eq_of_isBirthOneTwo h) (by omega)
  · exact absurd (HandleMoveSanity.numTubes_eq_of_isBirthTwoThree h) (by omega)
  · exact absurd (HandleMoveSanity.numTubes_eq_of_isBirthTwoThree h) (by omega)

/-- Near every point of the level outside the solid tori a move adds a 1-handle and a 2-handle, and
another one removes them. -/
theorem exists_isMove_index_one (L : AttachingLink M) {x : M} (hx : L.cut x = 0)
    (hx' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ≠ x) :
    ∃ L', L.IsMove L' ∧ L'.IsMove L ∧ L'.numTubes = L.numTubes + 1 ∧ ∃ p, L'.cut p < 0 ∧
      IsCriticalPoint (𝓡 4) L'.cut p ∧ morseIndexB (𝓡 4) L'.cut p = 1 ∧
      ¬IsCriticalPoint (𝓡 4) L.cut p := by
  obtain ⟨L', h⟩ := L.exists_isBirthOneTwo hx hx'
  obtain ⟨p, q, ⟨h1, h2, h3⟩, -, h4, -, h5, -⟩ := h.exists_critical
  exact ⟨L', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    HandleMoveSanity.numTubes_eq_of_isBirthOneTwo h, p, h1, (h5 p).2 (Or.inl rfl), h3, h4⟩

/-- In the boundary of a ball the framing of a single 2-handle does not change as long as it stays
alone: isotopies and reflections keep it. -/
theorem framing_eq_of_isMove {L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))}
    (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1) (hL' : ∀ x, L'.cut x = 0 → ‖x‖ = 1)
    (hc : L.cut = Ball.emptyLink.cut) (hc' : L'.cut = Ball.emptyLink.cut) (hn : L.numTubes = 1)
    (hn' : L'.numTubes = 1) (h : L.IsMove L') (i : Fin L.numTubes) (i' : Fin L'.numTubes) :
    (Ball.framedLink hL').framing i' = (Ball.framedLink hL).framing i := by
  have hi (σ : Fin L.numTubes ≃ Fin L'.numTubes) : i' = σ i := by
    have := (σ i).2
    have := i'.2
    exact Fin.ext (by omega)
  rcases h with ⟨ψ, hψ, hb, σ, h⟩ | ⟨-, T, σ, hs, hT, h⟩ | ⟨-, σ, a, b, h⟩ | h | h | h | h | h
  · obtain rfl := hi σ
    rw [hc, hc'] at hb
    exact Ball.framing_eq_of_ambientIsotopy hψ hb fun t w hw => h i (x := (t, w)) hw
  · obtain rfl := hi σ
    exact Ball.framing_eq_of_isotopy (hs i) hT (fun t w hw => (h i).1 (x := (t, w)) hw)
      fun t w hw => (h i).2 (x := (t, w)) hw
  · obtain rfl := hi σ
    exact Ball.framing_eq_of_reflection fun t w hw => h i (x := (t, w)) hw
  · exact absurd (HandleMoveSanity.two_le_numTubes h) (by omega)
  · exact absurd (HandleMoveSanity.numTubes_eq_of_isBirthOneTwo h) (by omega)
  · exact absurd (HandleMoveSanity.numTubes_eq_of_isBirthOneTwo h) (by omega)
  · exact absurd (HandleMoveSanity.numTubes_eq_of_isBirthTwoThree h) (by omega)
  · exact absurd (HandleMoveSanity.numTubes_eq_of_isBirthTwoThree h) (by omega)

/-- A slide can change framings: one of two parallel unknots with the framing one in the boundary of
a ball gets the framing zero when it slides over the other one. -/
theorem exists_isMove_framing :
    ∃ (L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))) (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1)
      (hL' : ∀ x, L'.cut x = 0 → ‖x‖ = 1), L.IsMove L' ∧ L.cut = Ball.emptyLink.cut ∧
        L'.cut = Ball.emptyLink.cut ∧ L.numTubes = 2 ∧ L'.numTubes = 2 ∧
        (∀ i, (Ball.framedLink hL).framing i = 1) ∧ ∃ i, (Ball.framedLink hL').framing i = 0 := by
  let L : AttachingLink (EuclideanSpace ℝ (Fin 4)) := Ball.ofTube (Knot.SphereTube.tube 1)
  have hL : ∀ x, L.cut x = 0 → ‖x‖ = 1 := fun _ => Ball.norm_eq_one_of_ofTube _
  let k : Fin L.numTubes := (0 : Fin 1)
  have h : (Rings.withParallel L k).IsSlide (Rings.withSlidParallel L k) :=
    ⟨_, _, _, _, (Rings.withParallel_isRingSlide L k).isSlideAlong⟩
  exact ⟨Rings.withParallel L k, Rings.withSlidParallel L k, hL, hL,
    Or.inr (Or.inr (Or.inr (Or.inl h))), rfl, rfl, rfl, rfl, Rings.framing_withParallel_unknot 1, _,
    Rings.framing_withSlidParallel_zero hL k⟩

/-- The unknot with the framing `k` in the boundary of a ball can be added by a move if and only if
`k = 0`: then the 2-handle cancels a 3-handle. -/
theorem unknot_isMove_iff (k : ℤ) :
    Ball.emptyLink.IsMove (Ball.ofTube (Knot.SphereTube.tube k)) ↔ k = 0 := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (HandleMoveSanity.unknot_isBirthTwoThree_iff k)
  · have h1 (e : Fin 0 ≃ Fin 1) : False := (e.symm 0).elim0
    have h2 (e : Option (Fin 1) ≃ Fin 0) : False := (e none).elim0
    rcases h with ⟨-, -, -, σ, -⟩ | ⟨-, -, σ, -⟩ | ⟨-, σ, -⟩ | ⟨e, -⟩ | h | ⟨e, -⟩ | h | ⟨-, e, -⟩
    · exact (h1 σ).elim
    · exact (h1 σ).elim
    · exact (h1 σ).elim
    · exact (h1 e).elim
    · obtain ⟨p, q, -, -, h4, -, h5, -⟩ := h.exists_critical
      exact absurd ((h5 p).2 (Or.inl rfl)) h4
    · exact (h2 e).elim
    · exact h
    · exact (h2 e).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

end Published5.Cerf.MoveTests
