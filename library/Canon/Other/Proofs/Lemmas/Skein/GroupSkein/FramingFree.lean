import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingWinding
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.InteriorPush
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.PositiveNormal

/-!
# The class of a link up to powers of `-A³` forgets the framing

If one more turn at an interior point always multiplies the class by a power of `-A³`, then up to
these powers the class only depends on the curves: framings of one component differ by finitely
many turns, a component may be pushed to reach the interior, and components may be treated one
after another.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- One more turn of any framing at an interior point scales the class by a power of `-A³`. -/
def TurnScalesClass (o : ManifoldOrientation I M) (R : Type*) [CommRing R] (A : Rˣ) : Prop :=
  ∀ (L : FramedLink I M) (i : Fin L.numComponents) (u : ℝ → TangentBundle I M)
    (hu : IsNormalField L i u) (t₀ : ℝ), I.IsInteriorPoint (L.curve i t₀) →
    ∀ n : ℤ, ∃ (θ θ' : ℝ → ℝ) (hθ : IsAngle θ n) (hθ' : IsAngle θ' (n + 1)),
      IsFramingMultiple o R A (SkeinModule.mk o R A (rotatedLink hu hθ))
        (SkeinModule.mk o R A (rotatedLink hu hθ'))

variable {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ} {L : FramedLink I M}
  {i : Fin L.numComponents}

/-- The framing of one component only matters up to a power of `-A³`. -/
lemma mk_update_of_turnScalesClass [T2Space M] (hE : finrank ℝ E = 3)
    (hone : TurnScalesClass o R A) {g : ℝ → TangentBundle I M}
    (h : IsFramedLinkBand (update L.band i g)) (hproj : ∀ t, (g t).proj = (L.band i t).proj) :
    IsFramingMultiple o R A (SkeinModule.mk o R A (⟨_, _, h⟩ : FramedLink I M))
      (SkeinModule.mk o R A L) := by
  classical
  obtain ⟨b, g', hb, hg', hLb, hgg', hproj', hint⟩ := exists_push_interior L i h hproj
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hgg', SkeinModule.mk_eq_mk_of_isIsotopic hLb]
  clear hgg' hLb h hproj g
  let K : FramedLink I M := ⟨_, _, hb⟩
  have hKi : K.band i = b := update_self i b L.band
  obtain ⟨u, hu, hup, huproj, hpos⟩ := exists_positive_normal hE o (K.isFramedLinkBand.smooth i)
    (K.isFramedLinkBand.periodic i) (K.isFramedLinkBand.independent i)
  have huK : IsNormalField K i u := ⟨hu, hup, huproj, fun t => by
    obtain ⟨f, -, -, hf⟩ := hpos t
    refine (linearIndependent_triple_iff hE).1 (Decidable.by_contra fun hdep => hf.ne' ?_)
    exact f.map_linearDependent _ hdep⟩
  have hint' : I.IsInteriorPoint (K.curve i 0) := by
    simpa [FramedLink.curve, hKi] using hint
  have hg'' : IsFramedLinkBand (update K.band i g') := by
    simpa [K, update_idem] using hg'
  refine IsFramingMultiple.trans (.of_eq ?_) (mk_update_isFramingMultiple hE huK
    (hone K i u huK 0 hint') hg'' fun t => by simpa [hKi] using hproj' t)
  refine SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => ?_)
  simp [K, update_idem]

/-- If a turn scales the class by a power of `-A³`, links with the same curves have classes that
differ by such a power. -/
theorem mk_isFramingMultiple_of_turn [T2Space M] (hE : finrank ℝ E = 3)
    (hone : TurnScalesClass o R A) (L L' : FramedLink I M)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h : ∀ j t, L'.curve (e j) t = L.curve j t) :
    IsFramingMultiple o R A (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') := by
  classical
  let f : ℕ → Fin L.numComponents → ℝ → TangentBundle I M := fun k j =>
    if (j : ℕ) < k then L'.band (e j) else L.band j
  have hcase : ∀ k j, f k j = L'.band (e j) ∨ f k j = L.band j := fun k j => by
    by_cases hj : (j : ℕ) < k
    · exact .inl (if_pos hj)
    · exact .inr (if_neg hj)
  have hproj : ∀ k j t, (f k j t).proj = L.curve j t := fun k j t => by
    rcases hcase k j with hf | hf <;> rw [congrFun hf t]
    · exact h j t
    · rfl
  have hf : ∀ k, IsFramedLinkBand (f k) := fun k => by
    refine ⟨fun j => ?_, fun j => ?_, fun j l s t hst => ?_, fun j t => ?_⟩
    · rcases hcase k j with hc | hc <;> rw [hc]
      exacts [L'.isFramedLinkBand.smooth _, L.isFramedLinkBand.smooth _]
    · rcases hcase k j with hc | hc <;> rw [hc]
      exacts [L'.isFramedLinkBand.periodic _, L.isFramedLinkBand.periodic _]
    · exact L.isFramedLinkBand.injective j l s t (by rw [hproj, hproj] at hst; exact hst)
    · rcases hcase k j with hc | hc <;> rw [hc]
      exacts [L'.isFramedLinkBand.independent _ t, L.isFramedLinkBand.independent j t]
  have hstep : ∀ k, IsFramingMultiple o R A (SkeinModule.mk o R A (⟨_, _, hf k⟩ : FramedLink I M))
      (SkeinModule.mk o R A (⟨_, _, hf (k + 1)⟩ : FramedLink I M)) := fun k => by
    by_cases hk : k < L.numComponents
    · have e1 : f (k + 1) = update (f k) ⟨k, hk⟩ (L'.band (e ⟨k, hk⟩)) := funext fun j => by
        rcases eq_or_ne j ⟨k, hk⟩ with hj | hj
        · simp [f, hj]
        · rw [update_of_ne hj]
          have : (j : ℕ) ≠ k := fun he => hj (Fin.ext he)
          simp only [f]
          split_ifs <;> first | rfl | omega
      have h1 : IsFramedLinkBand (update (f k) ⟨k, hk⟩ (L'.band (e ⟨k, hk⟩))) := e1 ▸ hf (k + 1)
      refine (mk_update_of_turnScalesClass (o := o) (R := R) (A := A)
        (L := (⟨_, _, hf k⟩ : FramedLink I M)) (i := ⟨k, hk⟩) hE hone h1
        fun t => (h _ t).trans (hproj k ⟨k, hk⟩ t).symm).symm.trans (.of_eq ?_)
      exact SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => congrFun e1 j)
    · refine .of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => ?_))
      have : (j : ℕ) < L.numComponents := j.isLt
      simp only [f, Equiv.refl_apply]
      split_ifs <;> first | rfl | omega
  have key : ∀ k, IsFramingMultiple o R A (SkeinModule.mk o R A (⟨_, _, hf 0⟩ : FramedLink I M))
      (SkeinModule.mk o R A (⟨_, _, hf k⟩ : FramedLink I M)) := fun k => by
    induction k with
    | zero => exact .of_eq rfl
    | succ k ih => exact ih.trans (hstep k)
  have e0 : SkeinModule.mk o R A L = SkeinModule.mk o R A (⟨_, _, hf 0⟩ : FramedLink I M) :=
    SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => by simp [f])
  rw [e0]
  refine (key L.numComponents).trans (.of_eq ?_)
  exact SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_band_eq e fun j => by simp [f, j.isLt])

end Canon.Skein
