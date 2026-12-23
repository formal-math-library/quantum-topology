import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.UnorientedSmoothing
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.ColouredValue
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Flattened

/-!
# Flat smoothings of coloured vertical links

A coloured link runs in the model of a crossing over a square whose points have the colour of the
unoriented components. At every small scale both smoothings there have flat vertical links that
keep the other components and whose values are those of the coloured smoothings of the code.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

variable {κ : Type} {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  {χ : E3 → κ} {k₀ : κ} {G : (L : FramedLink (𝓡 3) E3) → (Fin L.numComponents → κ) → W}
  {g : (D : LinkDiagram) → D.Colouring κ → W} {t : Rˣ} {a a' d : R} {L : Link} {ε : ℝ}

variable (G χ k₀) in
/-- Some coloured link with the flat model of sign `σ` at scale `ρ` and the points of `L`
elsewhere keeps the components of `L` of other colours than `k₀`, and the value of its vertical
link has the property `P`. -/
def HasFlatValue (ε ρ σ : ℝ) (L : Link) (P : W → Prop) : Prop :=
  ∃ (N : Link) (hN : ∀ i u, deriv (N.shadow i) u ≠ 0) (hε : ε ≠ 0),
    IsFlatSmoothing ε ρ σ {x | ∃ i u, L.curve i u = x} N ∧ N.IsColouredBy χ ∧
      L.KeepsColours N χ k₀ ∧ P (G (verticalLink N hN hε) fun i => χ (N.curve i 0))

omit [AddCommGroup W] in
/-- A flat smoothing of a copy of `L` with some components of colour `k₀` reversed is one of
`L`. -/
lemma HasFlatValue.of_reverseComponents {ρ σ : ℝ} {P : W → Prop}
    {r : Fin L.numComponents → Bool} (hL : L.IsColouredBy χ)
    (hr : ∀ i, r i = true → χ (L.curve i 0) = k₀)
    (h : HasFlatValue χ k₀ G ε ρ σ (L.reverseComponents r) P) :
    HasFlatValue χ k₀ G ε ρ σ L P := by
  obtain ⟨N, hN, hε, hflat, hNc, hk, hP⟩ := h
  refine ⟨N, hN, hε, ?_, hNc, (L.keepsColours_reverseComponents χ hr).trans
    (fun i u => ?_) hk, hP⟩
  · have hZ : {x | ∃ i u, (L.reverseComponents r).curve i u = x} =
        {x | ∃ i u, L.curve i u = x} := Set.ext fun x => by
      simpa using Set.ext_iff.1 (iUnion_range_reverseComponents L r) x
    exact hZ ▸ hflat
  · show χ (if r i then L.curve i (-u) else L.curve i u) =
      χ (if r i then L.curve i (-0) else L.curve i 0)
    split_ifs <;> simp [hL i (-u), hL i u]

/-- Replacing the square at a crossing by corners in the shape of a model gives, at every small
scale, a flat smoothing with the value of the coloured code. -/
theorem eventually_hasFlatValue (hV : IsDiagrammaticValue k₀ G g t a a' d) (hg : L.IsGeneric)
    (hε : 0 < ε) (hL : IsCrossingOverSquare L ε) (hu : HasUnitSpeed L)
    (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀)
    {p : Bool → Fin L.numComponents × ℝ} {k : Bool} (h₀ : ∀ b, L.shadow (p b).1 (p b).2 = 0)
    (hlt : L.curve (p (!k)).1 (p (!k)).2 2 < L.curve (p k).1 (p k).2 2)
    {positive : Bool} (hsign : positive = true ↔ 0 < Link.planeCross
      (deriv (L.shadow (p k).1) (p k).2) (deriv (L.shadow (p (!k)).1) (p (!k)).2))
    {τ : ℝ} (hτ : τ ^ 2 = 1) (γ : Link.CornerData L p → Bool → ℝ → E3)
    (hγ : ∀ (δ : ℝ) (e : Bool → ℝ × ℝ) (c : ℝ) (K : Link.CornerData L p),
      IsAxisCrossing L p δ e c → K.radius ≤ δ → K.profile = modelProfile K.radius →
      ∀ z : ℝ × ℝ, (∃ b x, |x| ≤ K.radius ∧ (γ K b x 0, γ K b x 1) = z) ↔
        |z.1| ≤ K.radius ∧ |z.2| ≤ K.radius ∧
          modelPoint (z.1 / K.radius) (z.2 / K.radius) 0 ∈ smoothingModel (τ * c))
    {P : W → Prop} (hex : ∀ K : Link.CornerData L p,
      (∀ b x, |x| ≤ K.radius → χ (γ K b x) = k₀) →
        ∃ (L' : Link) (E : LinkDiagram) (inst : E.Colouring κ),
          E.IsColouredProjection L' (fun i => χ (L'.curve i 0)) ∧ L'.IsColouredBy χ ∧
          L.KeepsColours L' χ k₀ ∧ K.IsSquareReplacement L' (γ K) ∧ P (g E inst)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      HasFlatValue χ k₀ G ε ρ (τ * if positive then 1 else -1) L P := by
  obtain ⟨δ, e, c, hδ, hax, hc⟩ := exists_isAxisCrossing hε hL hu h₀ hlt
  have hne : ¬SameParam (p true) (p false) := fun h => by
    have e' := L.curve_eq_of_sameParam h
    cases k <;> simp [e'] at hlt
  have hc' : c = if positive then 1 else -1 := by
    rw [← hc] at hsign
    rcases sq_eq_one_iff.1 hax.sq_kappa with rfl | rfl
    · rw [if_pos (hsign.2 one_pos)]
    · rw [if_neg fun h => absurd (hsign.1 h) (by norm_num)]
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ δ ∧ ρ ≤ ε / 2 :=
    ((eventually_le_nhds hδ).and (eventually_le_nhds (half_pos hε))).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_exists_cornerData hg hne (by rw [h₀, h₀]), hsmall]
    with ρ ⟨K, hKr, hKp⟩ ⟨hρδ, hρε⟩
  subst hKr
  have hcorner : ∀ b x, |x| ≤ K.radius → χ (γ K b x) = k₀ := fun b x hx => by
    obtain ⟨h1, h2, -⟩ :=
      (hγ δ e c K hax hρδ hKp (γ K b x 0, γ K b x 1)).1 ⟨b, x, hx, rfl⟩
    simp only at h1 h2
    exact hχ _ (by linarith) (by linarith)
  obtain ⟨L', E, inst, hE, hL'c, hk, hR, hP⟩ := hex K hcorner
  have hσ : (τ * c) ^ 2 = 1 := by rw [mul_pow, hτ, hax.sq_kappa, one_mul]
  obtain ⟨N, hN, e', hstep, hkeep, hflat⟩ :=
    exists_flattened hE.1.1 hε hL hρε (hax.square_eq K hρδ) hR hσ (hγ δ e c K hax hρδ hKp) hχ
  obtain ⟨hNc, hk'⟩ := keepsColours_of_curve_eq hL'c e' hkeep
  refine ⟨N, hN, hε.ne', hc' ▸ hflat, hNc, hk.trans hL'c hk', ?_⟩
  rw [← hV.step hstep]
  exact Eq.subst (motive := P) (hV.code (inst := inst) hE.1.1.immersed hε.ne' hE).symm hP

/-- At every small scale both smoothings of the crossing over the origin have flat links whose
values are those of coloured smoothings of the coloured code. -/
theorem eventually_hasFlatValue_smooth (hV : IsDiagrammaticValue k₀ G g t a a' d)
    (hg : L.IsGeneric) (hε : 0 < ε) (hL : IsCrossingOverSquare L ε) (hu : HasUnitSpeed L)
    (hLc : L.IsColouredBy χ) (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀) :
    ∃ (D : LinkDiagram) (_ : D.Colouring κ) (c : Fin D.numCrossings),
      D.IsColouredProjection L (fun i => χ (L.curve i 0)) ∧ (∀ s, D.colour (c, s) = k₀) ∧
      ∀ b : Bool, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        HasFlatValue χ k₀ G ε ρ (if b then -1 else 1) L fun w =>
          ∃ (E : LinkDiagram) (inst' : E.Colouring κ) (e : {x // x ≠ c} ≃ Fin E.numCrossings)
            (r : Fin D.numCrossings × Bool → Bool),
            LinkDiagram.IsBypassCode D E k₀ c b e r ∧ w = g E inst' := by
  obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
  obtain ⟨P, hP, hv, hfree, hs⟩ := hD.exists_crossingList
  obtain ⟨inst, hDc, hcol, hcirc⟩ :=
    hD.exists_colouring_of_crossingList (fun i => χ (L.curve i 0)) hP hv hfree hs
  -- the two points over the origin
  have hb : 0 < ε * bend 0 := mul_pos hε (bend_pos (by norm_num))
  have h3 : |(0 : ℝ)| < 3 * ε := by rw [abs_zero]; positivity
  obtain ⟨i, s, htop⟩ := (hL (modelPoint 0 0 (ε * bend 0)) (by simpa using h3)
    (by simpa using h3)).2 (.inl ⟨by simp, by simp [hε.ne']⟩)
  obtain ⟨j, u, hbot⟩ := (hL 0 (by simpa using h3) (by simpa using h3)).2
    (.inr ⟨by simp, by simp⟩)
  have hsh : L.shadow i s = L.shadow j u ∧ L.shadow i s = 0 := by
    constructor <;> simp [Link.shadow, htop, hbot]
  obtain ⟨c, hc₁, hc₂⟩ := hP.exists_of_meet (i, s) (j, u) hsh.1
    (by simp only [htop, hbot, modelPoint_two, PiLp.zero_apply]; exact hb)
  have h₀ : ∀ b, L.shadow (P (c, b)).1 (P (c, b)).2 = 0 := by
    rintro (_ | _)
    · rw [← L.shadow_eq_of_sameParam hc₂]; exact hsh.1.symm.trans hsh.2
    · rw [← L.shadow_eq_of_sameParam hc₁]; exact hsh.2
  have hck : ∀ b, χ (L.curve (P (c, b)).1 0) = k₀ := fun b => by
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (h₀ b)
    simp only [Link.shadow, Prod.fst_zero, Prod.snd_zero] at e0 e1
    rw [← hLc _ (P (c, b)).2]
    exact hχ _ (by rw [e0, abs_zero]; positivity) (by rw [e1, abs_zero]; positivity)
  refine ⟨D, inst, c, hDc, fun s => (hcol _).trans (hck _), fun b => ?_⟩
  set pos := D.isPositive c with hpos
  rcases eq_or_ne b (!pos) with rfl | hb'
  · -- the smoothing that follows the orientation
    obtain ⟨Q, hQ, hQP⟩ := LinkDiagram.exists_isVisitList (e := Equiv.refl _) hg hP hv hfree hs
    have htrue : SameParam (Q (c, !pos)) (P (c, true)) := by
      simpa [pos] using hQP c (!pos)
    have hfalse : SameParam (Q (c, pos)) (P (c, false)) := by simpa [pos] using hQP c pos
    have h₀' : ∀ b, L.shadow (Q (c, b)).1 (Q (c, b)).2 = 0 := fun b => by
      rw [← L.shadow_eq_of_sameParam (hQP c b)]
      exact h₀ _
    have := eventually_hasFlatValue hV hg hε hL hu hχ (p := fun b => Q (c, b)) (k := !pos)
      h₀'
      (by
        rw [Bool.not_not, ← L.curve_eq_of_sameParam hfalse, ← L.curve_eq_of_sameParam htrue]
        exact hP.height_lt c)
      (positive := pos) (by
        rw [Bool.not_not, ← L.deriv_shadow_eq_of_sameParam htrue,
          ← L.deriv_shadow_eq_of_sameParam hfalse]
        exact hs c)
      (one_pow 2) (fun K => K.corner)
      (fun δ e κ K h hKδ hKp z => by simpa using h.corner_shadow_iff K hKδ hKp z)
      (P := fun w => ∃ (E : LinkDiagram) (inst' : E.Colouring κ)
        (e : {x // x ≠ c} ≃ Fin E.numCrossings) (r : Fin D.numCrossings × Bool → Bool),
        LinkDiagram.IsBypassCode D E k₀ c (!pos) e r ∧ w = g E inst') fun K hK => by
        obtain ⟨M, hM, hLM, -, hR, inst', hE, hB⟩ :=
          LinkDiagram.exists_isBypassCode_corner c hLc hcol hcirc hck hg hQ hQP K hK
        exact ⟨M, _, inst', hE, hM, hLM, hR, _, inst', _, _, hB, rfl⟩
    cases hp : pos <;> simpa [hp] using this
  obtain rfl : b = pos := by revert hb'; cases b <;> cases pos <;> simp
  by_cases hk : (P (c, true)).1 = (P (c, false)).1
  · -- a component turned
    have := eventually_hasFlatValue hV hg hε hL hu hχ (p := fun b => P (c, b)) (k := true) h₀
      (hP.height_lt c) (hs c) (τ := -1) (by norm_num) (fun K => K.turnCorner)
      (fun δ e κ K h hKδ hKp z => by simpa using h.turnCorner_shadow_iff K hKδ hKp z)
      (P := fun w => ∃ (E : LinkDiagram) (inst' : E.Colouring κ)
        (e : {x // x ≠ c} ≃ Fin E.numCrossings) (r : Fin D.numCrossings × Bool → Bool),
        LinkDiagram.IsBypassCode D E k₀ c pos e r ∧ w = g E inst') fun K hK => by
        obtain ⟨M, hM, hLM, -, hR, E, e, inst', hE, hB⟩ :=
          LinkDiagram.exists_isBypassCode_turned c hLc hcol hcirc hck hD hP hv hfree hs hk K hK
        exact ⟨M, E, inst', hE, hM, hLM, hR, E, inst', e, _, hB, rfl⟩
    cases hp : pos <;> simpa [pos, hp] using this
  -- one of the two components reversed
  set r : Fin L.numComponents → Bool := fun i => decide (i = (P (c, false)).1) with hr
  have hr₀ : ∀ i, r i = true → χ (L.curve i 0) = k₀ := fun i hi => by
    rw [of_decide_eq_true hi]
    exact hck false
  obtain ⟨D', E, e₂, hD', hEc, hv', hs', hfree', hsign, hedge⟩ :=
    hD.exists_reverseComponents_crossingList (e₁ := Equiv.refl _) hP hv hfree hs r
  have hflip : D'.isPositive (E c) = !pos := by
    rw [hsign, hr]
    simp [hk, pos]
  obtain ⟨Q, hQ, hQP⟩ := LinkDiagram.exists_isVisitList (D := D') hD'.1 (hP.reverseComponents r)
    (e := e₂) hv' (hfree'.symm.trans hfree) hs'
  have hQv : ∀ x o, SameParam (Q (E x, o))
      (Link.reverseParam r (P (x, xor o (D'.isPositive (E x))))) := fun x o => by
    simpa [hEc] using hQP (E x) o
  have hQ' : ∀ b, SameParam (Q (E c, b)) (Link.reverseParam r (P (c, xor b (!pos)))) := fun b => by
    simpa [hflip] using hQv c b
  have htrue : SameParam (Q (E c, pos)) (Link.reverseParam r (P (c, true))) := by
    simpa using hQ' pos
  have hfalse : SameParam (Q (E c, !pos)) (Link.reverseParam r (P (c, false))) := by
    simpa using hQ' (!pos)
  have hL' : IsCrossingOverSquare (L.reverseComponents r) ε := fun x h h' => by
    refine Iff.trans ?_ (hL x h h')
    simpa using Set.ext_iff.1 (iUnion_range_reverseComponents L r) x
  have := eventually_hasFlatValue hV hD'.1 hε hL' (hu.reverseComponents r) hχ
    (p := fun b => Q (E c, b)) (k := pos)
    (fun b => by
      rw [← Link.shadow_eq_of_sameParam _ (hQ' b), Link.shadow_reverseParam]
      exact h₀ _)
    (by
      rw [← Link.curve_eq_of_sameParam _ hfalse, ← Link.curve_eq_of_sameParam _ htrue,
        Link.curve_reverseParam, Link.curve_reverseParam]
      exact hP.height_lt c)
    (positive := !pos) (by
      have h := hs' (E c)
      rw [hflip, hEc] at h
      rw [← Link.deriv_shadow_eq_of_sameParam _ htrue, ← Link.deriv_shadow_eq_of_sameParam _ hfalse]
      exact h)
    (one_pow 2) (fun K => K.corner)
    (fun δ e κ K h hKδ hKp z => by simpa using h.corner_shadow_iff K hKδ hKp z)
    (P := fun w => ∃ (E : LinkDiagram) (inst' : E.Colouring κ)
      (e : {x // x ≠ c} ≃ Fin E.numCrossings) (r : Fin D.numCrossings × Bool → Bool),
      LinkDiagram.IsBypassCode D E k₀ c pos e r ∧ w = g E inst') fun K hK => by
      obtain ⟨M, hM, hLM, -, hR, e, inst', hE, hB⟩ := LinkDiagram.exists_isBypassCode_reversed c
        hLc hcol hcirc hck hr₀ hD'.1 hfree' hsign hedge hflip hQ hQv K hK
      have hrev : (L.reverseComponents r).KeepsColours L χ k₀ := fun i hi =>
        ⟨i, CircleReparam.id, fun u => by
          have hri : r i = false := Bool.eq_false_iff.2 fun h => hi (by
            show χ (if r i then L.curve i (-0) else L.curve i 0) = k₀
            simp [hr₀ i h])
          show L.curve i u = if r i then L.curve i (-u) else L.curve i u
          rw [hri]; rfl⟩
      exact ⟨M, _, inst', hE, hM, hrev.trans hLc hLM, hR, _, inst', e, _, hB, rfl⟩
  refine this.mono fun ρ hρ => HasFlatValue.of_reverseComponents hLc hr₀ ?_
  cases hp : pos <;> simpa [hp] using hρ

end Canon.Skein.SpaceBracket
