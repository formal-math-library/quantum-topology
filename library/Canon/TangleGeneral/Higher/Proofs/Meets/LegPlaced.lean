import Canon.TangleGeneral.Higher.Proofs.Birth.EndFactorMove
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.TailFits
import Canon.TangleGeneral.Higher.Proofs.Meets.LegTailNumbers

/-!
# The stages of the tail of a leg at a meet are placed over its zoomed walls

Over straight starts at the data the cubic at the start of the move of framings and that of the
chosen maps fit the zoomed walls out at the numbers of the tail, and the number serves the saddles
of the move and of both restarts.  So the raise of the weight, the restart and the move of framings
itself are placed over these walls, and the move has walls at all times there.

## Main definitions

* `TangleGeneral.Higher.legTailOut`: the zoomed walls out.

## Main results

* `TangleGeneral.Higher.walls_legTailOut`: **the move has walls at all times.**
* `TangleGeneral.Higher.isPlanePlaced_legTailOut_move`: **it is placed.**
* `TangleGeneral.Higher.isPlanePlaced_legTailOut_restart`,
  `isPlanePlaced_legTailOut_raised`: **so are the restart and the raise.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Path

variable {k n i l : ℕ} {ι : Type} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {a₀ : ι} {E E₀ : DualEnds k n i l}

/-- A number far enough for a restart is so for that with another factor at the start where the
ends have the same values at the parameters. -/
private theorem isFar_restartPath_withStartFactor (h : IsDualEnds R₀ a₀ E)
    {μ : (Fin (l + 1) → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ₀ : ∀ v, 0 < μ v)
    (h₀ : IsDualEnds R₀ a₀ E₀)
    {ν : (Fin (l + 1) → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν) (hν₀ : ∀ v, 0 < ν v)
    (hfix : ∀ s : ExtSimplex l,
      ((E.withStartFactor μ).withEndFactor ν).fixed s.1 = E₀.fixed s.1)
    {sc : (Fin (l + 1) → ℝ) → ℝ} {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}
    {P : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hsc : ContDiff ℝ ∞ sc) (hsc₀ : ∀ u, 0 < sc u) (he : ContDiff ℝ ∞ e)
    (he₀ : ∀ u b, 0 < e u b) (hP) (hsmall) (hP₀) (hsmall₀)
    {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
    (hPc : ∀ a b, Continuous fun s : ExtSimplex l ↦ P s.1 a b) (hPreads)
    {p : Fin (n + 1)} {sgn : ℝ} {W : AxisWindow (ExtSimplex l)} {t : ExtSimplex l} {N : ℝ}
    (hfar : IsFar p sgn (h₀.restartPath hsc hsc₀ he he₀ hP₀ hsmall₀ hax hn hPc hPreads) W t N) :
    IsFar p sgn
      ((h.withStartFactor hμ hμ₀).restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads)
      W t N :=
  (show (h.withStartFactor hμ hμ₀).restartPath hsc hsc₀ he he₀ hP hsmall hax hn hPc hPreads =
      h₀.restartPath hsc hsc₀ he he₀ hP₀ hsmall₀ hax hn hPc hPreads from
    (IsDualEnds.restartPath_comap h₀ hsc hsc₀ he he₀ hP₀ hsmall₀ hax hn hPc hPreads
      ((h.withStartFactor hμ hμ₀).withEndFactor hν hν₀) hsc hsc₀ he he₀ hP hsmall hPc hPreads
      (ContinuousMap.id _) fun s ↦ ⟨hfix s, rfl, rfl, rfl⟩).trans rfl).symm ▸ hfar

end Path

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {A : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a₀ : ι} (hA : A a₀ = 1)
  {hi : (p : ℕ) + 1 ≤ m + 1} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 1 + 1))}
  {Z : ((Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1))))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1))))).obj d)
  {b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k (m + 1))}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData (k := k) (n := m + 1) (Fin.last (k + m)) hi A p (r.app L z) (b z) (D z) (g z)
      (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    J ((Z : SSet).map f z) = fun a ↦ (J z a).spatial f.unop.toOrderHom)
  {ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hT : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsStraightStart p (Fin.last (k + m) : Fin (k + (m + 1)))
      (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z)
      ((legStarts hA r h hnat J hJ).frame z))
  (u : (Z : SSet) ⟶ (meetFrameSet p A : SSet.{0}))
  (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
  (hslot : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → slot E = slot E')
  (hslot' : ∀ {L L'} (f : L ⟶ L') (E : S.Data L), slot (S.comap f E) = slot E)
  (g₀ : NaturalFunction (Z : SSet))
  (M : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hM : ∀ {L} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (M z) ∧ ∀ v, 0 < M z v)
  (hMmap : ∀ {L L'} (f : L ⟶ L') (z : (Z : SSet).obj L) (s : ExtSimplex L'.unop.len),
    M ((Z : SSet).map f z) s.1 = M z (ExtSimplex.map f.unop.toOrderHom s).1)
  (hrange : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
      (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    LinearMap.range (startDir (smoothPoint (u.app L z) s).1).toLinearMap = LinearMap.range
      (zoomedPlane (F.weightedNormalSize (dataWeights (D z))) F.plane s.1).toLinearMap)
  (f₀ : NaturalFunction (Z : SSet))

/-- **The zoomed walls out at the numbers of the tail.** -/
abbrev legTailOut {L : SimplexCategoryᵒᵖ} (E : S.Data L) :
    ∀ a, IntSimplex (d.unop a).len L.unop.len :=
  let G := legTargets hA S r h hnat u slot hslot hslot'
  let T₀ := legStarts hA r h hnat J hJ
  G.zoomedOut (T₀.onData S) (G.tailRadius T₀ g₀) (Fin.last (k + m) : Fin (k + (m + 1)))
    (fun E ↦ legMoveAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ isSaddle_legMoveAt hA r h u M hM hrange _) (fun e ↦ by rw [e])
    (fun f E ↦ by
      rw [S.toSimplex_comap]; exact legMoveAt_map hA r h hnat u M hM hMmap hrange f _)
    (legBeforeBound hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)
    (Nat.succ_pos m) rfl (by simp; omega) E
    ((T₀.frame (S.toSimplex E)).startPoint (Fin.last (k + m) : Fin (k + (m + 1))))

include hT in
/-- **The cubics at both ends fit the zoomed walls in one gap.** -/
theorem exists_fits_legTailOut {L : SimplexCategoryᵒᵖ} (E : S.Data L) (t : ExtSimplex L.unop.len) :
    let G := legTargets hA S r h hnat u slot hslot hslot'
    let T₀ := legStarts hA r h hnat J hJ
    let c := (T₀.frame (S.toSimplex E)).startPoint (k := k) (n := m + 1)
      (Fin.last (k + m) : Fin (k + (m + 1)))
    let N := legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M (S.toSimplex E)
    ∃ g₁ g₂, G.FitsZoomedWalls (T₀.onData S) (G.tailRadius T₀ g₀)
        (Fin.last (k + m) : Fin (k + (m + 1))) E c t g₁ g₂ (fun Y ↦ N.startProfile (Y, t.1)) ∧
      G.FitsZoomedWalls (T₀.onData S) (G.tailRadius T₀ g₀)
        (Fin.last (k + m) : Fin (k + (m + 1))) E c t g₁ g₂ fun Y ↦ N.endProfile (Y, t.1) := by
  intro G T₀ c N
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1) := by simp; omega
  have hF := (h (S.toSimplex E)).isStraightFrame hn
  have hnormal : ∀ Y, ((T₀.frame (S.toSimplex E)).model
      (G.shift E t.1 (Fin.last (k + m) : Fin (k + (m + 1))).castSucc +
        G.size E t.1 (Fin.last (k + m) : Fin (k + (m + 1))).castSucc * Y, t.1) -
          G.shift E t.1 (Fin.last (k + (m + 1)))) / G.size E t.1 (Fin.last (k + (m + 1))) =
      pairProfile 0 (Y / halfWeightFactor (dataWeights (D (S.toSimplex E)) t.1)
        (Fin.last (k + m) : Fin (k + (m + 1))).castSucc) :=
    StraightFrame.model_normalising ((h (S.toSimplex E)).endAxis_ne_zero hn hax hA)
      (fun v : Fin (L.unop.len + 1) → ℝ ↦ ((h (S.toSimplex E)).endNumbers_spec hn v).1)
      (fun v : Fin (L.unop.len + 1) → ℝ ↦ ((h (S.toSimplex E)).endNumbers_spec hn v).2) t.1
  have hwidth : 4 * axisEntry (meetValue ⟨a₀, hA⟩ (u.app L (S.toSimplex E)) t.1) ≤
      G.width.value (S.toSimplex E) t := by
    rw [meetValue_eq]
    exact (meetWidth_value _ (fun E ↦ u.app _ (S.toSimplex E)) (fun e ↦ by rw [e])
      (fun f E ↦ (congrArg (fun z ↦ u.app _ z) (S.toSimplex_comap f E)).trans
        (ConcreteCategory.congr_hom (u.naturality f) _)) E t).ge
  obtain ⟨g₁, g₂, h₁, h₂⟩ := G.exists_fitsZoomedWalls_cubics T₀ g₀ hax (Nat.succ_pos m) (p := p)
    rfl E (hT (S.toSimplex E)) (t := t)
    (a := halfWeightFactor (dataWeights (D (S.toSimplex E)) t.1)
      (Fin.last (k + m) : Fin (k + (m + 1))).castSucc)
    (e := axisEntry (meetValue ⟨a₀, hA⟩ (u.app L (S.toSimplex E)) t.1))
    ⟨((h (S.toSimplex E)).endNumbers_spec hn t.1).1, by
      simp [G, T₀, legInTargets, meetInTargets, StraightFrame.normalisingShift, normalShift,
        StraightStarts.ofFrameData], by
      simp [G, T₀, legInTargets, meetInTargets, StraightFrame.weightedNormalSize, normalSize,
        StraightStarts.ofFrameData]⟩
    (by simp [halfWeightFactor, Real.exp_pos])
    (exists_isRowPositive_meetValue _ _ t.1).choose_spec.axisEntry_pos
    hnormal hwidth
  refine ⟨g₁, g₂, h₁, ?_⟩
  simpa only [N, legEndsAt, legMeetEnds, legDualEnds, StraightFrame.normalisedEnds,
    legEndProfile_eq] using h₂

include hT in
/-- **The move to the chosen maps has walls at all times.** -/
theorem walls_legTailOut {L : SimplexCategoryᵒᵖ} (E : S.Data L) (t : ExtSimplex L.unop.len)
    (τ : I) :
    let c := ((legStarts hA r h hnat J hJ).frame (S.toSimplex E)).startPoint (k := k) (n := m + 1)
      (Fin.last (k + m) : Fin (k + (m + 1)))
    let W := legTailOut hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀ E
    ∃ B, IsWalled p (fun a ↦ sideOf (c a) (J (S.toSimplex E) a)) B
        ((legMoveAt hA r h u M hM hrange (S.toSimplex E)).member (t, τ)
          (fun a j ↦ (W a).a j t) fun a j ↦ (W a).b j t) ∧
      IsWalledFold (fun a ↦ sideOf (c a) (J (S.toSimplex E) a))
        ((legMoveAt hA r h u M hM hrange (S.toSimplex E)).member (t, τ)
          (fun a j ↦ (W a).a j t) fun a j ↦ (W a).b j t) := by
  intro c W
  obtain ⟨g₁, g₂, h₁, h₂⟩ :=
    exists_fits_legTailOut hA S r h hnat J hJ hT u slot hslot hslot' g₀ M E t
  obtain ⟨hfar, -⟩ :=
    legTailNumber_spec hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀ E t
  have hdesc : ∀ {ρ : ℝ}, 0 < ρ → ∃ Y, deriv (fun Y ↦ pairProfile 0 (Y / ρ)) Y < 0 := fun hρ ↦
    ⟨0, by
      simp only [div_eq_inv_mul]
      rw [deriv_comp_mul_left, smul_eq_mul,
        (CobordismLow.Sites.hasDerivAt_pairProfile 0 _).deriv]
      nlinarith [inv_pos.2 hρ]⟩
  refine (legTargets hA S r h hnat u slot hslot hslot').walls_zoomedOut_dual
    ((legStarts hA r h hnat J hJ).onData S)
    ((legTargets hA S r h hnat u slot hslot hslot').tailRadius (legStarts hA r h hnat J hJ) g₀)
    (Fin.last (k + m) : Fin (k + (m + 1)))
    (fun E ↦ legMoveAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ isSaddle_legMoveAt hA r h u M hM hrange _) (fun e ↦ by rw [e])
    (fun f E ↦ by
      rw [S.toSimplex_comap]; exact legMoveAt_map hA r h hnat u M hM hMmap hrange f _)
    (legBeforeBound hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)
    (Nat.succ_pos m) rfl (by simp; omega) E c
    ((h (S.toSimplex E)).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L (S.toSimplex E))
      (hM (S.toSimplex E)).1 (hM (S.toSimplex E)).2 (hrange (S.toSimplex E)))
    (fun a b _ hb ↦ timedSelection_reads hA a b hb) ?_ ⟨?_, ?_⟩ h₁ h₂ τ
  · simpa only [legMoveAt, legRestartAt, legTailRadius, legTailNumber,
      StraightStarts.number_onData] using hfar
  · simpa only [legMeetEnds, legDualEnds, StraightFrame.normalisedEnds] using
      hdesc (ρ := halfWeightFactor (dataWeights (D (S.toSimplex E)) t.1)
        (Fin.last (k + m) : Fin (k + (m + 1))).castSucc)
        (by simp [halfWeightFactor, Real.exp_pos])
  · simpa only [legEndsAt, legMeetEnds, legDualEnds, StraightFrame.normalisedEnds,
      legEndProfile_eq] using
      hdesc (exists_isRowPositive_meetValue ⟨a₀, hA⟩ (u.app L (S.toSimplex E))
        t.1).choose_spec.axisEntry_pos

variable {R₀ : ι → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ}

include hT in
/-- **It is placed at all times.** -/
theorem isPlanePlaced_legTailOut_move
    (hR : R₀ = fun a ↦ (timedSelection hi : Matrix (Fin ((p : ℕ) + 1)) _ ℝ) * A a)
    {L : SimplexCategoryᵒᵖ} (E : S.Data L) (w : Fin (L.unop.len + 1) → ℝ) :
    let F := (legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M
      (S.toSimplex E)).timedFrame R₀ a₀ w
    IsPlanePlaced F.centre F.plane
      (F.timedHeight (Fin.last (k + m) : Fin (k + (m + 1))) fun _ ↦ 0)
      (legTailOut hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀ E) := by
  subst hR
  refine IsDualEnds.isPlanePlaced_of_walled ((h (S.toSimplex E)).isDualEnds_legMeetEnds ⟨a₀, hA⟩
      hA (hM _).1 (hM _).2 (hrange _)) (by simp; omega) (Nat.succ_pos m)
    (fun a c _ hc ↦ timedSelection_reads hA a c hc) (p := p) (DualEnds.contDiff_moveTime w)
    (fun s ↦ ?_) _ fun s ↦ ⟨_, walls_legTailOut hA S r h hnat J hJ hT u slot hslot hslot' g₀ M hM
      hMmap hrange f₀ E s _⟩
  obtain ⟨e₁, e₂⟩ := acrossScale_mem w s.1
  exact ⟨sub_nonneg.2 e₂, sub_le_self _ e₁⟩

include hT in
/-- **The restart is placed at all times.** -/
theorem isPlanePlaced_legTailOut_restart
    (hR : R₀ = fun a ↦ (timedSelection hi : Matrix (Fin ((p : ℕ) + 1)) _ ℝ) * A a)
    {L : SimplexCategoryᵒᵖ} (E : S.Data L) (w : Fin (L.unop.len + 1) → ℝ) :
    let z := S.toSimplex E
    let F := ((legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M z).fieldsAt (fun _ ↦ 0)
        R₀ a₀).restartFrame
      (inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
        (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)).scale
      fun v ↦ rowWeightFactor hi (dataWeights (D z) v)
    IsPlanePlaced F.centre F.plane (F.timedHeight (Fin.last (k + m) : Fin (k + (m + 1))) w)
      (legTailOut hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀ E) := by
  subst hR
  intro z F
  have hE := (h z).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L z) (hM z).1 (hM z).2
    (hrange z)
  have hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1) := by simp; omega
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  refine (legTargets hA S r h hnat u slot hslot hslot').isPlanePlaced_zoomedOut_restart
    ((legStarts hA r h hnat J hJ).onData S)
    ((legTargets hA S r h hnat u slot hslot hslot').tailRadius (legStarts hA r h hnat J hJ) g₀)
    (Fin.last (k + m) : Fin (k + (m + 1)))
    (fun E ↦ legMoveAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ isSaddle_legMoveAt hA r h u M hM hrange _) (fun e ↦ by rw [e])
    (fun f E ↦ by
      rw [S.toSimplex_comap]; exact legMoveAt_map hA r h hnat u M hM hMmap hrange f _)
    (legBeforeBound hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)
    (Nat.succ_pos m) rfl (by simp; omega) E _ hE ((h z).isStraightFrame hn).contDiff_scale
    ((h z).isStraightFrame hn).scale_pos
    (contDiff_pi.2 fun _ ↦ ((contDiff_pi.1 (h z).contDiff_dataWeights _).div_const 2).exp)
    (fun _ _ ↦ Real.exp_pos _) ((h z).legStartProjection_spec hn _ _ _ _ _ _)
    ((h z).scale_le_legStartScale hn _ _ _ _ _ _) ((h z).continuous_legStartProjection hn hax hA)
    (fun s a c _ hc ↦ (h z).legStartProjection_reads hn hA s a c hc) (fun s ↦ ?_) (fun s ↦ ?_) w
  · obtain ⟨g₁, g₂, h₁, -⟩ :=
      exists_fits_legTailOut hA S r h hnat J hJ hT u slot hslot hslot' g₀ M E s
    exact ⟨g₁, g₂, h₁⟩
  · have hfar := (legTailNumber_spec hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap
      hrange f₀ E s).2.1
    simp only [legRestartAt, legTailRadius, legTailNumber, IsFrameData.legRestartPath] at hfar
    simp only [StraightStarts.number_onData]
    exact hfar

include hT in
/-- **So is the raise** from a weight which is that of the zoomed end over the simplex. -/
theorem isPlanePlaced_legTailOut_raised
    (hR : R₀ = fun a ↦ (timedSelection hi : Matrix (Fin ((p : ℕ) + 1)) _ ℝ) * A a)
    {L : SimplexCategoryᵒᵖ} (E : S.Data L) {μ₀ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hμ₀ : ContDiff ℝ ∞ μ₀) (hμ₀' : ∀ v, 0 < μ₀ v)
    (hμ : ∀ s : ExtSimplex L.unop.len, μ₀ s.1 =
      legZoomedWeight (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r (S.toSimplex E) s.1)
    (hle : ∀ s : ExtSimplex L.unop.len, μ₀ s.1 ≤ M (S.toSimplex E) s.1)
    (w : Fin (L.unop.len + 1) → ℝ) :
    let z := S.toSimplex E
    let N := legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M z
    let F := (N.fieldsAt (fun _ ↦ 0) R₀ a₀).weightedFrame
      (inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
        (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)).scale
      (fun v ↦ rowWeightFactor hi (dataWeights (D z) v)) μ₀
    IsPlanePlaced F.centre F.plane
      ((F.raised (M z)).timedHeight (Fin.last (k + m) : Fin (k + (m + 1))) w)
      (legTailOut hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀ E) := by
  subst hR
  intro z N F
  have hE := (h z).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L z) (hM z).1 (hM z).2
    (hrange z)
  have hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1) := by simp; omega
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  refine (legTargets hA S r h hnat u slot hslot hslot').isPlanePlaced_zoomedOut_raised
    ((legStarts hA r h hnat J hJ).onData S)
    ((legTargets hA S r h hnat u slot hslot hslot').tailRadius (legStarts hA r h hnat J hJ) g₀)
    (Fin.last (k + m) : Fin (k + (m + 1)))
    (fun E ↦ legMoveAt hA r h u M hM hrange (S.toSimplex E))
    (fun E ↦ isSaddle_legMoveAt hA r h u M hM hrange _) (fun e ↦ by rw [e])
    (fun f E ↦ by
      rw [S.toSimplex_comap]; exact legMoveAt_map hA r h hnat u M hM hMmap hrange f _)
    (legBeforeBound hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)
    (Nat.succ_pos m) rfl (by simp; omega) E _ hE ((h z).isStraightFrame hn).contDiff_scale
    ((h z).isStraightFrame hn).scale_pos
    (contDiff_pi.2 fun _ ↦ ((contDiff_pi.1 (h z).contDiff_dataWeights _).div_const 2).exp)
    (fun _ _ ↦ Real.exp_pos _) ((h z).legStartProjection_spec hn _ _ _ _ _ _)
    ((h z).scale_le_legStartScale hn _ _ _ _ _ _) ((h z).continuous_legStartProjection hn hax hA)
    (fun s a c _ hc ↦ (h z).legStartProjection_reads hn hA s a c hc) (fun s ↦ ?_) hμ₀ hμ₀'
    (hM z).1 (hM z).2 hle (fun s ↦ ?_) w
  · obtain ⟨g₁, g₂, h₁, -⟩ :=
      exists_fits_legTailOut hA S r h hnat J hJ hT u slot hslot hslot' g₀ M E s
    exact ⟨g₁, g₂, h₁⟩
  · have hfar := (legTailNumber_spec hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap
      hrange f₀ E s).2.2.1
    simp only [legTailRadius, legTailNumber] at hfar
    simp only [StraightStarts.number_onData]
    obtain ⟨N₁, hN₁, hN₂⟩ := hfar
    refine ⟨N₁, isFar_restartPath_withStartFactor hE hμ₀ hμ₀'
      ((h z).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L z)
        (contDiff_legZoomedWeight hA r h z).1 (contDiff_legZoomedWeight hA r h z).2 (hrange z))
      (contDiff_legZoomedWeight hA r h z).1 (contDiff_legZoomedWeight hA r h z).2
      (fun s ↦ ?_) _ _ _ _ _ _ _ _ _ _ _ _ hN₁, hN₂⟩
    simp only [DualEnds.fixed, DualEnds.withStartFactor, DualEnds.withEndFactor, legMeetEnds,
      legDualEnds, StraightFrame.normalisedEnds, z, hμ]

end TangleGeneral.Higher

end
