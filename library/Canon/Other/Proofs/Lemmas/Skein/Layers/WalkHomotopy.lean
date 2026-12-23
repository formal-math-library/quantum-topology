import Canon.Other.Proofs.Lemmas.Skein.Layers.BandStrip
import Canon.Other.Proofs.Lemmas.Skein.Layers.EdgeWalk
import Canon.Other.Proofs.Lemmas.Skein.Layers.WalkKnot

/-!
# The rest of the knot of a closed walk

Seen in the surface without a point beside the middle line of its first band, the projection of
the knot of a closed walk, from a place of the first strand beyond that point to one before it one
round later, is homotopic to the edges of the other steps between two short connecting paths.
-/

noncomputable section

open Set Function Canon.ChordCalculus
open scoped Manifold ContDiff
open Fin.NatCast

namespace Canon.Skein.BandModel.ClosedWalk

section Regroup

variable {X : Type*} [TopologicalSpace X] {a b c d x y z : X}

/-- Regrouping a chord, a strand and the rest. -/
private lemma homotopic_step {p : Path a b} {p₁ : Path a c} {p' : Path c b} {p₂ : Path c d}
    {p₃ : Path d b} {κ : Path a x} {κ₀ : Path x c} {α : Path x y} {κ₁ : Path d y} {δ : Path y z}
    {κ' : Path z b} {ε : Path x z} (hp : p.Homotopic (p₁.trans p'))
    (hp' : p'.Homotopic (p₂.trans p₃)) (h₁ : p₁.Homotopic (κ.trans κ₀))
    (h₂ : (κ₀.trans (p₂.trans κ₁)).Homotopic α) (h₃ : p₃.Homotopic (κ₁.trans (δ.trans κ')))
    (hε : ε.Homotopic (α.trans δ)) : p.Homotopic (κ.trans (ε.trans κ')) := by
  simp only [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans] at *
  rw [hp, hp', h₁, h₃, hε, ← h₂]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- Regrouping the two halves of the first strand with the rest. -/
private lemma homotopic_ends {p : Path a b} {p₁ : Path a c} {p' : Path c b} {p₂ : Path c d}
    {p₃ : Path d b} {κ : Path c x} {m : Path x y} {κ' : Path y d} {c₁ : Path a x} {c₂ : Path y b}
    (hp : p.Homotopic (p₁.trans p')) (hp' : p'.Homotopic (p₂.trans p₃))
    (hm : p₂.Homotopic (κ.trans (m.trans κ'))) (h₁ : (p₁.trans κ).Homotopic c₁)
    (h₂ : (κ'.trans p₃).Homotopic c₂) : p.Homotopic (c₁.trans (m.trans c₂)) := by
  simp only [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans] at *
  rw [hp, hp', hm, ← h₁, ← h₂]
  simp only [Path.Homotopic.Quotient.trans_assoc]

end Regroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} (w : ClosedWalk G) (above : Bool)
  (hG : IsBandGraph o G)
include hG

/-- Between the ends of a piece the projection of the loop of a walk is that piece. -/
lemma walkLoop_fst (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) / (2 * (w.size + 1) : ℕ)) (((j : ℝ) + 1) / (2 * (w.size + 1) : ℕ))) :
    (w.walkLoop I above t).proj.1 = (w.walkPiece I above ((⇑w.walkNext)^[j] (0, false))
      (t * (2 * (w.size + 1) : ℕ) - j)).proj.1 := by
  have hK : (0 : ℝ) < (2 * (w.size + 1) : ℕ) := by positivity
  have h1 := (div_le_iff₀ hK).1 ht.1
  have h2 := (le_div_iff₀ hK).1 ht.2
  rw [← w.walkLoop_eq (I := I) above hG j ⟨by linarith, by linarith⟩, add_sub_cancel,
    mul_div_cancel_right₀ _ hK.ne']

/-- A chord of a walk is continuous and lies in the square. -/
lemma chordCurve_walk (i : Fin (w.size + 1)) :
    Continuous (G.chordCurve (w.layout above) (w.exitPort above i)
        (mate (w.state above) (w.exitPort above i))) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, G.chordCurve (w.layout above) (w.exitPort above i)
        (mate (w.state above) (w.exitPort above i)) τ ∈ vertexSquare := by
  have hΛ := w.isAdmissible above hG.width_pos
  have hl := w.isState above
  exact ⟨((contDiff_curves (Λs := fun _ => w.layout above)
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const,
      fun _ => contDiff_const, contDiff_const⟩ (fun _ => hΛ) hl hG
    (w.exitPort_mem above i)).1.comp (contDiff_prodMk_right (0 : ℝ))).continuous,
    fun τ hτ => mem_vertexSquare_of_norm_lt (hΛ.norm_chordCurve_lt hl hG (w.exitPort_mem above i)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)⟩

/-- A strand of a walk is continuous, lies in the strip of its band at its place, and runs from
beyond the first end to beyond the last. -/
lemma strandCurve_walk (i : Fin (w.size + 1)) :
    Continuous (G.strandCurve (w.layout above) (w.state above) (w.exitPort above i).1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        G.strandCurve (w.layout above) (w.state above) (w.exitPort above i).1 τ ∈
          bandBox (G.length (w.step i).1) ∧
        G.strandCurve (w.layout above) (w.state above) (w.exitPort above i).1 τ ∈
          G.strip (w.step i).1) ∧
      G.strandCurve (w.layout above) (w.state above) (w.exitPort above i).1 0 0 ≤ 0 ∧
      G.length (w.step i).1 ≤
        G.strandCurve (w.layout above) (w.state above) (w.exitPort above i).1 1 0 := by
  have hΛ := w.isAdmissible above hG.width_pos
  have hl := w.isState above
  have hp := w.exitPort_mem above i
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hp
  refine ⟨((contDiff_curves (Λs := fun _ => w.layout above)
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const,
      fun _ => contDiff_const, contDiff_const⟩ (fun _ => hΛ) hl hG hp).2.comp
      (contDiff_prodMk_right (0 : ℝ))).continuous, fun τ hτ => ?_, ?_, ?_⟩
  · have hm : G.strandCurve (w.layout above) (w.state above) (w.exitPort above i).1 τ ∈
        bandBox (G.length (w.step i).1) :=
      hΛ.strandCurve_mem hl hG hp (τ := τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨hm, ⟨?_, ?_⟩, ?_⟩
    · linarith [hm.1]
    · linarith [hm.2.1]
    · simpa [BandData.strandCurve] using hΛ.pos_le _ hp
  · simp only [BandData.strandCurve]
    rw [pieceTime_start _ _ _ _ (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    simp
    linarith
  · simp only [BandData.strandCurve]
    rw [pieceTime_end _ _ _ _ (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
    simp
    simp only [exitPort] at c₂ b₂ ⊢
    linarith

variable {e : Fin G.numEdges} {q : ℝ} (hq : q ∈ Icc (1 / 8) (G.length e - 1 / 8))
  {c : ({G.sidePoint e q above}ᶜ : Set F)}
include hq

/-- The rest of a period from a chord on is homotopic to the edges of the steps still to come. -/
lemma homotopic_suffix
    (hU : ∀ t ∈ Icc (1 / ((2 * (w.size + 1) : ℕ) : ℝ)) 1,
      (w.walkLoop I above t).proj.1 ≠ G.sidePoint e q above)
    {v v' : Fin (G.avoiding c).numVertices} {L : List (Fin (G.avoiding c).numEdges × Bool)}
    {m : Path ((G.avoiding c).center v) ((G.avoiding c).center v')}
    (hm : (G.avoiding c).IsEdgeWalk L m) :
    ∀ j, j + L.length = w.size →
      (∀ i (hi : i < L.length), w.step ((j + 1 + i : ℕ) : Fin (w.size + 1)) = L[i]) →
      ∀ {A B : ({G.sidePoint e q above}ᶜ : Set F)} {p : Path A B},
        IsChartPath (fun t => (w.walkLoop I above t).proj.1)
          (Icc (((2 * j + 1 : ℕ) : ℝ) / (2 * (w.size + 1) : ℕ)) 1)
          (((2 * j + 1 : ℕ) : ℝ) / (2 * (w.size + 1) : ℕ)) 1 p →
        ∀ {x y : Plane} {κ : Path A ((G.avoiding c).center v)}
          {κ' : Path ((G.avoiding c).center v') B},
          IsChartPath (G.disc v) vertexSquare x 0 κ →
          IsChartPath (G.disc v') vertexSquare 0 y κ' →
          p.Homotopic (κ.trans (m.trans κ')) := by
  set K : ℝ := ((2 * (w.size + 1) : ℕ) : ℝ) with hKdef
  have hK : 0 < K := by positivity
  have hK' : K = 2 * (w.size : ℝ) + 2 := by rw [hKdef]; push_cast; ring
  set W : ℝ → F := fun t => (w.walkLoop I above t).proj.1
  have hWc : Continuous W := ((Bundle.contMDiff_proj (TangentSpace (I.prod 𝓘(ℝ)))).comp
    (w.contMDiff_walkLoop above hG)).continuous.fst
  -- the chord after a step
  have hchord : ∀ (j : ℕ) {a b : ℝ}, (j : ℕ) ≤ w.size →
      Icc a b ⊆ Icc (((2 * j + 1 : ℕ) : ℝ) / K) ((((2 * j + 1 : ℕ) : ℝ) + 1) / K) →
      ∀ {A B : ({G.sidePoint e q above}ᶜ : Set F)} {p : Path A B},
        IsChartPath W (Icc a b) a b p →
        IsChartPath (G.disc (G.sideSquare (w.step (j : Fin (w.size + 1))))) vertexSquare
          (G.chordCurve (w.layout above) (w.exitPort above j)
            (mate (w.state above) (w.exitPort above j)) (a * K - (2 * j + 1 : ℕ)))
          (G.chordCurve (w.layout above) (w.exitPort above j)
            (mate (w.state above) (w.exitPort above j)) (b * K - (2 * j + 1 : ℕ))) p := by
    intro j a b _ hab A B p hp
    obtain ⟨hc, hmem⟩ := w.chordCurve_walk above hG (j : Fin (w.size + 1))
    have hτ : ∀ t ∈ Icc a b, t * K - ((2 * j + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ht => by
      have h1 := (div_le_iff₀ hK).1 (hab ht).1
      have h2 := (le_div_iff₀ hK).1 (hab ht).2
      constructor <;> linarith
    refine hp.comp (g := fun t => G.chordCurve (w.layout above) (w.exitPort above j)
        (mate (w.state above) (w.exitPort above j)) (t * K - (2 * j + 1 : ℕ)))
      (hc.comp (by fun_prop)).continuousOn (fun t ht => hmem _ (hτ t ht)) fun t ht => ?_
    show (w.walkLoop I above t).proj.1 = _
    rw [w.walkLoop_fst (I := I) above hG (2 * j + 1) (hab ht), walkNext_iterate_two_mul_add_one]
    rfl
  have hsq : ∀ v, Convex ℝ vertexSquare ∧ ContinuousOn (G.disc v) vertexSquare ∧
      MapsTo (G.disc v) vertexSquare {G.sidePoint e q above}ᶜ := fun v => by
    refine ⟨fun x hx y hy a b ha hb hab i => abs_le.2 ?_,
      (hG.disc_patch v).smooth.continuousOn.mono vertexSquare_subset_vertexBox,
      hG.mapsTo_vertexSquare hq above v⟩
    simpa using convex_Icc (-1 : ℝ) 1 (abs_le.1 (hx i)) (abs_le.1 (hy i)) ha hb hab
  induction hm with
  | @nil v γ h =>
    intro j hj _ A B p hp x y κ κ' hκ hκ'
    simp only [List.length_nil, add_zero] at hj
    subst hj
    have hp' := hchord w.size le_rfl (Icc_subset_Icc_right (le_of_eq (by
      rw [eq_div_iff hK.ne', hK']; push_cast; ring))) hp
    obtain ⟨hv, rfl⟩ := hG.square_eq hp'.left.1 hκ.left.1 (hp'.left.2 ▸ hκ.left.2)
    rw [hv] at hp'
    obtain ⟨-, rfl⟩ := hG.square_eq hp'.right.1 hκ'.right.1
      (hp'.right.2 ▸ hκ'.right.2)
    refine (hp'.homotopic (hsq v).1 (hsq v).2.1 (hsq v).2.2 (hκ.trans hκ')).trans ?_
    exact .hcomp (.refl κ) (((h.hcomp (.refl κ')).trans ⟨Path.Homotopy.reflTrans κ'⟩).symm)
  | @cons s v' α hα L δ hδ ε hε ih =>
    intro j hj hsteps A B p hp x y κ κ' hκ hκ'
    simp only [List.length_cons] at hj
    obtain ⟨i, hi⟩ : ∃ i, i = ((j + 1 : ℕ) : Fin (w.size + 1)) := ⟨_, rfl⟩
    obtain rfl : w.step i = s := by
      have := hsteps 0 (by simp)
      simp only [List.getElem_cons_zero] at this
      rw [hi]
      exact this
    have hi0 : i ≠ 0 := fun h => by
      have := congrArg Fin.val h
      rw [hi, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
    have hjs : ((j : ℝ) + 1) ≤ w.size := by exact_mod_cast (show j + 1 ≤ w.size by omega)
    set a₁ : ℝ := ((2 * j + 1 : ℕ) : ℝ) / K with ha₁
    set a₂ : ℝ := ((2 * (j + 1) : ℕ) : ℝ) / K with ha₂
    set a₃ : ℝ := ((2 * (j + 1) + 1 : ℕ) : ℝ) / K with ha₃
    have h12 : a₁ ≤ a₂ := div_le_div_of_nonneg_right (by push_cast; linarith) hK.le
    have h23 : a₂ ≤ a₃ := div_le_div_of_nonneg_right (by push_cast; linarith) hK.le
    have h31 : a₃ ≤ 1 := by rw [ha₃, div_le_one hK, hK']; push_cast; linarith
    have hpos : ∀ t ∈ Icc a₁ 1, t ∈ Icc (1 / K) 1 := fun t ht =>
      ⟨le_trans (div_le_div_of_nonneg_right (by push_cast; linarith) hK.le) ht.1, ht.2⟩
    obtain ⟨M, p₁, p', hp₁, hp'', hpp⟩ := hp.exists_split (convex_Icc _ _) hWc.continuousOn
      (fun t ht => hU t (hpos t ht)) (convex_Icc a₁ a₂) (convex_Icc a₂ 1)
      (Icc_subset_Icc_right (h23.trans h31)) (Icc_subset_Icc_left h12) ⟨le_rfl, h12⟩
      (z := a₂) ⟨h12, le_rfl⟩ ⟨le_rfl, h23.trans h31⟩ ⟨h23.trans h31, le_rfl⟩
    obtain ⟨M', p₂, p₃, hp₂, hp₃, hpp'⟩ := hp''.exists_split (convex_Icc _ _) hWc.continuousOn
      (fun t ht => hU t (hpos t ⟨h12.trans ht.1, ht.2⟩)) (convex_Icc a₂ a₃) (convex_Icc a₃ 1)
      (Icc_subset_Icc_right h31) (Icc_subset_Icc_left h23) ⟨le_rfl, h23⟩
      (z := a₃) ⟨h23, le_rfl⟩ ⟨le_rfl, h31⟩ ⟨h31, le_rfl⟩
    -- the strand, in the strip of its band
    obtain ⟨hgc, hgmem, hg0, hg1⟩ := w.strandCurve_walk above hG i
    set T := G.strandCurve (w.layout above) (w.state above) (w.exitPort above i).1 with hT
    let g : ℝ → Plane := fun τ => T (if (w.step i).2 then τ else 1 - τ)
    have hdm : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → (if (w.step i).2 then τ else 1 - τ) ∈ Icc (0 : ℝ) 1 :=
      fun hτ => by split_ifs <;> constructor <;> linarith [hτ.1, hτ.2]
    have hgK : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ∈ G.middleStrip (w.step i).1 := fun τ hτ => by
      refine ⟨(hgmem _ (hdm hτ)).2, ?_⟩
      show |g τ 1| ≤ _
      have := w.abs_place_le above hi0
      simpa [g, T, BandData.strandCurve, layout, exitPort] using this
    have hτ : ∀ t ∈ Icc a₂ a₃, t * K - ((2 * (j + 1) : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ht => by
      have h1 := (div_le_iff₀ hK).1 ht.1
      have h2 := (le_div_iff₀ hK).1 ht.2
      push_cast at h1 h2 ⊢
      constructor <;> linarith
    have hp₂' : IsChartPath (G.stripMap (w.step i).1) (G.middleStrip (w.step i).1) (g 0) (g 1)
        p₂ := by
      have h := hp₂.comp (Θ' := G.stripMap (w.step i).1) (K' := G.middleStrip (w.step i).1)
        (g := fun t => g (t * K - ((2 * (j + 1) : ℕ) : ℝ)))
        ((hgc.comp ((continuous_if_const _ (fun _ => continuous_id) fun _ =>
          continuous_const.sub continuous_id))).comp
          ((continuous_id.mul continuous_const).sub continuous_const)).continuousOn
        (fun t ht => hgK _ (hτ t ht)) fun t ht => by
          show (w.walkLoop I above t).proj.1 = _
          rw [w.walkLoop_fst (I := I) above hG (2 * (j + 1)) ⟨ht.1, ht.2.trans (le_of_eq (by
            rw [ha₃, Nat.cast_succ]))⟩, walkNext_iterate_two_mul, zero_add, ← hi,
            hG.stripMap_eq_band (hgmem _ (hdm (hτ t ht))).1]
          rfl
      have e0 : a₂ * K - ((2 * (j + 1) : ℕ) : ℝ) = 0 := by rw [ha₂, div_mul_cancel₀ _ hK.ne']; simp
      have e1 : a₃ * K - ((2 * (j + 1) : ℕ) : ℝ) = 1 := by
        rw [ha₃, div_mul_cancel₀ _ hK.ne']; push_cast; ring
      simpa only [e0, e1] using h
    have hend : ∀ b, G.endPoint (w.step i).1 b ∈ G.middleStrip (w.step i).1 := fun b => by
      have hl := hG.one_le_length (w.step i).1
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
        cases b <;> simp [BandData.endPoint] <;> linarith
    have hm' := hG.mapsTo_middleStrip hq above (w.step i).1
    have hcv := G.convex_middleStrip (w.step i).1
    have hsub : G.middleStrip (w.step i).1 ⊆ G.strip (w.step i).1 := inter_subset_left
    have hcont := (hG.continuousOn_stripMap (w.step i).1).mono hsub
    have hb0 : bif !(w.step i).2 then G.length (w.step i).1 ≤ g 0 0 else g 0 0 ≤ 0 := by
      simp only [g]; cases (w.step i).2 <;> simp <;> assumption
    have hb1 : bif (w.step i).2 then G.length (w.step i).1 ≤ g 1 0 else g 1 0 ≤ 0 := by
      simp only [g]; cases (w.step i).2 <;> simp <;> assumption
    obtain ⟨κ₁, hκ₁, hκ₁'⟩ := hG.exists_endPath hq above c hcv hsub hm' (b := (w.step i).2)
      (hgK 1 ⟨by norm_num, le_rfl⟩) hb1 (hend (w.step i).2) hp₂'.right.2
    obtain ⟨κ₀, hκ₀, hκ₀'⟩ := hG.exists_endPath hq above c hcv hsub hm' (b := !(w.step i).2)
      (hgK 0 ⟨le_rfl, by norm_num⟩) hb0 (hend (!(w.step i).2)) hp₂'.left.2
    -- the edge
    have hα' : IsChartPath (G.stripMap (w.step i).1) (G.middleStrip (w.step i).1)
        (G.endPoint (w.step i).1 (!(w.step i).2)) (G.endPoint (w.step i).1 (w.step i).2) α := by
      set ℓ := G.length (w.step i).1
      have hl : 1 ≤ ℓ := hG.one_le_length (w.step i).1
      let f : unitInterval → Plane := fun t =>
        !₂[-1 + (ℓ + 2) * bif (w.step i).2 then (t : ℝ) else 1 - t, 0]
      have hf : Continuous f := (PiLp.continuous_toLp _ _).comp (continuous_pi fun k => by
        fin_cases k <;> cases (w.step i).2 <;> simp <;> fun_prop)
      have hfK : ∀ t, f t ∈ G.middleStrip (w.step i).1 := fun t => by
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
          cases hd' : (w.step i).2 <;> simp [f, hd'] <;>
          nlinarith [t.2.1, t.2.2]
      refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩, fun t => ⟨hfK t, ?_⟩⟩
      · cases hd' : (w.step i).2
        · simp [f, hd', BandData.endPoint, ℓ]; ring
        · simp [f, hd', BandData.endPoint, ℓ]
      · cases hd' : (w.step i).2
        · simp [f, hd', BandData.endPoint, ℓ]
        · simp [f, hd', BandData.endPoint, ℓ]; ring
      · rw [hα t]
        show ((G.avoiding c).edgePoint (w.step i).1
            (-1 + (ℓ + 2) * bif (w.step i).2 then (t : ℝ) else 1 - t) :
          F) = _
        rw [G.val_avoiding_edgePoint (by rw [G.edgePoint_eq_stripMap]; exact hm' (hfK t)),
          G.edgePoint_eq_stripMap]
        rfl
    -- the chord
    have hp₁' := hchord j (by omega) (Icc_subset_Icc_right (le_of_eq (by
      rw [ha₂]; push_cast; ring))) hp₁
    obtain ⟨hv, hx⟩ := hG.square_eq hp₁'.left.1 hκ.left.1 (hp₁'.left.2 ▸ hκ.left.2)
    rw [hv, hx] at hp₁'
    obtain ⟨-, hy⟩ := hG.square_eq hp₁'.right.1 hκ₀'.left.1
      (hp₁'.right.2 ▸ hκ₀'.left.2)
    rw [hy] at hp₁'
    obtain ⟨hS1, hS2, hS3⟩ := hsq (G.sideSquare ((w.step i).1, !(w.step i).2))
    have h₁ : p₁.Homotopic (κ.trans κ₀.symm) := hp₁'.homotopic hS1 hS2 hS3 (hκ.trans hκ₀'.symm)
    have h₂ : (κ₀.symm.trans (p₂.trans κ₁)).Homotopic α :=
      (hκ₀.symm.trans (hp₂'.trans hκ₁)).homotopic hcv hcont hm' hα'
    have h₃ : p₃.Homotopic (κ₁.trans (δ.trans κ')) := ih (j + 1) (by omega)
      (fun k hk => by
        have := hsteps (k + 1) (by simpa using hk)
        rw [show j + 1 + (k + 1) = j + 1 + 1 + k by omega] at this
        simpa using this) hp₃ hκ₁' hκ'
    exact homotopic_step hpp hpp' h₁ h₂ h₃ hε

/-- The rest of the projection of the knot of a walk, from a place of its first strand beyond the
point beside the middle line to one before it in the next round, is homotopic to the edges of the
other steps between connecting paths along the strip of the first band. -/
theorem homotopic_walkRest (hw : w.step 0 = (e, true))
    {L : List (Fin G.numEdges × Bool)}
    {m : Path ((G.avoiding c).center (G.tgt e)) ((G.avoiding c).center (G.src e))}
    (hm : (G.avoiding c).IsEdgeWalk L m) (hlen : L.length = w.size)
    (hsteps : ∀ i (hi : i < L.length), w.step ((i + 1 : ℕ) : Fin (w.size + 1)) = L[i])
    {a b : ℝ} (ha : a * (2 * (w.size + 1) : ℕ) ∈ Icc (0 : ℝ) 1)
    (hb : (b - 1) * (2 * (w.size + 1) : ℕ) ∈ Icc (0 : ℝ) 1)
    (hqa : q < w.firstTime above (a * (2 * (w.size + 1) : ℕ)))
    (hqb : w.firstTime above ((b - 1) * (2 * (w.size + 1) : ℕ)) < q)
    (hU : ∀ t ∈ Icc a b, (w.walkLoop I above t).proj.1 ≠ G.sidePoint e q above)
    {A B : ({G.sidePoint e q above}ᶜ : Set F)} {p : Path A B}
    (hp : IsChartPath (fun t => (w.walkLoop I above t).proj.1) (Icc a b) a b p)
    {c₁ : Path A ((G.avoiding c).center (G.tgt e))}
    (h₁ : IsChartPath (G.stripMap e) (G.strip e ∩ {z | q < z 0})
      !₂[w.firstTime above (a * (2 * (w.size + 1) : ℕ)), sideHeight above] (G.endPoint e true) c₁)
    {c₂ : Path ((G.avoiding c).center (G.src e)) B}
    (h₂ : IsChartPath (G.stripMap e) (G.strip e ∩ {z | z 0 < q}) (G.endPoint e false)
      !₂[w.firstTime above ((b - 1) * (2 * (w.size + 1) : ℕ)), sideHeight above] c₂) :
    p.Homotopic (c₁.trans (m.trans c₂)) := by
  set K : ℝ := ((2 * (w.size + 1) : ℕ) : ℝ) with hKdef
  have hK : 0 < K := by positivity
  have hK1 : 1 / K ≤ 1 := by
    rw [div_le_one hK, hKdef]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega)
  have ha1 : a ≤ 1 / K := by rw [le_div_iff₀ hK]; exact ha.2
  have hb1 : 1 ≤ b := by nlinarith [hb.1]
  set W : ℝ → F := fun t => (w.walkLoop I above t).proj.1
  have hWc : Continuous W := ((Bundle.contMDiff_proj (TangentSpace (I.prod 𝓘(ℝ)))).comp
    (w.contMDiff_walkLoop above hG)).continuous.fst
  have hW : MapsTo W (Icc a b) {G.sidePoint e q above}ᶜ := hU
  obtain ⟨M, p₁, p', hp₁, hp'', hpp⟩ := hp.exists_split (convex_Icc _ _) hWc.continuousOn hW
    (convex_Icc a (1 / K)) (convex_Icc (1 / K) b) (Icc_subset_Icc_right (hK1.trans hb1))
    (Icc_subset_Icc_left ha1) ⟨le_rfl, ha1⟩ (z := 1 / K) ⟨ha1, le_rfl⟩
    ⟨le_rfl, hK1.trans hb1⟩ ⟨hK1.trans hb1, le_rfl⟩
  obtain ⟨M', p₂, p₃, hp₂, hp₃, hpp'⟩ := hp''.exists_split (convex_Icc _ _) hWc.continuousOn
    (hW.mono_left (Icc_subset_Icc_left ha1)) (convex_Icc (1 / K) 1) (convex_Icc 1 b)
    (Icc_subset_Icc_right hb1) (Icc_subset_Icc_left hK1) ⟨le_rfl, hK1⟩ (z := 1) ⟨hK1, le_rfl⟩
    ⟨le_rfl, hb1⟩ ⟨hb1, le_rfl⟩
  -- the first strand, cut at the point beside the middle line
  obtain ⟨hd, hT0, hT1⟩ := w.firstTime_spec above hG
  have hmono : StrictMonoOn (w.firstTime above) (Icc 0 1) := strictMonoOn_of_deriv_pos
    (convex_Icc _ _) (w.contDiff_firstTime above).continuous.continuousOn
    fun t ht => hd t (interior_subset ht)
  obtain ⟨hgc, hgmem, hg0, hg1⟩ := w.strandCurve_walk above hG 0
  have hT : G.strandCurve (w.layout above) (w.state above) (w.exitPort above 0).1 =
      fun τ => !₂[w.firstTime above τ, sideHeight above] := funext (w.strandCurve_first above)
  rw [hT] at hgc hgmem hg0 hg1
  rw [hw] at hgmem hg1
  set g : ℝ → Plane := fun τ => !₂[w.firstTime above τ, sideHeight above] with hg
  have hWg : ∀ t ∈ Icc (0 : ℝ) (1 / K), W t = G.stripMap e (g (t * K)) := fun t ht => by
    have hτ : t * K ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 hK.le, (le_div_iff₀ hK).1 ht.2⟩
    show (w.walkLoop I above t).proj.1 = _
    rw [w.walkLoop_fst (I := I) above hG 0 ⟨by rw [Nat.cast_zero, zero_div]; exact ht.1,
      by rw [Nat.cast_zero, zero_add]; exact ht.2⟩,
      hG.stripMap_eq_band (hgmem _ hτ).1, iterate_zero, id_eq, Nat.cast_zero, sub_zero]
    show G.band (w.step 0).1 (G.strandCurve _ _ (w.exitPort above 0).1 _) = _
    rw [w.forward, if_pos rfl, hT, hw]
  have hS : ∀ (P : ℝ → Prop) (z : Plane), z ∈ G.strip e ∩ {z | P (z 0)} → (∀ x, P x → x ≠ q) →
      z ≠ !₂[q, sideHeight above] := fun P z hz hP h => hP _ hz.2 (by rw [h]; simp)
  have hm₁ : MapsTo (G.stripMap e) (G.strip e ∩ {z | q < z 0}) {G.sidePoint e q above}ᶜ :=
    fun z hz => hG.stripMap_ne_sidePoint hq above hz.1 fun _ =>
      hS (q < ·) z hz fun _ h => h.ne'
  have hm₂ : MapsTo (G.stripMap e) (G.strip e ∩ {z | z 0 < q}) {G.sidePoint e q above}ᶜ :=
    fun z hz => hG.stripMap_ne_sidePoint hq above hz.1 fun _ =>
      hS (· < q) z hz fun _ h => h.ne
  have hlin := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) 0).isLinear
  have hcv₁ : Convex ℝ (G.strip e ∩ {z | q < z 0}) :=
    (G.convex_strip e).inter (convex_halfSpace_gt hlin q)
  have hcv₂ : Convex ℝ (G.strip e ∩ {z | z 0 < q}) :=
    (G.convex_strip e).inter (convex_halfSpace_lt hlin q)
  have hcont := hG.continuousOn_stripMap e
  have hp₁' : IsChartPath (G.stripMap e) (G.strip e ∩ {z | q < z 0}) (g (a * K)) (g 1) p₁ := by
    have h := hp₁.comp (Θ' := G.stripMap e) (K' := G.strip e ∩ {z | q < z 0})
      (g := fun t => g (t * K)) (hgc.comp (by fun_prop)).continuousOn (fun t ht => by
        have hτ : t * K ∈ Icc (0 : ℝ) 1 :=
          ⟨ha.1.trans (mul_le_mul_of_nonneg_right ht.1 hK.le), (le_div_iff₀ hK).1 ht.2⟩
        refine ⟨(hgmem _ hτ).2, hqa.trans_le ?_⟩
        simpa [g] using hmono.monotoneOn ha hτ (mul_le_mul_of_nonneg_right ht.1 hK.le))
      fun t ht => hWg t ⟨le_trans (by nlinarith [ha.1]) ht.1, ht.2⟩
    simpa [div_mul_cancel₀ _ hK.ne'] using h
  have hp₃' : IsChartPath (G.stripMap e) (G.strip e ∩ {z | z 0 < q}) (g 0) (g ((b - 1) * K))
      p₃ := by
    have hτ : ∀ t ∈ Icc 1 b, (t - 1) * K ∈ Icc (0 : ℝ) 1 ∧ (t - 1) * K ≤ (b - 1) * K := by
      intro t ht
      have h1 : (t - 1) * K ≤ (b - 1) * K :=
        mul_le_mul_of_nonneg_right (by linarith [ht.2]) hK.le
      exact ⟨⟨mul_nonneg (by linarith [ht.1]) hK.le, h1.trans hb.2⟩, h1⟩
    have h := hp₃.comp (Θ' := G.stripMap e) (K' := G.strip e ∩ {z | z 0 < q})
      (g := fun t => g ((t - 1) * K)) (hgc.comp (by fun_prop)).continuousOn (fun t ht => by
        refine ⟨(hgmem _ (hτ t ht).1).2, lt_of_le_of_lt ?_ hqb⟩
        simpa [g] using hmono.monotoneOn (hτ t ht).1 hb (hτ t ht).2)
      fun t ht => by
        rw [← hWg (t - 1) ⟨by linarith [ht.1], (le_div_iff₀ hK).2 (hτ t ht).1.2⟩]
        exact congrArg (fun z => z.proj.1) ((w.periodic_walkLoop I above).sub_eq t).symm
    simpa using h
  have hq' := hG.one_le_length e
  obtain ⟨κ, hκ, hκ'⟩ := hG.exists_endPath hq above c hcv₁ inter_subset_left hm₁ (b := true)
    hp₁'.right.1 hg1 ⟨⟨⟨by simp [BandData.endPoint]; linarith, by simp [BandData.endPoint]⟩,
      by simp [BandData.endPoint]⟩, by simp [BandData.endPoint]; linarith [hq.2]⟩ hp₁'.right.2
  obtain ⟨κ₀, hκ₀, hκ₀'⟩ := hG.exists_endPath hq above c hcv₂ inter_subset_left hm₂ (b := false)
    hp₃'.left.1 hg0 ⟨⟨⟨by simp [BandData.endPoint], by simp [BandData.endPoint]; linarith⟩,
      by simp [BandData.endPoint]⟩, by simp [BandData.endPoint]; linarith [hq.1]⟩ hp₃'.left.2
  have hs : p₂.Homotopic (κ.trans (m.trans κ₀.symm)) := by
    refine w.homotopic_suffix above hG hq (fun t ht => hU t ⟨ha1.trans ht.1, ht.2.trans hb1⟩) hm 0
      (by rw [zero_add, hlen]) (fun i hi => ?_)
            (by rw [show ((2 * 0 + 1 : ℕ) : ℝ) = 1 by norm_num]; exact hp₂) hκ'
      hκ₀'.symm
    rw [show 0 + 1 + i = i + 1 by omega]
    exact hsteps i hi
  have e₁ : (p₁.trans κ).Homotopic c₁ :=
    (hp₁'.trans hκ).homotopic hcv₁ (hcont.mono inter_subset_left) hm₁ h₁
  have e₂ : (κ₀.symm.trans p₃).Homotopic c₂ :=
    (hκ₀.symm.trans hp₃').homotopic hcv₂ (hcont.mono inter_subset_left) hm₂ h₂
  exact homotopic_ends hpp hpp' hs e₁ e₂

end Canon.Skein.BandModel.ClosedWalk
