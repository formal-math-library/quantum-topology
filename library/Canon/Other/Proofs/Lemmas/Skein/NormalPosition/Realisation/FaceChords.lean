import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryBand
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EdgeBands
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalisedFace
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.Spots
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.FaceChord
import Mathlib.Topology.Order.IntermediateValue

/-!
# Disjoint chords for the strands of a colouring

The sides of a triangulation have half bands that fit together at the interior edges, and the
strands of a colouring are drawn as disjoint chords of the faces between the spots on the middle
lines of these bands, running along the fibres at their ends.

Two straight chords of a disc are disjoint when a connected part of the circle joins the ends of
one and avoids those of the other. For two strands of one face such a part is the way round the
corner of the inner one, so straight chords in a straightened face are disjoint, and near their
ends they are turned into the fibres within disjoint neighbourhoods.

## Main definitions

* `Canon.IdealTriangulation.StrandChords`

## Main results

* `Canon.IdealTriangulation.exists_gluedHalfBands`
* `Canon.IdealTriangulation.nonempty_strandChords`
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold Topology ContDiff ComplexConjugate

namespace Canon

/-- A connected part of the unit circle that avoids two of its points lies on one side of their
chord, so the chord between two points of that part misses it. -/
theorem chord_ne_chord_of_isPreconnected {a b x y : ℂ} {C : Set ℂ} (hC : IsPreconnected C)
    (hCs : C ⊆ sphere 0 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (haC : a ∉ C)
    (hbC : b ∉ C) (hx : x ∈ C) (hy : y ∈ C) {u v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    a + u • (b - a) ≠ x + v • (y - x) := by
  set g : ℂ → ℝ := fun z => ((z - a) * conj (b - a)).im with hg
  have h0 : ∀ z ∈ C, g z ≠ 0 := fun z hz hgz => by
    have hd : 0 < Complex.normSq (b - a) := Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm)
    set t : ℝ := ((z - a) * conj (b - a)).re / Complex.normSq (b - a) with ht
    have hzt : z = a + t • (b - a) := by
      have e : (z - a) * conj (b - a) = (t * Complex.normSq (b - a) : ℝ) := by
        rw [ht, div_mul_cancel₀ _ hd.ne']
        exact Complex.ext rfl (by simpa [hg] using hgz)
      rw [Complex.ofReal_mul, ← Complex.mul_conj, ← mul_assoc] at e
      rw [Complex.real_smul,
        ← mul_right_cancel₀ ((map_ne_zero _).2 (sub_ne_zero.2 hab.symm)) e, add_sub_cancel]
    have hsq : ∀ w : ℂ, ‖w‖ = 1 → w.re * w.re + w.im * w.im = 1 := fun w hw => by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
    have h₁ := hsq _ (mem_sphere_zero_iff_norm.1 (hCs hz))
    have h₂ := hsq a ha
    have h₃ := hsq b hb
    rw [hzt] at h₁
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero,
      add_zero] at h₁
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hd
    have : t * (t - 1) = 0 := mul_right_cancel₀ hd.ne' <| by
      linear_combination h₁ - (1 - t) * h₂ - t * h₃
    rcases mul_eq_zero.1 this with h | h
    · exact haC (by rwa [hzt, h, zero_smul, add_zero] at hz)
    · exact hbC (by rwa [hzt, show t = 1 by linarith, one_smul, add_sub_cancel] at hz)
  intro e
  have hgl : g (x + v • (y - x)) = (1 - v) * g x + v * g y := by
    simp [hg, Complex.real_smul, Complex.mul_im, Complex.mul_re]
    ring
  have hga : g (a + u • (b - a)) = 0 := by
    simp [hg, Complex.real_smul, Complex.mul_im, Complex.mul_re]
    ring
  have hsign := hC.image g (by fun_prop : Continuous g).continuousOn
  rw [e, hgl] at hga
  rcases (h0 x hx).lt_or_gt with hx' | hx' <;> rcases (h0 y hy).lt_or_gt with hy' | hy'
  · rcases hv.1.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_neg_of_pos_of_neg h hy',
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hv.2) hx'.le]
  · obtain ⟨z, hz, hz0⟩ := hsign.Icc_subset (mem_image_of_mem g hx) (mem_image_of_mem g hy)
      ⟨hx'.le, hy'.le⟩
    exact h0 z hz hz0
  · obtain ⟨z, hz, hz0⟩ := hsign.Icc_subset (mem_image_of_mem g hy) (mem_image_of_mem g hx)
      ⟨hy'.le, hx'.le⟩
    exact h0 z hz hz0
  · rcases hv.1.eq_or_lt with rfl | h
    · linarith
    · nlinarith [_root_.mul_pos h hy', mul_nonneg (sub_nonneg.2 hv.2) hx'.le]

namespace IdealTriangulation

open TriangleGluing

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The sides have half bands of which the two at an interior edge are the halves of one band. -/
theorem exists_gluedHalfBands : ∃ B : ∀ h, T.HalfBand h, ∀ h, T.gluing.glueSide h ≠ h →
    ∃ A : T.SideBand h, (B h).toFun = A.toFun ∧
      (B (T.gluing.glueSide h)).toFun = fun z => A.toFun (-z) := by
  classical
  obtain ⟨β⟩ := T.exists_edgeBands
  have hint : ∀ h, T.gluing.glueSide h ≠ h → (T.edge (T.side h.1 h.2)).IsInterior := fun h hh =>
    (T.edge _).isInterior_or_isBoundary.resolve_right fun hb =>
      hh (glueSide_eq_self_iff.2 ((T.gluing_isBoundaryEdge_iff _).2 hb))
  let e : ∀ h, T.gluing.glueSide h ≠ h → T.InteriorEdge := fun h hh => ⟨_, hint h hh⟩
  choose A hA using fun h (hh : T.gluing.glueSide h ≠ h) =>
    show ∃ A : T.SideBand h, A.toFun = if β.side (e h hh) = h then (β.band (e h hh)).toFun
        else fun z => (β.band (e h hh)).toFun (-z) by
      by_cases hs : β.side (e h hh) = h
      · exact ⟨hs ▸ β.band (e h hh), by rw [if_pos hs]; congr 1 <;> simp [hs]⟩
      · exact ⟨(β.band (e h hh)).reverse (Ne.symm hs) (β.side_eq (e h hh)).symm,
          by rw [if_neg hs]; rfl⟩
  let B : ∀ h, T.HalfBand h := fun h =>
    if hh : T.gluing.glueSide h ≠ h then (A h hh).toHalfBand else (T.exists_halfBand h).some
  refine ⟨B, fun h hh => ⟨A h hh, by simp only [B, dif_pos hh]; rfl, ?_⟩⟩
  set g := T.gluing.glueSide h
  have hg : T.gluing.glueSide g ≠ g := by
    rw [involutive_glueSide]
    exact Ne.symm hh
  have hside : T.side g.1 g.2 = T.side h.1 h.2 := side_glueSide (G := T.gluing) h
  have he : e g hg = e h hh := Subtype.ext hside
  have hone : β.side (e h hh) = h ∨ β.side (e h hh) = g := or_iff_not_imp_left.2 fun hne =>
    ((glueSide_eq_of_side_eq (G := T.gluing) hne (β.side_eq (e h hh))).symm)
  simp only [B, dif_pos hg]
  show (A g hg).toFun = _
  rw [hA g hg, hA h hh, he]
  rcases hone with hs | hs
  · rw [if_pos hs, if_neg (by rw [hs]; exact Ne.symm hh)]
  · rw [if_pos hs, if_neg (by rw [hs]; exact hh)]
    exact funext fun z => by rw [neg_neg]

variable (B : ∀ h, T.HalfBand h) (c : Fin T.numFaces × Fin 3 → ℕ)

/-- The place of a spot in the triangle. -/
def spotPoint (q : Spot c) : EuclideanSpace ℝ (Fin 2) := (B q.1).lift (spotPos c q, 0)

variable {T B c}

/-- Different spots of one face are at different places. -/
lemma spotPoint_injOn {q q' : Spot c} (hf : q.1.1 = q'.1.1)
    (e : T.spotPoint B c q = T.spotPoint B c q') : q = q' := by
  obtain ⟨⟨f, n⟩, i⟩ := q
  obtain ⟨⟨f', n'⟩, i'⟩ := q'
  obtain rfl : f = f' := hf
  obtain rfl : n = n' := by
    by_contra hne
    have hside' : T.spotPoint B c ⟨(f, n'), i'⟩ ∈ stdTriangleSide n' := (B (f, n')).lift_mem_side _
    exact (disjoint_stdTriangleSide hne).notMem_of_mem_left
      ((B (f, n)).lift_mem_side _) (show (B (f, n)).lift _ ∈ stdTriangleSide n' from
        (e.symm ▸ hside' : T.spotPoint B c ⟨(f, n), i⟩ ∈ stdTriangleSide n'))
  have hpos := congrArg Prod.fst ((B (f, n)).injOn_lift
    (show ((_, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :))
    (show ((_, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :)) e)
  exact (spotPos_eq_iff c (q := ⟨(f, n), i⟩) (q' := ⟨(f, n), i'⟩) rfl).1 hpos

/-- The spot is on the way round the corner of a strand between its two ends. -/
def InSpan (k : Strand c) (q : Spot c) : Prop :=
  q.1 = k.1 ∧ ((strandEnd c (k, false)).2 : ℕ) ≤ q.2 ∨ q.1 = nextSide k.1 ∧ (q.2 : ℕ) ≤ k.2

/-- Of two strands one keeps both ends off the way round the corner of the other. -/
lemma notInSpan_or {k k' : Strand c} (h : k ≠ k') :
    (∀ b, ¬InSpan k (strandEnd c (k', b))) ∨ ∀ b, ¬InSpan k' (strandEnd c (k, b)) := by
  obtain ⟨h₁, j⟩ := k
  obtain ⟨h₂, j'⟩ := k'
  have hne : ∀ x : Fin T.numFaces × Fin 3, nextSide x ≠ x := fun x e => by
    simpa [nextSide] using congrArg Prod.snd e
  by_cases he : h₁ = h₂
  · subst he
    have hj : (j : ℕ) ≠ j' := fun e => h (by rw [Fin.ext e])
    have := j.2
    have := j'.2
    rcases Nat.lt_or_gt_of_ne hj with hlt | hlt
    · left
      rintro (_ | _) (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;>
        simp only [strandEnd, cond_false, cond_true] at h₁ h₂
      exacts [by omega, hne _ h₁.symm, hne _ h₁, by omega]
    · right
      rintro (_ | _) (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;>
        simp only [strandEnd, cond_false, cond_true] at h₁ h₂
      exacts [by omega, hne _ h₁.symm, hne _ h₁, by omega]
  · left
    rintro (_ | _) (⟨e, h₃⟩ | ⟨e, h₃⟩) <;> simp only [strandEnd, cond_false, cond_true] at e h₃
    · exact he e.symm
    · subst e
      rw [prevSide_nextSide] at h₃
      have := j.2
      have := j'.2
      omega
    · subst e
      rw [prevSide_nextSide] at h₃
      have := j.2
      have := j'.2
      omega
    · exact he (by simpa using (congrArg prevSide e).symm)

/-- The way round the corner of a strand in the rim of a parametrised face contains its ends and
no spot off it. -/
lemma exists_cornerPath {f : Fin T.numFaces} {k : Strand c} (hk : k.1.1 = f)
    {F : ℂ → EuclideanSpace ℝ (Fin 2)} (hc : ContinuousOn F (closedBall 0 1))
    (hi : InjOn F (closedBall 0 1)) (him : F '' ball 0 1 = stdTriangleInterior)
    (hcl : F '' closedBall 0 1 = stdTriangle) :
    ∃ C : Set ℂ, IsPreconnected C ∧ C ⊆ sphere 0 1 ∧ ∀ q : Spot c, q.1.1 = f →
      ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = T.spotPoint B c q →
        (∀ b, q = strandEnd c (k, b) → ζ ∈ C) ∧ (¬InSpan k q → ζ ∉ C) := by
  obtain ⟨⟨f', n⟩, j⟩ := k
  obtain rfl : f' = f := hk
  set k : Strand c := ⟨(f', n), j⟩
  set V := stdTriangleVertex (n + 1)
  set X : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun s => (B (f', n)).lift (s, 0)) '' Ici (spotPos c (strandEnd c (k, false))) with hX
  set Y : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun s => (B (f', n + 1)).lift (s, 0)) '' Iic (spotPos c (strandEnd c (k, true))) with hY
  have hline : ∀ m, Continuous fun s : ℝ => (B (f', m)).lift (s, 0) := fun m =>
    (B (f', m)).continuousOn_lift.comp_continuous (by fun_prop) fun s => (le_refl (0 : ℝ) :)
  have haxis : ∀ l : Filter ℝ, Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) l (l ×ˢ 𝓟 (Ici (0 : ℝ))) :=
    fun l => tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ => le_refl (0 : ℝ)))
  have hVX : V ∈ closure X := mem_closure_of_tendsto
    ((B (f', n)).tendsto_lift.2.comp (haxis atTop))
    ((eventually_ge_atTop _).mono fun s hs => mem_image_of_mem _ hs)
  have hVY : V ∈ closure Y := mem_closure_of_tendsto
    ((B (f', n + 1)).tendsto_lift.1.comp (haxis atBot))
    ((eventually_le_atBot _).mono fun s hs => mem_image_of_mem _ hs)
  have hcon : IsPreconnected (insert V X ∪ insert V Y) :=
    ((isPreconnected_Ici.image _ (hline n).continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hVX subset_closure)).union V (mem_insert _ _) (mem_insert _ _)
      ((isPreconnected_Iic.image _ (hline (n + 1)).continuousOn).subset_closure (subset_insert _ _)
        (insert_subset hVY subset_closure))
  have hrim : ∀ y ∈ insert V X ∪ insert V Y, y ∈ stdTriangle \ stdTriangleInterior := by
    rintro _ ((rfl | ⟨s, -, rfl⟩) | (rfl | ⟨s, -, rfl⟩))
    exacts [stdTriangleVertex_mem_boundary _,
      stdTriangleSide_subset_boundary _ ((B _).lift_mem_side s),
      stdTriangleVertex_mem_boundary _,
      stdTriangleSide_subset_boundary _ ((B _).lift_mem_side s)]
  set Φ := invFunOn F (closedBall (0 : ℂ) 1)
  refine ⟨Φ '' (insert V X ∪ insert V Y),
    hcon.image _ ((continuousOn_invFunOn_closedBall hc hi).mono fun y hy => hcl ▸ (hrim y hy).1),
    ?_, fun q hq ζ hζ hFζ => ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ F '' closedBall 0 1 := hcl ▸ (hrim y hy).1
    refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (invFunOn_mem hy'))
      (not_lt.1 fun h => (hrim y hy).2 ?_))
    rw [← invFunOn_eq hy', ← him]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 h)
  · rintro b rfl
    refine ⟨_, ?_, (congrArg Φ hFζ.symm).trans (hi.leftInvOn_invFunOn (by simp [hζ]))⟩
    cases b
    · exact .inl (.inr (mem_image_of_mem _ self_mem_Ici))
    · exact .inr (.inr (mem_image_of_mem _ self_mem_Iic))
  · rintro hspan ⟨y, hy, hye⟩
    have hy' : y ∈ F '' closedBall 0 1 := hcl ▸ (hrim y hy).1
    have e : T.spotPoint B c q = y := by rw [← hFζ, ← hye, invFunOn_eq hy']
    obtain ⟨⟨g, m⟩, i⟩ := q
    obtain rfl : g = f' := hq
    have hm : ∀ {m'}, y ∈ stdTriangleSide m' → m = m' := fun {m'} hy'' => by
      by_contra hne
      exact (disjoint_stdTriangleSide hne).notMem_of_mem_left
        ((B (g, m)).lift_mem_side _) (e ▸ hy'')
    have hpos : ∀ s, (B (g, m)).lift (s, 0) = y → spotPos c ⟨(g, m), i⟩ = s := fun s hs =>
      congrArg Prod.fst ((B (g, m)).injOn_lift
        (show ((_, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :))
        (show ((_, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :)) (e.trans hs.symm))
    have hVnot : y ≠ V := fun h => stdTriangleVertex_notMem_side _ _
      (show V ∈ stdTriangleSide m from h ▸ e ▸ (B (g, m)).lift_mem_side _)
    rcases hy with (h | ⟨s, hs, rfl⟩) | (h | ⟨s, hs, rfl⟩)
    · exact hVnot h
    · obtain rfl := hm ((B _).lift_mem_side s)
      refine hspan (.inl ⟨rfl, not_lt.1 fun hlt => ?_⟩)
      have h' := (spotPos_lt_iff c
        (q := ⟨(g, m), i⟩) (q' := strandEnd c (k, false)) rfl).2 hlt
      rw [hpos s rfl] at h'
      exact (mem_Ici.1 hs).not_gt h'
    · exact hVnot h
    · obtain rfl := hm ((B _).lift_mem_side s)
      refine hspan (.inr ⟨rfl, not_lt.1 fun hlt => ?_⟩)
      have h' := (spotPos_lt_iff c
        (q := strandEnd c (k, true)) (q' := ⟨(g, n + 1), i⟩) rfl).2 hlt
      rw [hpos s rfl] at h'
      exact (mem_Iic.1 hs).not_gt h'

/-- The strands of a colouring are disjoint chords of their faces from spot to spot, which run
along the fibres of the bands at their ends, all at one speed. -/
private theorem exists_strandPaths : ∃ κ > (0 : ℝ),
    ∃ γ : Strand c → ℝ → EuclideanSpace ℝ (Fin 2),
    (∀ k, ContinuousOn (γ k) (Icc 0 1) ∧ γ k 0 ∈ stdTriangleSide k.1.2 ∧
      γ k 1 ∈ stdTriangleSide (k.1.2 + 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, γ k u ∈ stdTriangleInterior) ∧
      (∀ᶠ u in 𝓝[≥] (0 : ℝ),
        γ k u = (B k.1).lift (spotPos c (strandEnd c (k, false)), κ * u)) ∧
      (∀ᶠ u in 𝓝[≤] (1 : ℝ),
        γ k u = (B (nextSide k.1)).lift (spotPos c (strandEnd c (k, true)), κ * (1 - u))) ∧
      ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (T.face k.1.1 ∘ γ k) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        ∃ L, HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (T.face k.1.1 ∘ γ k) (Icc 0 1) u L ∧ L 1 ≠ 0) ∧
    ∀ k k', k.1.1 = k'.1.1 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ k u = γ k' v →
      k = k' ∧ u = v := by
  classical
  choose F hFc hFi hFim hFcl hFd hFdet hFG using fun f => T.exists_straightFace f fun m => B (f, m)
  choose ζ hζ hFζ using fun q : Spot c =>
    exists_rimPoint_lift (hFim q.1.1) (hFcl q.1.1) (B q.1) (spotPos c q)
  have hζ' : ∀ q : Spot c, ζ q ∈ closedBall (0 : ℂ) 1 := fun q => by simp [hζ q]
  have hζi : ∀ q q' : Spot c, q.1.1 = q'.1.1 → ζ q = ζ q' → q = q' := fun q q' hf e =>
    spotPoint_injOn hf ((hFζ q).symm.trans (by rw [e, hf]; exact hFζ q'))
  have hend : ∀ (k : Strand c) b, (strandEnd c (k, b)).1.1 = k.1.1 := fun k b => by cases b <;> rfl
  have hne : ∀ k : Strand c, ζ (strandEnd c (k, false)) ≠ ζ (strandEnd c (k, true)) := fun k e => by
    simpa using congrArg Prod.snd
      ((bijective_strandEnd c).1 (hζi _ _ ((hend k _).trans (hend k _).symm) e))
  -- the straight chord of a strand
  let seg : Strand c → ℝ → ℂ := fun k u =>
    ζ (strandEnd c (k, false)) + u • (ζ (strandEnd c (k, true)) - ζ (strandEnd c (k, false)))
  have hseg : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, seg k u ∈ closedBall (0 : ℂ) 1 := fun k u hu => by
    refine (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem (hζ' _) (hζ' _) hu
  have hdisj : ∀ k k', k.1.1 = k'.1.1 → k ≠ k' → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      seg k u ≠ seg k' v := fun k k' hf hkk => by
    have key : ∀ {k k'}, k.1.1 = k'.1.1 → (∀ b, ¬InSpan k (strandEnd c (k', b))) →
        ∀ u, ∀ v ∈ Icc (0 : ℝ) 1, seg k' u ≠ seg k v := fun {k k'} hf hsp u v hv => by
      obtain ⟨C, hC, hCs, hmem⟩ := exists_cornerPath (T := T) (B := B) (k := k) rfl
        (hFc k.1.1) (hFi _) (hFim _) (hFcl _)
      have hF : ∀ q : Spot c, q.1.1 = k.1.1 → F k.1.1 (ζ q) = T.spotPoint B c q := fun q hq => by
        rw [← hq]; exact hFζ q
      have hmem' := fun q hq => hmem q hq (ζ q) (hζ q) (hF q hq)
      exact chord_ne_chord_of_isPreconnected hC hCs (hζ _) (hζ _) (hne k')
        ((hmem' _ ((hend k' _).trans hf.symm)).2 (hsp _))
        ((hmem' _ ((hend k' _).trans hf.symm)).2 (hsp _))
        ((hmem' _ (hend k _)).1 _ rfl) ((hmem' _ (hend k _)).1 _ rfl) hv
    intro u hu v hv
    rcases notInSpan_or hkk with h | h
    · exact fun e => key hf h v u hu e.symm
    · exact key hf.symm h u v hv
  -- neighbourhoods of the spots
  let P : Spot c → EuclideanSpace ℝ (Fin 2) := fun q => F q.1.1 (ζ q)
  obtain ⟨U, hU, hUd⟩ := (finite_range P).t2_separation
  let W : Spot c → Set (EuclideanSpace ℝ (Fin 2)) := fun q =>
    U (P q) ∩ (⋃ k ∈ {k : Strand c | k.1.1 = q.1.1 ∧ ∀ b, strandEnd c (k, b) ≠ q},
      (fun u => F k.1.1 (seg k u)) '' Icc 0 1)ᶜ
  have hW : ∀ q, W q ∈ 𝓝 (P q) := fun q => by
    refine inter_mem ((hU _).2.mem_nhds (hU _).1) (IsOpen.mem_nhds (IsClosed.isOpen_compl
      (self := (Set.toFinite _).isClosed_biUnion fun k _ => (isCompact_Icc.image_of_continuousOn
        ((hFc _).comp (by fun_prop : Continuous (seg k)).continuousOn (hseg k))).isClosed)) ?_)
    simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    rintro k ⟨hk, hkq⟩ u hu e
    have e' : seg k u = ζ q := hFi k.1.1 (hseg k u hu) (hζ' q) (by rw [e]; simp only [P, hk])
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | h
    · exact hkq false (hζi _ _ ((hend k _).trans hk) (by simpa [seg] using e'))
    · exact hkq true (hζi _ _ ((hend k _).trans hk) (by simpa [seg] using e'))
    · have hmem : seg k u ∈ openSegment ℝ (ζ (strandEnd c (k, false)))
          (ζ (strandEnd c (k, true))) := by
        rw [openSegment_eq_image']
        exact mem_image_of_mem _ h
      have := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
        (hζ' (strandEnd c (k, false))) (hζ' (strandEnd c (k, true))) (hne k) hmem
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
      exact this.ne (by rw [← hζ q, ← e'])
  have hFend : ∀ k, F k.1.1 (ζ (strandEnd c (k, false))) =
        (B (k.1.1, k.1.2)).lift (spotPos c (strandEnd c (k, false)), 0) ∧
      F k.1.1 (ζ (strandEnd c (k, true))) =
        (B (k.1.1, k.1.2 + 1)).lift (spotPos c (strandEnd c (k, true)), 0) := fun k =>
    ⟨hFζ (strandEnd c (k, false)), hFζ (strandEnd c (k, true))⟩
  choose κ₀ hκ₀ hchord using fun k : Strand c => exists_faceChord_near
    (fun m => B (k.1.1, m)) (hFc k.1.1) (hFi _) (hFim _) (hFd _) (fun z hz => (hFdet _ z hz).1)
    (hFG _) (a := k.1.2) (b := k.1.2 + 1) (hζ (strandEnd c (k, false)))
    (hζ (strandEnd c (k, true))) (hFend k).1 (hFend k).2 (hne k)
    (hW (strandEnd c (k, false))) (hW (strandEnd c (k, true)))
  obtain ⟨κ, hκ, hκle⟩ : ∃ κ > (0 : ℝ), ∀ k, κ ≤ κ₀ k := by
    refine ⟨(insert 1 (Finset.univ.image κ₀)).min' (Finset.insert_nonempty _ _), ?_, fun k =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩
    rw [gt_iff_lt, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      exact hκ₀ k
  choose γ h₁ hinj h₃ h₄ h₅ h₆ h₇ h₈ h₉ hnear using fun k => hchord k κ ⟨hκ, hκle k⟩
  refine ⟨κ, hκ, γ, fun k => ⟨h₁ k, h₃ k, h₄ k, h₅ k, h₆ k, h₇ k, h₈ k, h₉ k⟩,
    fun k k' hf u hu v hv e => ?_⟩
  by_cases hkk : k = k'
  · subst hkk
    exact ⟨rfl, hinj k hu hv e⟩
  exfalso
  have hnear' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
      (∃ b, γ k u ∈ W (strandEnd c (k, b))) ∨ γ k u = F k.1.1 (seg k u) := fun k u hu => by
    rcases hnear k u hu with h | h | h
    exacts [.inl ⟨_, h⟩, .inl ⟨_, h⟩, .inr h]
  have hsepW : ∀ {k k' : Strand c} {b}, k.1.1 = k'.1.1 → k ≠ k' → ∀ {x v}, v ∈ Icc (0 : ℝ) 1 →
      x ∈ W (strandEnd c (k, b)) → x ≠ F k'.1.1 (seg k' v) := fun {k k' b} hf hkk x v hv hx e =>
    hx.2 (mem_biUnion (x := k') ⟨by rw [hend, hf], fun b' h => hkk
      (congrArg Prod.fst ((bijective_strandEnd c).1 h)).symm⟩ ⟨v, hv, e.symm⟩)
  rcases hnear' k u hu with ⟨b, hb⟩ | hb <;> rcases hnear' k' v hv with ⟨b', hb'⟩ | hb'
  · refine disjoint_left.1 (hUd (mem_range_self _) (mem_range_self _) fun h => ?_) hb.1 (e ▸ hb').1
    have hq := spotPoint_injOn (T := T) (B := B) ((hend k b).trans (hf.trans (hend k' b').symm))
      ((hFζ _).symm.trans (h.trans (hFζ _)))
    exact hkk (congrArg Prod.fst ((bijective_strandEnd c).1 hq))
  · exact hsepW hf hkk hv hb (e.trans hb')
  · exact hsepW hf.symm (Ne.symm hkk) hu hb' (e.symm.trans hb)
  · refine hdisj k k' hf hkk u hu v hv (hFi k.1.1 (hseg k u hu) (hseg k' v hv) ?_)
    rw [← hb, e, hb', hf]

variable (T c) in
/-- Chords for the strands of a colouring: half bands along all sides, the two at an interior edge
the halves of one band, and disjoint paths across the faces, one for each strand, between the
spots on the middle lines, which follow the fibres at their ends. -/
structure StrandChords where
  /-- The half bands. -/
  band : ∀ h, T.HalfBand h
  band_glue : ∀ h, T.gluing.glueSide h ≠ h → ∃ A : T.SideBand h, (band h).toFun = A.toFun ∧
    (band (T.gluing.glueSide h)).toFun = fun z => A.toFun (-z)
  /-- The speed at the ends. -/
  speed : ℝ
  speed_pos : 0 < speed
  /-- The path of a strand in the triangle. -/
  path : Strand c → ℝ → EuclideanSpace ℝ (Fin 2)
  continuousOn : ∀ k, ContinuousOn (path k) (Icc 0 1)
  start_mem : ∀ k, path k 0 ∈ stdTriangleSide k.1.2
  stop_mem : ∀ k, path k 1 ∈ stdTriangleSide (k.1.2 + 1)
  inside : ∀ k, ∀ u ∈ Ioo (0 : ℝ) 1, path k u ∈ stdTriangleInterior
  eventually_start : ∀ k, ∀ᶠ u in 𝓝[≥] (0 : ℝ),
    path k u = (band k.1).lift (spotPos c (strandEnd c (k, false)), speed * u)
  eventually_stop : ∀ k, ∀ᶠ u in 𝓝[≤] (1 : ℝ), path k u =
    (band (nextSide k.1)).lift (spotPos c (strandEnd c (k, true)), speed * (1 - u))
  smooth : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (T.face k.1.1 ∘ path k) (Icc 0 1)
  immersed : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
    ∃ L, HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (T.face k.1.1 ∘ path k) (Icc 0 1) u L ∧ L 1 ≠ 0
  eq_of_path_eq : ∀ k k', k.1.1 = k'.1.1 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
    path k u = path k' v → k = k' ∧ u = v

variable (T c) in
/-- Every colouring has chords for its strands. -/
theorem nonempty_strandChords : Nonempty (T.StrandChords c) := by
  obtain ⟨B, hB⟩ := T.exists_gluedHalfBands
  obtain ⟨κ, hκ, γ, hγ, hdis⟩ := exists_strandPaths (B := B) (c := c)
  exact ⟨⟨B, hB, κ, hκ, γ, fun k => (hγ k).1, fun k => (hγ k).2.1, fun k => (hγ k).2.2.1,
    fun k => (hγ k).2.2.2.1, fun k => (hγ k).2.2.2.2.1, fun k => (hγ k).2.2.2.2.2.1,
    fun k => (hγ k).2.2.2.2.2.2.1, fun k => (hγ k).2.2.2.2.2.2.2, hdis⟩⟩

end IdealTriangulation

end Canon

end
