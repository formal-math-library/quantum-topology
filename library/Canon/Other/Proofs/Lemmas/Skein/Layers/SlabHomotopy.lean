import Canon.Other.Proofs.Lemmas.Skein.Homotopy.MemberClass
import Canon.Other.Proofs.Lemmas.Skein.Layers.SmoothedStrip
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.Heights
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Homotopies inside a slab of heights

A piece of a link in a thickened surface along which the height has no critical point may be
moved by any homotopy of its projection that is fixed near its ends and meets no other point of
the link of the same height: the moved curves stay embedded. So every isotopy invariant that
forgets the framing takes the same value at both ends of such a homotopy.
-/

noncomputable section

open Set Filter Function Bundle Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {α : Type*} {f : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) → α}
  (hiso : ∀ L L', L.IsIsotopic L' → f L = f L')
  (hfree : ∀ (L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (e : Fin L.numComponents ≃ Fin L'.numComponents),
    (∀ i t, L'.curve (e i) t = L.curve i t) → f L = f L')

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- The height of a component of a link in a thickening is smooth. -/
lemma contDiff_height (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (i : Fin L.numComponents) : ContDiff ℝ ∞ fun u => ((L.curve i u).2 : ℝ) :=
  (contMDiff_iff_val.1
    (contMDiff_snd.comp (FramedLink.contMDiff_curve L i))).contDiff

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A curve in a thickening whose height has a derivative other than zero has non-zero velocity. -/
lemma curveVelocity_ne_zero_of_deriv_height {γ : ℝ → F × openUnitInterval} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) γ t)
    (h : deriv (fun u => ((γ u).2 : ℝ)) t ≠ 0) :
    curveVelocity (I.prod 𝓘(ℝ)) γ t ≠ 0 := by
  intro h0
  have hv : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun p : F × openUnitInterval => (p.2 : ℝ))
      (γ t) := ((contMDiff_subtype_val (n := ∞)).comp contMDiff_snd).mdifferentiableAt (by simp)
  refine h ?_
  rw [← curveVelocity_eq_deriv]
  show mfderiv 𝓘(ℝ) 𝓘(ℝ) ((fun p : F × openUnitInterval => (p.2 : ℝ)) ∘ γ) t (1 : ℝ) = (0 : ℝ)
  rw [mfderiv_comp t hv hγ]
  show mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) _ (γ t) (curveVelocity (I.prod 𝓘(ℝ)) γ t) = (0 : ℝ)
  rw [h0]
  exact map_zero _

include hiso hfree in
/-- Along a piece `(a, b)` of the component `i` on which the height has no critical point, a
homotopy `g` of the projection, fixed off the piece, that avoids all other points of the link of
the same height leaves every isotopy invariant that forgets the framing unchanged. -/
theorem invariant_eq_of_slabHomotopy (hE : finrank ℝ E = 2)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (i : Fin L.numComponents) {a b : ℝ}
    {g : ℝ × ℝ → F} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (hgper : ∀ s, Periodic (fun t => g (s, t)) 1) (hg0 : ∀ t, g (0, t) = (L.curve i t).1)
    (hout : ∀ s t : ℝ, (∀ k : ℤ, t - k ∉ Ioo a b) → g (s, t) = (L.curve i t).1)
    (hslope : ∀ t ∈ Icc a b, deriv (fun u => ((L.curve i u).2 : ℝ)) t ≠ 0)
    (havoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a b, ∀ (j : Fin L.numComponents) (u : ℝ),
      (j = i → ∀ k : ℤ, u - k ∉ Ioo a b) → (L.curve j u).2 = (L.curve i t).2 →
        (L.curve j u).1 ≠ g (s, t))
    (hcurve : ∀ t, L'.curve (e i) t = (g (1, t), (L.curve i t).2))
    (hother : ∀ j ≠ i, ∀ t, L'.curve (e j) t = L.curve j t) :
    f L = f L' := by
  classical
  have hperk : ∀ j (t : ℝ) (k : ℤ), L.curve j (t - k) = L.curve j t := fun j t k => by
    simpa using (FramedLink.periodic_curve L j).sub_int_mul_eq (x := t) k
  have hgk : ∀ s t (k : ℤ), g (s, t - k) = g (s, t) := fun s t k => by
    simpa using (hgper s).sub_int_mul_eq (x := t) k
  let pt : Fin L.numComponents → ℝ × ℝ → F × openUnitInterval := fun j p =>
    (if j = i then g p else (L.curve j p.2).1, (L.curve j p.2).2)
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun j p => TotalSpace.mk' (E × ℝ) (pt j p) 0
  have hpt : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) ∞ (pt j) := fun j => by
    have hL := (FramedLink.contMDiff_curve L j).comp
      (contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ))
    by_cases hj : j = i
    · exact (show pt j = fun p => (g p, (L.curve j p.2).2) from funext fun p => by
        simp [pt, hj]) ▸ hg.prodMk (contMDiff_snd.comp hL)
    · exact (show pt j = fun p => L.curve j p.2 from funext fun p => by simp [pt, hj]) ▸ hL
  have hΦ : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (Φ j) := fun j =>
    (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (I.prod 𝓘(ℝ)) : F × openUnitInterval → Type _)).comp (hpt j)
  have hptper : ∀ j s, Periodic (fun t => pt j (s, t)) 1 := fun j s t => by
    have h1 := hgper s t
    have h2 : L.curve j (t + 1) = L.curve j t := FramedLink.periodic_curve L j t
    simp only [pt, h1, h2]
  have hΦper : ∀ j s, Periodic (fun t => Φ j (s, t)) 1 := fun j s t =>
    congrArg (fun x => TotalSpace.mk' (E × ℝ) x 0) (hptper j s t)
  -- the moving points
  let mov : Fin L.numComponents → ℝ → Prop := fun j u => j = i ∧ ∃ k : ℤ, u - k ∈ Ioo a b
  have hstill : ∀ j s u, ¬mov j u → pt j (s, u) = L.curve j u := fun j s u h => by
    by_cases hj : j = i
    · subst hj
      simp only [pt, if_true, hout s u fun k hk => h ⟨rfl, k, hk⟩]
    · simp only [pt, if_neg hj]
  have hne : ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, (L.curve i t).2 = (L.curve i u).2 → t = u := by
    have key : ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, t < u → (L.curve i t).2 ≠ (L.curve i u).2 := by
      intro t ht u hu htu heq
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero htu
        ((contDiff_height L i).continuous.continuousOn) (congrArg Subtype.val heq)
      exact hslope c ⟨ht.1.le.trans hc.1.le, hc.2.le.trans hu.2.le⟩ hc0
    intro t ht u hu heq
    rcases lt_trichotomy t u with h | h | h
    exacts [absurd heq (key t ht u hu h), h, absurd heq.symm (key u hu t ht h)]
  have hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j t l u, mov j t → ¬mov l u →
      pt j (s, t) ≠ pt l (s, u) := by
    rintro s hs j t l u ⟨rfl, k, hk⟩ hlu heq
    rw [hstill l s u hlu] at heq
    simp only [pt, if_true] at heq
    refine havoid s hs (t - k) hk l u (fun hl k' hk' => hlu ⟨hl, k', hk'⟩) ?_ ?_
    · rw [hperk, ← heq]
    · rw [hgk, ← heq]
  have hemb : ∀ s ∈ uIcc (0 : ℝ) 1, ∀ j t, IsEmbeddedAt (I.prod 𝓘(ℝ)) Φ (j, s, t) := by
    intro s hs j t
    rw [uIcc_of_le zero_le_one] at hs
    refine ⟨?_, fun l u heq => ?_⟩
    · show curveVelocity (I.prod 𝓘(ℝ)) (fun u => pt j (s, u)) t ≠ 0
      have hd : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => pt j (s, u)) t :=
        ((hpt j).comp ((contDiff_prodMk_right s).contMDiff)).mdifferentiableAt (by simp)
      by_cases h : j = i ∧ ∃ k : ℤ, t - k ∈ Icc a b
      · obtain ⟨rfl, k, hk⟩ := h
        refine curveVelocity_ne_zero_of_deriv_height hd ?_
        simp only [pt]
        have he : (fun u => ((L.curve j u).2 : ℝ)) = fun u => ((L.curve j (u - k)).2 : ℝ) :=
          funext fun u => by rw [hperk]
        rw [he]
        rw [deriv_comp_sub_const (f := fun u => ((L.curve j u).2 : ℝ))]
        exact hslope _ hk
      · have hev : (fun u => pt j (s, u)) =ᶠ[𝓝 t] L.curve j := by
          by_cases hj : j = i
          · subst hj
            have hr : b < a + Int.fract (t - a) := not_le.1 fun hle => h ⟨rfl, ⌊t - a⌋, by
              rw [show t - (⌊t - a⌋ : ℝ) = a + Int.fract (t - a) by rw [Int.fract]; ring]
              exact ⟨by simp, hle⟩⟩
            have hc : ContinuousAt (fun u : ℝ => u - (⌊t - a⌋ : ℝ)) t := by fun_prop
            filter_upwards [hc.eventually_mem (isOpen_Ioo.mem_nhds
              (show t - (⌊t - a⌋ : ℝ) ∈ Ioo b (a + 1) from ⟨by
                rw [show t - (⌊t - a⌋ : ℝ) = a + Int.fract (t - a) by rw [Int.fract]; ring]
                exact hr, by linarith [Int.lt_floor_add_one (t - a)]⟩))] with u hu
            refine hstill j s u fun ⟨_, k, hk⟩ => ?_
            have h1 : ((⌊t - a⌋ : ℤ) : ℝ) < k := by linarith [hu.1, hk.2]
            have h2 : (k : ℝ) < ((⌊t - a⌋ : ℤ) : ℝ) + 1 := by linarith [hu.2, hk.1]
            norm_cast at h1 h2
            omega
          · exact Eventually.of_forall fun u => hstill j s u fun hm => hj hm.1
        rw [curveVelocity, hev.mfderiv_eq]
        exact fun h0 => (L.isFramedLinkBand.independent j t).ne_zero 0 h0
    · change pt j (s, t) = pt l (s, u) at heq
      show j = l ∧ _
      by_cases hjt : mov j t <;> by_cases hlu : mov l u
      · obtain ⟨rfl, k, hk⟩ := hjt
        obtain ⟨rfl, k', hk'⟩ := hlu
        refine ⟨rfl, k' - k, ?_⟩
        have := hne _ hk _ hk' (by
          rw [hperk, hperk]
          exact (congrArg Prod.snd heq :))
        push_cast
        linarith
      · exact absurd heq (hcross s hs j t l u hjt hlu)
      · exact absurd heq.symm (hcross s hs l u j t hlu hjt)
      · rw [hstill j s t hjt, hstill l s u hlu] at heq
        exact L.isFramedLinkBand.injective j l t u heq
  have hE3 : finrank ℝ (E × ℝ) = 3 := by rw [finrank_prod, hE, finrank_self]
  refine invariant_eq_of_forall_isEmbeddedAt hiso hfree hE3 hΦ hΦper hemb
    (L := L) (L' := L') ⟨Equiv.refl _, fun j t => ?_⟩ ⟨e.symm, fun j t => ?_⟩
  · show L.curve j t = pt j (0, t)
    by_cases hj : j = i
    · subst hj; simp only [pt, if_true, hg0]
    · simp only [pt, if_neg hj]
  · show L'.curve j t = pt (e.symm j) (1, t)
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    by_cases hj : j = i
    · subst hj; simp only [pt, if_true, hcurve]
    · simp only [pt, if_neg hj, hother j hj]

include hiso hfree in
/-- Monotone slab lemma: a piece of a link along which the height is strictly monotone may be
replaced by any piece at the same heights whose projection is homotopic to it, relative to the
ends, in an open set free of the projections of the other points of the link of these heights. -/
theorem invariant_eq_of_pieceHomotopy (hE : finrank ℝ E = 2)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (i : Fin L.numComponents)
    {a b a' b' : ℝ} (ha : a' < a) (hab : a ≤ b) (hb : b < b') (hlen : b' - a' < 1)
    (hslope : ∀ t ∈ Icc a' b', deriv (fun u => ((L.curve i u).2 : ℝ)) t ≠ 0)
    {W : Set F} (hW : IsOpen W)
    (hmargin : ∀ t ∈ Icc a' b', t ∉ Ioo a b → (L.curve i t).1 ∈ W)
    (havoid : ∀ t ∈ Ioo a' b', ∀ (j : Fin L.numComponents) (u : ℝ),
      (j = i → ∀ k : ℤ, u - k ∉ Ioo a' b') → (L.curve j u).2 = (L.curve i t).2 →
        (L.curve j u).1 ∉ W)
    (hheight : ∀ t, (L'.curve (e i) t).2 = (L.curve i t).2)
    (hsame : ∀ t ∈ Icc b (a + 1), L'.curve (e i) t = L.curve i t)
    (hother : ∀ j ≠ i, ∀ t, L'.curve (e j) t = L.curve j t) (G : ℝ × ℝ → F)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc a b)) (hGW : ∀ p ∈ Icc 0 1 ×ˢ Icc a b, G p ∈ W)
    (hG0 : ∀ t ∈ Icc a b, G (0, t) = (L.curve i t).1)
    (hG1 : ∀ t ∈ Icc a b, G (1, t) = (L'.curve (e i) t).1)
    (hGa : ∀ s ∈ Icc (0 : ℝ) 1, G (s, a) = (L.curve i a).1)
    (hGb : ∀ s ∈ Icc (0 : ℝ) 1, G (s, b) = (L.curve i b).1) :
    f L = f L' := by
  have hP : ∀ (K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) j,
      ContMDiff 𝓘(ℝ) I ∞ fun t => (K.curve j t).1 := fun K j =>
    contMDiff_fst.comp (FramedLink.contMDiff_curve K j)
  have hPper : ∀ (K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) j,
      Periodic (fun t => (K.curve j t).1) 1 := fun K j t =>
    congrArg Prod.fst (FramedLink.periodic_curve K j t)
  obtain ⟨g, hg, hgper, hg0, hg1, hgout, hgW⟩ := exists_smooth_pieceHomotopy (hP L i) (hP L' (e i))
    (hPper L i) (hPper L' (e i)) ha hab hb hlen
    (fun t ht => congrArg Prod.fst (hsame t ht)) hW hmargin G hG hGW hG0 hG1 hGa hGb
  have hout : ∀ s t : ℝ, (∀ k : ℤ, t - k ∉ Ioo a' b') → g (s, t) = (L.curve i t).1 := by
    intro s
    -- the open piece and its ends, by continuity
    have hcl : ∀ x ∈ ({a', b'} : Set ℝ), g (s, x) = (L.curve i x).1 := by
      have hend : ∀ (x : ℝ) (S : Set ℝ), x ∈ closure S → S ⊆ {t | ∀ k : ℤ, t - k ∉ Icc a' b'} →
          g (s, x) = (L.curve i x).1 := fun x S hx hS =>
        (EqOn.closure (f := fun u => g (s, u)) (g := fun u => (L.curve i u).1)
          (fun u hu => hgout s u (hS hu)) (hg.continuous.comp (by fun_prop))
          (hP L i).continuous) hx
      rintro x (rfl | rfl)
      · refine hend x (Ioo (b' - 1) x) ?_ fun u hu k hk => ?_
        · rw [closure_Ioo (by linarith)]; exact right_mem_Icc.2 (by linarith)
        · have h1 : (k : ℝ) < 0 := by linarith [hu.2, hk.1]
          have h2 : (-1 : ℝ) < k := by linarith [hu.1, hk.2]
          norm_cast at h1 h2
          omega
      · refine hend x (Ioo x (a' + 1)) ?_ fun u hu k hk => ?_
        · rw [closure_Ioo (by linarith)]; exact left_mem_Icc.2 (by linarith)
        · have h1 : (0 : ℝ) < k := by linarith [hu.1, hk.2]
          have h2 : (k : ℝ) < 1 := by linarith [hu.2, hk.1]
          norm_cast at h1 h2
          omega
    intro t ht
    by_cases h : ∃ k : ℤ, t - k ∈ Icc a' b'
    · obtain ⟨k, hk⟩ := h
      have hx : t - k ∈ ({a', b'} : Set ℝ) := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hk with h | h | h
        exacts [.inl h, .inr h, absurd h (ht k)]
      have h1 := hcl _ hx
      have h2 : g (s, t - k) = g (s, t) := by simpa using (hgper s).sub_int_mul_eq (x := t) k
      rwa [h2, show (L.curve i (t - k)).1 = (L.curve i t).1 by
        simpa using (hPper L i).sub_int_mul_eq (x := t) k] at h1
    · exact hgout s t (not_exists.1 h)
  refine invariant_eq_of_slabHomotopy hiso hfree hE e i (a := a') (b := b') hg hgper
    hg0 hout hslope (fun s hs t ht j u hju heq hmem => ?_)
    (fun t => Prod.ext (hg1 t).symm (hheight t)) hother
  exact havoid t ht j u hju heq (hmem ▸ hgW (s, t) ⟨hs, Ioo_subset_Icc_self ht⟩)

end Canon.Skein
