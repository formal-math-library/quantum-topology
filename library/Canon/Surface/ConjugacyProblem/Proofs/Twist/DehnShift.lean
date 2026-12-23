/-
Twists along a multicurve shift the twists of crossing lines by their exponents.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandImage
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Relative
import Canon.Surface.ConjugacyProblem.Proofs.Twist.DehnLift
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Additive
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Shift

/-!
# Twists along a multicurve shift twists

For lines over the classes of a multicurve with a chosen side there is one automorphism, induced
by twists along disjoint bands, which fixes the classes missing the multicurve and shifts the
twist against each of these lines, measured from the chosen side, by the given number up to two.

## Main results

* `NormalSurfaces.Conjugacy.Line.exists_adapted_band`: a band with core and direction of a line.
* `NormalSurfaces.Conjugacy.exists_line_inPosition`: lines in position with disjoint cores.
* `NormalSurfaces.Conjugacy.exists_line_image`: images of lines.
* `NormalSurfaces.Conjugacy.MarkedSurface.exists_twist_shift`: the automorphism.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff Pointwise
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier} (hp : IsCoveringMap p) (hps : Surjective p)

include hp hps

/-- **A band with the core and the direction of a line**, inside a given band about a homotopic
curve, and the line over it with the same ends and transformation. -/
theorem Line.exists_adapted_band (L₀ : Line p) {q : ElementClass G}
    (hL₀ : M.Carries L₀.curve q) {e : ℝ × ℝ → M.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hcore : M.Carries (he.parallel 0) q) :
    ∃ (e' : ℝ × ℝ → M.carrier) (he' : IsAnnularBand (𝓡 2) e') (L : Line p),
      Set.range e' = Set.range e ∧ M.Carries (he'.parallel 0) q ∧
      L.curve = he'.parallel 0 ∧ L.elt = L₀.elt ∧
      ∀ g k : Canon.deckTransformations p,
        SameEnds L.range g k ↔ SameEnds L₀.range g k := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨L, hL, helt, hends⟩ := L₀.exists_line_of_isHomotopicTo o hp hps hL₀.not_null
    (hcore.isHomotopicTo hL₀)
  rcases helt with helt | helt
  · exact ⟨e, he, L, rfl, hcore, hL, helt, hends⟩
  have hrev : (he.comp_neg.parallel 0).IsHomotopicTo (he.parallel 0) := by
    refine ⟨-1, .inr rfl, ?_⟩
    rw [show (fun t => he.parallel 0 (-1 * t)) = (he.comp_neg.parallel 0).toFun from
      funext fun t => by
        show e (-1 * t, 0) = e (-(t, (0 : ℝ)))
        rw [Prod.neg_mk, neg_zero, neg_one_mul]]
    exact LoopHomotopic.refl (he.comp_neg.parallel 0).contMDiff_toFun.continuous
      (he.comp_neg.parallel 0).periodic
  refine ⟨fun q => e (-q), he.comp_neg, ⟨he.comp_neg.parallel 0,
    L.lift.comp ⟨fun t => -t, continuous_neg⟩, L.elt⁻¹, fun t => ?_, fun t => ?_⟩,
    Set.Subset.antisymm (range_comp_subset_range _ e) fun _ ⟨r, hr⟩ => ⟨-r, by simpa using hr⟩,
    hcore.of_isHomotopicTo hrev, rfl, inv_eq_iff_eq_inv.2 helt, fun g k => ?_⟩
  · show p (L.lift (-t)) = e (-(t, (0 : ℝ)))
    rw [L.proj, hL]
    show e (-t, 0) = e (-t, -0)
    rw [neg_zero]
  · show L.lift (-(t + 1)) = L.elt⁻¹ • L.lift (-t)
    rw [eq_inv_smul_iff, ← L.add_one]
    congr 1
    ring
  · show SameEnds (Set.range (L.lift ∘ fun t => -t)) g k ↔ _
    rw [Surjective.range_comp neg_surjective]
    exact hends g k

/-- **A line in position with disjoint cores**, with the same ends. -/
theorem exists_line_inPosition {ι : Type} [Finite ι] {d : ι → SimpleClosedCurve (𝓡 2) M.carrier}
    (hd : SimpleClosedCurve.IsMinimalFamily d)
    (hnull : ∀ i z, ¬ LoopHomotopic (d i).toFun fun _ => z)
    {q : ElementClass G} (X : Line p) (hX : M.Carries X.curve q) :
    ∃ X₁ : Line p, M.Carries X₁.curve q ∧ (X₁.elt = X.elt ∨ X₁.elt = X.elt⁻¹) ∧
      (∀ g k : Canon.deckTransformations p, SameEnds X₁.range g k ↔ SameEnds X.range g k) ∧
      ∀ (D : Line p) i, D.curve = d i → InPosition D X₁ := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨a, hgen, hhom, hmin⟩ := exists_homotopic_isMinimalWith o hd hX.not_null
  obtain ⟨X₁, hc, helt, hends⟩ := X.exists_line_of_isHomotopicTo o hp hps hX.not_null hhom
  subst hc
  exact ⟨X₁, hX.of_isHomotopicTo hhom, helt, hends, fun D i hD =>
    ⟨hD ▸ (hgen.transverse i).symm, hD ▸ (hmin i).2, hD ▸ (hmin i).1, hD ▸ hnull i,
      (hX.of_isHomotopicTo hhom).not_null⟩⟩

/-- A line over a core which is disjoint from a line over a core is beside it. -/
theorem isBeside_of_cores {ι : Type} {q : ι → ElementClass G} (hq : Injective q)
    {d : ι → SimpleClosedCurve (𝓡 2) M.carrier} (hd : ∀ i, M.Carries (d i) (q i)) {L D : Line p}
    {i j : ι} (hL : L.curve = d i) (hD : D.curve = d j) (hDL : Disjoint D.range L.range) :
    IsBeside L D := by
  refine ⟨hDL, fun k hk hmem => ?_⟩
  have hkeep := D.smul_range_eq_of_mem hp (mem_range_self 0) hmem
  have hhom := isHomotopicTo_of_zpow_smul_range_eq hp (hL ▸ (hd i).not_null)
    (hD ▸ (hd j).not_null) hk hkeep
  rw [hL, hD] at hhom
  obtain rfl : i = j := hq ((hd i).unique ((hd j).of_isHomotopicTo hhom))
  obtain ⟨δ, rfl⟩ := Line.exists_smul_eq hp hps (L := L) (hD.trans hL.symm)
  rw [Line.smul_range] at hkeep
  have heq := eq_of_zpow_smul_range_eq hp hps (hL ▸ (hd i).not_null) δ hk hkeep
  rw [Line.smul_range, heq] at hDL
  exact disjoint_left.1 hDL (mem_range_self 0) (mem_range_self 0)

omit hp hps in
/-- A homeomorphism joined to the identity off the curves of a minimal family fixes the classes
which do not meet their classes. -/
theorem MarkedSurface.smul_eq_of_track {ι : Type} [Finite ι]
    {d : ι → SimpleClosedCurve (𝓡 2) M.carrier} (hd : SimpleClosedCurve.IsMinimalFamily d)
    {c : ι → M.Curve} (hc : ∀ i, M.Carries (d i) (c i).1) {Φ : M.carrier → M.carrier}
    {φ : MulAut (SurfaceGroup G)}
    (hφ : ∀ (γ : ℝ → M.carrier) y, LoopRepresents γ (M.elt y) →
      LoopRepresents (fun t => Φ (γ t)) (M.elt (φ y)))
    {H : ℝ × M.carrier → M.carrier}
    (hH : ContinuousOn H (univ ×ˢ {z | ∀ i t, d i t ≠ z})) (hH0 : ∀ z, H (0, z) = Φ z)
    (hH1 : ∀ z, (∀ i t, d i t ≠ z) → H (1, z) = z) {x : M.Curve}
    (hx : ∀ i, M.inter (c i) x = 0) : φ • x = x := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ, hγ⟩ := x.2
  obtain ⟨a, hgen, hhom, hmin⟩ := exists_homotopic_isMinimalWith o hd hγ.not_null
  have ha := hγ.of_isHomotopicTo hhom
  have hoff : ∀ t i r, d i r ≠ a t := fun t i r h => by
    have h0 := hx i
    rw [inter_eq_ncard (hc i) ha (hgen.transverse i).symm (hmin i).2,
      ncard_eq_zero (finite_inter_range o (hgen.transverse i).symm)] at h0
    exact h0.subset ⟨⟨r, rfl⟩, t, h.symm⟩
  obtain ⟨z, hz, hzq, hrep⟩ := ha
  have hloop : LoopRepresents a.toFun (M.elt (φ z)) := by
    let K : C(ℝ × ℝ, M.carrier) := ⟨fun w => H (w.1, a w.2), hH.comp_continuous
      (continuous_fst.prodMk (a.contMDiff_toFun.continuous.comp continuous_snd))
      fun w => ⟨trivial, hoff w.2⟩⟩
    have hk := LoopRepresents.of_homotopy (H := K)
      (fun u t => congrArg (fun z => H (u, z)) (a.periodic t))
      (show LoopRepresents (fun t => K (0, t)) (M.elt (φ z)) by
        simpa [K, hH0] using! hφ _ _ hrep)
    simpa [K, fun t => hH1 _ (hoff t)] using! hk
  have himg : M.Carries a (φ • x.1) :=
    ⟨φ z, (map_ne_one_iff _ φ.injective).2 hz, hzq ▸ rfl, hloop⟩
  exact Subtype.ext (Carries.unique himg ⟨z, hz, hzq, hrep⟩)

/-- **Ends beyond one core have positions which differ by the translation**, up to one. -/
theorem natAbs_endPos_sub_conj_le {ι : Type} {d : ι → SimpleClosedCurve (𝓡 2) M.carrier}
    {q : ι → ElementClass G} (hq : Injective q) (hd : ∀ i, M.Carries (d i) (q i))
    {L D X₁ Y₁ : Line p}
    {i j : ι} (hL : L.curve = d i) (hD : D.curve = d j) (hDL : Disjoint D.range L.range)
    (hX₁pos : ∀ (D : Line p) i, D.curve = d i → InPosition D X₁)
    (hX₁L : (L.range ∩ X₁.range).Nonempty) (hY₁pos : InPosition L Y₁)
    (hY₁L : (L.range ∩ Y₁.range).Nonempty) {h f : Canon.deckTransformations p}
    (hh : h = Y₁.elt ∨ h = Y₁.elt⁻¹) (m : ℤ)
    (hD' : ∀ τ', IsSide p D.lift τ' → ∀ v ∈ L.range,
      (∀ w, ∀ᶠ k : ℕ in atTop, f ^ k • w ∉ D.range ∧ τ' (f ^ k • w) = !τ' v) ∧
      ∀ w, ∀ᶠ k : ℕ in atTop, (L.elt ^ m * h * (L.elt ^ m)⁻¹) ^ k • w ∉ D.range ∧
        τ' ((L.elt ^ m * h * (L.elt ^ m)⁻¹) ^ k • w) = !τ' v) :
    (endPos L.elt X₁.range f - (endPos L.elt X₁.range h + m)).natAbs ≤ 1 := by
  have hmoves : IsBeside L D := isBeside_of_cores hp hps hq hd hL hD hDL
  obtain ⟨τ', a, hτ', hLa, hγ, -⟩ := hmoves.exists_side hp
  have ha := hLa _ (mem_range_self (0 : ℝ))
  have mk : ∀ {f : Canon.deckTransformations p}, (∀ w, ∀ᶠ k : ℕ in atTop,
      f ^ k • w ∉ D.range ∧ τ' (f ^ k • w) = !τ' (L.lift 0)) → EndsBeyond L D f :=
    fun hf => ⟨hmoves, (hτ'.sameEnds_iff hf hf).2 rfl, fun hs => by
      simpa [ha] using (hτ'.sameEnds_iff hf hγ).1 hs⟩
  obtain ⟨h₁, h₂⟩ := hD' τ' hτ' _ (mem_range_self (0 : ℝ))
  have key := (mk h₁).natAbs_endPos_sub_le hp hps (mk h₂) (hX₁pos L i hL) hX₁L
    (hX₁pos D j hD)
  rwa [endPos_conj_zpow (fun m => (hY₁pos.endsBeyond hp hps hY₁L hh
    ).not_behind_iff hp hps (hX₁pos L i hL) hX₁L (hX₁pos (h • L) i hL) m)] at key

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] hp hps in
/-- **The image of a line** under a diffeomorphism with a lift which keeps the line `L`: a line
which crosses `L` as it does, with twists read through the lift. -/
theorem exists_line_image (Φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) {Ψ : E ≃ₜ E}
    {θ : Canon.deckTransformations p ≃* Canon.deckTransformations p}
    (hΨp : ∀ u, p (Ψ u) = Φ.toHomeomorph.symm (p u))
    (hθ : ∀ (g : Canon.deckTransformations p) u, Ψ (g • u) = θ g • Ψ u) {L X₁ : Line p}
    (hθL : θ L.elt = L.elt) (hΨL : Ψ '' L.range = L.range) (hX₁c : Crosses L.range X₁.elt) :
    ∃ X' : Line p, X'.curve = X₁.curve.image Φ.contMDiff Φ.injective (fun z =>
        (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective) ∧
      Crosses L.range X'.elt ∧
      ∀ g, lineTwist L.elt X'.range g = lineTwist L.elt X₁.range (θ g) := by
  have hθ' : ∀ (g : Canon.deckTransformations p) u, Ψ.symm (g • u) = θ.symm g • Ψ.symm u :=
    fun g u => Ψ.injective (by
      rw [hθ, Ψ.apply_symm_apply, Ψ.apply_symm_apply, MulEquiv.apply_symm_apply])
  obtain ⟨X', hX'c, hX'r, hX'e⟩ := X₁.exists_line_map Ψ.symm θ.symm hθ' (f := Φ)
    (fun u => Φ.toHomeomorph.symm.injective (by
      rw [← hΨp, Ψ.apply_symm_apply]
      exact (Φ.toHomeomorph.symm_apply_apply _).symm))
    (a := X₁.curve.image Φ.contMDiff Φ.injective fun z =>
      (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective) fun t => rfl
  have hLsymm : Ψ.symm '' L.range = L.range := by
    conv_lhs => rw [← hΨL]
    exact Ψ.symm_image_image _
  have hmap : ∀ g k, SameEnds L.range (θ.symm g) (θ.symm k) ↔ SameEnds L.range g k := fun g k => by
    conv_lhs => rw [← hLsymm]
    exact sameEnds_map Ψ.symm θ.symm.toMonoidHom hθ'
  refine ⟨X', hX'c, ?_, fun g => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hX₁c
    rw [hX'e]
    refine ⟨(hmap _ _).2 h₁, ?_, fun hs => h₃ ?_⟩
    · rw [← map_inv]
      exact (hmap _ _).2 h₂
    · rw [← map_inv] at hs
      exact (hmap _ _).1 hs
  · rw [hX'r]
    have := lineTwist_map (S := X₁.range) (g := θ g) Ψ.symm θ.symm.toMonoidHom hθ' L.elt
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
    rwa [show θ.symm L.elt = L.elt from θ.symm_apply_eq.2 hθL.symm] at this

/-- **Twists along a multicurve shift twists.** -/
theorem MarkedSurface.exists_twist_shift {F₀ C : Finset M.Curve}
    (hC : (M.curveData F₀).IsMulti C) (s : M.Curve → ℤ) (L₀ : C → Line p)
    (hL₀ : ∀ c : C, M.Carries (L₀ c).curve c.1.1) (s₀ : C → Canon.deckTransformations p)
    (hs₀ : ∀ c, SameEnds (L₀ c).range (s₀ c) (s₀ c)) :
    ∃ φ : MulAut (SurfaceGroup G), (∀ x, (∀ c ∈ C, M.inter c x = 0) → φ • x = x) ∧
      ∀ (c : C) (x : M.Curve) (X : Line p), M.Carries X.curve x.1 →
        Crosses (L₀ c).range X.elt →
        ∃ X' : Line p, M.Carries X'.curve (φ • x).1 ∧ Crosses (L₀ c).range X'.elt ∧
          ∀ (y : M.Curve) (Y : Line p), M.Carries Y.curve y.1 →
            ∀ g, (g = Y.elt ∨ g = Y.elt⁻¹) → Crosses (L₀ c).range g →
              SameEnds (L₀ c).range g (s₀ c) →
              (lineTwist (L₀ c).elt X'.range g -
                (lineTwist (L₀ c).elt X.range g - s c.1)).natAbs ≤ 2 := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨e₀, he₀, hdis₀, hcar₀⟩ := M.exists_bands_of_isMulti hC
  choose e he L hrange hcar hL helt hends using fun c =>
    (L₀ c).exists_adapted_band hp hps (hL₀ c) (he₀ c) (hcar₀ c)
  have hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j)) := fun i j hij => by
    show Disjoint (range (e i)) (range (e j))
    rw [hrange, hrange]
    exact hdis₀ hij
  -- the cores form a minimal family
  set d : C → SimpleClosedCurve (𝓡 2) M.carrier := fun c => (he c).parallel 0
  have hdd : ∀ {i j}, i ≠ j → Disjoint (d i).range (d j).range := fun {i j} hij =>
    (hdis hij).mono (by rintro _ ⟨t, rfl⟩; exact mem_range_self _)
      (by rintro _ ⟨t, rfl⟩; exact mem_range_self _)
  have hd : SimpleClosedCurve.IsMinimalFamily d :=
    ⟨fun i j hij a b h => absurd (mem_range_self b)
        (disjoint_left.1 (hdd hij) ⟨a, h⟩),
      fun i j hij ψ _ => by simp [(hdd hij).inter_eq],
      fun i j k hij _ _ => by rw [(hdd hij).inter_eq]; exact disjoint_bot_left⟩
  -- the exponents, read from the chosen sides
  choose τ hτ using fun c => exists_isSide o hp (L c)
  choose b₀ hb₀ using fun c => (hτ c).exists_eventually (g := s₀ c)
    ((L c).zpow_notMem_of_sameEnds hp ((hends c _ _).2 (hs₀ c))) ((L c).smul_lift_zero_mem hp)
  choose B D₀ hD₀ hB0 hBp hBδ hD₀B using fun c => exists_bandLift hp he c (u := (L c).lift 0)
    (a := 0) (by rw [(L c).proj, hL]; rfl)
  let n : C → ℤ := fun c => if b₀ c = τ c (B c (0, 1 / 2)) then s c.1 else -s c.1
  obtain ⟨Φ, hband, hout⟩ := exists_twist_diffeomorph he hdis n
  have hband' : ∀ c q, Φ.toHomeomorph.symm (e c q) = e c (Band.shear ((-n) c) q) := fun c q => by
    apply Φ.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    show e c q = Φ (e c (Band.shear (-n c) q))
    rw [hband, ← Band.shear_add, add_neg_cancel]
    simp [Band.shear]
  have hout' : ∀ z, (∀ c, z ∉ range (e c)) → Φ.toHomeomorph.symm z = z := fun z hz =>
    Φ.toHomeomorph.injective (by rw [Homeomorph.apply_symm_apply]; exact (hout z hz).symm)
  obtain ⟨φ, hφ⟩ := M.exists_mulAut_of_homeomorph Φ.toHomeomorph
  have himage : ∀ {γ : SimpleClosedCurve (𝓡 2) M.carrier} {q}, M.Carries γ q →
      M.Carries (γ.image Φ.contMDiff Φ.injective fun z =>
        (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective) (φ • q) := by
    rintro γ q ⟨x, hx, rfl, hrep⟩
    exact ⟨φ x, (map_ne_one_iff _ φ.injective).2 hx, rfl, hφ γ x hrep⟩
  refine ⟨φ, fun x hx => ?_, fun c x X hX hXc => ?_⟩
  · -- off the cores the twists are joined to the identity
    obtain ⟨H, hH, hH0, hH1, -, -⟩ := exists_twistTrack he hdis n (Φ := Φ) hband hout
    exact M.smul_eq_of_track hd hcar hφ hH hH0 hH1 fun c => hx c.1 c.2
  -- the lift along the line
  obtain ⟨Ψ, θ, hΨp, hθ, hθL, hΨL, hbeyond⟩ := exists_twistLift o hp hps he hdis (-n)
    Φ.toHomeomorph.symm hband' hout' (hL c) (hτ c) (B c) (hB0 c) (hBp c)
  obtain ⟨X₁, hX₁, hX₁e, hX₁ends, hX₁pos⟩ :=
    exists_line_inPosition hp hps hd (fun i => (hcar i).not_null) X hX
  have hcross : ∀ {h : Canon.deckTransformations p}, Crosses (L₀ c).range h →
      Crosses (L c).range h := fun hh =>
    ⟨(hends c _ _).2 hh.1, (hends c _ _).2 hh.2.1, fun hs => hh.2.2 ((hends c _ _).1 hs)⟩
  have hsymm : ∀ {h h' : Canon.deckTransformations p}, (h' = h ∨ h' = h⁻¹) →
      Crosses (L c).range h → Crosses (L c).range h' := by
    rintro h h' (rfl | rfl) hh
    exacts [hh, hh.inv]
  have hX₁c := hsymm hX₁e (hcross hXc)
  have hX₁L : ((L c).range ∩ X₁.range).Nonempty :=
    ((hX₁pos (L c) c (hL c)).crosses_iff o hp hps).1 hX₁c
  obtain ⟨X', hX'c, hX'L, hX't⟩ := exists_line_image Φ hΨp hθ hθL hΨL hX₁c
  refine ⟨X', hX'c ▸ himage hX₁, ⟨(hends c _ _).1 hX'L.1, (hends c _ _).1 hX'L.2.1,
    fun hs => hX'L.2.2 ((hends c _ _).2 hs)⟩, fun y Y hY g hg hgc hgs => ?_⟩
  obtain ⟨Y₁, hY₁, hY₁e, -, hY₁pos⟩ :=
    exists_line_inPosition hp hps hd (fun i => (hcar i).not_null) Y hY
  have hg₁ : g = Y₁.elt ∨ g = Y₁.elt⁻¹ := by
    rcases hY₁e with h | h <;> rcases hg with h' | h' <;> simp [h, h']
  have hY₁L : ((L c).range ∩ Y₁.range).Nonempty := ((hY₁pos (L c) c (hL c)).crosses_iff o hp hps).1
    (hsymm (by rcases hg₁ with h | h <;> simp [h]) (hcross hgc))
  -- the positions of both ends
  have hend : ∀ h, (h = Y₁.elt ∨ h = Y₁.elt⁻¹) → ∀ b,
      (∀ u, ∀ᶠ k : ℕ in atTop, h ^ k • u ∉ (L c).range ∧ τ c (h ^ k • u) = b) →
      (endPos (L c).elt X₁.range (θ h) - (endPos (L c).elt X₁.range h +
        (if b = τ c (B c (0, 1 / 2)) then -n c else 0))).natAbs ≤ 1 := by
    intro h hh b hb
    obtain ⟨D, ⟨j, hD⟩, hDL, hD'⟩ := hbeyond Y₁ (fun D i hD => hY₁pos D i hD) hY₁L h hh b hb
    exact natAbs_endPos_sub_conj_le hp hps (d := d) (q := fun i : C => i.1.1)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) hcar (hL c) hD hDL hX₁pos hX₁L
      (hY₁pos (L c) c (hL c)) hY₁L hh _ hD'
  obtain ⟨b, hb, hb'⟩ : ∃ b,
      (∀ u, ∀ᶠ k : ℕ in atTop, g ^ k • u ∉ (L c).range ∧ τ c (g ^ k • u) = b) ∧
      ∀ u, ∀ᶠ k : ℕ in atTop, g⁻¹ ^ k • u ∉ (L c).range ∧ τ c (g⁻¹ ^ k • u) = !b :=
    (hY₁pos (L c) c (hL c)).exists_bit hp hps hY₁L (hτ c) hg₁
  obtain rfl : b = b₀ c := ((hτ c).sameEnds_iff hb (hb₀ c)).1 ((hends c _ _).2 hgs)
  have h₁ := hend g hg₁ _ hb
  have h₂ := hend g⁻¹ (by rcases hg₁ with h | h <;> simp [h]) _ hb'
  have hmap : lineTwist (L₀ c).elt X'.range g = lineTwist (L₀ c).elt X₁.range (θ g) := by
    rw [← helt c, hX't]
  rw [hmap, ← lineTwist_congr hX₁ends, ← helt c, lineTwist, lineTwist, ← map_inv]
  simp only [n] at h₁ h₂
  by_cases hup : b₀ c = τ c (B c (0, 1 / 2))
  · have hne : ¬ (!b₀ c) = τ c (B c (0, 1 / 2)) := by rw [← hup]; simp
    rw [if_pos hup, if_pos hup] at h₁
    rw [if_neg hne] at h₂
    omega
  · have hne : (!b₀ c) = τ c (B c (0, 1 / 2)) := (Bool.eq_not.2 (Ne.symm hup)).symm
    rw [if_neg hup] at h₁
    rw [if_pos hne, if_neg hup, neg_neg] at h₂
    omega

end NormalSurfaces.Conjugacy

end
