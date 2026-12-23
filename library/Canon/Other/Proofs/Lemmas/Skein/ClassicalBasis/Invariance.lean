import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxChain
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxExistence
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ReparamTransport
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyCrossingless

/-!
# Isotopy invariance of what graph moves keep

Every diagram without crossings is isotopic to one in general position with a given diagram. A
function of diagrams without crossings in general position with a diagram without crossings that
depends on the points only and is kept by graph moves takes one value on isotopic diagrams: near a
diagram all small perturbations in general position differ by graph moves, so their value is
locally constant along isotopies.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_isotopic_isInGeneralPosition`: general position exists.
* `Canon.MarkedSurface.CurveDiagram.eq_of_isIsotopic_of_isGraphMove`: invariance under isotopy.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B B' : CurveDiagram S}

/-- The curves of the diagram itself are close to it with every bound. -/
lemma BoxSystem.isClose_self (W : BoxSystem A B) {η : ℝ} (hη : 0 ≤ η) : W.IsClose η B.curve :=
  ⟨fun _ _ => rfl, fun x t ht => ⟨(W.box x).source t ht, by simpa using hη, by simpa using hη⟩⟩

/-- Two properties open in families are open in families together. -/
lemma IsOpenInFamilies.and {P Q : (Fin B.numCurves → ℝ → S.carrier) → Prop}
    (hP : B.IsOpenInFamilies P) (hQ : B.IsOpenInFamilies Q) :
    B.IsOpenInFamilies fun c => P c ∧ Q c :=
  fun F hF s₀ h => (hP F hF s₀ h.1).and (hQ F hF s₀ h.2)

/-- The diagram has a perturbation in general position by an isotopy, with every open property of
its curves kept. -/
lemma BoxSystem.exists_perturbation_self (W : BoxSystem A B) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ c, B.IsShapedCurves c → W.IsClose η c → W.IsControlled c) ∧
      ∀ Q : (Fin B.numCurves → ℝ → S.carrier) → Prop, B.IsOpenInFamilies Q → Q B.curve →
        ∃ c', ∃ h : W.IsControlled c', Q c' ∧ W.IsClose η c' ∧ A.IsInGeneralPosition h.diagram ∧
          B.IsIsotopic h.diagram := by
  filter_upwards [W.exists_perturbation, W.exists_isControlled, self_mem_nhdsWithin]
    with η hpert hctl hη
  refine ⟨hctl, fun Q hQ hQB => ?_⟩
  obtain ⟨c', h, ⟨hQ', η₁, hη₁, hcl⟩, hgp, hiso⟩ := hpert
    (fun c => Q c ∧ ∃ η₁ < η, W.IsClose η₁ c) (hQ.and (W.isOpenInFamilies_isClose η))
    (fun c _ ⟨_, η₁, h1, h⟩ => ⟨h.1, fun x => (h.isCloseOn x).mono h1.le⟩) B.curve
    B.isShapedCurves
    ⟨hQB, 0, hη, W.isClose_self le_rfl⟩ (hctl _ B.isShapedCurves (W.isClose_self (le_of_lt hη)))
  exact ⟨c', h, hQ', ⟨hcl.1, fun x => (hcl.isCloseOn x).mono hη₁.le⟩, hgp, hiso⟩

/-- Every diagram without crossings is isotopic to one in general position with a given one. -/
theorem exists_isotopic_isInGeneralPosition (A : CurveDiagram S) (hB : B.IsCrossingless) :
    ∃ B', B.IsIsotopic B' ∧ B'.IsCrossingless ∧ A.IsInGeneralPosition B' := by
  obtain ⟨W⟩ := nonempty_boxSystem A hB
  obtain ⟨η, -, h⟩ := W.exists_perturbation_self.exists
  obtain ⟨c', hc', -, -, hgp, hiso⟩ := h (fun _ => True)
    (fun _ _ _ _ => .of_forall fun _ => trivial) trivial
  exact ⟨_, hiso, hc'.isCrossingless_diagram, hgp⟩

variable {α : Type*} {F : CurveDiagram S → α}

/-- The value which `F` takes on all perturbations of `B` small enough that are in general
position with `A`. -/
private def HasLimit (A B : CurveDiagram S) (F : CurveDiagram S → α) (v : α) : Prop :=
  ∀ W : BoxSystem A B, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → W.IsClose η c →
    ∀ h : W.IsControlled c, A.IsInGeneralPosition h.diagram → F h.diagram = v

variable (hA : A.IsCrossingless)
  (himg : ∀ D D' : CurveDiagram S, D.IsCrossingless → D.image = D'.image → F D = F D')
  (hmove : ∀ D D' : CurveDiagram S, D.IsCrossingless → D'.IsCrossingless →
    A.IsInGeneralPosition D → A.IsInGeneralPosition D' → A.IsGraphMove D D' → F D = F D')

include hA himg hmove

private lemma exists_hasLimit (hB : B.IsCrossingless) : ∃ v, HasLimit A B F v := by
  obtain ⟨W₀⟩ := nonempty_boxSystem A hB
  obtain ⟨η₀, ⟨⟨hctl₀, hpert₀⟩, hchain₀⟩, hη₀⟩ := (((W₀.exists_perturbation_self.and
    (W₀.eventually_eq_of_isClose hA F himg hmove))).and self_mem_nhdsWithin).exists
  obtain ⟨c₀, h₀, -, hcl₀, hgp₀, -⟩ := hpert₀ (fun _ => True)
    (fun _ _ _ _ => .of_forall fun _ => trivial) trivial
  refine ⟨F h₀.diagram, fun W => ?_⟩
  filter_upwards [W.exists_perturbation_self, W.eventually_eq_of_isClose hA F himg hmove]
    with η hp hchain c hc hcl h hgp
  -- a perturbation close in both systems
  obtain ⟨c₁, h₁, ⟨η₂, hη₂, hcl₁'⟩, hcl₁, hgp₁, -⟩ := hp.2
    (fun c => ∃ η₂ < η₀, W₀.IsClose η₂ c) (W₀.isOpenInFamilies_isClose η₀)
    ⟨0, hη₀, W₀.isClose_self le_rfl⟩
  have hcl₂ : W₀.IsClose η₀ c₁ := ⟨hcl₁'.1, fun x => (hcl₁'.isCloseOn x).mono hη₂.le⟩
  exact (hchain c c₁ hc h₁.shaped hcl hcl₁ h h₁ hgp hgp₁).trans
    (hchain₀ c₁ c₀ h₁.shaped h₀.shaped hcl₂ hcl₀ (hctl₀ _ h₁.shaped hcl₂) h₀ hgp₁ hgp₀)

omit hA himg hmove in
private lemma hasLimit_self (hB : B.IsCrossingless) (hgp : A.IsInGeneralPosition B) {v : α}
    (hv : HasLimit A B F v) : F B = v := by
  obtain ⟨W⟩ := nonempty_boxSystem A hB
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ := ((W.exists_isControlled.and (hv W)).and self_mem_nhdsWithin).exists
  exact h2 _ B.isShapedCurves (W.isClose_self (le_of_lt hη))
    (h1 _ B.isShapedCurves (W.isClose_self (le_of_lt hη))) hgp

omit hA hmove in
private lemma hasLimit_unique_of_image_eq (hB : B.IsCrossingless) (he : B.image = B'.image)
    {v v' : α} (hv : HasLimit A B F v) (hv' : HasLimit A B' F v') : v = v' := by
  obtain ⟨e, u, hue, huimg, hufam⟩ := hB.exists_transport he
  obtain ⟨W⟩ := nonempty_boxSystem A hB
  obtain ⟨W'⟩ := nonempty_boxSystem A ((isCrossingless_iff_of_image_eq he).1 hB)
  obtain ⟨η, ⟨hctl, hval⟩, hη⟩ :=
    ((W.exists_isControlled.and (hv W)).and self_mem_nhdsWithin).exists
  obtain ⟨η', ⟨⟨-, hpert'⟩, hval'⟩, -⟩ :=
    ((W'.exists_perturbation_self.and (hv' W')).and self_mem_nhdsWithin).exists
  -- the property of the curves of `B'` that their transports are close
  have hconst : B'.IsShapedFamily fun _ : ℝ => B'.curve :=
    ⟨fun i => (B'.isTransverse.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hp => hp.2,
      fun _ => B'.isShapedCurves.periodic, fun _ _ _ => rfl⟩
  have hself : W.IsClose 0 (transport e u B'.curve) := by
    refine ⟨fun p hp => ?_, fun x t ht => ?_⟩
    · exact hue p.1 (by rw [(Finset.mem_filter.1 hp).2]; exact endParam_mem_paramDomain _)
    · have e0 : transport e u B'.curve (W.box x).curve t = B.curve (W.box x).curve t :=
        hue _ ht.2
      have ev : curveVelocityWithin S (B.isArc (W.box x).curve)
          (transport e u B'.curve (W.box x).curve) t =
          curveVelocityWithin S (B.isArc (W.box x).curve) (B.curve (W.box x).curve) t :=
        velocity_eq_of_eqOn isOpen_univ (mem_univ t) ht.2 fun y hy => hue _ hy.2
      refine ⟨e0 ▸ (W.box x).source t ht, ?_, ?_⟩
      · simp only [e0, sub_self, norm_zero, le_refl]
      · simp only [e0, ev, sub_self, norm_zero, le_refl]
  obtain ⟨c', h', ⟨hc, η₂, hη₂, hcl⟩, hcl', hgp', -⟩ := hpert'
    (fun c => B.IsShapedCurves (transport e u c) ∧ ∃ η₂ < η, W.IsClose η₂ (transport e u c))
    (fun G hG s₀ ⟨_, h⟩ => (W.isOpenInFamilies_isClose η _ (hufam G hG) s₀ h).mono fun s hs =>
      ⟨(hufam G hG).isShapedCurves s, hs⟩)
    ⟨(hufam _ hconst).isShapedCurves 0, 0, hη, hself⟩
  have hcl₂ : W.IsClose η (transport e u c') := ⟨hcl.1, fun x => (hcl.isCloseOn x).mono hη₂.le⟩
  have h₂ := hctl _ hc hcl₂
  have himg₂ : h₂.diagram.image = h'.diagram.image := huimg c' h'.shaped
  rw [← hval' c' h'.shaped hcl' h' hgp', ← hval _ hc hcl₂ h₂ (hgp'.of_image_eq himg₂.symm)]
  exact himg _ _ h₂.isCrossingless_diagram himg₂

private lemma hasLimit_family {Φ : Fin B.numCurves → ℝ → ℝ → S.carrier} (hΦ : B.IsFamilyFrom Φ)
    (hB : B.IsCrossingless) {v v' : α}
    (hv : HasLimit A ⟨B.numCurves, B.isArc, fun i => Φ i 0, hΦ.2.1 0⟩ F v)
    (hv' : HasLimit A ⟨B.numCurves, B.isArc, fun i => Φ i 1, hΦ.2.1 1⟩ F v') : v = v' := by
  set st : ℝ → CurveDiagram S := fun s => ⟨B.numCurves, B.isArc, fun i => Φ i s, hΦ.2.1 s⟩
  have hst : ∀ s, (st s).IsCrossingless := fun s => (hΦ.isCrossingless_iff s).2 hB
  choose w hw using fun s => exists_hasLimit hA himg hmove (hst s)
  have hloc : IsLocallyConstant w := by
    refine (IsLocallyConstant.iff_eventually_eq w).2 fun s₀ => ?_
    obtain ⟨W₀⟩ := nonempty_boxSystem A (hst s₀)
    obtain ⟨η₀, ⟨hctl₀, hval₀⟩, hη₀⟩ :=
      ((W₀.exists_isControlled.and (hw s₀ W₀)).and self_mem_nhdsWithin).exists
    have hfam₀ : (st s₀).IsShapedFamily fun s i => Φ i s :=
      ⟨hΦ.1, fun s => (hΦ.2.1 s).1, fun s p hp =>
        (hΦ.apply_endParam (Finset.mem_filter.1 hp).2 p.2 s).trans
          (hΦ.apply_endParam (Finset.mem_filter.1 hp).2 p.2 s₀).symm⟩
    filter_upwards [W₀.isOpenInFamilies_isClose η₀ _ hfam₀ s₀
      ⟨0, hη₀, W₀.isClose_self le_rfl⟩] with s hs
    obtain ⟨W⟩ := nonempty_boxSystem A (hst s)
    obtain ⟨η, ⟨⟨-, hpert⟩, hval⟩, -⟩ :=
      ((W.exists_perturbation_self.and (hw s W)).and self_mem_nhdsWithin).exists
    obtain ⟨c', h', ⟨η₂, hη₂, hcl₀⟩, hcl, hgp, -⟩ := hpert
      (fun c => ∃ η₂ < η₀, W₀.IsClose η₂ c)
      (fun G hG s₁ h => W₀.isOpenInFamilies_isClose η₀ G ⟨hG.contMDiffOn, hG.periodic, fun r p hp =>
        (hG.end_eq r p hp).trans (hfam₀.end_eq s p hp)⟩ s₁ h) hs
    have hcl₂ : W₀.IsClose η₀ c' := ⟨hcl₀.1, fun x => (hcl₀.isCloseOn x).mono hη₂.le⟩
    have hsh : (st s₀).IsShapedCurves c' := ⟨h'.shaped.periodic, h'.shaped.contMDiffOn⟩
    exact (hval c' h'.shaped hcl h' hgp).symm.trans
      (hval₀ c' hsh hcl₂ (hctl₀ c' hsh hcl₂) hgp)
  rw [hasLimit_unique_of_image_eq himg (hst 0) rfl hv (hw 0),
    hasLimit_unique_of_image_eq himg (hst 1) rfl hv' (hw 1)]
  exact hloc.apply_eq_of_preconnectedSpace 0 1

/-- A function of diagrams in general position with a diagram without crossings that depends on
the points only and is kept by graph moves takes one value on isotopic diagrams without
crossings. -/
theorem eq_of_isIsotopic_of_isGraphMove (hB : B.IsCrossingless) (hgp : A.IsInGeneralPosition B)
    (hgp' : A.IsInGeneralPosition B') (hiso : B.IsIsotopic B') : F B = F B' := by
  have key : (B.IsCrossingless ↔ B'.IsCrossingless) ∧ (B.IsCrossingless → ∀ v v',
      HasLimit A B F v → HasLimit A B' F v' → v = v') := by
    clear hgp hgp' hB
    induction hiso with
    | @rel D D' h =>
      obtain ⟨Φ, hΦ, himage⟩ := h
      have h0 : (⟨D.numCurves, D.isArc, fun i => Φ i 0, hΦ.2.1 0⟩ : CurveDiagram S).image =
          D.image := iUnion_congr fun i => (hΦ.2.2 i).image_eq
      have h1 : (⟨D.numCurves, D.isArc, fun i => Φ i 1, hΦ.2.1 1⟩ : CurveDiagram S).image =
          D'.image := himage
      refine ⟨(hΦ.isCrossingless_iff 1).symm.trans (isCrossingless_iff_of_image_eq h1),
        fun hD v v' hv hv' => ?_⟩
      obtain ⟨w₀, hw₀⟩ := exists_hasLimit hA himg hmove ((hΦ.isCrossingless_iff 0).2 hD)
      obtain ⟨w₁, hw₁⟩ := exists_hasLimit hA himg hmove ((hΦ.isCrossingless_iff 1).2 hD)
      rw [hasLimit_unique_of_image_eq himg hD h0.symm hv hw₀,
        ← hasLimit_unique_of_image_eq himg ((hΦ.isCrossingless_iff 1).2 hD) h1 hw₁ hv']
      exact hasLimit_family hA himg hmove hΦ hD hw₀ hw₁
    | refl D =>
      exact ⟨Iff.rfl, fun hD v v' hv hv' => hasLimit_unique_of_image_eq himg hD rfl hv hv'⟩
    | symm D D' _ ih =>
      exact ⟨ih.1.symm, fun hD v v' hv hv' => (ih.2 (ih.1.2 hD) v' v hv' hv).symm⟩
    | trans D D' D'' _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hD v v' hv hv' => ?_⟩
      obtain ⟨w, hw⟩ := exists_hasLimit hA himg hmove (ih.1.1 hD)
      exact (ih.2 hD v w hv hw).trans (ih'.2 (ih.1.1 hD) w v' hw hv')
  obtain ⟨v, hv⟩ := exists_hasLimit hA himg hmove hB
  obtain ⟨v', hv'⟩ := exists_hasLimit hA himg hmove (key.1.1 hB)
  rw [hasLimit_self hB hgp hv, hasLimit_self (key.1.1 hB) hgp' hv',
    key.2 hB v v' hv hv']

end Canon.MarkedSurface.CurveDiagram

end
