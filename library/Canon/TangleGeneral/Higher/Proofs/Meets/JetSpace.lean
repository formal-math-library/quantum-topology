import Canon.TangleGeneral.Higher.Proofs.Meets.JetFactors
import Canon.TangleGeneral.Higher.Proofs.Meets.JetFrames
import Canon.TangleGeneral.Higher.Proofs.Meets.JetSmoothing

/-!
# The jets of a meet model its turns

Factors and forms of a jet stretch to an end, and matched data contract over their frames, so
the jets over the paths of frames contract onto the paths from the frames of the meet.  As the
jets form an open set, the families with smooth starting jets read all turns from these frames.

## Main definitions

* `TangleGeneral.Higher.MeetJets p g`: the jets over paths of frames.
* `TangleGeneral.Higher.meetJetRead`: their starting jets.
* `TangleGeneral.Higher.meetJetTurn`: their turns.

## Main results

* `TangleGeneral.Higher.exists_retraction_meetJets`: the contraction.
* `TangleGeneral.Higher.isWeakEquivalence_meetJetSet_read`: **the jets model the turns.**
-/

open CategoryTheory Matrix Set HigherBord HigherCat HigherTangle
open TangleGeneral.Generation (smoothPart HasSmoothing)
open scoped unitInterval

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **Jets stretch to ends**: matched data give jets over their frames, to which the jets
deform. -/
theorem exists_retraction_meetJets {k n j : ℕ} {ι : Type*} {hj : j ≤ n}
    {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hone : ∃ i, g i = 1) :
    ∃ (r : C(matchedData hj g, {q : JetData k n // IsMeetJet hj g q}))
      (Ψ : C(I × {q : JetData k n // IsMeetJet hj g q}, {q : JetData k n // IsMeetJet hj g q})),
      (∀ q, (r q).1.1 = q.1.1) ∧ (∀ p, (Ψ p).1.1 = p.2.1.1) ∧ (∀ q, Ψ (0, q) = q) ∧
        ∀ q, Ψ (1, q) = r ⟨q.1, q.2.pos, q.2.exists_matched⟩ := by
  obtain ⟨σ₀, hσ⟩ := exists_continuous_jetStretch (hj := hj) (g := g) hone
  have hfac : ∀ {Z : Type} [TopologicalSpace Z] {a b : Z → Fin (k + n) → ℝ},
      Continuous a → Continuous b → Continuous fun z ↦ jetFactors j (a z) (b z) := by
    intro Z _ a b ha hb
    refine continuous_pi fun r ↦ ?_
    simp only [jetFactors]
    split_ifs
    exacts [(continuous_apply r).comp ha, (continuous_apply r).comp hb]
  let inc : C({q : JetData k n // IsMeetJet hj g q}, matchedData hj g) :=
    ⟨fun q ↦ ⟨q.1, q.2.pos, q.2.exists_matched⟩, continuous_subtype_val.subtype_mk _⟩
  let mix : I → {q : JetData k n // IsMeetJet hj g q} → (Fin (k + n) → ℝ) × ℝ :=
    fun t q ↦ (1 - (t : ℝ)) • (q.1.2.1, (1 : ℝ)) + (t : ℝ) • σ₀ (inc q)
  have hmix : ∀ t q, IsJetStretch j q.1 (mix t q) := fun t q ↦
    convex_setOf_isJetStretch j q.1 q.2.isJetStretch (hσ (inc q)).1 (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel 1 _)
  have hmc : Continuous fun p : I × {q : JetData k n // IsMeetJet hj g q} ↦ mix p.1 p.2 := by
    have ht : Continuous fun p : I × {q : JetData k n // IsMeetJet hj g q} ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous fun p : I × {q : JetData k n // IsMeetJet hj g q} ↦ p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).smul (hv.snd.fst.prodMk continuous_const)).add
      (ht.smul (σ₀.continuous.comp (inc.continuous.comp continuous_snd)))
  refine ⟨⟨fun q ↦ ⟨(q.1.1, jetFactors j q.1.2.1 (σ₀ q).1, (σ₀ q).2 • q.1.2.2),
      (hσ q).1.isMeetJet (fun r _ ↦ q.2.1 r) q.2.2⟩, ?_⟩,
    ⟨fun p ↦ ⟨(p.2.1.1, jetFactors j p.2.1.2.1 (mix p.1 p.2).1, (mix p.1 p.2).2 • p.2.1.2.2),
      (hmix p.1 p.2).isMeetJet (fun r _ ↦ p.2.2.pos r) p.2.2.exists_matched⟩, ?_⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun q ↦ ?_, fun q ↦ ?_⟩
  · exact (continuous_subtype_val.fst.prodMk ((hfac continuous_subtype_val.snd.fst
      σ₀.continuous.fst).prodMk (σ₀.continuous.snd.smul
        continuous_subtype_val.snd.snd))).subtype_mk _
  · have hv : Continuous fun p : I × {q : JetData k n // IsMeetJet hj g q} ↦ p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact (hv.fst.prodMk ((hfac hv.snd.fst hmc.fst).prodMk
      (hmc.snd.smul hv.snd.snd))).subtype_mk _
  · refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun r ↦ ?_) ?_))
    · simp [mix, jetFactors]
    · simp [mix]
  · refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)) <;> simp [mix, inc]

variable {k n : ℕ} {ι : Type*} {p : Fin (n + 2)}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

variable (hp : (p : ℕ) ≤ n) (hone : ∃ i, g i = 1)

variable (p g) in
/-- **The jets of a meet over paths of frames.** -/
abbrev MeetJets : Type :=
  {x : CapFrames k (n + 1) × ((Fin (k + (n + 1)) → ℝ) ×
      ((Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ) →L[ℝ] ℝ)) //
    (startDir x.1, x.2) ∈
      {q : JetData k (n + 1) | IsMeetJet (show (p : ℕ) + 1 ≤ n + 1 by omega) g q}}

variable (p g) in
/-- **Their starting jets.** -/
abbrev meetJetRead : C(MeetJets p g hp, JetData k (n + 1)) :=
  startDirProd {q : JetData k (n + 1) | IsMeetJet (show (p : ℕ) + 1 ≤ n + 1 by omega) g q}

include hone in
/-- **Families of jets deform to smooth starting jets.** -/
theorem hasSmoothing_meetJetRead [Finite ι] : HasSmoothing (meetJetRead p g hp) :=
  hasSmoothing_startDirProd (isOpen_setOf_isMeetJet hone)

variable (p g) in
/-- **The paths of frames of the jets.** -/
def meetJetPath : C(MeetJets p g hp, {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g}) :=
  ⟨fun x ↦ ⟨x.1.1, IsMeetJet.mem_meetFrames x.2 hone⟩,
    continuous_subtype_val.fst.subtype_mk _⟩

variable (p g) in
/-- **Their turns.** -/
def meetJetTurn :
    C(MeetJets p g hp,
      {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g}) :=
  (meetPlaneEquiv p g).toFun.comp (meetJetPath p g hp hone)

/-- **The jets contract onto the paths from the frames of the meet.** -/
theorem exists_homotopyEquiv_meetJetPath [Finite ι] :
    ∃ e : ContinuousMap.HomotopyEquiv (MeetJets p g hp)
      {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g},
        e.toFun = meetJetPath p g hp hone := by
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨hone.choose⟩
  obtain ⟨r, Ψ, hr, hΨ, hΨ₀, hΨ₁⟩ :=
    exists_retraction_meetJets (hj := (show (p : ℕ) + 1 ≤ n + 1 by omega)) (g := g) hone
  obtain ⟨τ₀, Φ, hτ, hΦ, hΦ₀, hΦ₁⟩ :=
    exists_contraction_matchedData (show (p : ℕ) + 1 ≤ n + 1 by omega) g
  have he := pairedFrames_eq_meetFrames (g := g) (hj := (show (p : ℕ) + 1 ≤ n + 1 by omega)) hone
  have hback : ∀ f : {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g},
      IsMeetJet (show (p : ℕ) + 1 ≤ n + 1 by omega) g
        (startDir f.1, (r (τ₀ ⟨startDir f.1, he.symm ▸ f.2⟩)).1.2) := fun f ↦ by
    have h := (r (τ₀ ⟨startDir f.1, he.symm ▸ f.2⟩)).2
    rwa [← Prod.mk.eta (p := (r (τ₀ ⟨startDir f.1, he.symm ▸ f.2⟩)).1), hr, hτ] at h
  let back : C({f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g}, MeetJets p g hp) :=
    ⟨fun f ↦ ⟨(f.1, (r (τ₀ ⟨startDir f.1, he.symm ▸ f.2⟩)).1.2), hback f⟩,
      (continuous_subtype_val.prodMk ((continuous_subtype_val.comp (r.continuous.comp
        (τ₀.continuous.comp ((startDir.continuous.comp continuous_subtype_val).subtype_mk
          fun f ↦ he.symm ▸ f.2)))).snd)).subtype_mk hback⟩
  let jet : C(MeetJets p g hp,
      {q : JetData k (n + 1) // IsMeetJet (show (p : ℕ) + 1 ≤ n + 1 by omega) g q}) :=
    ⟨fun x ↦ ⟨(startDir x.1.1, x.1.2), x.2⟩,
      (meetJetRead p g hp).continuous.subtype_mk fun x ↦ x.2⟩
  let inc : C(MeetJets p g hp, matchedData (show (p : ℕ) + 1 ≤ n + 1 by omega) g) :=
    ⟨fun x ↦ ⟨(jet x).1, x.2.pos, x.2.exists_matched⟩,
      (continuous_subtype_val.comp jet.continuous).subtype_mk fun x ↦
        ⟨x.2.pos, x.2.exists_matched⟩⟩
  have hK₁ : ∀ z : I × MeetJets p g hp, IsMeetJet (show (p : ℕ) + 1 ≤ n + 1 by omega) g
      (startDir z.2.1.1, (Ψ (z.1, jet z.2)).1.2) := fun z ↦ by
    have h := (Ψ (z.1, jet z.2)).2
    rwa [← Prod.mk.eta (p := (Ψ (z.1, jet z.2)).1), hΨ] at h
  let K₁ : C(I × MeetJets p g hp, MeetJets p g hp) :=
    ⟨fun z ↦ ⟨(z.2.1.1, (Ψ (z.1, jet z.2)).1.2), hK₁ z⟩,
      ((continuous_subtype_val.comp continuous_snd).fst.prodMk
        (continuous_subtype_val.comp (Ψ.continuous.comp
          (continuous_fst.prodMk (jet.continuous.comp continuous_snd)))).snd).subtype_mk hK₁⟩
  have hK₂ : ∀ z : I × MeetJets p g hp, IsMeetJet (show (p : ℕ) + 1 ≤ n + 1 by omega) g
      (startDir z.2.1.1, (r (Φ (z.1, inc z.2))).1.2) := fun z ↦ by
    have h := (r (Φ (z.1, inc z.2))).2
    rwa [← Prod.mk.eta (p := (r (Φ (z.1, inc z.2))).1), hr, hΦ] at h
  let K₂ : C(I × MeetJets p g hp, MeetJets p g hp) :=
    ⟨fun z ↦ ⟨(z.2.1.1, (r (Φ (z.1, inc z.2))).1.2), hK₂ z⟩,
      ((continuous_subtype_val.comp continuous_snd).fst.prodMk
        (continuous_subtype_val.comp (r.continuous.comp (Φ.continuous.comp
          (continuous_fst.prodMk (inc.continuous.comp continuous_snd))))).snd).subtype_mk hK₂⟩
  let mid : C(MeetJets p g hp, MeetJets p g hp) :=
    K₁.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have h₁ : ContinuousMap.Homotopic (ContinuousMap.id _) mid :=
    ⟨{ toContinuousMap := K₁
       map_zero_left := fun x ↦ Subtype.ext (Prod.ext rfl (by simp [K₁, hΨ₀]; rfl))
       map_one_left := fun x ↦ rfl }⟩
  have h₂ : ContinuousMap.Homotopic mid (back.comp (meetJetPath p g hp hone)) :=
    ⟨{ toContinuousMap := K₂
       map_zero_left := fun x ↦ Subtype.ext (Prod.ext rfl (by
        simp [K₂, mid, K₁, hΦ₀, hΨ₁, inc]))
       map_one_left := fun x ↦ Subtype.ext (Prod.ext rfl (by
        obtain ⟨D, hD, hD'⟩ := hΦ₁ (inc x)
        show (r (Φ (1, inc x))).1.2 = (r (τ₀ _)).1.2
        rw [hD', show D = ⟨startDir x.1.1, _⟩ from Subtype.ext hD]
        rfl)) }⟩
  exact ⟨⟨meetJetPath p g hp hone, back, (h₁.trans h₂).symm, ⟨ContinuousMap.Homotopy.refl _⟩⟩,
    rfl⟩

/-- **The families with smooth starting jets read all turns of the meet.** -/
theorem isWeakEquivalence_meetJetSet_read [Finite ι] :
    Canon.IsWeakEquivalence
      ((smoothPart (meetJetRead p g hp)).ι ≫ extSing.map (meetJetTurn p g hp hone)) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_meetJetPath (p := p) (g := g) hp hone
  refine (hasSmoothing_meetJetRead hp hone).isWeakEquivalence_smoothPart_ι.comp
    ((Bridge.isWeakEquivalence_iff _).2 ?_)
  have h := CobordismLow.isWeakEquivalence_extSing_map (e.trans (meetPlaneEquiv p g))
  rwa [show (e.trans (meetPlaneEquiv p g)).toFun = meetJetTurn p g hp hone from
    congrArg (fun f ↦ ContinuousMap.comp (meetPlaneEquiv p g).toFun f) he] at h

end TangleGeneral.Higher

end
