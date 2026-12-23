import Canon.CobordismGeneral.Values.Proofs.CounitLink.HandleShape
import Canon.CobordismGeneral.Values.Proofs.StepPath.Segments
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldBirths
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CutRows
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.LayoutShape

/-!
# From the first handle of the exchange to the mirrored birth

On the upper box of the mirrored configuration with the triangle below it the member at one with
its rows cut at zero is the first handle.  Its saddle bends to `a ^ 2 - b ^ 2`, and then, as the
rows and the right cut move out, that becomes the folded curve of the pair: two segments of allowed
models on this part.

## Main definitions

* `TangleGeneral.Values.handleStrip`, `handleLayout`: the first handle as a layout.
* `TangleGeneral.Values.handleMotion φ`: the intervals moving to those of the mirrored birth.

## Main results

* `TangleGeneral.Values.isShapeModel_bentHandle`, `isShapeModel_foldHandle`: **the segments.**
-/

open CategoryTheory Simplicial Opposite Set
open CobordismGeneral.Generation CobordismGeneral.Exchange
open CobordismGeneral.Sites.ExchangePlane
open CobordismGeneral.Values (consIndex handleShape)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (pairIndex)
open Canon.Bordism (fibreDeriv)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z}

/-- The two strips of the last time at the last two times of the configuration. -/
abbrev handleStrip : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ (0 : Fin 2)

/-- The member at one with its rows cut at zero. -/
abbrev handleLayout : MemberLayout ℝ 3 3 1 :=
  cutLayout (fun _ : ℝ ↦ (1 : ℝ)) contDiff_const fun _ ↦ by simp

/-- Intervals moving with a time in `[0, 1]` from the handle to the mirrored birth. -/
abbrev handleMotion (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ₁ : ∀ p, φ p ∈ Icc (0 : ℝ) 1) :
    SolidGrid ℝ ((consIndex (.mk 1) 2).obj pairIndex) :=
  (handleLayout.shapeGrid (between (m := 3) 0 2) (𝟙 _) handleStrip).mix
    (stripsSolid foldEdge foldRows foldTimes) φ hφ hφ₁

/-- The vertices of a face of the handle. -/
theorem pairMap_mem_handleShape {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : labelledFace (pairMap α β) ∈ handleShape) :
    (∀ x, α.toOrderHom x ≠ 0) ∧ (∀ x, β.toOrderHom x ≠ 0) ∧
      ((∀ x, α.toOrderHom x ≠ 2) ∨ ∀ x, β.toOrderHom x ≠ 2) := by
  have hα : ∀ x, α.toOrderHom x ∈ (labelledFace (pairMap α β)).1 0 :=
    fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hβ : ∀ x, β.toOrderHom x ∈ (labelledFace (pairMap α β)).1 1 :=
    fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  refine ⟨fun x e ↦ (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) (e ▸ h.1.1 (hα x)),
    fun x e ↦ (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))) (e ▸ h.1.2 (hβ x)), ?_⟩
  by_contra hc
  simp only [not_or, not_forall, not_not] at hc
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hc
  exact h.2 ⟨CobordismLow.Local.mem_labels.2 fun e ↦ Fin.succ_ne_zero (0 : Fin 1) e,
    Finset.singleton_subset_iff.2 (hx ▸ hα x), Finset.singleton_subset_iff.2 (hy ▸ hβ y)⟩

/-- **A layout with an admissible square and triangle gives a handle.** -/
theorem isShapeModel_handleShape {L : MemberLayout ℝ 3 3 1} {f : ⦋1⦌ ⟶ ⦋3⦌}
    (hbox : L.IsPiece τ f (between (m := 3) 1 3) (𝟙 ⦋1⦌))
    (htop : L.IsPiece τ f (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (vertexInto 1 0)) :
    IsShapeModel τ (consIndex (.mk 1) 2) handleShape (L.shapeGrid f (𝟙 ⦋3⦌) handleStrip)
      L.height := by
  refine MemberLayout.isShapeModel_of_isPiece fun {a b} α β hs ↦ ?_
  obtain ⟨h₀, h₁, h | h⟩ := pairMap_mem_handleShape hs
  · let α' : ⦋a⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
      ⟨fun x ↦ (![0, 0, 1, 1] : Fin 4 → Fin 2) (α.toOrderHom x), fun x y hxy ↦
        (by decide : ∀ u v : Fin 4, u ≤ v →
          (![0, 0, 1, 1] : Fin 4 → Fin 2) u ≤ (![0, 0, 1, 1] : Fin 4 → Fin 2) v) _ _
            (α.toOrderHom.monotone hxy)⟩
    have e : α' ≫ between (m := 3) 1 3 = α ≫ 𝟙 _ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
      have key : ∀ v : Fin 4, v ≠ 0 → v ≠ 2 →
          (between (m := 3) 1 3).toOrderHom ((![0, 0, 1, 1] : Fin 4 → Fin 2) v) = v := by decide
      exact key _ (h₀ x) (h x)
    have h' := hbox.comp (𝟙 ⦋1⦌) α' (β ≫ handleStrip)
    rwa [Category.id_comp, e, Category.comp_id (β ≫ handleStrip)] at h'
  · let α' : ⦋a⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk
      ⟨fun x ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) (α.toOrderHom x), fun x y hxy ↦
        (by decide : ∀ u v : Fin 4, u ≤ v →
          (![0, 0, 1, 2] : Fin 4 → Fin 3) u ≤ (![0, 0, 1, 2] : Fin 4 → Fin 3) v) _ _
            (α.toOrderHom.monotone hxy)⟩
    have e : α' ≫ SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) = α ≫ 𝟙 _ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
      have key : ∀ v : Fin 4, v ≠ 0 →
          (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)).toOrderHom
            ((![0, 0, 1, 2] : Fin 4 → Fin 3) v) = v := by decide
      exact key _ (h₀ x)
    have eβ : SimplexCategory.const ⦋b⦌ ⦋0⦌ 0 ≫ vertexInto 1 0 = β ≫ handleStrip := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
      have key : ∀ v : Fin 3, v ≠ 2 → (0 : Fin 2) = handleStrip.toOrderHom v := by decide
      exact key _ (h x)
    have h' := htop.comp (𝟙 ⦋1⦌) α' (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)
    rwa [Category.id_comp, e, eβ] at h'

variable {φ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ} {hφ₁ : ∀ p, φ p ∈ Icc (0 : ℝ) 1}

/-- The moving intervals at a vertex of the handle. -/
theorem handleMotion_bounds (p : ℝ) :
    (∀ y : Fin 2, -(9 / 2) ≤ (handleMotion φ hφ hφ₁).lo 0 y p ∧
      (handleMotion φ hφ hφ₁).hi 0 y p ≤ 7 / 16 + 57 / 16 * φ p ∧
      ((handleMotion φ hφ hφ₁).hi 0 y p ≤ -(7 / 2) ∨
        13 / 32 + 83 / 32 * φ p ≤ (handleMotion φ hφ hφ₁).lo 0 y p)) ∧
    (∀ y : Fin 4, y ≠ 0 → -(1 / 16) ≤ (handleMotion φ hφ hφ₁).lo 1 y p ∧
      (handleMotion φ hφ hφ₁).hi 1 y p ≤ 1 / 16 + 13 / 48 * φ p ∧
      (y = 2 → -(1 / 512) ≤ (handleMotion φ hφ hφ₁).lo 1 y p ∧
        (handleMotion φ hφ hφ₁).hi 1 y p ≤ 1 / 512) ∧
      (y ≠ 2 → (handleMotion φ hφ hφ₁).hi 1 y p ≤ -(1 / 32) ∨
        1 / 32 ≤ (handleMotion φ hφ hφ₁).lo 1 y p)) ∧
    ∀ y : Fin 3, y ≠ 0 → -(1 / 10000) ≤ (handleMotion φ hφ hφ₁).lo 2 y p ∧
      (handleMotion φ hφ hφ₁).hi 2 y p ≤ 1 / 10000 ∧
      ((handleMotion φ hφ hφ₁).hi 2 y p < 0 ∨ 0 < (handleMotion φ hφ hφ₁).lo 2 y p) ∧
      (y ≠ 2 → (handleMotion φ hφ hφ₁).hi 2 y p ≤ -(1 / 20000)) := by
  obtain ⟨h₀, h₁⟩ := hφ₁ p
  have c := cutLayout_apply (σ := fun _ : ℝ ↦ (1 : ℝ)) (hσ := contDiff_const)
    (hσ₁ := fun _ ↦ by simp) p
  refine ⟨fun y ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · change Fin 2 at y
    let v : Fin 4 := (between (m := 3) 0 2).toOrderHom y
    have e : (handleMotion φ hφ hφ₁).lo 0 y p =
          (1 - φ p) * rightCuts.lo v + φ p * foldEdge.lo y ∧
        (handleMotion φ hφ hφ₁).hi 0 y p = (1 - φ p) * rightCuts.hi v + φ p * foldEdge.hi y :=
      ⟨congrArg (fun t ↦ (1 - φ p) * t + φ p * foldEdge.lo y) ((c.1 v).1.trans (by ring)),
        congrArg (fun t ↦ (1 - φ p) * t + φ p * foldEdge.hi y) ((c.1 v).2.trans (by ring))⟩
    rw [e.1, e.2]
    obtain rfl | rfl : y = 0 ∨ y = 1 := by fin_cases y <;> simp
    · rw [show v = (0 : Fin 4) from rfl]
      simp [rightCuts, foldEdge, Strips.four, Strips.two]
      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · rw [show v = (2 : Fin 4) from rfl]
      simp [rightCuts, foldEdge, Strips.four, Strips.two]
      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · have e : (handleMotion φ hφ hφ₁).lo 1 y p =
          (1 - φ p) * cutRows.lo y + φ p * foldRows.lo y ∧
        (handleMotion φ hφ hφ₁).hi 1 y p = (1 - φ p) * cutRows.hi y + φ p * foldRows.hi y :=
      ⟨congrArg (fun t ↦ (1 - φ p) * t + φ p * foldRows.lo y) (c.2.1 y).1,
        congrArg (fun t ↦ (1 - φ p) * t + φ p * foldRows.hi y) (c.2.1 y).2⟩
    rw [e.1, e.2]
    fin_cases y <;> simp at hy <;> simp [cutRows, foldRows, Strips.four]
    · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · let v : Fin 2 := handleStrip.toOrderHom y
    have e : (handleMotion φ hφ hφ₁).lo 2 y p =
          (1 - φ p) * lastStrips.lo v + φ p * foldTimes.lo y ∧
        (handleMotion φ hφ hφ₁).hi 2 y p = (1 - φ p) * lastStrips.hi v + φ p * foldTimes.hi y :=
      ⟨congrArg (fun t ↦ (1 - φ p) * t + φ p * foldTimes.lo y) (c.2.2 v).1,
        congrArg (fun t ↦ (1 - φ p) * t + φ p * foldTimes.hi y) (c.2.2 v).2⟩
    rw [e.1, e.2]
    obtain rfl | rfl : y = 1 ∨ y = 2 := by
      revert hy
      fin_cases y <;> decide
    · rw [show v = (0 : Fin 2) from rfl]
      simp [lastStrips, foldTimes, Strips.four, Strips.two]
      exact ⟨by linarith, by linarith, Or.inl (by linarith), by linarith⟩
    · rw [show v = (1 : Fin 2) from rfl]
      simp [lastStrips, foldTimes, Strips.four, Strips.two]
      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩

/-- The box of a face lies in the plane of the handle, its times within the two strips, and at
its middle row below the upper one. -/
theorem handleFace_bounds {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (hs : labelledFace (pairMap α β) ∈ handleShape) (p : ℝ) :
    let G := (handleMotion φ hφ hφ₁).reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)
    (∀ z ∈ G.box p, (-(9 / 2) ≤ z 0 ∧ z 0 ≤ 7 / 16 + 57 / 16 * φ p) ∧
      (-(1 / 16) ≤ z 1 ∧ z 1 ≤ 1 / 16 + 13 / 48 * φ p)) ∧
    (∀ y, ∀ x ∈ G.interval 0 y p, x ≤ -(7 / 2) ∨ 13 / 32 + 83 / 32 * φ p ≤ x) ∧
    (∀ y, ∀ x ∈ G.interval 1 y p, 1 / 32 ≤ |x| ∨
      |x| ≤ 1 / 512 ∧ G.span 2 p ⊆ Iio (-(1 / 20000))) ∧
    (-(1 / 10000) ≤ G.lo 2 0 p ∧ G.hi 2 (Fin.last _) p ≤ 1 / 10000) ∧
      ∀ y, (0 : ℝ) ∉ G.interval 2 y p := by
  intro G
  obtain ⟨hα, hβ, hαβ⟩ := pairMap_mem_handleShape hs
  obtain ⟨b₀, b₁, b₂⟩ := handleMotion_bounds (φ := φ) (hφ := hφ) (hφ₁ := hφ₁) p
  refine ⟨fun z hz ↦ ?_, fun y x hx ↦ ?_, fun y x hx ↦ ?_,
    ⟨(b₂ _ (hβ _)).1, (b₂ _ (hβ _)).2.1⟩, fun y hy ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ : z 0 ∈ Ioo ((handleMotion φ hφ hφ₁).lo 0 (0 : Fin 2) p)
      ((handleMotion φ hφ hφ₁).hi 0 (Fin.last 1 : Fin 2) p) := hz 0
    obtain ⟨h₃, h₄⟩ : z 1 ∈ Ioo ((handleMotion φ hφ hφ₁).lo 1 (α.toOrderHom 0) p)
      ((handleMotion φ hφ hφ₁).hi 1 (α.toOrderHom (Fin.last _)) p) := hz 1
    exact ⟨⟨(b₀ 0).1.trans h₁.le, h₂.le.trans (b₀ _).2.1⟩,
      (b₁ _ (hα 0)).1.trans h₃.le, h₄.le.trans (b₁ _ (hα _)).2.1⟩
  · obtain ⟨h₁, h₂⟩ : x ∈ Icc ((handleMotion φ hφ hφ₁).lo 0 (y : Fin 2) p)
      ((handleMotion φ hφ hφ₁).hi 0 (y : Fin 2) p) := hx
    exact (b₀ y).2.2.imp h₂.trans fun h ↦ h.trans h₁
  · obtain ⟨h₁, h₂⟩ : x ∈ Icc ((handleMotion φ hφ hφ₁).lo 1 (α.toOrderHom y) p)
      ((handleMotion φ hφ hφ₁).hi 1 (α.toOrderHom y) p) := hx
    by_cases e : α.toOrderHom y = 2
    · obtain ⟨e₁, e₂⟩ := (b₁ _ (hα y)).2.2.1 e
      refine Or.inr ⟨abs_le.2 ⟨e₁.trans h₁, h₂.trans e₂⟩, fun X hX ↦ ?_⟩
      exact hX.2.trans_le ((b₂ _ (hβ _)).2.2.2 ((hαβ.resolve_left fun h ↦ h y e) _))
    · refine Or.inl (le_abs.2 ?_)
      rcases (b₁ _ (hα y)).2.2.2 e with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (h.trans h₁)
  · obtain ⟨h₁, h₂⟩ : (0 : ℝ) ∈ Icc ((handleMotion φ hφ hφ₁).lo 2 (β.toOrderHom y) p)
      ((handleMotion φ hφ hφ₁).hi 2 (β.toOrderHom y) p) := hy
    rcases (b₂ _ (hβ y)).2.2.1 with h | h <;> linarith

/-- The time of the bending. -/
abbrev handleTime : C(ℝ, ℝ) :=
  ⟨Real.smoothTransition, Real.smoothTransition.continuous⟩

/-- The intervals of the bending: those of the handle. -/
abbrev handleGrid₀ : SolidGrid ℝ ((consIndex (.mk 1) 2).obj pairIndex) :=
  handleMotion (fun _ ↦ 0) contDiff_const fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- **Bending the saddle gives models on the handle.** -/
theorem isShapeModel_bentHandle (hτ : τ.AllowsMorse) :
    IsShapeModel τ (consIndex (.mk 1) 2) handleShape handleGrid₀
      (bentProfile 1 handleTime) := by
  intro J f hf
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, J = op (cellIndex a b) :=
    ⟨(J.unop 0).len, (J.unop 1).len,
      Opposite.unop_injective (funext fun i ↦ by fin_cases i <;> rfl)⟩
  obtain ⟨α, β, rfl⟩ : ∃ (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌), f = pairMap α β :=
    ⟨f.unop 0, f.unop 1, Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)⟩
  set G := handleGrid₀.reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)
  have hε : (1 : ℝ) * 1 = 1 := one_mul 1
  have hq : ContDiff ℝ ∞ (bentProfile 1 handleTime) := by
    have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
    unfold bentProfile bent
    simp only [ContinuousMap.coe_mk]
    fun_prop
  have hd : ∀ (z : Fin 2 → ℝ) (p : ℝ) (v : Fin 2 → ℝ),
      fibreDeriv (bentProfile 1 handleTime) (z, p) v =
        fderiv ℝ (bentProfile 1 handleTime) (z, p) (v, 0) := fun z p v ↦ by
    have e : HasFDerivAt (fun w ↦ bentProfile 1 handleTime (w, p)) _ z :=
      HasFDerivAt.comp (g := bentProfile 1 handleTime) z
        (hq.differentiable (by simp) (z, p)).hasFDerivAt (hasFDerivAt_prodMk_left z p)
    exact congrArg (· v) e.fderiv
  have ht : ∀ p, handleTime p ∈ Icc (0 : ℝ) 1 := fun p ↦
    ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩
  have key := fun p ↦ handleFace_bounds (φ := fun _ ↦ 0) (hφ := contDiff_const)
    (hφ₁ := fun _ ↦ ⟨le_rfl, zero_le_one⟩) hf p
  have hval : ∀ p (z : Fin 2 → ℝ), bentProfile 1 handleTime (z, p) =
      bent (handleTime p) (z 0 - 3 / 16 * (1 - handleTime p) * z 1) (z 1) := fun p z ↦ by
    simp [bentProfile]
  have hslope : ∀ p (z : Fin 2 → ℝ),
      fderiv ℝ (bentProfile 1 handleTime) (z, p) (Pi.single 0 1, 0) = 0 →
      bentSlope (handleTime p) (z 0 - 3 / 16 * (1 - handleTime p) * z 1) (z 1) = 0 := fun p z h ↦ by
    rw [← hd] at h
    simpa [fibreDeriv_bentProfile hε] using h
  have hbox : ∀ p, ∀ z ∈ G.box p,
      z 0 - 3 / 16 * (1 - handleTime p) * z 1 ≤ 1 / 2 ∧
        abs (z 0 - 3 / 16 * (1 - handleTime p) * z 1) ≤ 5 ∧ abs (z 1) ≤ 1 / 16 := fun p z hz ↦ by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (key p).1 z hz
    obtain ⟨t₀, t₁⟩ := ht p
    exact ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hzero : ∀ p, ∀ z ∈ G.box p,
      (∀ r, fderiv ℝ (bentProfile 1 handleTime) (z, p) (Pi.single r 1, 0) = 0) → z = 0 :=
    fun p z hz h ↦ bentProfile_eq_zero_of_critical hε (ht p) (by simpa using (hbox p z hz).1)
      (ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun r ↦ LinearMap.ext_ring
        (((hd z p _).trans (h r)).trans rfl)))
  have hm : IsSolidModel G (bentProfile 1 handleTime) :=
    { smooth := hq
      bound := fun p z hz ↦ by
        rw [hval]
        exact (abs_bent_le (ht p) (hbox p z hz).2.1 (hbox p z hz).2.2).trans (by norm_num)
      window := fun p ↦ ⟨(show (-1 : ℝ) ≤ -(1 / 10000) by norm_num).trans (key p).2.2.2.1.1,
        (key p).2.2.2.1.2.trans (by norm_num)⟩
      first_plane := fun y p z hz hy hs ↦ by
        obtain ⟨h₁, h₂⟩ := (hbox p z hz).2
        obtain ⟨t₀, t₁⟩ := ht p
        obtain ⟨⟨-, hu⟩, hl, hr⟩ := (key p).1 z hz
        have := hs.2.trans_le (key p).2.2.2.1.2
        rw [hval] at this
        rcases (key p).2.1 y _ hy with h | h
        · linarith [bent_end_pos (ht p) (a := z 0 - 3 / 16 * (1 - handleTime p) * z 1)
            (by nlinarith) h₂]
        · linarith [bent_middle_pos (ht p) (a := z 0 - 3 / 16 * (1 - handleTime p) * z 1)
            ⟨by nlinarith, by nlinarith⟩ h₂]
      second_plane := fun y p z hz hy hdz hs ↦ by
        obtain ⟨ha, -, hb⟩ := hbox p z hz
        rcases (key p).2.2.1 y _ hy with h | ⟨h, hlow⟩
        · have := (key p).2.2.2.1.1.trans_lt hs.1
          rw [hval] at this
          linarith [bent_inner_lt (ht p) h hb ha (hslope p z hdz)]
        · have h' : bentProfile 1 handleTime (z, p) < -(1 / 20000) := hlow hs
          rw [hval] at h'
          obtain ⟨hb₁, hb₂⟩ := abs_le.1 h
          linarith [CobordismGeneral.Values.neg_bent_le_of_critical (ht p) ha hb₁ hb₂
            (hslope p z hdz)]
      critical := fun y p z hz hdz ↦ by
        rw [hzero p z hz hdz, show bentProfile 1 handleTime ((0 : Fin 2 → ℝ), p) = 0 by
          simp [bentProfile, bent]]
        exact (key p).2.2.2.2 y }
  refine ⟨hm, hτ hm fun p z hz hdz _ ↦ ?_⟩
  obtain rfl := hzero p z hz hdz
  obtain ⟨t₀, t₁⟩ := ht p
  simp only [ContinuousMap.coe_mk] at t₀ t₁
  refine Or.inr ⟨?_, Or.inr ?_⟩ <;> rw [planeForm_bentProfile hε]
  · rw [planeForm_bentProfile hε, planeForm_bentProfile hε]
    simp
    nlinarith [sq_nonneg (1 - Real.smoothTransition p)]
  · simp
    nlinarith [sq_nonneg (1 - Real.smoothTransition p)]

/-- The curve growing to that of the pair. -/
abbrev handleCurve (z : ℝ × ℝ) : ℝ :=
  pairCurve (Real.smoothTransition z.2) 0 z.1

/-- The moving intervals of the second segment. -/
abbrev handleGrid₁ : SolidGrid ℝ ((consIndex (.mk 1) 2).obj pairIndex) :=
  handleMotion Real.smoothTransition Real.smoothTransition.contDiff fun p ↦
    ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩

/-- **The growing curve gives models on the handle.** -/
theorem isShapeModel_foldHandle (hτ : τ.AllowsFolds) :
    IsShapeModel τ (consIndex (.mk 1) 2) handleShape handleGrid₁
      (foldHeight (fun _ ↦ 0) handleCurve) := by
  intro J f hf
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, J = op (cellIndex a b) :=
    ⟨(J.unop 0).len, (J.unop 1).len,
      Opposite.unop_injective (funext fun i ↦ by fin_cases i <;> rfl)⟩
  obtain ⟨α, β, rfl⟩ : ∃ (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌), f = pairMap α β :=
    ⟨f.unop 0, f.unop 1, Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)⟩
  set G := handleGrid₁.reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)
  have key := fun p ↦ handleFace_bounds (φ := Real.smoothTransition)
    (hφ := Real.smoothTransition.contDiff)
    (hφ₁ := fun p ↦ ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩) hf p
  have hspan : ∀ p, ∀ X ∈ G.span 1 p,
      -(1 / 16) ≤ X ∧ X ≤ 1 / 16 + 13 / 48 * Real.smoothTransition p := fun p X hX ↦ by
    have hz : ![(G.lo 0 0 p + G.hi 0 (Fin.last _) p) / 2, X] ∈ G.box p := Fin.forall_fin_two.2
      ⟨by
        have := (G.lo_lt_hi 0 0 p).trans_le (G.monotone_hi 0 p (Fin.zero_le (Fin.last _)))
        exact ⟨left_lt_add_div_two.2 this, add_div_two_lt_right.2 this⟩, by simpa using hX⟩
    simpa using ((key p).1 _ hz).2
  have hlow : ∀ p, ∀ X ∈ G.span 1 p, handleCurve (X, p) ≤ 0 ∧
      -(2 * (1 / 16 + 13 / 48 * Real.smoothTransition p)) ^ 2 ≤ handleCurve (X, p) :=
    fun p X hX ↦ by
    obtain ⟨h₁, h₂⟩ := hspan p X hX
    have s₀ := Real.smoothTransition.nonneg p
    have s₁ := Real.smoothTransition.le_one p
    simp only [handleCurve, pairCurve, zero_mul, sub_zero]
    have hf₀ : 0 ≤ 1 + 8 * (Real.smoothTransition p * X) := by nlinarith
    have hf₁ : 1 + 8 * (Real.smoothTransition p * X) ≤ 4 := by nlinarith
    have hX2 : X ^ 2 ≤ (1 / 16 + 13 / 48 * Real.smoothTransition p) ^ 2 :=
      sq_le_sq' (by linarith) h₂
    exact ⟨by nlinarith [mul_nonneg (sq_nonneg X) hf₀],
      by nlinarith [mul_le_mul hX2 hf₁ hf₀ (sq_nonneg _)]⟩
  have hturn : ∀ p, ∀ X ∈ G.span 1 p, deriv (fun x ↦ handleCurve (x, p)) X = 0 →
      X = 0 ∧ deriv (deriv fun x ↦ handleCurve (x, p)) X = -2 := fun p X hX hd ↦ by
    obtain ⟨h₁, h₂, -⟩ := deriv_pairCurve (Real.smoothTransition p) 0 X
    obtain ⟨hl, -⟩ := hspan p X hX
    have s₀ := Real.smoothTransition.nonneg p
    have s₁ := Real.smoothTransition.le_one p
    change deriv (pairCurve (Real.smoothTransition p) 0) X = 0 at hd
    change X = 0 ∧ deriv (deriv (pairCurve (Real.smoothTransition p) 0)) X = -2
    rw [h₁, zero_mul, sub_zero] at hd
    rw [h₂]
    have hX0 : X = 0 := by
      refine (mul_eq_zero.1 (show X * (2 + 24 * Real.smoothTransition p * X) = 0 by linarith)
        ).resolve_right fun e ↦ ?_
      nlinarith
    subst hX0
    exact ⟨rfl, by ring⟩
  have hm : IsFoldModel G (fun _ ↦ 0) handleCurve := by
    refine ⟨contDiff_const, by unfold handleCurve pairCurve; fun_prop, fun p ↦ ?_, fun p z hz ↦ ?_,
      fun y p z hz hy hs ↦ ?_, fun y p X hX hy hs ↦ ?_, fun y p X hX hd hI ↦ ?_,
      fun p X hX hd _ ↦ ?_⟩
    · exact ⟨(show (-1 : ℝ) ≤ -(1 / 10000) by norm_num).trans (key p).2.2.2.1.1,
        (key p).2.2.2.1.2.trans (by norm_num)⟩
    · obtain ⟨⟨h₁, h₂⟩, -⟩ := (key p).1 z hz
      obtain ⟨h₃, h₄⟩ := hlow p _ (hz 1)
      have := Real.smoothTransition.le_one p
      have := Real.smoothTransition.nonneg p
      simp only [foldHeight, zero_mul, add_zero]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨-, h₄⟩ := hlow p _ (hz 1)
      have hI := hs.2.trans_le (key p).2.2.2.1.2
      have := Real.smoothTransition.le_one p
      have := Real.smoothTransition.nonneg p
      simp only [foldHeight, zero_mul, add_zero] at hI
      rcases (key p).2.1 y _ hy with h | h <;> nlinarith
    · obtain ⟨hl, hr⟩ := hspan p X hX
      have s₀ := Real.smoothTransition.nonneg p
      have s₁ := Real.smoothTransition.le_one p
      rcases (key p).2.2.1 y _ hy with h | ⟨h, hlow'⟩
      · have hI := (key p).2.2.2.1.1.trans_lt hs.1
        simp only [handleCurve, pairCurve, zero_mul, sub_zero] at hI
        have hX2 : 1 / 1024 ≤ X ^ 2 := by
          rw [← sq_abs]
          nlinarith
        nlinarith [mul_le_mul hX2 (show 1 / 2 ≤ 1 + 8 * (Real.smoothTransition p * X) by nlinarith)
          (by norm_num) (sq_nonneg X)]
      · have hI : handleCurve (X, p) < -(1 / 20000) := hlow' hs
        obtain ⟨h₁, h₂⟩ := abs_le.1 h
        simp only [handleCurve, pairCurve, zero_mul, sub_zero] at hI
        nlinarith [mul_le_mul_of_nonneg_left
          (show 1 + 8 * (Real.smoothTransition p * X) ≤ 2 by nlinarith) (sq_nonneg X)]
    · obtain ⟨rfl, -⟩ := hturn p X hX hd
      rw [show handleCurve (0, p) = 0 by simp [handleCurve, pairCurve]] at hI
      exact (key p).2.2.2.2 y hI
    · obtain ⟨-, e⟩ := hturn p X hX hd
      exact Or.inr (Or.inl ⟨by rw [e]; norm_num, by rw [e]; norm_num⟩)
  exact ⟨hm.isSolidModel, hm.allowed hτ⟩

end TangleGeneral.Values

end
