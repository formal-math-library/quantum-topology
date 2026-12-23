import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Arcs

/-!
# Links on the marked disc and the points of the basic diagrams

Links with a constant height on each curve, and coordinates for the points of the diameters,
chords and circles.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

namespace MarkedSurface.Link

variable {S : MarkedSurface}

/-- A link with a constant height on each curve of a diagram. -/
def ofHeights (D : CurveDiagram S) (c : Fin D.numCurves → ℝ)
    (h : ∀ i j, ∀ s ∈ innerDomain (D.isArc i), ∀ t ∈ innerDomain (D.isArc j),
      D.curve i s = D.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) → c i ≠ c j) : Link S where
  toCurveDiagram := D
  height i _ := c i
  continuous_height _ := continuous_const
  periodic_height _ _ _ := rfl
  height_ne := h

lemma not_isOver_of_const {L : Link S} {r : ℝ} (h : ∀ i t, L.height i t = r) {x u w} :
    ¬L.IsOver x u w := by
  rintro ⟨i, s, -, j, t, -, -, -, hlt, -, -⟩
  exact hlt.ne (by rw [h, h])

end MarkedSurface.Link

namespace discSurface

open SmoothDisc MarkedSurface

lemma component_diagram {P : Finset SmoothDisc} {n : ℕ} {isArc : Fin n → Bool}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsPlaneMulticurve P isArc γ) (i : Fin n)
    (x : SmoothDisc) : x ∈ (diagram P isArc γ h).component i ↔
      ∃ t ∈ paramDomain (isArc i), γ i t = x.val := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (val_clamp (h.norm_le i ht)).symm⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, (congrArg clamp he).trans (clamp_val x)⟩

lemma image_diagram {P : Finset SmoothDisc} {n : ℕ} {isArc : Fin n → Bool}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsPlaneMulticurve P isArc γ)
    (x : SmoothDisc) : x ∈ (diagram P isArc γ h).image ↔
      ∃ i, ∃ t ∈ paramDomain (isArc i), γ i t = x.val :=
  mem_iUnion.trans (exists_congr fun i => component_diagram h i x)

lemma exists_hLine_eq (x : SmoothDisc) :
    (∃ t ∈ Icc (0 : ℝ) 1, hLine t = x.val) ↔ x.val 1 = 0 := by
  refine ⟨fun ⟨t, _, h⟩ => by simp [← h, hLine], fun h => ?_⟩
  have h2 := x.sq_add_sq_le
  refine ⟨(x.val 0 + 1) / 2, ⟨by nlinarith, by nlinarith⟩, plane_ext ?_ (by simp [hLine, h])⟩
  simp [hLine]; ring

lemma exists_vLine_eq (x : SmoothDisc) :
    (∃ t ∈ Icc (0 : ℝ) 1, vLine t = x.val) ↔ x.val 0 = 0 := by
  refine ⟨fun ⟨t, _, h⟩ => by simp [← h, vLine], fun h => ?_⟩
  have h2 := x.sq_add_sq_le
  refine ⟨(x.val 1 + 1) / 2, ⟨by nlinarith, by nlinarith⟩, plane_ext (by simp [vLine, h]) ?_⟩
  simp [vLine]; ring

lemma mem_image_hDiagram (x : SmoothDisc) : x ∈ hDiagram.image ↔ x.val 1 = 0 :=
  (image_diagram _ x).trans ((exists_const (Fin 1)).trans (exists_hLine_eq x))

lemma mem_image_vDiagram (x : SmoothDisc) : x ∈ vDiagram.image ↔ x.val 0 = 0 :=
  (image_diagram _ x).trans ((exists_const (Fin 1)).trans (exists_vLine_eq x))

lemma mem_image_crossDiagram (x : SmoothDisc) :
    x ∈ crossDiagram.image ↔ x.val 1 = 0 ∨ x.val 0 = 0 :=
  (image_diagram _ x).trans (Fin.exists_fin_two.trans
    (or_congr (exists_hLine_eq x) (exists_vLine_eq x)))

lemma mem_image_circleDiagram {P : Finset SmoothDisc} {hP} (x : SmoothDisc) :
    x ∈ (circleDiagram P hP).image ↔ ‖x.val‖ = 1 / 2 := by
  refine (image_diagram _ x).trans ⟨fun ⟨_, t, _, h⟩ => ?_, fun h => ?_⟩
  · rw [← h, norm_circleCurve (by norm_num)]
  · obtain ⟨t, ht⟩ := circleCurve_surjective (by norm_num) h
    exact ⟨0, t, trivial, ht⟩

/-- The link of plane curves, each without self-crossings, with constant heights. -/
def planeLink {P : Finset SmoothDisc} {n : ℕ} {isArc : Fin n → Bool}
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsPlaneMulticurve P isArc γ)
    (hinj : ∀ i, ∀ s ∈ innerDomain (isArc i), ∀ t ∈ innerDomain (isArc i), γ i s = γ i t →
      ∃ k : ℤ, t = s + k)
    (c : Fin n → ℝ)
    (hc : ∀ i j, i ≠ j → ∀ s ∈ innerDomain (isArc i), ∀ t ∈ innerDomain (isArc j),
      γ i s = γ j t → c i ≠ c j) : Link (discSurface P) :=
  .ofHeights (diagram P isArc γ h) c fun i j s hs t ht he hne => by
    have he' := h.eq_of_clamp_eq (innerDomain_subset _ hs) (innerDomain_subset _ ht) he
    refine hc i j (fun hij => hne ⟨hij, ?_⟩) s hs t ht he'
    subst hij
    exact hinj i s hs t ht he'

lemma injOn_arcs {P : Finset SmoothDisc} {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, IsPlaneArc P (γ i)) (i : Fin n) (s : ℝ) (hs : s ∈ innerDomain true) (t : ℝ)
    (ht : t ∈ innerDomain true) (he : γ i s = γ i t) : ∃ k : ℤ, t = s + k :=
  ⟨0, by simp [(h i).injOn hs ht he]⟩

/-- The crossing diameters with heights `a` on the horizontal and `b` on the vertical one. -/
def crossLink (a b : ℝ) (hab : a ≠ b) : Link (discSurface cardinalPoints) :=
  planeLink (isArc := fun _ : Fin 2 => true) (γ := ![hLine, vLine]) crossDiagram_isPlane
      (injOn_arcs (Fin.forall_fin_two.2 ⟨isPlaneArc_hLine, isPlaneArc_vLine⟩)) ![a, b]
      (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨absurd rfl, fun _ _ _ _ _ _ => hab⟩,
        Fin.forall_fin_two.2 ⟨fun _ _ _ _ _ _ => hab.symm, absurd rfl⟩⟩)

/-- The two chords from `(1, 0)` with heights `a` and `b`. -/
def chordPairLink (a b : ℝ) : Link (discSurface cardinalPoints) :=
  planeLink (isArc := fun _ : Fin 2 => true) (γ := ![chordCurve 1, chordCurve (-1)])
    chordPairDiagram_isPlane
    (injOn_arcs (Fin.forall_fin_two.2
      ⟨isPlaneArc_chordCurve (.inl rfl), isPlaneArc_chordCurve (.inr rfl)⟩)) ![a, b]
    (Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨absurd rfl, fun _ s hs t ht he => absurd he
          (chordCurve_ne hs.1)⟩,
        Fin.forall_fin_two.2 ⟨fun _ s hs t ht he => absurd he.symm (chordCurve_ne ht.1),
          absurd rfl⟩⟩)

/-- The horizontal diameter as a link. -/
def hLink : Link (discSurface cardinalPoints) :=
  planeLink hDiagram_isPlane (injOn_arcs fun _ => isPlaneArc_hLine) 0
    fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The vertical diameter as a link. -/
def vLink : Link (discSurface cardinalPoints) :=
  planeLink vDiagram_isPlane (injOn_arcs fun _ => isPlaneArc_vLine) 0
    fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The chord from `(1, 0)` to `(0, σ)` as a link. -/
def chordLink (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : Link (discSurface cardinalPoints) :=
  planeLink (chordDiagram_isPlane σ hσ) (injOn_arcs fun _ => isPlaneArc_chordCurve hσ) 0
    fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The teardrop as a link. -/
def teardropLink : Link (discSurface cardinalPoints) :=
  planeLink teardropDiagram_isPlane (injOn_arcs fun _ => isPlaneArc_teardrop) 0
    fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The circle as a link. -/
def circleLink (P : Finset SmoothDisc) (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ ≠ 1 / 2) :
    Link (discSurface P) :=
  planeLink (n := 1) (isPlaneMulticurve_circle (P := P) (by norm_num) (by norm_num) hP)
    (fun _ s _ t _ he => (circleCurve_eq_iff (by norm_num)).1 he) 0
    fun i j hij => absurd (Subsingleton.elim i j) hij

end discSurface

end Canon
