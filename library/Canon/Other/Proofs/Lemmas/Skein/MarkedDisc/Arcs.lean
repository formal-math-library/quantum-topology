import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Curves
import Canon.Other.Proofs.Skein.Marked.Diagram

/-!
# Basic diagrams on marked discs

Diameters, chords, circles and the teardrop at a marked point, as curve diagrams on discs whose
marked points lie on the boundary circle, and links made of them with constant heights.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.discSurface

open SmoothDisc MarkedSurface

/-- The four marked points at the ends of the axes. -/
def cardinalPoints : Finset SmoothDisc :=
  open Classical in {point 1 0, point (-1) 0, point 0 1, point 0 (-1)}

/-- The marked centre of the disc. -/
def centerPoint : Finset SmoothDisc := {point 0 0}

lemma norm_val_cardinal {p : SmoothDisc} (hp : p ∈ cardinalPoints) : ‖p.val‖ = 1 := by
  classical
  rw [norm_eq_one_iff]
  simp only [cardinalPoints, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- A plane curve is an arc of the disc with marked points `P`: its ends are in `P`, it is not
radially stationary there, and its interior is embedded in the open disc. -/
structure IsPlaneArc (P : Finset SmoothDisc) (c : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  smooth : ContDiff ℝ ∞ c
  deriv_ne : ∀ t ∈ Icc (0 : ℝ) 1, deriv c t ≠ 0
  end_norm : ∀ b, ‖c (endParam b)‖ = 1
  end_mem : ∀ b, clamp (c (endParam b)) ∈ P
  end_radial : ∀ b, c (endParam b) 0 * deriv c (endParam b) 0 +
    c (endParam b) 1 * deriv c (endParam b) 1 ≠ 0
  inner_norm : ∀ t ∈ Ioo (0 : ℝ) 1, ‖c t‖ < 1
  injOn : InjOn c (Ioo 0 1)
  rays : c 0 = c 1 → ∀ r : ℝ, 0 < r → deriv c 0 ≠ r • -deriv c 1

variable {P : Finset SmoothDisc} {n : ℕ}

/-- Finitely many embedded arcs in general position form a multicurve. -/
lemma IsPlaneMulticurve.of_arcs (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ = 1)
    {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} (h : ∀ i, IsPlaneArc P (c i))
    (hcross : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, c i s = c j t →
      cross (deriv (c i) s) (deriv (c j) t) ≠ 0)
    (htriple : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ t ∈ Ioo (0 : ℝ) 1, c i r = c j s → c j s ≠ c k t)
    (hrays : ∀ i j, i ≠ j → ∀ a b, c i (endParam a) = c j (endParam b) → ∀ r : ℝ, 0 < r →
      (bif a then (-1 : ℝ) else 1) • deriv (c i) (endParam a) ≠
        r • (bif b then (-1 : ℝ) else 1) • deriv (c j) (endParam b)) :
    IsPlaneMulticurve P (fun _ => true) c where
  smooth i := (h i).smooth
  periodic _ hi := absurd hi (by simp)
  deriv_ne i := (h i).deriv_ne
  end_norm i _ := (h i).end_norm
  end_mem i _ := (h i).end_mem
  end_radial i _ := (h i).end_radial
  inner_norm i := (h i).inner_norm
  inner_notMem i t ht hm := by
    have hlt := (h i).inner_norm t ht
    exact hlt.ne (val_clamp hlt.le ▸ hP _ hm)
  crossing i j s hs t ht he hne := by
    refine hcross i j (fun hij => hne ⟨hij, 0, ?_⟩) s hs t ht he
    subst hij; simp [(h i).injOn hs ht he]
  double i j k r hr s hs t ht he he' := by
    by_cases hij : i = j
    · subst hij; exact .inl ⟨rfl, 0, by simp [(h i).injOn hr hs he]⟩
    by_cases hjk : j = k
    · subst hjk; exact .inr (.inl ⟨rfl, 0, by simp [(h j).injOn hs ht he']⟩)
    by_cases hik : i = k
    · subst hik; exact .inr (.inr ⟨rfl, 0, by simp [(h i).injOn hr ht (he.trans he')]⟩)
    exact absurd he' (htriple i j k hij hjk hik r hr s hs t ht he)
  rays i j _ _ a b he hne r hr := by
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun e => hne ⟨rfl, e⟩
      cases a <;> cases b <;> simp_all only [endParam, ne_eq, Bool.cond_true, Bool.cond_false,
        one_smul, neg_one_smul, not_true_eq_false]
      · exact (h i).rays he r hr
      · intro e
        refine (h i).rays he.symm r⁻¹ (inv_pos.2 hr) ?_
        rw [e, inv_smul_smul₀ hr.ne']
    · exact hrays i j hij a b he r hr

lemma IsPlaneMulticurve.of_arc (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ = 1)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsPlaneArc P c) :
    IsPlaneMulticurve P (n := 1) (fun _ => true) fun _ => c :=
  .of_arcs hP (fun _ => h) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j _ hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

/-- Two embedded arcs crossing transversely form a multicurve. -/
lemma IsPlaneMulticurve.of_arc_pair (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ = 1)
    {c d : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : IsPlaneArc P c) (hd : IsPlaneArc P d)
    (hcross : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, c s = d t →
      cross (deriv c s) (deriv d t) ≠ 0)
    (hrays : ∀ a b, c (endParam a) = d (endParam b) → ∀ r : ℝ, 0 < r →
      (bif a then (-1 : ℝ) else 1) • deriv c (endParam a) ≠
        r • (bif b then (-1 : ℝ) else 1) • deriv d (endParam b)) :
    IsPlaneMulticurve P (n := 2) (fun _ => true) ![c, d] := by
  refine .of_arcs hP (Fin.forall_fin_two.2 ⟨hc, hd⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨absurd rfl, fun _ => hcross⟩,
      Fin.forall_fin_two.2 ⟨fun _ s hs t ht he e => hcross t ht s hs he.symm ?_, absurd rfl⟩⟩)
    (fun i j k hij hjk hik => absurd hik (by omega))
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨absurd rfl, fun _ => hrays⟩,
      Fin.forall_fin_two.2 ⟨fun _ b a he r hr e => ?_, absurd rfl⟩⟩)
  · simp [cross] at e ⊢
    linarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he e
    refine hrays a b he.symm r⁻¹ (inv_pos.2 hr) ?_
    rw [e, inv_smul_smul₀ hr.ne']

/-! ### The curves -/

/-- The horizontal diameter. -/
def hLine (t : ℝ) : EuclideanSpace ℝ (Fin 2) := planePoint (2 * t - 1) 0

/-- The vertical diameter. -/
def vLine (t : ℝ) : EuclideanSpace ℝ (Fin 2) := planePoint 0 (2 * t - 1)

/-- The chord from `(1, 0)` to `(0, σ)`. -/
def chordCurve (σ t : ℝ) : EuclideanSpace ℝ (Fin 2) := planePoint (1 - t) (σ * t)

/-- A loop at `(1, 0)` around an empty region. -/
def teardrop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (1 - Real.sin (Real.pi * t)) (Real.sin (2 * (Real.pi * t)) / 4)

lemma deriv_hLine (t : ℝ) : deriv hLine t = planePoint 2 0 :=
  (hasDerivAt_planePoint (by simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1)
    (hasDerivAt_const t 0)).deriv

lemma deriv_vLine (t : ℝ) : deriv vLine t = planePoint 0 2 :=
  (hasDerivAt_planePoint (hasDerivAt_const t 0)
    (by simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1)).deriv

lemma deriv_chordCurve (σ t : ℝ) : deriv (chordCurve σ) t = planePoint (-1) σ :=
  (hasDerivAt_planePoint (by simpa using (hasDerivAt_id t).const_sub 1)
    (by simpa using (hasDerivAt_id t).const_mul σ)).deriv

lemma isPlaneArc_hLine : IsPlaneArc cardinalPoints hLine where
  smooth := contDiff_planePoint (by fun_prop) contDiff_const
  deriv_ne t _ := by simp [deriv_hLine, planePoint_eq_zero]
  end_norm b := norm_planePoint_eq_one (by cases b <;> norm_num [endParam])
  end_mem b := by
    classical
    cases b <;> norm_num [hLine, endParam, cardinalPoints, point]
  end_radial b := by cases b <;> norm_num [deriv_hLine, hLine, endParam]
  inner_norm t ht := norm_planePoint_lt_one (by nlinarith [ht.1, ht.2])
  injOn s _ t _ h := by simpa [hLine] using congrArg (fun v => v 0) h
  rays h := absurd (congrArg (fun v => v 0) h) (by norm_num [hLine])

lemma isPlaneArc_vLine : IsPlaneArc cardinalPoints vLine where
  smooth := contDiff_planePoint contDiff_const (by fun_prop)
  deriv_ne t _ := by simp [deriv_vLine, planePoint_eq_zero]
  end_norm b := norm_planePoint_eq_one (by cases b <;> norm_num [endParam])
  end_mem b := by
    classical
    cases b <;> norm_num [vLine, endParam, cardinalPoints, point]
  end_radial b := by cases b <;> norm_num [deriv_vLine, vLine, endParam]
  inner_norm t ht := norm_planePoint_lt_one (by nlinarith [ht.1, ht.2])
  injOn s _ t _ h := by simpa [vLine] using congrArg (fun v => v 1) h
  rays h := absurd (congrArg (fun v => v 1) h) (by norm_num [vLine])

lemma isPlaneArc_chordCurve {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsPlaneArc cardinalPoints (chordCurve σ) where
  smooth := contDiff_planePoint (by fun_prop) (by fun_prop)
  deriv_ne t _ := by simp [deriv_chordCurve, planePoint_eq_zero]
  end_norm b := norm_planePoint_eq_one (by
    rcases hσ with rfl | rfl <;> cases b <;> norm_num [endParam])
  end_mem b := by
    classical
    rcases hσ with rfl | rfl <;> cases b <;>
      norm_num [chordCurve, endParam, cardinalPoints, point]
  end_radial b := by
    rcases hσ with rfl | rfl <;> cases b <;> norm_num [deriv_chordCurve, chordCurve, endParam]
  inner_norm t ht := norm_planePoint_lt_one (by
    rcases hσ with rfl | rfl <;> nlinarith [ht.1, ht.2])
  injOn s _ t _ h := by simpa [chordCurve] using congrArg (fun v => v 0) h
  rays h := absurd (congrArg (fun v => v 0) h) (by norm_num [chordCurve])

/-- A circle inside the disc, away from the marked points, is a multicurve. -/
lemma isPlaneMulticurve_circle {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ ≠ r) :
    IsPlaneMulticurve P (n := 1) (fun _ => false) fun _ => circleCurve r where
  smooth _ := contDiff_planePoint (by fun_prop) (by fun_prop)
  periodic _ _ t := ((circleCurve_eq_iff hr.ne').2 ⟨1, by simp⟩).symm
  deriv_ne _ t _ h := by
    rw [(hasDerivAt_circleCurve r t).deriv, planePoint_eq_zero] at h
    simp [hr.ne', Real.pi_ne_zero] at h
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
  end_norm _ h := absurd h (by simp)
  end_mem _ h := absurd h (by simp)
  end_radial _ h := absurd h (by simp)
  inner_norm _ t _ := by rwa [norm_circleCurve hr.le]
  inner_notMem _ t _ hm := hP _ hm (by
    rw [val_clamp (by rw [norm_circleCurve hr.le]; exact hr1.le), norm_circleCurve hr.le])
  crossing _ _ s _ t _ he hne :=
    absurd ⟨Subsingleton.elim _ _, (circleCurve_eq_iff hr.ne').1 he⟩ hne
  double _ _ _ r' _ s _ _ _ he _ :=
    .inl ⟨Subsingleton.elim _ _, (circleCurve_eq_iff hr.ne').1 he⟩
  rays _ _ h := absurd h (by simp)

lemma hasDerivAt_teardrop (t : ℝ) : HasDerivAt teardrop
    (planePoint (-(Real.cos (Real.pi * t) * Real.pi))
      (Real.cos (2 * (Real.pi * t)) * (2 * Real.pi) / 4)) t := by
  have h : HasDerivAt (fun u => Real.pi * u) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  exact hasDerivAt_planePoint (by simpa using h.sin.const_sub 1)
    ((h.const_mul 2).sin.div_const 4)

lemma isPlaneArc_teardrop : IsPlaneArc cardinalPoints teardrop where
  smooth := contDiff_planePoint (by fun_prop) (by fun_prop)
  deriv_ne t _ h := by
    rw [(hasDerivAt_teardrop t).deriv, planePoint_eq_zero] at h
    simp [Real.pi_ne_zero, Real.cos_two_mul] at h
    obtain ⟨h0, h1⟩ := h
    rw [h0] at h1
    norm_num at h1
  end_norm b := norm_planePoint_eq_one (by cases b <;> simp [endParam])
  end_mem b := by
    classical
    cases b <;> simp [teardrop, endParam, cardinalPoints, point]
  end_radial b := by
    rw [(hasDerivAt_teardrop _).deriv]
    cases b <;> simp [teardrop, endParam, Real.pi_ne_zero]
  inner_norm t ht := norm_planePoint_lt_one (by
    have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
    have hs1 := Real.sin_le_one (Real.pi * t)
    rw [Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), mul_pos hs hs,
      sq_nonneg (Real.cos (Real.pi * t)), mul_le_mul_of_nonneg_left hs1 hs.le])
  injOn s hs t ht h := by
    have hpi := Real.pi_pos
    have h0 : Real.sin (Real.pi * s) = Real.sin (Real.pi * t) := by
      simpa [teardrop] using congrArg (fun v => v 0) h
    have h1 : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) := by
      have hx : Real.sin (Real.pi * s) * Real.cos (Real.pi * s) =
          Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
        have := congrArg (fun v => v 1) h
        simp only [teardrop, planePoint_one, Real.sin_two_mul] at this
        linarith
      rw [← h0] at hx
      exact mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hs.1)
        (by nlinarith [hs.2])).ne' hx
    have := Real.injOn_cos ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h1
    exact mul_left_cancel₀ hpi.ne' this
  rays _ r hr h := by
    have h0 := congrArg (fun v => v 1) h
    rw [(hasDerivAt_teardrop 0).deriv, (hasDerivAt_teardrop 1).deriv] at h0
    simp at h0
    nlinarith [Real.pi_pos]

lemma chordCurve_ne {s : ℝ} (hs : 0 < s) {t : ℝ} : chordCurve 1 s ≠ chordCurve (-1) t := by
  intro h
  have h0 := congrArg (fun v => v 0) h
  have h1 := congrArg (fun v => v 1) h
  simp [chordCurve] at h0 h1
  linarith

/-! ### The diagrams -/

lemma hDiagram_isPlane : IsPlaneMulticurve cardinalPoints (n := 1) (fun _ => true)
    fun _ => hLine :=
  .of_arc (fun _ => norm_val_cardinal) isPlaneArc_hLine

lemma vDiagram_isPlane : IsPlaneMulticurve cardinalPoints (n := 1) (fun _ => true)
    fun _ => vLine :=
  .of_arc (fun _ => norm_val_cardinal) isPlaneArc_vLine

lemma chordDiagram_isPlane (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    IsPlaneMulticurve cardinalPoints (n := 1) (fun _ => true) fun _ => chordCurve σ :=
  .of_arc (fun _ => norm_val_cardinal) (isPlaneArc_chordCurve hσ)

lemma teardropDiagram_isPlane : IsPlaneMulticurve cardinalPoints (n := 1) (fun _ => true)
    fun _ => teardrop :=
  .of_arc (fun _ => norm_val_cardinal) isPlaneArc_teardrop

lemma crossDiagram_isPlane :
    IsPlaneMulticurve cardinalPoints (n := 2) (fun _ => true) ![hLine, vLine] :=
  .of_arc_pair (fun _ => norm_val_cardinal) isPlaneArc_hLine
    isPlaneArc_vLine (fun s _ t _ _ => by simp [deriv_hLine, deriv_vLine, cross])
    fun a b h => absurd h (by
      cases a <;> cases b <;> intro h <;>
        have h0 := congrArg (fun v => v 0) h <;> norm_num [hLine, vLine, endParam] at h0)

lemma chordPairDiagram_isPlane :
    IsPlaneMulticurve cardinalPoints (n := 2) (fun _ => true) ![chordCurve 1, chordCurve (-1)] :=
  .of_arc_pair (fun _ => norm_val_cardinal)
    (isPlaneArc_chordCurve (.inl rfl)) (isPlaneArc_chordCurve (.inr rfl))
    (fun s _ t _ _ => by norm_num [deriv_chordCurve, cross])
    fun a b _ r hr h => by
      have h0 := congrArg (fun v => v 0) h
      have h1 := congrArg (fun v => v 1) h
      cases a <;> cases b <;> simp [deriv_chordCurve] at h0 h1 <;> linarith

/-- The horizontal diameter as a diagram. -/
def hDiagram : CurveDiagram (discSurface cardinalPoints) :=
  diagram cardinalPoints _ _ hDiagram_isPlane

/-- The vertical diameter as a diagram. -/
def vDiagram : CurveDiagram (discSurface cardinalPoints) :=
  diagram cardinalPoints _ _ vDiagram_isPlane

/-- The two crossing diameters. -/
def crossDiagram : CurveDiagram (discSurface cardinalPoints) :=
  diagram cardinalPoints _ _ crossDiagram_isPlane

/-- The chord from `(1, 0)` to `(0, σ)` for `σ = ±1`. -/
def chordDiagram (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : CurveDiagram (discSurface cardinalPoints) :=
  diagram cardinalPoints _ _ (chordDiagram_isPlane σ hσ)

/-- The two chords from `(1, 0)`. -/
def chordPairDiagram : CurveDiagram (discSurface cardinalPoints) :=
  diagram cardinalPoints _ _ chordPairDiagram_isPlane

/-- The teardrop as a diagram. -/
def teardropDiagram : CurveDiagram (discSurface cardinalPoints) :=
  diagram cardinalPoints _ _ teardropDiagram_isPlane

/-- The circle of radius one half as a diagram. -/
def circleDiagram (P : Finset SmoothDisc) (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ ≠ 1 / 2) :
    CurveDiagram (discSurface P) :=
  diagram P _ _ (isPlaneMulticurve_circle (by norm_num) (by norm_num) hP)

end Canon.discSurface
