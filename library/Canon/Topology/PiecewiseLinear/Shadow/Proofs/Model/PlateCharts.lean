/-
Germs that are models of simple polyhedra, and those of the rectangle of a diagram.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Diagram

/-!
# Model germs

A model germ is a germ on the cone of one of the five models of a simple polyhedron.

## Main definitions and results

* `HandleCalculus.Shadow.shadowModels`: the five models.
* `HandleCalculus.Shadow.HasModelGerm`: model germs, giving model charts.
* `HandleCalculus.Shadow.hasModelGerm_plate`: the rectangle has model germs at all its points.
-/

noncomputable section

open Set Function Topology Filter SpineModel

namespace HandleCalculus.Shadow

/-- The five models of a simple polyhedron with boundary. -/
def shadowModels : Set (Set (Fin 3 → ℝ)) :=
  {disc, tripleLine, vertexCone, halfDisc, tripleLineEnd}

/-- The three models of a simple polyhedron without boundary. -/
def closedModels : Set (Set (Fin 3 → ℝ)) :=
  {disc, tripleLine, vertexCone}

/-- The set has at the point the germ of one of the models in `M`. -/
def HasGermIn (M : Set (Set (Fin 3 → ℝ))) (X : Set (Fin 4 → ℝ)) (x : Fin 4 → ℝ) : Prop :=
  ∃ C, ∃ m ∈ M, ModelCone C m ∧ HasGerm X x C

/-- The set has at the point the germ of one of the five models. -/
def HasModelGerm (X : Set (Fin 4 → ℝ)) (x : Fin 4 → ℝ) : Prop :=
  HasGermIn shadowModels X x

variable {X Y : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ}

/-- A germ of a plane is a model germ. -/
theorem hasModelGerm_of_disc (h : HasGerm X x discCone) : HasModelGerm X x :=
  ⟨_, _, by simp [shadowModels], modelCone_disc, h⟩

/-- A germ of a half plane is a model germ. -/
theorem hasModelGerm_of_halfDisc (h : HasGerm X x halfDiscCone) : HasModelGerm X x :=
  ⟨_, _, by simp [shadowModels], modelCone_halfDisc, h⟩

/-- A germ of three half planes is a model germ. -/
theorem hasModelGerm_of_tripleLine (h : HasGerm X x tripleLineCone) : HasModelGerm X x :=
  ⟨_, _, by simp [shadowModels], modelCone_tripleLine, h⟩

/-- A germ of three quarter planes is a model germ. -/
theorem hasModelGerm_of_tripleLineEnd (h : HasGerm X x tripleLineEndCone) : HasModelGerm X x :=
  ⟨_, _, by simp [shadowModels], modelCone_tripleLineEnd, h⟩

/-- A germ of the cone on the edges of a tetrahedron is a model germ. -/
theorem hasModelGerm_of_vertexCone (h : HasGerm X x vertexConeCone) : HasModelGerm X x :=
  ⟨_, _, by simp [shadowModels], modelCone_vertexCone, h⟩

/-- Model germs are carried along. -/
theorem HasModelGerm.comap {e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)} (he : IsPLAut e)
    (h : HasModelGerm Y (e x)) (hX : ∀ᶠ y in 𝓝 x, y ∈ X ↔ e y ∈ Y) : HasModelGerm X x := by
  obtain ⟨C, m, hm, hC, hY⟩ := h
  exact ⟨C, m, hm, hC, hY.comap he hX⟩

/-- The three models without boundary are among the five. -/
theorem closedModels_subset : closedModels ⊆ shadowModels := by
  intro m hm
  rcases hm with rfl | rfl | rfl <;> simp [shadowModels]

/-- A germ of a plane is a germ without boundary. -/
theorem hasGermIn_of_disc {M : Set (Set (Fin 3 → ℝ))} (hM : closedModels ⊆ M)
    (h : HasGerm X x discCone) : HasGermIn M X x :=
  ⟨_, _, hM (by simp [closedModels]), modelCone_disc, h⟩

/-- A germ of three half planes is a germ without boundary. -/
theorem hasGermIn_of_tripleLine {M : Set (Set (Fin 3 → ℝ))} (hM : closedModels ⊆ M)
    (h : HasGerm X x tripleLineCone) : HasGermIn M X x :=
  ⟨_, _, hM (by simp [closedModels]), modelCone_tripleLine, h⟩

/-- A germ of the cone on the edges of a tetrahedron is a germ without boundary. -/
theorem hasGermIn_of_vertexCone {M : Set (Set (Fin 3 → ℝ))} (hM : closedModels ⊆ M)
    (h : HasGerm X x vertexConeCone) : HasGermIn M X x :=
  ⟨_, _, hM (by simp [closedModels]), modelCone_vertexCone, h⟩

/-- Germs are carried along. -/
theorem HasGermIn.comap {M : Set (Set (Fin 3 → ℝ))} {e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)}
    (he : IsPLAut e)
    (h : HasGermIn M Y (e x)) (hX : ∀ᶠ y in 𝓝 x, y ∈ X ↔ e y ∈ Y) : HasGermIn M X x := by
  obtain ⟨C, m, hm, hC, hY⟩ := h
  exact ⟨C, m, hm, hC, hY.comap he hX⟩

/-- More models allow more germs. -/
theorem HasGermIn.mono {M M' : Set (Set (Fin 3 → ℝ))} (h : HasGermIn M X x) (hM : M ⊆ M') :
    HasGermIn M' X x :=
  let ⟨C, m, hm, hC, hX⟩ := h
  ⟨C, m, hM hm, hC, hX⟩

/-- A model germ gives a model chart. -/
theorem HasModelGerm.isLocalModel (h : HasModelGerm X x) {W : Set (Fin 4 → ℝ)} (hW : W ∈ 𝓝 x) :
    ∃ m ∈ shadowModels, IsLocalModel X W m x := by
  obtain ⟨C, m, hm, hC, hX⟩ := h
  exact ⟨m, hm, hC.isLocalModel hX hW⟩

/-- The rectangle has model germs, at a point with nonnegative coordinates. -/
theorem hasModelGerm_plate_of_nonneg {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hx : x ∈ plate σ ρ)
    (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) : HasModelGerm (plate σ ρ) x := by
  obtain ⟨a, b, x2, x3⟩ := hx
  rw [abs_le] at a b
  have hev0 : ∀ᶠ y in 𝓝 x, -σ < y 0 :=
    continuous_apply (A := fun _ : Fin 4 => ℝ) 0 |>.continuousAt.eventually
      (lt_mem_nhds (by linarith))
  have hev1 : ∀ᶠ y in 𝓝 x, -ρ < y 1 :=
    continuous_apply (A := fun _ : Fin 4 => ℝ) 1 |>.continuousAt.eventually
      (lt_mem_nhds (by linarith))
  have iff0 : ∀ᶠ y in 𝓝 x, |y 0| ≤ σ ↔ (x 0 = σ → y 0 ≤ σ) := by
    rcases a.2.lt_or_eq with ha | ha
    · filter_upwards [hev0, (continuous_apply 0).continuousAt.eventually (gt_mem_nhds ha)]
        with y h h' using iff_of_true (abs_le.2 ⟨h.le, h'.le⟩) fun e => absurd e ha.ne
    · filter_upwards [hev0] with y h
      simp [abs_le, ha, h.le]
  have iff1 : ∀ᶠ y in 𝓝 x, |y 1| ≤ ρ ↔ (x 1 = ρ → y 1 ≤ ρ) := by
    rcases b.2.lt_or_eq with hb | hb
    · filter_upwards [hev1, (continuous_apply 1).continuousAt.eventually (gt_mem_nhds hb)]
        with y h h' using iff_of_true (abs_le.2 ⟨h.le, h'.le⟩) fun e => absurd e hb.ne
    · filter_upwards [hev1] with y h
      simp [abs_le, hb, h.le]
  have ht := isPLAut_translateBy x
  rcases a.2.lt_or_eq with ha | ha <;> rcases b.2.lt_or_eq with hb | hb
  · refine hasModelGerm_of_disc (hasGerm_plane.of_translate ?_)
    filter_upwards [iff0, iff1] with y h h'
    simp [plate, h, h', ha.ne, hb.ne, x2, x3]
  · refine hasModelGerm_of_halfDisc (HasGerm.comap ((ht.trans
      (isPLAut_scaleCoord 1 (-1) (by norm_num))).trans (isPLAut_permCoord (Equiv.swap 0 1)))
      (Y := {y | y 2 = 0 ∧ y 3 = 0 ∧ 0 ≤ y 0}) ?_ ?_)
    · convert hasGerm_halfPlane using 1
      ext i
      fin_cases i <;> simp
    filter_upwards [iff0, iff1] with y h h'
    simp [plate, h, h', ha.ne, hb, x2, x3, Equiv.swap_apply_def]
    grind
  · refine hasModelGerm_of_halfDisc (HasGerm.comap (ht.trans
      (isPLAut_scaleCoord 0 (-1) (by norm_num)))
      (Y := {y | y 2 = 0 ∧ y 3 = 0 ∧ 0 ≤ y 0}) ?_ ?_)
    · convert hasGerm_halfPlane using 1
      ext i
      fin_cases i <;> simp
    filter_upwards [iff0, iff1] with y h h'
    simp [plate, h, h', ha, hb.ne, x2, x3]
    grind
  · refine hasModelGerm_of_halfDisc (HasGerm.comap ((ht.trans
      (isPLAut_scaleCoord 0 (-1) (by norm_num))).trans (isPLAut_scaleCoord 1 (-1) (by norm_num)))
      (Y := {y | y 2 = 0 ∧ y 3 = 0 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1}) ?_ ?_)
    · convert hasGerm_plateCorner using 1
      ext i
      fin_cases i <;> simp
    filter_upwards [iff0, iff1] with y h h'
    simp [plate, h, h', ha, hb, x2, x3]
    grind

/-- The rectangle has model germs at all its points. -/
theorem hasModelGerm_plate {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hx : x ∈ plate σ ρ) :
    HasModelGerm (plate σ ρ) x := by
  obtain ⟨c₀, hc₀, hc₀x⟩ : ∃ c : ℝ, |c| = 1 ∧ 0 ≤ c * x 0 := by
    rcases le_total 0 (x 0) with h | h
    exacts [⟨1, by simp, by simpa⟩, ⟨-1, by simp, by simpa⟩]
  obtain ⟨c₁, hc₁, hc₁x⟩ : ∃ c : ℝ, |c| = 1 ∧ 0 ≤ c * x 1 := by
    rcases le_total 0 (x 1) with h | h
    exacts [⟨1, by simp, by simpa⟩, ⟨-1, by simp, by simpa⟩]
  have he := (isPLAut_scaleCoord 0 c₀ (by rintro rfl; simp at hc₀)).trans
    (isPLAut_scaleCoord 1 c₁ (by rintro rfl; simp at hc₁))
  refine HasModelGerm.comap he (hasModelGerm_plate_of_nonneg hσ hρ ?_ ?_ ?_)
    (Eventually.of_forall fun y => ?_)
  · obtain ⟨a, b, x2, x3⟩ := hx
    simp [plate, abs_mul, hc₀, hc₁, a, b, x2, x3]
  · simpa using hc₀x
  · simpa using hc₁x
  · simp [plate, abs_mul, hc₀, hc₁]

end HandleCalculus.Shadow
