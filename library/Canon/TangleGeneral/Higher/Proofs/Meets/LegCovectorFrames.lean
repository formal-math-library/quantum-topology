import Canon.TangleGeneral.Higher.Proofs.Birth.LegRestartKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StartZero
import Canon.TangleGeneral.Higher.Proofs.Meets.LegNumbers
import Canon.TangleGeneral.Higher.Proofs.Meets.LegRowCovectors
import Canon.TangleGeneral.Higher.Proofs.Meets.LegTailNumbers
import Canon.TangleGeneral.Higher.Proofs.Meets.SlopeMatrixRows

/-!
# The frames of the moving covectors of a leg at a meet

Over the ends of the leg with the factor one the model with the factors of the data carries the
covectors of the data to the rows at the start, and the restarted frame carries these rows.  The
frames and the covectors are natural and second derivatives zero are allowed along them, so they
are fit for the margins from which the weight of the moves to the chosen maps is chosen.  With this
weight the second derivatives of the profile at the start are allowed over the window.

## Main definitions

* `TangleGeneral.Higher.legCovectorFrame`: **the frame of the moving covectors.**
* `TangleGeneral.Higher.legRestartFrame`: **the restarted frame.**

## Main results

* `TangleGeneral.Higher.isStraightFrame_legCovectorFrame`, `isStraightFrame_legRestartFrame`:
  **they are straight frames.**
* `TangleGeneral.Higher.legStartFrames_map`: **they are natural**, as are the covectors.
* `TangleGeneral.Higher.zero_mem_legStartFrames`: **zero is allowed.**
* `TangleGeneral.Higher.mem_boundSet_legStartFrames`: **what the bound over the window gives.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {A : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a₀ : ι} (hA : A a₀ = 1)
  {hi : (p : ℕ) + 1 ≤ m + 1} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 1 + 1))}
  {Z : ((Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1))))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1))))).obj d)
  {b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k (m + 1))}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData (k := k) (n := m + 1) (Fin.last (k + m)) hi A p (r.app L z) (b z) (D z) (g z)
      (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (u : (Z : SSet) ⟶ (meetFrameSet p A : SSet.{0}))
  (hrange : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
      (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    LinearMap.range (startDir (smoothPoint (u.app L z) s).1).toLinearMap = LinearMap.range
      (zoomedPlane (F.weightedNormalSize (dataWeights (D z))) F.plane s.1).toLinearMap)

/-- The fields at the start of the moves to the chosen maps, with a weight. -/
abbrev legStartFields
    (M : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    DualFields k (m + 1) (p : ℕ) L.unop.len :=
  (legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M z).fieldsAt (fun _ ↦ 0)
    (fun a ↦ slopeMatrix p (A a)) a₀

/-- The scale of the frame of the data at the inflections. -/
abbrev legScale {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  (inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
    (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)).scale

/-- **The frame of the moving covectors**: the model with the factors of the data over the fields
at the start. -/
def legCovectorFrame {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    StraightFrame k (m + 1) (p : ℕ) L.unop.len :=
  (legStartFields (hi := hi) (g := g) (μ := μ) (D := D) hA r u (fun _ _ ↦ 1) z).weightedFrame
    (legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z)
    (fun v ↦ rowWeightFactor hi (dataWeights (D z) v)) fun _ ↦ 1

/-- **The restarted frame** over the fields at the start with the factor one. -/
def legRestartFrame {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    StraightFrame k (m + 1) (p : ℕ) L.unop.len :=
  (legStartFields (hi := hi) (g := g) (μ := μ) (D := D) hA r u (fun _ _ ↦ 1) z).restartFrame
    (legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z)
    fun v ↦ rowWeightFactor hi (dataWeights (D z) v)

/-- **They do not read the weight of the ends.** -/
theorem legStartFrames_eq
    (M : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    legCovectorFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z =
        (legStartFields (hi := hi) (g := g) (μ := μ) (D := D) hA r u M z).weightedFrame
          (legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z)
          (fun v ↦ rowWeightFactor hi (dataWeights (D z) v)) (fun _ ↦ 1) ∧
      legRestartFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z =
        ((legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M z).unitFactor.fieldsAt
          (fun _ ↦ 0) (fun a ↦ slopeMatrix p (A a)) a₀).restartFrame
          (legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z)
          fun v ↦ rowWeightFactor hi (dataWeights (D z) v) :=
  ⟨rfl, rfl⟩

omit [Fintype ι] in
/-- The timed rows of the matrices are their rows up to the axis. -/
private theorem timedSelection_mul_eq :
    (fun a ↦ (timedSelection hi : Matrix (Fin ((p : ℕ) + 1)) _ ℝ) * A a) =
      fun a ↦ slopeMatrix p (A a) :=
  funext fun a ↦ timedSelection_mul_eq_slopeMatrix hi (A a)

section Frames

variable (M : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hM : ∀ {L} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (M z) ∧ ∀ v, 0 < M z v)
  {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
include hrange hM h

/-- **What a restart at the fields asks of the projections at the start.** -/
theorem legStartFields_spec :
    let G := legStartFields (hi := hi) (g := g) (μ := μ) (D := D) hA r u M z
    let σ := LabelledSimplex.toPBordSimplex (r.app L z)
    let Q := legStartProjection (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ (D z) (g z) (μ z)
    IsDualFields (fun a ↦ slopeMatrix p (A a)) G ∧
      (∀ v, Q v * Q v = Q v ∧ (Q v)ᵀ * G.splitForm v = G.splitForm v * Q v ∧
        G.rows v * Q v = G.rows v ∧
        legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z v ≤ slopeScale
          (fun a ↦ diagonal (rowWeightFactor hi (dataWeights (D z) v))⁻¹ *
            G.restrictedSlopes (fun a ↦ slopeMatrix p (A a)) Q v a)
          (diagonal (rowWeightFactor hi (dataWeights (D z) v)) * G.readRows v)) ∧
      ∀ s : ExtSimplex L.unop.len, slopeMatrix p (A a₀) * Q s.1 = slopeMatrix p (A a₀) ∧
        ∀ y, G.plane s.1 y = y → Q s.1 *ᵥ y = y := by
  intro G σ Q
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hE := (h z).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L z) (hM z).1 (hM z).2
    (hrange z)
  rw [timedSelection_mul_eq] at hE
  refine ⟨hE.isDualFields_fieldsAt (fun _ ↦ (0 : ℝ)) contDiff_const, fun v ↦ ?_,
    fun s ↦ ⟨?_, fun y hy ↦ (h z).legStartProjection_mulVec_of_plane hn s hy⟩⟩
  · obtain ⟨hrows, hsplit⟩ := DualEnds.fieldsAt_zero_eq hE v
    obtain ⟨h₁, h₂, h₃⟩ := (h z).legStartProjection_spec hn (M z) _ _ _ _ _ v
    have hs := (h z).scale_le_legStartScale hn (M z) (legEndProfile A ⟨a₀, hA⟩ (u.app L z))
      (legEndFraming A ⟨a₀, hA⟩ (u.app L z))
      (legEndProduct A ⟨a₀, hA⟩ (legEndSlope A hi σ (D z) (g z) (μ z)) (u.app L z))
      (fun _ ↦ (3 * ((m : ℝ) + 2))⁻¹) (M z) v
    simp only [timedSelection_mul_eq_slopeMatrix hi] at hs
    refine ⟨h₁, ?_, ?_, ?_⟩
    · rw [hsplit]; exact h₂
    · rw [hrows]; exact h₃
    · show _ ≤ slopeScale (fun a ↦ _ * (_ * _ * orthoBasis (G.splitForm v)))
        (_ * (G.rows v * orthoBasis (G.splitForm v)))
      rw [hrows, hsplit]
      exact hs
  · simpa only [timedSelection_mul_eq_slopeMatrix hi] using
      (h z).timedSelection_mul_legStartProjection hn hA s

end Frames

variable {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)

section Facts

include h

/-- The scale and the factors are smooth and positive. -/
theorem contDiff_legScale_factor :
    (ContDiff ℝ ∞ (legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z) ∧
        ∀ v, 0 < legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z v) ∧
      ContDiff ℝ ∞ (fun v ↦ rowWeightFactor hi (dataWeights (D z) v)) ∧
        ∀ v c, 0 < rowWeightFactor hi (dataWeights (D z) v) c :=
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  ⟨⟨((h z).isStraightFrame hn).contDiff_scale, ((h z).isStraightFrame hn).scale_pos⟩,
    contDiff_pi.2 fun _ ↦ ((contDiff_pi.1 (h z).contDiff_dataWeights _).div_const 2).exp,
    fun _ _ ↦ Real.exp_pos _⟩

include hrange

/-- **The frame of the moving covectors is one of straight moves.** -/
theorem isStraightFrame_legCovectorFrame :
    IsStraightFrame (fun v a ↦ diagonal (rowWeightFactor hi (dataWeights (D z) v))⁻¹ *
        (legStartFields (hi := hi) (g := g) (μ := μ) (D := D) hA r u (fun _ _ ↦ 1) z
          ).restrictedSlopes (fun a ↦ slopeMatrix p (A a))
          (legStartProjection (k := k) (n := m + 1) (Fin.last (k + m)) hi A
            (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)) v a)
      (legCovectorFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z) := by
  obtain ⟨hG, hQ, -⟩ := legStartFields_spec hA r h u hrange (fun _ _ ↦ 1)
    (fun _ ↦ ⟨contDiff_const, fun _ ↦ one_pos⟩) z
  obtain ⟨⟨hσ, hσ₀⟩, he, he₀⟩ := contDiff_legScale_factor r h z
  exact hG.isStraightFrame_weightedFrame (fun v ↦ (hQ v).1) (fun v ↦ (hQ v).2.1)
    (fun v ↦ (hQ v).2.2.1) hσ hσ₀ he he₀ contDiff_const (fun _ ↦ one_pos) fun v ↦ (hQ v).2.2.2

/-- **The restarted frame is one of straight moves.** -/
theorem isStraightFrame_legRestartFrame :
    IsStraightFrame
      ((legStartFields (hi := hi) (g := g) (μ := μ) (D := D) hA r u (fun _ _ ↦ 1) z
          ).restrictedSlopes (fun a ↦ slopeMatrix p (A a))
        (legStartProjection (k := k) (n := m + 1) (Fin.last (k + m)) hi A
          (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)))
      (legRestartFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z) := by
  obtain ⟨hG, hQ, -⟩ := legStartFields_spec hA r h u hrange (fun _ _ ↦ 1)
    (fun _ ↦ ⟨contDiff_const, fun _ ↦ one_pos⟩) z
  obtain ⟨⟨hσ, hσ₀⟩, he, he₀⟩ := contDiff_legScale_factor r h z
  exact hG.isStraightFrame_restartFrame (fun v ↦ (hQ v).1) (fun v ↦ (hQ v).2.1)
    (fun v ↦ (hQ v).2.2.1) hσ hσ₀ (contDiff_pi.1 he) he₀ fun v ↦ (hQ v).2.2.2

/-- **Zero is allowed on the way of the covectors** from those of the data to the rows, and along
the restarted frame at these. -/
theorem zero_mem_legStartFrames (s : ExtSimplex L.unop.len) :
    let σ := LabelledSimplex.toPBordSimplex (r.app L z)
    let ax : Fin (k + (m + 1)) := Fin.last (k + m)
    let ℓ₀ := legStartCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ (D z) (g z) (μ z)
    let ℓ₁ := legNewCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ (D z) (g z) (μ z)
    (∀ c, (s, (0 : ℝ)) ∈ (legCovectorFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z
        ).boundSet ax A (covectorLine ℓ₀ ℓ₁ c) fun _ ↦ 0) ∧
      ∀ c, (s, (0 : ℝ)) ∈ (legRestartFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z
        ).boundSet ax A (covectorLine ℓ₁ ℓ₁ c) fun _ ↦ 0 := by
  intro σ ax ℓ₀ ℓ₁
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hp : (p : ℕ) ≤ m := Nat.le_of_succ_le_succ hi
  obtain ⟨hG, hQ, hP⟩ := legStartFields_spec hA r h u hrange (fun _ _ ↦ 1)
    (fun _ ↦ ⟨contDiff_const, fun _ ↦ one_pos⟩) z
  obtain ⟨⟨hσ, hσ₀⟩, he, he₀⟩ := contDiff_legScale_factor r h z
  have hE := (h z).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (z := u.app L z)
    (M := fun _ ↦ 1) contDiff_const (fun _ ↦ one_pos) (hrange z)
  have h₀ := (h z).rowProjection_legStartCovectors hn hE (s := s) ⟨rfl, rfl⟩
  have h₁ : ∀ c : Fin ((p : ℕ) + 1), rowProjection ((legStartFields (hi := hi) (g := g) (μ := μ)
      (D := D) hA r u (fun _ _ ↦ 1) z).readRows s.1) *ᵥ
        ℓ₁ s (c.castLE (Nat.succ_le_succ (Nat.le_of_succ_le hi))) =
      (legStartFields (hi := hi) (g := g) (μ := μ) (D := D) hA r u (fun _ _ ↦ 1) z).readRows s.1
        c := fun c ↦ by
    have e := IsFrameData.rowProjection_startRows hE (s := s) c
    simp only [timedSelection_mul_eq] at e
    simp only [ℓ₁, legNewCovectors, Fin.val_castLE, dif_pos (Nat.le_of_lt_succ c.2), Fin.eta]
    exact e
  simp only [timedSelection_mul_eq] at h₀
  have hR₀ : ∀ y, (slopeMatrix p (A a₀) *ᵥ y) (Fin.last (p : ℕ)) =
      y (Fin.last (k + m) : Fin (k + (m + 1))) := fun y ↦ by
    rw [hA]
    exact slopeMatrix_one_mulVec hp _ (by simp; omega) y
  exact ⟨fun c ↦ hG.zero_mem_boundSet_weightedFrame (fun v ↦ (hQ v).1) (fun v ↦ (hQ v).2.1)
      (fun v ↦ (hQ v).2.2.1) hσ hσ₀ he he₀ (fun v ↦ (hQ v).2.2.2) (Nat.le_of_succ_le hi) hR₀
      (hP s).1 (hP s).2 (fun a y c _ ↦ slopeMatrix_mulVec_rowDir hp (A a) c y) contDiff_const
      (fun _ ↦ one_pos) h₀ h₁ c,
    fun c ↦ by
      rw [show covectorLine ℓ₁ ℓ₁ c = ℓ₁ from funext fun v ↦ by
        show (1 - c) • ℓ₁ v + c • ℓ₁ v = ℓ₁ v
        rw [← add_smul, sub_add_cancel, one_smul]]
      exact hG.zero_mem_boundSet_restartFrame (fun v ↦ (hQ v).1) (fun v ↦ (hQ v).2.1)
        (fun v ↦ (hQ v).2.2.1) hσ hσ₀ he he₀ (fun v ↦ (hQ v).2.2.2) (Nat.le_of_succ_le hi) hR₀
        (hP s).1 (hP s).2 (fun a y c _ ↦ slopeMatrix_mulVec_rowDir hp (A a) c y) h₁⟩

end Facts

section Natural

include hnat

/-- **The frames and the covectors are natural.** -/
theorem legStartFrames_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (s : ExtSimplex L'.unop.len) :
    let v := ExtSimplex.map f.unop.toOrderHom s
    let z' := (Z : SSet).map f z
    let σ := LabelledSimplex.toPBordSimplex (r.app L z)
    let σ' := LabelledSimplex.toPBordSimplex (r.app L' z')
    (legCovectorFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z').fixed s.1 =
        (legCovectorFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z).fixed v.1 ∧
      (legRestartFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z').fixed s.1 =
        (legRestartFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u z).fixed v.1 ∧
      legStartCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ' (D z') (g z') (μ z') s =
        legStartCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ (D z) (g z) (μ z) v ∧
      legNewCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ' (D z') (g z') (μ z') s =
        legNewCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ (D z) (g z) (μ z) v := by
  intro v z' σ σ'
  have hσ : r.app L' ((Z : SSet).map f z) =
      (r.app L z : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  have hM' : σ'.M = Total.map f.unop.toOrderHom ⁻¹' σ.M := by
    simp only [σ, σ', z', hσ]
    rfl
  have hI' : ∀ t, (σ'.I (Fin.last (k + (m + 1)))).a 0 t =
      (σ.I (Fin.last (k + (m + 1)))).a 0 (ExtSimplex.map f.unop.toOrderHom t) := fun t ↦ by
    simp only [σ, σ', z', hσ]
    rfl
  obtain ⟨hD, hg, hμ⟩ := hnat f z s
  have hsc : legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z' s.1 =
      legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r z v.1 :=
    congrArg (fun F ↦ F.scale 0) (inflectionFrame_fixed_map (k := k) (n := m + 1)
      (Fin.last (k + m)) hi A hM' hI' hD hg hμ)
  have he : rowWeightFactor hi (dataWeights (D z') s.1) =
      rowWeightFactor hi (dataWeights (D z) v.1) := by
    rw [rowWeightFactor_dataWeights, rowWeightFactor_dataWeights, hD]
  have hE := legEndsAt_map (hi := hi) (g := g) (μ := μ) (D := D) hA r hnat u (fun _ _ ↦ 1)
    (fun _ _ _ ↦ rfl) f z s
  have e₁ : ∀ {o : ℕ} (E : DualEnds k (m + 1) (p : ℕ) o) ρ t w,
      ((E.fieldsAt (fun _ ↦ 0) (fun a ↦ slopeMatrix p (A a)) a₀).weightedFrame ρ t
          fun _ ↦ 1).fixed w =
        (((E.fixed w).fieldsAt (fun _ ↦ 0) (fun a ↦ slopeMatrix p (A a)) a₀).weightedFrame
          (fun _ ↦ ρ w) (fun _ ↦ t w) fun _ ↦ 1).fixed 0 ∧
      ((E.fieldsAt (fun _ ↦ 0) (fun a ↦ slopeMatrix p (A a)) a₀).restartFrame ρ t).fixed w =
        (((E.fixed w).fieldsAt (fun _ ↦ 0) (fun a ↦ slopeMatrix p (A a)) a₀).restartFrame
          (fun _ ↦ ρ w) fun _ ↦ t w).fixed 0 := fun _ _ _ _ ↦ ⟨rfl, rfl⟩
  refine ⟨?_, ?_, legStartCovectors_congr _ hi A hM' hI' hD hg hμ,
    (legCovectors_fields_map _ hi A hM' hI' hD hg hμ).1⟩
  · simp only [legCovectorFrame, legStartFields]
    rw [(e₁ _ _ _ s.1).1, (e₁ _ _ _ v.1).1, hE, hsc, he]
  · simp only [legRestartFrame, legStartFields]
    rw [(e₁ _ _ _ s.1).2, (e₁ _ _ _ v.1).2, hE, hsc, he]

end Natural

variable {T₀ : Type} [Fintype T₀] {t₀ : T₀} {S : SimplexData (Z : SSet)}
  {R' : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → T₀ →
    Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ}
  (G : InTargets (n := m + 1) S d) (T : StraightStarts S d t₀ R') (g₁ : NaturalFunction (Z : SSet))
include h hrange

/-- **Second derivatives of the profile at the start are allowed over the window** over a weight
with which those within the bound there are allowed. -/
theorem mem_boundSet_legStartFrames
    (M : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hM : ∀ {L} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (M z) ∧ ∀ v, 0 < M z v)
    (hE : ∀ ⦃L⦄ (x : (Z : SSet).obj L), IsDualEnds (fun a ↦ slopeMatrix p (A a)) a₀
      (legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u (fun _ _ ↦ 1) x))
    (hmap) (E : S.Data L) (s : ExtSimplex L.unop.len)
    {ℓ₀ ℓ₁ : ExtSimplex L.unop.len → Fin (m + 1 + 1) → Fin (k + (m + 1)) → ℝ}
    (hweight : let x := S.toSimplex E
      let ax : Fin (k + (m + 1)) := Fin.last (k + m)
      ∀ c : ℝ, |c| ≤ (G.endsBound T g₁ ax (fun ⦃_⦄ x ↦
          legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u (fun _ _ ↦ 1) x) hE hmap).value
            x s →
        (∀ τ ∈ Icc (0 : ℝ) 1, (s, c / M x s.1) ∈
          (legCovectorFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u x).boundSet ax A
            (covectorLine ℓ₀ ℓ₁ τ) fun _ ↦ 0) ∧
        (s, c / M x s.1) ∈
          (legRestartFrame (hi := hi) (g := g) (μ := μ) (D := D) hA r u x).boundSet ax A ℓ₁
            fun _ ↦ 0)
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hlo : (G.window T g₁ (Fin.last (k + m) : Fin (k + (m + 1))) E).left s ≤
      (J (Fin.last (k + m) : Fin (k + (m + 1))).castSucc).a 0 s)
    (hhi : (J (Fin.last (k + m) : Fin (k + (m + 1))).castSucc).b (Fin.last _) s ≤
      (G.window T g₁ (Fin.last (k + m) : Fin (k + (m + 1))) E).right s)
    (Y : ℝ) :
    let x := S.toSimplex E
    let ax : Fin (k + (m + 1)) := Fin.last (k + m)
    let e := fun v ↦ rowWeightFactor hi (dataWeights (D x) v)
    let F := legStartFields (hi := hi) (g := g) (μ := μ) (D := D) hA r u M x
    ((F.restartFrame (legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r x) e).axisPoint
        ax 1 Y s.1, s) ∈ boxFamily J →
      ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦
          (legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M x).startProfile (W, s.1)) Y),
        (∀ τ ∈ Icc (0 : ℝ) 1, (s, c / M x s.1) ∈
          (F.weightedFrame (legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r x) e
            fun _ ↦ 1).boundSet ax A (covectorLine ℓ₀ ℓ₁ τ) fun _ ↦ 0) ∧
        (s, c / M x s.1) ∈
          (((legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u M x).unitFactor.fieldsAt
            (fun _ ↦ 0) (fun a ↦ slopeMatrix p (A a)) a₀).restartFrame
              (legScale (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r x) e).boundSet ax A ℓ₁
            fun _ ↦ 0 := by
  intro x ax e F hY c hc
  obtain ⟨hG, hQ, hP⟩ := legStartFields_spec hA r h u hrange M hM x
  obtain ⟨⟨hσ, hσ₀⟩, he, he₀⟩ := contDiff_legScale_factor r h x
  have hF := hG.isStraightFrame_restartFrame (fun v ↦ (hQ v).1) (fun v ↦ (hQ v).2.1)
    (fun v ↦ (hQ v).2.2.1) hσ hσ₀ (contDiff_pi.1 he) he₀ fun v ↦ (hQ v).2.2.2
  obtain ⟨e₁, e₂⟩ := legStartFrames_eq (hi := hi) (g := g) (μ := μ) (D := D) hA r u M x
  have := hweight c (G.abs_le_endsBound (n := m + 1) T g₁ ax (fun ⦃L⦄ x ↦
      legEndsAt (hi := hi) (g := g) (μ := μ) (D := D) hA r u (fun _ _ ↦ 1) x) hE hmap hF
    (Nat.succ_pos m) (by simp [ax]; omega) a₀ E (fun a c _ hc y ↦ ?_) hY hlo hhi
    (θ := 0) ⟨le_rfl, zero_le_one⟩ ?_)
  · rw [e₁, e₂] at this
    exact this
  · show ((slopeMatrix p (A a₀) * _ * _) *ᵥ y) a = _
    rw [(hP s).1, ← mulVec_mulVec, hA]
    exact slopeMatrix_one_mulVec (Nat.le_of_succ_le_succ hi) a hc _
  · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hc

end TangleGeneral.Higher

end
