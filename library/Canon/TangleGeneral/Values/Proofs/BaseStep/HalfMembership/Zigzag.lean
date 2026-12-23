import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.GraphBowl
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.Turns
import Canon.TangleGeneral.Values.Proofs.Forced.MirroredShape
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.Corner
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.IdleEdges

/-!
# The zigzag bowls in the lower half are births

The bowl over the graph of the cubic is a tangle of the lower half over every face of the
configuration of a birth, and that over the reflected cubic over the mirrored one.  Its regular
boxes move in the first direction, its long box is joined by cubics to one which does, and its
bottom and top are off the middle.  The slide of the caps joins the two corners.

## Main definitions

* `TangleGeneral.Values.halfBirth`, `halfMirror`: the two members.

## Main results

* `TangleGeneral.Values.isBirth_halfBirth`, `isMirroredBirth_halfMirror`: **they are births.**
* `TangleGeneral.Values.π₀_mk_corner_halfBirths`: **their corners agree.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace_mem)
open CobordismLow.Local (pairRegion pairCorner pairIndex)
open CobordismGeneral.Values (mirrorRegion pairFace_mem_mirror)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {c m : ℕ}

/-- The zigzag and its reflection as bowls. -/
abbrev cubicBowl (σ : ℝ) : Bowl 0 :=
  graphBowl (cubicHeight σ) (contDiff_cubicHeight σ)

/-- The cubics from the zigzag to one without turns. -/
def unfoldHeight (σ : ℝ) (q : ℝ × (Fin 2 → ℝ)) : ℝ :=
  σ * (q.1 ^ 3 - 3 * (1 - 2 * edgeWeight q.2) * q.1)

/-- They are smooth. -/
theorem contDiff_unfoldHeight (σ : ℝ) : ContDiff ℝ ∞ (unfoldHeight σ) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) ↦ edgeWeight q.2 :=
    contDiff_edgeWeight.comp contDiff_snd
  unfold unfoldHeight
  fun_prop

/-- The windows of the configuration behind standard ones. -/
abbrev zigzagWindows (c m l : ℕ) : CubeWindows c m pairIndex l :=
  gridWindows c m (pairIntervals l)

/-- The time stays below the graphs over the configuration by less than the gain allows. -/
theorem bound_cubic {σ τ v : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : -1 ≤ v ∧ v ≤ 1) (h₁ : -20 < τ)
    (h₂ : τ < 20) : 9 < σ * (τ ^ 3 - 3 * v * τ) + 56250 := by
  have e : τ ^ 2 ≤ 400 := by nlinarith
  have e₃ : abs (τ ^ 3 - 3 * v * τ) ≤ 8060 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 e) (by linarith : (0 : ℝ) ≤ τ + 20),
      mul_nonneg (sub_nonneg.2 e) (by linarith : (0 : ℝ) ≤ 20 - τ)]
  rcases hσ with rfl | rfl <;> linarith [abs_le.1 e₃]

/-- A clear cubic gives a clear bowl. -/
theorem isClearAt_cubicBowl {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {K : Fin 2 → SimplexCategory}
    {θ : K ⟶ pairIndex} (h : (cubicPath σ).IsClear (pairIntervals 0) θ) :
    (cubicBowl σ).IsClearAt (zigzagWindows c m 0) θ :=
  isClearAt_graphBowl h fun τ s h₁ h₂ ↦ by
    change -20 < τ at h₁
    change τ < 20 at h₂
    change (9 : ℝ) < cubicHeight σ (τ, s.1) + 56250
    have := bound_cubic hσ (v := 1) ⟨by norm_num, le_rfl⟩ h₁ h₂
    simpa [cubicHeight] using this

/-- **The zigzag in the lower half.** -/
def halfBirth (c m : ℕ) : (shape pairRegion).toDiagram ⟶ halfPlane c m :=
  Bowl.member (cubicBowl 1) (zigzagWindows c m 0) (shape pairRegion).ι
    fun x ↦ isClearAt_cubicBowl (Or.inl rfl) (isClear_birth x.1 x.2)

/-- **The reflected zigzag there.** -/
def halfMirror (c m : ℕ) : (shape mirrorRegion).toDiagram ⟶ halfPlane c m :=
  Bowl.member (cubicBowl (-1)) (zigzagWindows c m 0) (shape mirrorRegion).ι
    fun x ↦ isClearAt_cubicBowl (Or.inr rfl) (isClear_mirror x.1 x.2)

section Value

variable {s : Faces pairIndex} {B : Bowl 0} {I : CubeWindows c m pairIndex 0}
  (hρ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {a : SimplexCategoryᵒᵖ}
    (x : ((shape s).toDiagram.obj J).obj a), B.IsClearAt I x.1.unop)

/-- The values of a member are bowls. -/
theorem pairValue_member {b d : ℕ} (α : ⦋b⦌ ⟶ ⦋3⦌) (β : ⦋d⦌ ⟶ ⦋2⦌) (h) :
    pairValue (mapSpace.ofHom (Bowl.member B I (shape s).ι hρ)) α β h =
      Bowl.tangle (hρ (a := op ⦋0⦌) ⟨pairMap α β, h⟩) := by
  change ((halfPlane c m).obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl,
    op_id, Functor.map_id_apply]
  rfl

/-- An edge of a member off whose spans its middle lies is idle. -/
theorem isIdleEdge_member (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋0⦌ ⟶ ⦋2⦌) (h)
    (hoff : ∀ p t, Bowl.InSpan (I.face (pairMap α β).unop) p t → B.profile (p, t.1) ≠ 0) :
    IsIdleEdge (pairValue (mapSpace.ofHom (Bowl.member B I (shape s).ι hρ)) α β h) := by
  rw [pairValue_member hρ]
  exact Bowl.isIdleEdge_tangle _ hoff

/-- A box of a member whose middle moves in the first direction is degenerate. -/
theorem isDegenerateBox_member (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋1⦌ ⟶ ⦋2⦌) (h)
    (hmove : ∀ p t, Bowl.InSpan (I.face (pairMap α β).unop) p t → B.profile (p, t.1) = 0 →
      B.slope (1, 0) p t.1 ≠ 0) :
    IsDegenerateBox (Bowl.member B I (shape s).ι hρ) α β h := by
  obtain ⟨z, hz⟩ := Bowl.exists_degenerate_tangle (hρ (a := op ⦋0⦌) ⟨pairMap α β, h⟩) hmove
  exact ⟨z, (congrArg SSet.π₀.mk (pairValue_member hρ α β h)).trans hz⟩

end Value

/-- The slope of a cubic bowl. -/
theorem slope_cubicBowl {σ : ℝ} (p : ℝ × ℝ) (s : Fin 1 → ℝ) :
    (cubicBowl σ).slope (1, 0) p s = σ * (3 * p.1 ^ 2 - 3) := by
  have hd : HasDerivAt (fun z ↦ cubicHeight σ (z, s)) (σ * (3 * p.1 ^ 2 - 3)) p.1 := by
    have := (((hasDerivAt_pow 3 p.1).sub ((hasDerivAt_id p.1).const_mul 3))).const_mul σ
    simpa [cubicHeight] using this
  rw [(slope_graphBowl p s).1, velocity_graphPath hd]

/-- A cubic bowl moves over a box without its turns. -/
theorem cubicBowl_moves {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b u v : ℝ} {p : ℝ × ℝ}
    {s : Fin 1 → ℝ} (h₁ : a < p.1 ∧ p.1 < b) (h₂ : u < p.2 ∧ p.2 < v)
    (hp : -1 ≤ a ∨ -σ * -2 ≤ u ∨ v ≤ -σ * -2) (hn : b ≤ 1 ∨ σ * -2 ≤ u ∨ v ≤ σ * -2)
    (e : (cubicBowl σ).profile (p, s) = 0) : (cubicBowl σ).slope (1, 0) p s ≠ 0 := by
  rw [slope_cubicBowl]
  intro h0
  have e' : σ * (p.1 ^ 3 - 3 * p.1) = p.2 := sub_eq_zero.1 e
  have h1 : p.1 ^ 2 = 1 := by rcases hσ with rfl | rfl <;> linarith
  rcases sq_eq_one_iff.1 h1 with h1 | h1 <;> rw [h1] at e' h₁ <;> norm_num at e'
  · rcases hn with hn | hn | hn <;> rcases hσ with rfl | rfl <;> norm_num at e' hn <;> linarith
  · rcases hp with hp | hp | hp <;> rcases hσ with rfl | rfl <;> norm_num at e' hp <;> linarith

/-- A cubic in the long strip of times is off the end windows. -/
theorem cubic_off_ends {σ v τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : -1 ≤ v ∧ v ≤ 1)
    (hτ : -20 < τ ∧ τ < 20) (t₁ : -9 < σ * (τ ^ 3 - 3 * v * τ))
    (t₂ : σ * (τ ^ 3 - 3 * v * τ) < 9) (x : Fin 4) (hx : x = 0 ∨ x = 3)
    (hle : (![-20, -13 / 10, 3 / 10, 15] : Fin 4 → ℝ) x ≤ τ) :
    (![-15, -3 / 10, 13 / 10, 20] : Fin 4 → ℝ) x < τ := by
  obtain ⟨u₁, u₂⟩ := hτ
  rcases hx with rfl | rfl
  · change -15 < τ
    by_contra hc
    rcases hσ with rfl | rfl <;> nlinarith [hv.1, hv.2, mul_le_mul_of_nonneg_left
      (show (225 : ℝ) ≤ τ ^ 2 by nlinarith) (show (0 : ℝ) ≤ -τ by linarith)]
  · change 15 ≤ τ at hle
    rcases hσ with rfl | rfl <;> nlinarith [hv.1, hv.2, mul_le_mul_of_nonneg_left
      (show (225 : ℝ) ≤ τ ^ 2 by nlinarith) (show (0 : ℝ) ≤ τ by linarith)]

/-- The turns of a cubic are off the outer time windows. -/
theorem cubic_turns_off {σ v τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : -1 ≤ v ∧ v ≤ 1) (h : τ ^ 2 = v)
    (x : Fin 3) (hx : x = 0 ∨ x = 2)
    (g₁ : (![-9, -1 / 4, 8] : Fin 3 → ℝ) x ≤ σ * (τ ^ 3 - 3 * v * τ))
    (g₂ : σ * (τ ^ 3 - 3 * v * τ) ≤ (![-8, 1 / 4, 9] : Fin 3 → ℝ) x) : False := by
  have h3 : τ ^ 3 - 3 * v * τ = -2 * (v * τ) := by
    rw [← h]
    ring
  have hb : abs (v * τ) ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 hv) (abs_nonneg _)
      ((sq_le_one_iff_abs_le_one τ).1 (h.trans_le hv.2))
  rw [h3] at g₁ g₂
  rcases hx with rfl | rfl <;> norm_num [Matrix.cons_val_two] at g₁ g₂ <;>
    rcases hσ with rfl | rfl <;> linarith [abs_le.1 hb]

/-- A cubic whose turns have size at most one is clear of the long box. -/
theorem isClearAt_longCubic {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {l : ℕ}
    (F : ℝ × (Fin (l + 1) → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (v : ExtSimplex l → ℝ)
    (hv : ∀ s, -1 ≤ v s ∧ v s ≤ 1) (hFv : ∀ τ s, F (τ, s.1) = σ * (τ ^ 3 - 3 * v s * τ)) :
    (graphBowl F hF).IsClearAt (zigzagWindows c m l)
      (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3))).unop := by
  have hd : ∀ τ (s : ExtSimplex l), ((graphPath F hF).velocity (τ, s.1)).2 =
      σ * (3 * τ ^ 2 - 3 * v s) := fun τ s ↦ by
    have hd : HasDerivAt (fun z ↦ F (z, s.1)) (σ * (3 * τ ^ 2 - 3 * v s)) τ := by
      have := (((hasDerivAt_pow 3 τ).sub ((hasDerivAt_id τ).const_mul (3 * v s)))).const_mul σ
      exact (this.congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (hFv z s).trans (by simp))
    rw [velocity_graphPath hd]
  refine isClearAt_graphBowl ⟨fun τ s hτ ht x hx ↦ ?_, fun τ s hτ x hx₁ hx₂ h0 ↦ ?_⟩
    fun τ s h₁ h₂ ↦ ?_
  · obtain ⟨t₁, t₂⟩ : -9 < F (τ, s.1) ∧ F (τ, s.1) < 9 := ht
    rw [hFv] at t₁ t₂
    have key := cubic_off_ends hσ (hv s) hτ t₁ t₂
    exact key _ ((by decide : ∀ y : Fin 2, (SimplexCategory.mkOfLe (n := 3) 0 3
      (Fin.zero_le _)).toOrderHom y = (0 : Fin 4) ∨ (SimplexCategory.mkOfLe (n := 3) 0 3
      (Fin.zero_le _)).toOrderHom y = (3 : Fin 4)) x) hx
  · rw [hd] at h0
    simp only [graphPath_point, hFv] at hx₁ hx₂
    have h2 : τ ^ 2 = v s := by rcases hσ with rfl | rfl <;> linarith
    have key := cubic_turns_off hσ (hv s) h2
    exact key _ ((by decide : ∀ y : Fin 2, (SimplexCategory.δ (1 : Fin 3)).toOrderHom y =
      (0 : Fin 3) ∨
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom y = (2 : Fin 3)) x) hx₁ hx₂
  · change (9 : ℝ) < _
    rw [hFv]
    exact bound_cubic hσ (hv s) h₁ h₂

/-- The long box of a clear zigzag is joined to one without turns. -/
theorem isDegenerateBox_zigzagLong {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s : Faces pairIndex}
    (hρ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {a : SimplexCategoryᵒᵖ}
      (x : ((shape s).toDiagram.obj J).obj a),
        (cubicBowl σ).IsClearAt (zigzagWindows c m 0) x.1.unop)
    (h) :
    IsDegenerateBox (Bowl.member (cubicBowl σ) (zigzagWindows c m 0) (shape s).ι hρ)
      (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (SimplexCategory.δ (1 : Fin 3)) h := by
  let θ := (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
    (SimplexCategory.δ (1 : Fin 3))).unop
  have hclear := fun {l} ↦ isClearAt_longCubic (c := c) (m := m) hσ (l := l)
  have h₁ : (graphBowl (unfoldHeight σ) (contDiff_unfoldHeight σ)).IsClearAt
      (zigzagWindows c m 1) θ :=
    hclear _ _ (fun s ↦ 1 - 2 * edgeWeight s.1)
      (fun s ↦ ⟨by linarith [(edgeWeight_mem s.1).2], by linarith [(edgeWeight_mem s.1).1]⟩)
      fun τ s ↦ rfl
  have hF₂ : ContDiff ℝ ∞ fun q : ℝ × (Fin 1 → ℝ) ↦ σ * (q.1 ^ 3 - 3 * -1 * q.1) := by fun_prop
  have h₂ : (graphBowl _ hF₂).IsClearAt (zigzagWindows c m 0) θ :=
    hclear _ hF₂ (fun _ ↦ -1) (fun _ ↦ ⟨le_rfl, by norm_num⟩) fun _ _ ↦ rfl
  have hfix : ∀ (v : Fin 2) (i : Fin (c + 1 + (m + 1))) x,
      (zigzagWindows c m 1 i).a x (ExtSimplex.vertex v) =
        (zigzagWindows c m 0 i).a x (ExtSimplex.vertex 0) ∧
      (zigzagWindows c m 1 i).b x (ExtSimplex.vertex v) =
        (zigzagWindows c m 0 i).b x (ExtSimplex.vertex 0) := fun v ↦
    gridWindows_vertex (D := pairIntervals 1) (D₀ := pairIntervals 0)
      (fun r x ↦ by fin_cases r <;> exact ⟨rfl, rfl⟩)
  obtain ⟨z, hz⟩ := Bowl.exists_degenerate_tangle h₂ fun p s _ _ h0 ↦ by
    have hd : HasDerivAt (fun z ↦ σ * (z ^ 3 - 3 * -1 * z)) (σ * (3 * p.1 ^ 2 + 3)) p.1 := by
      have := (((hasDerivAt_pow 3 p.1).sub ((hasDerivAt_id p.1).const_mul (3 * -1)))).const_mul σ
      exact this.congr_deriv (by simp)
    rw [(slope_graphBowl p s.1).1, velocity_graphPath hd] at h0
    rcases hσ with rfl | rfl <;> nlinarith
  refine ⟨z, Eq.trans ?_ hz⟩
  rw [pairValue_member hρ]
  exact Bowl.π₀_mk_tangle (hfix 0) (hfix 1)
    (fun p ↦ by simp [graphBowl, unfoldHeight, cubicHeight, edgeWeight_vertex.1])
    (fun p ↦ by simp [graphBowl, unfoldHeight, edgeWeight_vertex.2]; norm_num)
    rfl rfl h₁ (hρ (a := op ⦋0⦌) ⟨pairMap _ _, h⟩) h₂

/-- **The zigzag of the lower half is a birth.** -/
theorem isBirth_halfBirth : IsBirth (halfBirth c m) where
  left := isDegenerateBox_member (s := pairRegion)
      (fun x ↦ isClearAt_cubicBowl (Or.inl rfl) (isClear_birth x.1 x.2)) _ _ _ fun p t hp e ↦ by
    obtain ⟨h₁, h₂⟩ := inSpan_gridWindows.1 hp
    exact cubicBowl_moves (Or.inl rfl) (a := -20) (b := -3 / 10) (u := -9) (v := 1 / 4) h₁ h₂
      (Or.inr (Or.inr (by norm_num))) (Or.inl (by norm_num)) e
  right := isDegenerateBox_member (s := pairRegion)
      (fun x ↦ isClearAt_cubicBowl (Or.inl rfl) (isClear_birth x.1 x.2)) _ _ _ fun p t hp e ↦ by
    obtain ⟨h₁, h₂⟩ := inSpan_gridWindows.1 hp
    exact cubicBowl_moves (Or.inl rfl) (a := 3 / 10) (b := 20) (u := -1 / 4) (v := 9) h₁ h₂
      (Or.inl (by norm_num)) (Or.inr (Or.inl (by norm_num))) e
  long := isDegenerateBox_zigzagLong (Or.inl rfl) (s := pairRegion)
    (fun x ↦ isClearAt_cubicBowl (Or.inl rfl) (isClear_birth x.1 x.2)) _
  bottom := isIdleEdge_member (s := pairRegion)
      (fun x ↦ isClearAt_cubicBowl (Or.inl rfl) (isClear_birth x.1 x.2)) _ _ _ fun p t hp e ↦ by
    obtain ⟨⟨h₁, -⟩, -, h₂⟩ := inSpan_gridWindows.1 hp
    change (-13 / 10 : ℝ) < p.1 at h₁
    change p.2 < (-8 : ℝ) at h₂
    have := neg_eight_le_cubic h₁
    have e' : (1 : ℝ) * (p.1 ^ 3 - 3 * p.1) = p.2 := sub_eq_zero.1 e
    linarith
  top := isIdleEdge_member (s := pairRegion)
      (fun x ↦ isClearAt_cubicBowl (Or.inl rfl) (isClear_birth x.1 x.2)) _ _ _ fun p t hp e ↦ by
    obtain ⟨⟨-, h₁⟩, h₂, -⟩ := inSpan_gridWindows.1 hp
    change p.1 < (13 / 10 : ℝ) at h₁
    change (8 : ℝ) < p.2 at h₂
    have := cubic_le_eight h₁
    have e' : (1 : ℝ) * (p.1 ^ 3 - 3 * p.1) = p.2 := sub_eq_zero.1 e
    linarith

/-- **The reflected zigzag is a mirrored birth.** -/
theorem isMirroredBirth_halfMirror : IsMirroredBirth (halfMirror c m) where
  right := isDegenerateBox_member (s := mirrorRegion)
      (fun x ↦ isClearAt_cubicBowl (Or.inr rfl) (isClear_mirror x.1 x.2)) _ _ _ fun p t hp e ↦ by
    obtain ⟨h₁, h₂⟩ := inSpan_gridWindows.1 hp
    exact cubicBowl_moves (Or.inr rfl) (a := 3 / 10) (b := 20) (u := -9) (v := 1 / 4) h₁ h₂
      (Or.inl (by norm_num)) (Or.inr (Or.inr (by norm_num))) e
  left := isDegenerateBox_member (s := mirrorRegion)
      (fun x ↦ isClearAt_cubicBowl (Or.inr rfl) (isClear_mirror x.1 x.2)) _ _ _ fun p t hp e ↦ by
    obtain ⟨h₁, h₂⟩ := inSpan_gridWindows.1 hp
    exact cubicBowl_moves (Or.inr rfl) (a := -20) (b := -3 / 10) (u := -1 / 4) (v := 9) h₁ h₂
      (Or.inr (Or.inl (by norm_num))) (Or.inl (by norm_num)) e
  long := isDegenerateBox_zigzagLong (Or.inr rfl) (s := mirrorRegion)
    (fun x ↦ isClearAt_cubicBowl (Or.inr rfl) (isClear_mirror x.1 x.2)) _
  bottom := isIdleEdge_member (s := mirrorRegion)
      (fun x ↦ isClearAt_cubicBowl (Or.inr rfl) (isClear_mirror x.1 x.2)) _ _ _ fun p t hp e ↦ by
    obtain ⟨⟨-, h₁⟩, -, h₂⟩ := inSpan_gridWindows.1 hp
    change p.1 < (13 / 10 : ℝ) at h₁
    change p.2 < (-8 : ℝ) at h₂
    have := cubic_le_eight h₁
    have e' : (-1 : ℝ) * (p.1 ^ 3 - 3 * p.1) = p.2 := sub_eq_zero.1 e
    linarith
  top := isIdleEdge_member (s := mirrorRegion)
      (fun x ↦ isClearAt_cubicBowl (Or.inr rfl) (isClear_mirror x.1 x.2)) _ _ _ fun p t hp e ↦ by
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := inSpan_gridWindows.1 hp
    change (-13 / 10 : ℝ) < p.1 at h₁
    change (8 : ℝ) < p.2 at h₂
    have := neg_eight_le_cubic h₁
    have e' : (-1 : ℝ) * (p.1 ^ 3 - 3 * p.1) = p.2 := sub_eq_zero.1 e
    linarith

/-- The birth corner as a bowl member. -/
theorem regionCorner_halfBirth :
    regionCorner (mapSpace.ofHom (halfBirth c m)) =
      mapSpace.ofHom (Bowl.member (cubicBowl 1) (zigzagWindows c m 0) (shape pairCorner).ι
        fun x ↦ isClearAt_cubicBowl (Or.inl rfl) (isClear_birthCorner x.1 x.2)) := by
  simp only [regionCorner, oldData, toCorner, mapSpace.precomp_ofHom]
  rfl

/-- The windows of the shifted corner at a face are those at the shifted face. -/
theorem face_shiftedIntervals {K : Fin 2 → SimplexCategory} (θ : K ⟶ pairIndex) :
    (zigzagWindows c m 0).face (θ ≫ CobordismGeneral.Values.shiftVertices) =
      (gridWindows c m shiftedIntervals).face θ :=
  funext fun i ↦ match m, i with
    | 0, i => selectedIntervals_shiftedIntervals c θ i
    | m + 1, i => selectedIntervals_shiftedIntervals (c + 1 + m) θ i

/-- The shifted corner is clear. -/
theorem isClearAt_shiftedCorner {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
    (h : labelledFace f ∈ pairCorner) :
    (cubicBowl (-1)).IsClearAt (gridWindows c m shiftedIntervals) f.unop := by
  have := isClearAt_cubicBowl (c := c) (m := m) (Or.inr rfl)
    (isClear_mirror (CobordismGeneral.Values.shiftVertices.op ≫ f)
      (labelledFace_shiftVertices_comp_mem f h))
  unfold Bowl.IsClearAt at this ⊢
  rwa [show (CobordismGeneral.Values.shiftVertices.op ≫ f).unop =
    f.unop ≫ CobordismGeneral.Values.shiftVertices from rfl, face_shiftedIntervals] at this

/-- The mirrored corner as a bowl member. -/
theorem shiftedCorner_comp_halfMirror :
    shiftedCorner ≫ halfMirror c m =
      Bowl.member (cubicBowl (-1)) (gridWindows c m shiftedIntervals) (shape pairCorner).ι
        fun x ↦ isClearAt_shiftedCorner x.1 x.2 := by
  refine NatTrans.ext (funext fun J ↦ SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine congrArg (((halfPlane c m).obj J).map _) (Subtype.ext ?_)
  have key : ∀ {I I' : CubeWindows c m J.unop 0} (_ : I = I') (hI : (cubicBowl (-1)).IsClear I)
      (hI' : (cubicBowl (-1)).IsClear I'),
      (cubicBowl (-1)).simplex I hI = (cubicBowl (-1)).simplex I' hI' := by
    rintro _ _ rfl _ _
    rfl
  exact key (face_shiftedIntervals x.1.unop) _ _

/-- **The two corners lie in one component.** -/
theorem π₀_mk_corner_halfBirths :
    SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ halfMirror c m)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (halfBirth c m))) := by
  rw [regionCorner_halfBirth, shiftedCorner_comp_halfMirror]
  refine (Bowl.π₀_mk_member
    (B₁ := graphBowl (fun q ↦ capHeight (slideWeight q.2) (q.1 - (1 - 2 * slideWeight q.2)))
      (contDiff_snd.comp capPath.smooth))
    (B₀ := cubicBowl 1) (B₂ := cubicBowl (-1))
    (J := gridWindows c m slideIntervals)
    (gridWindows_vertex slide_vertex.1.1)
    (gridWindows_vertex slide_vertex.2.1)
    (fun p ↦ congrArg (· - p.2) (congrArg Prod.snd (slide_vertex.1.2 p.1)))
    (fun p ↦ congrArg (· - p.2) (congrArg Prod.snd (slide_vertex.2.2 p.1))) rfl rfl
    (shape pairCorner).ι (fun x ↦ isClearAt_graphBowl (isClear_capPath x.1 x.2) ?_) _ _).symm
  intro τ s h₁ h₂
  change (9 : ℝ) < capHeight (slideWeight s.1) (τ - (1 - 2 * slideWeight s.1)) + 56250
  obtain ⟨-, hv', -, -⟩ := slide_weights s
  simp only [slideIntervals, slideStations, IntSimplex.conv, pairIntervals, fixedIntervals,
    Matrix.cons_val_zero, Fin.isValue] at h₁ h₂
  have hv₀ : 0 ≤ slideWeight s.1 := Real.smoothTransition.nonneg _
  have hv₁ : slideWeight s.1 ≤ 1 := Real.smoothTransition.le_one _
  have hb : -21 ≤ τ - (1 - 2 * slideWeight s.1) ∧ τ - (1 - 2 * slideWeight s.1) ≤ 21 := by
    norm_num [show (Fin.last 3 : Fin 4) = 3 from rfl, Matrix.cons_val_three] at h₁ h₂
    have conv : ∀ {w a b : ℝ}, 0 ≤ w → w ≤ 1 → a ≤ 20 → b ≤ 20 → (1 - w) * a + w * b ≤ 20 :=
      fun {w a b} h h' ha hb ↦ by nlinarith
    have := conv (Real.smoothTransition.nonneg (ExtSimplex.affine ![-2, 1] s))
      (Real.smoothTransition.le_one _)
      (conv (Real.smoothTransition.nonneg (ExtSimplex.affine ![-1, 2] s))
        (Real.smoothTransition.le_one _)
        (conv (Real.smoothTransition.nonneg (ExtSimplex.affine ![0, 3] s))
          (Real.smoothTransition.le_one _) (le_refl 20) (show (33 / 10 : ℝ) ≤ 20 by norm_num))
        (show (13 / 10 : ℝ) ≤ 20 by norm_num))
      (show (13 / 10 : ℝ) ≤ 20 by norm_num)
    change (1 - _) * ((1 - _) * ((1 - _) * (-20 : ℝ) + _ * (-20)) + _ * (-20)) + _ * (-20) < τ at h₁
    constructor <;> linarith
  generalize τ - (1 - 2 * slideWeight s.1) = x at hb
  have hx : x ^ 2 ≤ 441 := by nlinarith
  have h3 : abs (x ^ 3) ≤ 9261 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 hb) 3).trans_eq (by norm_num)
  have h4 : abs ((1 - 2 * slideWeight s.1) * x ^ 3) ≤ 9261 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith, by linarith⟩)).trans h3
  unfold capHeight
  nlinarith [abs_le.1 h4, sq_nonneg x]

end TangleGeneral.Values

end
