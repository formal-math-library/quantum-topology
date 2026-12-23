import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldCurve
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldValues
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.Zigzag

/-!
# The birth and the mirrored birth of the exchange

The folded curve of the pair, in the reversed rows over the configuration of a birth and in the
rows over the mirrored configuration, gives members in the edge plane of values which allow the
folds.  Over the regular boxes its one turn is off the times, over the long box both turns cancel,
and over the outer edges it misses the times: these are births.

## Main definitions

* `TangleGeneral.Values.foldBirth`, `foldMirroredBirth`: the two members.

## Main results

* `TangleGeneral.Values.isBirth_foldBirth`, `isMirroredBirth_foldMirroredBirth`: **they are
  births.**
-/

open CategoryTheory Simplicial Opposite Set
open CobordismGeneral.Generation (Strips)
open CobordismGeneral.Values (consIndex mirrorRegion)
open CobordismLow.Local (pairIndex pairRegion)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} {σ : ℝ} {B : Strips} {ρ : Fin 4 → Fin 4}
  {s : Faces pairIndex}

/-- The height of the two members. -/
abbrev pairFold (σ : ℝ) : (Fin 2 → ℝ) × ℝ → ℝ :=
  foldHeight (fun _ ↦ (σ - 1) / 2) fun x ↦ pairCurve σ 0 x.1

/-- **The reversed rows give models over the configuration of a birth.** -/
theorem isShapeModel_foldBirth (hτ : τ.AllowsFolds) :
    IsShapeModel τ (consIndex (.mk 1) 2) pairRegion (stripsSolid foldEdge reversedRows foldTimes)
      (pairFold (-1)) := by
  intro J f hf
  obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := hf
  have h := isFoldModel_pairCurve (Or.inr rfl) (fun i x hx ↦ (mem_foldRows i).2 hx) f.unop
    (s := fun _ ↦ 0) contDiff_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (Or.inl ⟨fun _ ↦ rfl, ?_, ?_⟩)
  · exact ⟨h.isSolidModel, h.allowed hτ⟩
  · have key : ∀ i : Fin 4, i ≠ 2 → Fin.rev i ≠ 1 := by decide
    refine Or.imp (fun (h : ∀ p, (f.unop 0).toOrderHom p ≠ (2 : Fin 4)) i ↦ key _ (h i)) id ?_
    rcases or_of_mem_avoiding f hA with h | h
    · exact Or.inl h
    rcases or_of_mem_avoiding f hB with h' | h'
    · exact Or.inl h'
    exact Or.inr (eq_outer_of_ne (d := 2) (by decide) (by decide) (by decide) h h'.symm)
  · have key : ∀ i : Fin 4, i ≠ 1 → Fin.rev i ≠ 2 := by decide
    refine Or.imp (fun (h : ∀ p, (f.unop 0).toOrderHom p ≠ (1 : Fin 4)) i ↦ key _ (h i)) id ?_
    rcases or_of_mem_avoiding f hC with h | h
    · exact Or.inl h
    rcases or_of_mem_avoiding f hD with h' | h'
    · exact Or.inl h'
    exact Or.inr (eq_outer_of_ne (d := 0) (by decide) (by decide) (by decide) h.symm h')

/-- **The rows give models over the mirrored configuration.** -/
theorem isShapeModel_foldMirroredBirth (hτ : τ.AllowsFolds) :
    IsShapeModel τ (consIndex (.mk 1) 2) mirrorRegion (stripsSolid foldEdge foldRows foldTimes)
      (pairFold 1) := by
  intro J f hf
  obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := hf
  have h := isFoldModel_pairCurve (ρ := id) (Or.inl rfl) (fun i x hx ↦ (mem_foldRows i).1 hx) f.unop
    (s := fun _ ↦ 0) contDiff_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (Or.inl ⟨fun _ ↦ rfl, ?_, ?_⟩)
  · exact ⟨h.isSolidModel, h.allowed hτ⟩
  · rcases or_of_mem_avoiding f hA with h | h
    · exact Or.inl h
    rcases or_of_mem_avoiding f hB with h' | h'
    · exact Or.inl h'
    exact Or.inr (eq_outer_of_ne (d := 2) (by decide) (by decide) (by decide) h h'.symm)
  · rcases or_of_mem_avoiding f hC with h | h
    · exact Or.inl h
    rcases or_of_mem_avoiding f hD with h' | h'
    · exact Or.inl h'
    exact Or.inr (eq_outer_of_ne (d := 0) (by decide) (by decide) (by decide) h.symm h')

/-- **The birth.** -/
def foldBirth (hτ : τ.AllowsFolds) : (shape pairRegion).toDiagram ⟶ edgePlane Z :=
  IsShapeModel.memberMap (isShapeModel_foldBirth hτ) (0 : ℝ)

/-- **The mirrored birth.** -/
def foldMirroredBirth (hτ : τ.AllowsFolds) : (shape mirrorRegion).toDiagram ⟶ edgePlane Z :=
  IsShapeModel.memberMap (isShapeModel_foldMirroredBirth hτ) (0 : ℝ)

/-- The curve which is not cancelling over the two halves of the rows. -/
theorem pairCurve_zero_bounds (hσ : σ = 1 ∨ σ = -1) {x : ℝ} :
    (σ * x ≤ 1 / 512 → -(1 / 20) < pairCurve σ 0 x) ∧
      (-(1 / 16) ≤ σ * x → pairCurve σ 0 x ≤ 0) := by
  rw [pairCurve_eq hσ, zero_mul, sub_zero]
  obtain ⟨u, hu⟩ : ∃ u, σ * x = u := ⟨_, rfl⟩
  rw [hu]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · nlinarith [mul_nonneg (sq_nonneg (u + 1 / 12)) (show 0 ≤ 1 / 24 - u by linarith)]
  · nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (show 0 ≤ 1 + 8 * u by linarith)]

/-- The strips of the rows as numbers. -/
theorem foldRows_bounds (i : Fin 4) :
    (2 ≤ i → -(1 / 512) ≤ foldRows.lo i) ∧ (i ≤ 1 → foldRows.hi i ≤ -(1 / 32)) ∧
      (i ≤ 2 → foldRows.hi i ≤ 1 / 512) ∧ (1 ≤ i → -(1 / 16) ≤ foldRows.lo i) ∧
        -2 ≤ foldRows.lo i ∧ foldRows.hi i ≤ 1 / 3 := by
  fin_cases i <;> simp [foldRows, Strips.four] <;> norm_num

section

variable (hτ : τ.AllowsFolds) (hσ : σ = 1 ∨ σ = -1)
  (hB : ∀ (i : Fin 4), ∀ x ∈ Icc (B.lo i) (B.hi i),
    σ * x ∈ Icc (foldRows.lo (ρ i : Fin 4)) (foldRows.hi (ρ i : Fin 4)))
  (hm : IsShapeModel τ (consIndex (.mk 1) 2) s (stripsSolid foldEdge B foldTimes) (pairFold σ))
  (α : ⦋1⦌ ⟶ ⦋3⦌)

include hτ hσ hB hm

/-- Over a regular box the one turn is off the times. -/
theorem isDegenerateBox_regular (β : ⦋1⦌ ⟶ ⦋2⦌) (h)
    (hc : (∀ i, 2 ≤ ρ (α.toOrderHom i)) ∧ (∀ y, β.toOrderHom y ≠ 2) ∨
      (∀ i, ρ (α.toOrderHom i) ≤ 1) ∧ ∀ y, β.toOrderHom y ≠ 0) :
    IsDegenerateBox (X := edgePlane Z) (hm.memberMap (0 : ℝ)) α β h := by
  have key : ∀ c : Fin 4, (2 ≤ c → c ≠ 1) ∧ (c ≤ 1 → c ≠ 2) := by decide
  refine isDegenerateBox_fold hτ hm (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) α β h
    (m := fun x ↦ pairCurve σ 0 x.1) (fun _ ↦ rfl)
    (isFoldModel_pairCurve hσ hB (pairMap α β).unop (s := fun _ ↦ 0) contDiff_const
      (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (Or.inl ⟨fun _ ↦ rfl, ?_⟩)) fun x hx hd hI ↦ ?_
  · rcases hc with ⟨hr, ht⟩ | ⟨hr, ht⟩
    exacts [⟨Or.inl fun i ↦ (key _).1 (hr i), Or.inr (Or.inl ht)⟩,
      ⟨Or.inr (Or.inl ht), Or.inl fun i ↦ (key _).2 (hr i)⟩]
  obtain ⟨-, h₀, -⟩ := pairCurve_turn hσ (r := 0) ⟨le_rfl, zero_le_one⟩ hd
  obtain ⟨hI₀, hI₁⟩ : pairCurve σ 0 x ∈ Icc (foldTimes.lo (β.toOrderHom 0 : Fin 3))
    (foldTimes.hi (β.toOrderHom 1 : Fin 3)) := hI
  obtain ⟨-, above, -, below, -⟩ := foldTimes_bounds (β.toOrderHom 0)
  obtain ⟨-, -, -, below', -⟩ := foldTimes_bounds (β.toOrderHom 1)
  rw [pairCurve_eq hσ] at hI₀ hI₁
  rcases hc with ⟨hr, ht⟩ | ⟨hr, ht⟩
  · have hx' := mem_foldFace_span hσ hB (pairMap α β).unop (c₀ := -(1 / 512)) (c₁ := 1 / 3)
      (fun y ↦ ⟨(foldRows_bounds _).1 (hr y), (foldRows_bounds _).2.2.2.2.2⟩) x hx
    rcases h₀ rfl with hu | hu <;> rw [hu] at hI₀ hI₁ hx'
    · linarith [below' (ht 1)]
    · linarith [hx'.1]
  · have hx' := mem_foldFace_span hσ hB (pairMap α β).unop (c₀ := -2) (c₁ := -(1 / 32))
      (fun y ↦ ⟨(foldRows_bounds _).2.2.2.2.1, (foldRows_bounds _).2.1 (hr y)⟩) x hx
    rcases h₀ rfl with hu | hu <;> rw [hu] at hI₀ hI₁ hx'
    · linarith [hx'.2]
    · linarith [above (ht 0)]

/-- Over the long box the turns cancel. -/
theorem isDegenerateBox_long (β : ⦋1⦌ ⟶ ⦋2⦌) (h)
    (hr : ∀ i, ρ (α.toOrderHom i) ≠ 1 ∧ ρ (α.toOrderHom i) ≠ 2)
    (ht : ∀ y, β.toOrderHom y ≠ 1) :
    IsDegenerateBox (X := edgePlane Z) (hm.memberMap (0 : ℝ)) α β h := by
  refine isDegenerateBox_fold hτ hm (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) α β h
    (m := fun x ↦ pairCurve σ x.2 x.1) (fun _ ↦ rfl)
    (isFoldModel_pairCurve hσ hB (pairMap α β).unop Real.smoothTransition.contDiff
      (fun p ↦ ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩)
      (Or.inr ⟨fun i ↦ (hr i).1, fun i ↦ (hr i).2, ht⟩)) fun x _ hd _ ↦ ?_
  obtain ⟨-, -, -, hle, -⟩ := pairCurve_turn hσ (r := 1) ⟨zero_le_one, le_rfl⟩ hd
  norm_num at hle

/-- An edge over which the curve misses the time is idle. -/
theorem isIdleEdge_outer (β : ⦋0⦌ ⟶ ⦋2⦌) (h)
    (hc : (∀ i, ρ (α.toOrderHom i) ≤ 2) ∧ β.toOrderHom 0 = 0 ∨
      (∀ i, 1 ≤ ρ (α.toOrderHom i)) ∧ β.toOrderHom 0 = 2) :
    IsIdleEdge (Y := edgePlane Z)
      (pairValue (Canon.mapSpace.ofHom (hm.memberMap (0 : ℝ))) α β h) := by
  have h1 : ∀ (c : Fin 3) (y : Fin ((⦋0⦌ : SimplexCategory).len + 1)), β.toOrderHom 0 = c →
      β.toOrderHom y = c := fun c y e ↦ by fin_cases y; exact e
  refine isIdleEdge_fold hτ hm (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) α β h
    (isFoldModel_pairCurve hσ hB (pairMap α β).unop (s := fun _ ↦ 0) contDiff_const
      (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (Or.inl ⟨fun _ ↦ rfl, ?_⟩)) fun x hx hI ↦ ?_
  · rcases hc with ⟨-, e⟩ | ⟨-, e⟩
    · exact ⟨Or.inr (Or.inr fun y ↦ h1 _ y e),
        Or.inr (Or.inl fun y ↦ (h1 0 y e).trans_ne (by decide))⟩
    · exact ⟨Or.inr (Or.inl fun y ↦ (h1 2 y e).trans_ne (by decide)),
        Or.inr (Or.inr fun y ↦ h1 _ y e)⟩
  obtain ⟨hI₀, hI₁⟩ : pairCurve σ 0 x ∈ Ioo (foldTimes.lo (β.toOrderHom 0 : Fin 3))
    (foldTimes.hi (β.toOrderHom 0 : Fin 3)) := hI
  obtain ⟨-, -, bot, -, top⟩ := foldTimes_bounds (β.toOrderHom 0)
  rcases hc with ⟨hr, e⟩ | ⟨hr, e⟩
  · have hx' := mem_foldFace_span hσ hB (pairMap α β).unop (c₀ := -2) (c₁ := 1 / 512)
      (fun y ↦ ⟨(foldRows_bounds _).2.2.2.2.1, (foldRows_bounds _).2.2.1 (hr y)⟩) x hx
    linarith [(pairCurve_zero_bounds hσ).1 hx'.2, bot e]
  · have hx' := mem_foldFace_span hσ hB (pairMap α β).unop (c₀ := -(1 / 16)) (c₁ := 1 / 3)
      (fun y ↦ ⟨(foldRows_bounds _).2.2.2.1 (hr y), (foldRows_bounds _).2.2.2.2.2⟩) x hx
    linarith [(pairCurve_zero_bounds hσ).2 hx'.1, top e]

end

/-- **The birth is a birth.** -/
theorem isBirth_foldBirth (hτ : τ.AllowsFolds) : IsBirth (foldBirth hτ) := by
  have hB := fun (i : Fin 4) x (hx : x ∈ Icc (reversedRows.lo i) (reversedRows.hi i)) ↦
    (mem_foldRows i).2 hx
  have hm : IsShapeModel τ (consIndex (.mk 1) 2) pairRegion _ _ := fun {J} f hf ↦
    isShapeModel_foldBirth hτ f hf
  exact
    { left := isDegenerateBox_regular hτ (Or.inr rfl) hB hm _ _ _ (Or.inl (by decide))
      right := isDegenerateBox_regular hτ (Or.inr rfl) hB hm _ _ _ (Or.inr (by decide))
      long := isDegenerateBox_long hτ (Or.inr rfl) hB hm _ _ _ (by decide) (by decide)
      bottom := isIdleEdge_outer hτ (Or.inr rfl) hB hm _ _ _ (Or.inl (by decide))
      top := isIdleEdge_outer hτ (Or.inr rfl) hB hm _ _ _ (Or.inr (by decide)) }

/-- **The mirrored birth is one.** -/
theorem isMirroredBirth_foldMirroredBirth (hτ : τ.AllowsFolds) :
    IsMirroredBirth (foldMirroredBirth hτ) := by
  have hB := fun (i : Fin 4) x (hx : x ∈ Icc (foldRows.lo i) (foldRows.hi i)) ↦
    (mem_foldRows i).1 hx
  have hm : IsShapeModel τ (consIndex (.mk 1) 2) mirrorRegion _ _ := fun {J} f hf ↦
    isShapeModel_foldMirroredBirth hτ f hf
  exact
    { right := isDegenerateBox_regular (ρ := id) hτ (Or.inl rfl) hB hm _ _ _ (Or.inl (by decide))
      left := isDegenerateBox_regular (ρ := id) hτ (Or.inl rfl) hB hm _ _ _ (Or.inr (by decide))
      long := isDegenerateBox_long (ρ := id) hτ (Or.inl rfl) hB hm _ _ _ (by decide) (by decide)
      bottom := isIdleEdge_outer (ρ := id) hτ (Or.inl rfl) hB hm _ _ _ (Or.inl (by decide))
      top := isIdleEdge_outer (ρ := id) hτ (Or.inl rfl) hB hm _ _ _ (Or.inr (by decide)) }

end TangleGeneral.Values

end
