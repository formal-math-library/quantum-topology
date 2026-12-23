import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.Labels.Proofs.Point
import Canon.TangleGeneral.Slices.Proofs.Suspension
import Canon.TangleGeneral.Values.Proofs.Hemispheres.RoundFamily

/-!
# The boundary of a cap at a pole moved to the round sphere

The boundary of a cap at a standard frame is the sphere of squared diameter two over standard
windows.  Shrinking it to diameter one while the windows go to those around minus one and one is a
homotopy of members in the labelled slices.

## Main definitions

* `TangleGeneral.Values.poleWindows`: the windows at a stage.
* `TangleGeneral.Values.poleFace`: the sphere at a stage over a face of the cell.
* `TangleGeneral.Values.poleMove`: the homotopy of members.

## Main results

* `TangleGeneral.Values.poleFace_zero`, `poleFace_one`: its ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {l l' K : ℕ}

/-- The stage at a parameter, for the numbers of the stages at the vertices. -/
def poleStage (θ : Fin (l + 1) → ℝ) (w : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (∑ i, w i * θ i)

/-- Stages vary smoothly. -/
theorem contDiff_poleStage (θ : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (poleStage θ) :=
  Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const)

/-- Stages commute with maps of vertices. -/
theorem poleStage_map (f : Fin (l' + 1) → Fin (l + 1)) (θ : Fin (l + 1) → ℝ)
    (s : ExtSimplex l') : poleStage θ (ExtSimplex.map f s).1 = poleStage (θ ∘ f) s.1 :=
  congrArg Real.smoothTransition (ExtSimplex.affine_map f θ s)

/-- **The windows at a stage**: from the standard ones to those around `-1, 1, 3, …`. -/
def poleWindows (K : ℕ) (θ : Fin (l + 1) → ℝ) : IntSimplex K l where
  a j s := (2 * ((j : ℕ) : ℝ) - 1) * (2 - poleStage θ s.1) - (1 - 3 * poleStage θ s.1 / 4)
  b j s := (2 * ((j : ℕ) : ℝ) - 1) * (2 - poleStage θ s.1) + (1 - 3 * poleStage θ s.1 / 4)
  smooth_a j := ⟨fun w => (2 * ((j : ℕ) : ℝ) - 1) * (2 - poleStage θ w) -
    (1 - 3 * poleStage θ w / 4), by have := contDiff_poleStage θ; fun_prop, fun _ => rfl⟩
  smooth_b j := ⟨fun w => (2 * ((j : ℕ) : ℝ) - 1) * (2 - poleStage θ w) +
    (1 - 3 * poleStage θ w / 4), by have := contDiff_poleStage θ; fun_prop, fun _ => rfl⟩
  lt j s := by
    have : poleStage θ s.1 ≤ 1 := Real.smoothTransition.le_one _
    linarith
  a_mono i j h s := by
    have : poleStage θ s.1 ≤ 1 := Real.smoothTransition.le_one _
    gcongr
    · linarith
    · exact_mod_cast h
  b_mono i j h s := by
    have : poleStage θ s.1 ≤ 1 := Real.smoothTransition.le_one _
    gcongr
    · linarith
    · exact_mod_cast h

/-- The windows pulled back are those of the stages pulled back. -/
theorem spatial_poleWindows (f : Fin (l' + 1) → Fin (l + 1)) (θ : Fin (l + 1) → ℝ) :
    (poleWindows K θ).spatial f = poleWindows K (θ ∘ f) :=
  IntSimplex.ext (funext₂ fun j s => by simp [poleWindows, poleStage_map])
    (funext₂ fun j s => by simp [poleWindows, poleStage_map])

variable {c m : ℕ}

/-- The squared diameter at a stage. -/
def poleDiameter (θ : Fin (l + 1) → ℝ) (w : Fin (l + 1) → ℝ) : ℝ :=
  2 - poleStage θ w

/-- **The windows miss the spheres.** -/
theorem isOutside_poleWindows {K : Fin (c + 1 + m) → ℕ} (θ : Fin (l + 1) → ℝ) :
    IsOutside (poleDiameter θ) fun i => poleWindows (K i) θ where
  smooth := contDiff_const.sub (contDiff_poleStage θ)
  pos s := by
    have : poleStage θ s.1 ≤ 1 := Real.smoothTransition.le_one _
    simp only [poleDiameter]
    linarith
  miss i t s y ha hb := by
    have h₁ : poleStage θ s.1 ≤ 1 := Real.smoothTransition.le_one _
    have h₀ : 0 ≤ poleStage θ s.1 := Real.smoothTransition.nonneg _
    simp only [poleWindows] at ha hb
    simp only [poleDiameter]
    rcases Nat.eq_zero_or_pos (t : ℕ) with ht | ht
    · rw [ht] at hb
      simp at hb
      nlinarith
    · have h : (1 : ℝ) ≤ ((t : ℕ) : ℝ) := by exact_mod_cast ht
      have : 3 / 4 ≤ y := by nlinarith
      nlinarith

variable (c m) in
/-- The cell of the caps. -/
abbrev poleCell : Fin (c + 1 + (m + 1 + 1)) → SimplexCategory :=
  cellIndex (c + 1 + (m + 1 + 1)) (c + 1 + (m + 1 + 1))

variable {d d' : (Fin (c + 1 + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}

/-- A direction which is not onto the cell selects one window. -/
theorem poleCell_eq_of_not_surjective (g : d.unop ⟶ poleCell c m) (i : Fin (c + 1 + (m + 1 + 1)))
    (h : ¬ Function.Surjective (g i).toOrderHom) :
    (g i).toOrderHom 0 = (g i).toOrderHom (Fin.last _) := by
  have hlen : (poleCell c m i).len = 1 := CubeBoundary.cellIndex_len_of_lt i.isLt
  refine Fin.ext (by_contra fun hne => h fun y => ?_)
  have h₁ := ((g i).toOrderHom 0).isLt
  have h₂ := ((g i).toOrderHom (Fin.last _)).isLt
  have h₃ := y.isLt
  have h₄ : ((g i).toOrderHom 0 : ℕ) ≤ (g i).toOrderHom (Fin.last _) :=
    (g i).toOrderHom.monotone (Fin.zero_le _)
  rcases (show (y : ℕ) = (g i).toOrderHom 0 ∨ (y : ℕ) = (g i).toOrderHom (Fin.last _) by
    omega) with h | h
  exacts [⟨_, Fin.ext h.symm⟩, ⟨_, Fin.ext h.symm⟩]

/-- The selections of a face in the directions of the slices. -/
abbrev poleSelect (g : d.unop ⟶ poleCell c m) (i : Fin (c + 1 + (m + 1))) :
    Fin ((d.unop i.castSucc).len + 1) →o
      Fin ((poleCell c m i.castSucc).len + 1) :=
  (g i.castSucc).toOrderHom

/-- **The sphere at a stage over a face of the cell**: empty at the bottom of the last time. -/
def poleFace (g : d.unop ⟶ poleCell c m) (θ : Fin (l + 1) → ℝ) :
    LabelledSimplex (pathStart (spherePlane c (m + 1)))
      (fun i : Fin (c + 1 + (m + 1)) => (d.unop i.castSucc).len) l :=
  if ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) = 0 then
    LabelledSimplex.empty _ fun i => (poleWindows _ θ).reindex (poleSelect g i)
  else (roundSimplex (isOutside_poleWindows θ)).reindex (poleSelect g)

/-- Where the last time is constantly at the bottom it is empty. -/
theorem poleFace_of_eq_zero (g : d.unop ⟶ poleCell c m) (θ : Fin (l + 1) → ℝ)
    (h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) = 0) :
    poleFace g θ = LabelledSimplex.empty _ fun i => (poleWindows _ θ).reindex (poleSelect g i) :=
  if_pos h

/-- Elsewhere it is the sphere over the selected windows. -/
theorem poleFace_of_ne_zero (g : d.unop ⟶ poleCell c m) (θ : Fin (l + 1) → ℝ)
    (h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) ≠ 0) :
    poleFace g θ = (roundSimplex (isOutside_poleWindows θ)).reindex (poleSelect g) :=
  if_neg h

/-- **It commutes with maps of vertices.** -/
theorem spatial_poleFace (f : Fin (l' + 1) → Fin (l + 1)) (g : d.unop ⟶ poleCell c m)
    (θ : Fin (l + 1) → ℝ) :
    LabelledSimplex.spatial (e := c + 1) (n := m + 1) f (poleFace g θ) = poleFace g (θ ∘ f) := by
  by_cases h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [poleFace_of_eq_zero g θ h, poleFace_of_eq_zero g _ h]
    refine ((LabelledSimplex.empty _ _).spatial f).eq_empty rfl |>.trans
      (congrArg (LabelledSimplex.empty _) (funext fun i => ?_))
    exact congrArg (·.reindex (poleSelect g i)) (spatial_poleWindows f θ)
  · rw [poleFace_of_ne_zero g θ h, poleFace_of_ne_zero g _ h, LabelledSimplex.spatial_reindex,
      spatial_roundSimplex]
    exact congrArg (LabelledSimplex.reindex (poleSelect g)) (roundSimplex_congr _ _
      (funext fun _ => spatial_poleWindows f θ) fun s => congrArg (2 - ·) (poleStage_map f θ s))

/-- **On the boundary of the cell it commutes with selecting intervals.** -/
theorem reindex_poleFace (a : d ⟶ d') (g : d.unop ⟶ poleCell c m) (θ : Fin (l + 1) → ℝ)
    (hg : ∃ i, ¬ Function.Surjective (g i).toOrderHom) :
    (poleFace g θ).reindex (fun i => (a.unop i.castSucc).toOrderHom) = poleFace (a.unop ≫ g) θ := by
  have hle : (((a.unop ≫ g) (Fin.last _)).toOrderHom (Fin.last _) : ℕ) ≤
      (g (Fin.last _)).toOrderHom (Fin.last _) :=
    (g (Fin.last _)).toOrderHom.monotone (Fin.le_last _)
  by_cases h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [poleFace_of_eq_zero g θ h, poleFace_of_eq_zero _ θ (by omega)]
    exact ((LabelledSimplex.empty _ _).reindex _).eq_empty (Set.empty_inter _)
  rw [poleFace_of_ne_zero g θ h, LabelledSimplex.reindex_comp]
  by_cases h' : (((a.unop ≫ g) (Fin.last _)).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [poleFace_of_eq_zero _ θ h']
    obtain ⟨i, hi⟩ := hg
    have e := poleCell_eq_of_not_surjective g i hi
    induction i using Fin.lastCases with
    | last =>
      refine absurd ?_ h
      have h₁ : ((g (Fin.last _)).toOrderHom 0 : ℕ) ≤
          (g (Fin.last _)).toOrderHom ((a.unop (Fin.last _)).toOrderHom (Fin.last _)) :=
        (g (Fin.last _)).toOrderHom.monotone (Fin.zero_le _)
      have h₂ : ((g (Fin.last _)).toOrderHom 0 : ℕ) = (g (Fin.last _)).toOrderHom (Fin.last _) :=
        congrArg Fin.val e
      have h₃ : ((g (Fin.last _)).toOrderHom ((a.unop (Fin.last _)).toOrderHom (Fin.last _)) : ℕ) =
          0 := h'
      omega
    | cast i =>
      refine ((roundSimplex _).reindex _).eq_empty
        (reindex_roundSimplex_M_eq_empty _ _ i ?_)
      have h₁ : (g i.castSucc).toOrderHom 0 ≤
          (g i.castSucc).toOrderHom ((a.unop i.castSucc).toOrderHom 0) :=
        (g i.castSucc).toOrderHom.monotone (Fin.zero_le _)
      have h₂ : (g i.castSucc).toOrderHom ((a.unop i.castSucc).toOrderHom (Fin.last _)) ≤
          (g i.castSucc).toOrderHom (Fin.last _) :=
        (g i.castSucc).toOrderHom.monotone (Fin.le_last _)
      exact le_antisymm ((g i.castSucc).toOrderHom.monotone
        ((a.unop i.castSucc).toOrderHom.monotone (Fin.zero_le _))) (h₂.trans (e ▸ h₁))
  · rw [poleFace_of_ne_zero _ θ h']
    rfl

variable (c m) in
/-- **The homotopy of members at a pole.** -/
def poleMove : representableBoundary.{0} (poleCell c m) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) where
  app d :=
    { app := fun L => TypeCat.ofHom fun z => poleFace (d := d) z.1.1.down
        fun j => (((SSet.stdSimplex.objEquiv z.2).toOrderHom j : ℕ) : ℝ)
      naturality := fun L L' f => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        let g : d.unop ⟶ poleCell c m := z.1.1.down
        let θ : Fin (L.unop.len + 1) → ℝ :=
          fun j => (((SSet.stdSimplex.objEquiv z.2).toOrderHom j : ℕ) : ℝ)
        show poleFace g (θ ∘ f.unop.toOrderHom) =
          LabelledSimplex.spatial (e := c + 1) (n := m + 1) f.unop.toOrderHom (poleFace g θ)
        exact (spatial_poleFace _ g θ).symm }
  naturality d d' a := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun z =>
    (reindex_poleFace a z.1.1.down _
      ((mem_representableBoundaryPresheaf_iff _).1 z.1.2)).symm)

/-- **At the start it is the sphere of squared diameter two over the standard windows.** -/
theorem poleFace_zero (g : d.unop ⟶ poleCell c m)
    (h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) ≠ 0)
    (hI : IsOutside (fun _ => 2) fun i : Fin (c + 1 + (m + 1)) =>
      standardIntervals (poleCell c m i.castSucc).len l) :
    poleFace g (fun _ : Fin (l + 1) => 0) = (roundSimplex hI).reindex (poleSelect g) := by
  rw [poleFace_of_ne_zero g _ h]
  refine congrArg (LabelledSimplex.reindex (poleSelect g)) (roundSimplex_congr _ _
    (funext fun i => IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_)) fun s => ?_)
  all_goals simp [poleWindows, poleStage, poleDiameter, standardIntervals,
    Real.smoothTransition.zero] <;> ring

/-- **At the end it is the sphere of diameter one over windows around minus one and one.** -/
theorem poleFace_one (g : d.unop ⟶ poleCell c m)
    (h : ((g (Fin.last _)).toOrderHom (Fin.last _) : ℕ) ≠ 0)
    {J : ∀ i : Fin (c + 1 + (m + 1)), IntSimplex (poleCell c m i.castSucc).len l}
    (hJ : IsPlacedSphere J) (ha : ∀ i j s, (J i).a j s = 2 * ((j : ℕ) : ℝ) - 1 - 1 / 4)
    (hb : ∀ i j s, (J i).b j s = 2 * ((j : ℕ) : ℝ) - 1 + 1 / 4) :
    poleFace g (fun _ : Fin (l + 1) => 1) = (sphereSimplex J hJ).reindex (poleSelect g) := by
  have hs : ∀ s : ExtSimplex l, poleStage (fun _ => 1) s.1 = 1 := fun s => by
    simp [poleStage, s.2, Real.smoothTransition.one]
  have eI : (fun i : Fin (c + 1 + (m + 1)) =>
      poleWindows (poleCell c m i.castSucc).len (fun _ : Fin (l + 1) => (1 : ℝ))) = J :=
    funext fun i => IntSimplex.ext
      (funext₂ fun j s => by simp [poleWindows, hs, ha]; ring)
      (funext₂ fun j s => by simp [poleWindows, hs, hb]; ring)
  subst eI
  rw [poleFace_of_ne_zero g _ h, roundSimplex_eq_sphereSimplex _ hJ fun s => by
    simp [poleDiameter, hs]; norm_num]

end TangleGeneral.Values
