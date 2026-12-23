import Canon.TangleGeneral.Values.Proofs.Hemispheres.Hypersurface

/-!
# Tangles given by a height over the horizontal plane

In the coordinate plane of the last direction of space and the times, a function of all
coordinates but the last gives a family of tangles, its graph, as soon as over the interval of
each direction it moves along an earlier one.  The segment from the gradient of the equation of a
graph to the axis of space avoids zero, so the graphs are framed hypersurfaces.  The members of
the exchange are such graphs.

## Main definitions

* `TangleGeneral.Values.horizontalAxis`, `topAxis`: the axes of the plane.
* `TangleGeneral.Values.graphPoint`: the points of a graph.
* `TangleGeneral.Values.Hypersurface.ofHeight`: the hypersurface of a height.

## Main results

* `TangleGeneral.Values.Hypersurface.isZero_ofHeight_iff`: its points are those of the graph.
-/

open Set Function HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {j n l : ℕ}

/-- The directions of the plane but the last. -/
def horizontalAxis (j : ℕ) (a : Fin n) : Fin (j + 1 + n) := ⟨j + a, by omega⟩

/-- The last direction. -/
def topAxis (j n : ℕ) : Fin (j + 1 + n) := ⟨j + n, by omega⟩

/-- A direction is before the plane, horizontal in it, or the last. -/
theorem lt_or_exists_horizontalAxis (i : Fin (j + 1 + n)) :
    (i : ℕ) < j ∨ (∃ a, i = horizontalAxis j a) ∨ i = topAxis j n := by
  rcases lt_or_ge (i : ℕ) j with h | h
  · exact Or.inl h
  rcases lt_or_ge (i : ℕ) (j + n) with h' | h'
  · exact Or.inr (Or.inl ⟨⟨i - j, by omega⟩, Fin.ext (show (i : ℕ) = j + (i - j) by omega)⟩)
  · exact Or.inr (Or.inr (Fin.ext (show (i : ℕ) = j + n by omega)))

/-- The horizontal coordinates. -/
def horizontal (j n : ℕ) : (Fin (j + 1 + n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (horizontalAxis j a)

/-- The point of the plane with given horizontal coordinates and height. -/
def graphPoint (j : ℕ) (x : Fin n → ℝ) (y : ℝ) (i : Fin (j + 1 + n)) : ℝ :=
  if h : j ≤ (i : ℕ) ∧ (i : ℕ) < j + n then x ⟨i - j, by omega⟩
  else if (i : ℕ) < j then 0 else y

/-- Its horizontal coordinates. -/
@[simp]
theorem graphPoint_horizontalAxis (x : Fin n → ℝ) (y : ℝ) (a : Fin n) :
    graphPoint j x y (horizontalAxis j a) = x a := by
  simp [graphPoint, horizontalAxis]

/-- Its height. -/
@[simp]
theorem graphPoint_topAxis (x : Fin n → ℝ) (y : ℝ) : graphPoint j x y (topAxis j n) = y := by
  simp [graphPoint, topAxis]

/-- The point lies in the plane. -/
theorem graphPoint_of_lt (x : Fin n → ℝ) (y : ℝ) {i : Fin (j + 1 + n)} (hi : (i : ℕ) < j) :
    graphPoint j x y i = 0 := by
  simp [graphPoint, not_le.2 hi, hi]

variable {K K' : Fin (j + 1 + n) → ℕ} (f : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → ℝ)

/-- The equation of the graph of a height. -/
def heightEqn (x : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  x.1 (topAxis j n) - f (horizontal j n x.1, x.2)

/-- The derivative of a height along a horizontal axis. -/
def heightSlope (x : Fin n → ℝ) (s : Fin (l + 1) → ℝ) (a : Fin n) : ℝ :=
  fderiv ℝ f (x, s) (Pi.single a 1, 0)

variable {f}

/-- The gradient of the equation of a graph. -/
theorem gradient_heightEqn (hf : ContDiff ℝ ∞ f) (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l)
    (i : Fin (j + 1 + n)) :
    gradient (heightEqn f) q i = (if i = topAxis j n then 1 else 0) -
      fderiv ℝ f (horizontal j n q.1, q.2.1) (horizontal j n (Pi.single i 1), 0) := by
  have h : HasFDerivAt (heightEqn (j := j) f) _ (q.1, q.2.1) :=
    ((ContinuousLinearMap.proj (topAxis j n)).comp
      (ContinuousLinearMap.fst ℝ (Fin (j + 1 + n) → ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt.sub
        ((hf.differentiable (by simp) (horizontal j n q.1, q.2.1)).hasFDerivAt.comp (q.1, q.2.1)
          (((horizontal j n).hasFDerivAt.comp (q.1, q.2.1) hasFDerivAt_fst).prodMk
            hasFDerivAt_snd))
  rw [gradient, h.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- Along a horizontal axis it is the opposite of the slope. -/
theorem gradient_heightEqn_horizontalAxis (hf : ContDiff ℝ ∞ f)
    (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) (a : Fin n) :
    gradient (heightEqn f) q (horizontalAxis j a) =
      -heightSlope f (horizontal j n q.1) q.2.1 a := by
  have h₁ : horizontalAxis j a ≠ topAxis j n :=
    Fin.ne_of_val_ne (by simp [horizontalAxis, topAxis]; omega)
  have h₂ : horizontal j n (Pi.single (horizontalAxis j a) 1) = Pi.single a 1 := funext fun b => by
    simp [horizontal, Pi.single_apply, horizontalAxis, Fin.ext_iff]
  rw [gradient_heightEqn hf, if_neg h₁, h₂, zero_sub]
  rfl

/-- Along the last axis it is one. -/
theorem gradient_heightEqn_topAxis (hf : ContDiff ℝ ∞ f)
    (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) : gradient (heightEqn f) q (topAxis j n) = 1 := by
  have h : horizontal j n (Pi.single (topAxis j n) 1) = 0 := funext fun b => by
    simp [horizontal, horizontalAxis, topAxis, Fin.ext_iff, show (b : ℕ) ≠ n by omega]
  rw [gradient_heightEqn hf, if_pos rfl, h, show ((0 : Fin n → ℝ), (0 : Fin (l + 1) → ℝ)) = 0
    from rfl, map_zero, sub_zero]

variable (f) in
/-- The segment from the gradient of the equation of a graph to the axis of space. -/
def heightLine (p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval) :
    Fin (j + 1 + n) → ℝ :=
  (1 - (p.2 : ℝ)) • planeGradient (heightEqn f) p.1 +
    (p.2 : ℝ) • Pi.single (Fin.castAdd n (Fin.last j)) 1

/-- It does not vanish. -/
theorem heightLine_ne_zero (hf : ContDiff ℝ ∞ f)
    (p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval) : heightLine f p ≠ 0 := by
  intro h
  have h₁ := congrFun h (topAxis j n)
  have h₂ := congrFun h (Fin.castAdd n (Fin.last j))
  simp only [heightLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, planeGradient,
    Pi.single_eq_same] at h₁ h₂
  rcases eq_or_ne (topAxis j n) (Fin.castAdd n (Fin.last j)) with e | e
  · rw [← e, gradient_heightEqn_topAxis hf, if_pos (by simp [topAxis])] at h₂
    linarith
  · rw [gradient_heightEqn_topAxis hf, if_pos (by simp [topAxis]), Pi.single_eq_of_ne e] at h₁
    have ht : (p.2 : ℝ) = 1 := by linarith
    simp [ht] at h₂

namespace Hypersurface

/-- **The hypersurface of a height.** Over the interval of a direction the height must move along
an earlier horizontal axis. -/
def ofHeight (I : ∀ i, IntSimplex (K i) l) (f : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hcut : ∀ x (s : ExtSimplex l), (graphPoint j x (f (x, s.1)), s) ∈ boxFamily I →
      ∀ i t, (I i).a t s ≤ graphPoint j x (f (x, s.1)) i →
        graphPoint j x (f (x, s.1)) i ≤ (I i).b t s →
          ∃ a : Fin n, horizontalAxis j a < i ∧ heightSlope f x s.1 a ≠ 0) :
    Hypersurface j n l K where
  I := I
  eqn := heightEqn f
  contDiff_eqn := ((contDiff_apply ℝ ℝ (topAxis j n)).comp contDiff_fst).sub
    (hf.comp (((horizontal j n).contDiff.comp contDiff_fst).prodMk contDiff_snd))
  exists_gradient_ne_zero q _ := ⟨topAxis j n, by simp [topAxis],
    by rw [gradient_heightEqn_topAxis hf]; exact one_ne_zero⟩
  cut := fun ⟨q, s⟩ ⟨h₁, h₂, h₃⟩ i t ha hb => by
    have e : q = graphPoint j (horizontal j n q) (f (horizontal j n q, s.1)) := funext fun m => by
      rcases lt_or_exists_horizontalAxis m with h | ⟨a, rfl⟩ | rfl
      · rw [graphPoint_of_lt _ _ h]
        exact h₁ ⟨m, h⟩
      · rw [graphPoint_horizontalAxis]
        rfl
      · rw [graphPoint_topAxis]
        exact sub_eq_zero.1 h₂
    obtain ⟨a, hai, ha'⟩ := hcut (horizontal j n q) s (e ▸ h₃) i t (e ▸ ha) (e ▸ hb)
    refine ⟨_, by simp [horizontalAxis], hai, ?_⟩
    rw [gradient_heightEqn_horizontalAxis hf]
    exact neg_ne_zero.2 ha'
  line := heightLine f
  continuous_line := by
    have hd : Continuous fun z => fderiv ℝ (heightEqn (j := j) f) z :=
      ContDiff.continuous_fderiv (((contDiff_apply ℝ ℝ (topAxis j n)).comp contDiff_fst).sub
        (hf.comp (((horizontal j n).contDiff.comp contDiff_fst).prodMk contDiff_snd))) (by simp)
    have ht : Continuous fun p : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval =>
        (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine ((continuous_const.sub ht).smul
      (continuous_pi fun i => ?_)).add (ht.smul continuous_const)
    unfold planeGradient gradient
    split_ifs
    · exact (hd.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).clm_apply
          continuous_const
    · exact continuous_const
  line_fixed p a := by
    have h : fixedAxis (n := n) a ≠ Fin.castAdd n (Fin.last j) :=
      Fin.ne_of_val_ne (by simp; omega)
    simp [heightLine, planeGradient, h]
  line_ne_zero q _ t := heightLine_ne_zero hf _
  line_zero q _ i hi := by simp [heightLine, planeGradient, hi]
  line_one q _ := by simp [heightLine]

variable {I : ∀ i, IntSimplex (K i) l}

/-- The points of the hypersurface of a height are those of the graph in the boxes. -/
theorem isZero_ofHeight_iff {q : Fin (j + 1 + n) → ℝ} {s : ExtSimplex l} :
    IsZero I (heightEqn f) (q, s) ↔
      (q, s) ∈ boxFamily I ∧ q = graphPoint j (horizontal j n q) (f (horizontal j n q, s.1)) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₃, funext fun m => ?_⟩
    rcases lt_or_exists_horizontalAxis m with h | ⟨a, rfl⟩ | rfl
    · rw [graphPoint_of_lt _ _ h]
      exact h₁ ⟨m, h⟩
    · rw [graphPoint_horizontalAxis]
      rfl
    · rw [graphPoint_topAxis]
      exact sub_eq_zero.1 h₂
  · rintro ⟨h₃, e⟩
    refine ⟨fun a => ?_, sub_eq_zero.2 ?_, h₃⟩
    · exact (congrFun e _).trans (graphPoint_of_lt _ _ (by simp))
    · exact (congrFun e _).trans (graphPoint_topAxis _ _)

end Hypersurface

end TangleGeneral.Values
