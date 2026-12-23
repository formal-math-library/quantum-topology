import Canon.TangleGeneral.Higher.Proofs.Birth.AlongCuts
import Canon.TangleGeneral.Higher.Proofs.Birth.LargeFlattening
import Canon.TangleGeneral.Higher.Proofs.Birth.RowGap

/-!
# The cuts before the axis through the contraction along it

A contracted point lies over the chord of the axis by the vector which its part across it has at
the shrunk point, and beyond the profile by the form there.  So let, in some chart of each whole
member, a point of the form in the window of the last time have small rows where the form is
critical after the axis, and small horizontal coordinates where its rows are in narrow intervals,
both smaller than the gaps of the chords from the intervals before it.  Then every value of a row
and those after it is taken over its intervals, and the other directions before the axis miss
theirs.

## Main definitions

* `TangleGeneral.Higher.IsAlongSteep`: the bounds in a chart of a member.
* `TangleGeneral.Higher.HasAlongMargins`: some chart of the member has them.

## Main results

* `TangleGeneral.Higher.IsBirthChart.exists_crossMap`: the vectors across the axis of two charts.
* `TangleGeneral.Higher.alongCuts_of_hasAlongMargins`: **the cuts.**
-/

open Set Filter Function HigherBord
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (axisCross axisCross_self axisCross_eq_self axisCross_apply)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

/-- The direction read by a coordinate before the axis or on it. -/
def rowOf (k : ℕ) (p : Fin (n + 1)) (i : Fin (n + 1)) (hi : i < p) : Fin (k + n) :=
  ⟨k + n + i - ((p : ℕ) + 1), by have := Fin.lt_def.1 hi; omega⟩

/-- **The bounds for the cuts before the axis** of a chart of a member over the span of the new
intervals along it: in the window of the last time the form bounds the rows where it is critical
after the axis and, where the rows are as narrow as their intervals, the other coordinates before
the axis, and the chords of the axis about the centre `c` keep these bounds from the intervals. -/
structure IsAlongSteep (p : Fin (n + 1)) (J : ∀ i, IntSimplex (K' i) l) (s : ExtSimplex l) (c : ℝ)
    (dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)))
    (φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) (W ρ : ℝ) (B : Fin (k + n) → ℝ) : Prop where
  /-- The profile is within the width of the window. -/
  window : ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
    F (Pi.single p X, pointParam) - W ≤ (J (Fin.last (k + n))).a 0 s ∧
      (J (Fin.last (k + n))).b (Fin.last _) s ≤ F (Pi.single p X, pointParam) + W
  /-- The intervals of the rows are narrow about the chords. -/
  narrow : ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i (hi : i < p), (p : ℕ) + 1 ≤ n + i →
      axisChord (axisCurve p φ pointParam) c t X (rowOf k p i hi) - ρ ≤
          (J (rowOf k p i hi).castSucc).a 0 s ∧
        (J (rowOf k p i hi).castSucc).b (Fin.last _) s ≤
          axisChord (axisCurve p φ pointParam) c t X (rowOf k p i hi) + ρ
  /-- The chords keep the bounds from the intervals. -/
  gap : ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : Fin (k + n), r.castSucc < axisDir k n → ∀ j,
      axisChord (axisCurve p φ pointParam) c t X r + B r < (J r.castSucc).a j s ∨
        (J r.castSucc).b j s + B r < axisChord (axisCurve p φ pointParam) c t X r
  /-- At scale `0` they keep them over the closed span. -/
  gap_zero : ∀ X ∈ Icc ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
    ∀ r : Fin (k + n), r.castSucc < axisDir k n → ∀ j,
      axisChord (axisCurve p φ pointParam) c 0 X r + B r < (J r.castSucc).a j s ∨
        (J r.castSucc).b j s + B r < axisChord (axisCurve p φ pointParam) c 0 X r
  /-- Where the form is critical after the axis the rows are small. -/
  rows : ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
    ∀ v : Fin (n + 1) → ℝ, v p = 0 → |axisForm p F (X, pointParam) v v| ≤ W →
      (∀ u : Fin (n + 1) → ℝ, (∀ i, i ≤ p → u i = 0) →
        fderiv ℝ (fderiv ℝ fun y ↦ F (y, pointParam)) (Pi.single p X) v u = 0) →
      ∀ i (hi : i < p), (p : ℕ) + 1 ≤ n + i → |v i| ≤ B (rowOf k p i hi)
  /-- Where the rows are narrow the other coordinates before the axis are small. -/
  unread : ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
    ∀ v : Fin (n + 1) → ℝ, v p = 0 → |axisForm p F (X, pointParam) v v| ≤ W →
      (∀ i < p, (p : ℕ) + 1 ≤ n + i → |v i| ≤ ρ) →
      ∀ r : Fin (k + n), r.castSucc < axisDir k n →
        ((r : ℕ) < k ∨ (r : ℕ) + ((p : ℕ) + 1) < k + n) →
        |fderiv ℝ (fun y ↦ φ (y, pointParam)) (Pi.single p X) v r.castSucc| ≤ B r

/-- **The member has the bounds**, in some chart of it, one of them for all rows and one for all
the other coordinates before the axis. -/
def HasAlongMargins (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (J : ∀ i, IntSimplex (K' i) l) (ζ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) : Prop :=
  ∃ dom φ F sh W ρ δ eps, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧ 0 < δ ∧
    IsAlongSteep p J s (ζ s.1) dom φ F W ρ fun r ↦ if IsNarrowRow k n p r.castSucc then δ else eps

namespace IsBirthChart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
include h

/-- A row moves with its coordinate on the vectors without component along the axis. -/
theorem fderiv_rowOf {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} (hx : (x, w) ∈ dom)
    {i : Fin (n + 1)} (hi : i < p) (hi' : (p : ℕ) + 1 ≤ n + i) {v : Fin (n + 1) → ℝ}
    (hv : v p = 0) : fderiv ℝ (fun y ↦ φ (y, w)) x v (rowOf k p i hi).castSucc = v i := by
  have hsl : Differentiable ℝ fun y : Fin (n + 1) → ℝ ↦ y i + sh (y p, w) i :=
    ((contDiff_apply ℝ ℝ i).add ((contDiff_apply ℝ ℝ i).comp (h.contDiff_shift.comp
      ((contDiff_apply ℝ ℝ p).prodMk contDiff_const)))).differentiable (n := ∞) (by simp)
  rw [h.fderiv_coord hx (rowOf k p i hi).castSucc (f := fun y ↦ y i + sh (y p, w) i)
    (fun y hy ↦ h.row_eq _ hy i hi.le hi')]
  refine (hsl x).hasFDerivAt.hasLineDerivAt v |>.unique ?_
  show HasDerivAt (fun t : ℝ ↦ (x + t • v) i + sh ((x + t • v) p, w) i) (v i) 0
  simp only [Pi.add_apply, Pi.smul_apply, hv, smul_eq_mul, mul_zero, add_zero]
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)).add_const
    (sh (x p, w) i)

/-- **The vectors across the axis of a chart of a part and of the whole member** correspond, with
the same velocities and forms. -/
theorem exists_crossMap (hn : 1 ≤ n) (hM : M ⊆ σ.M) {s : ExtSimplex l}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) {X : ℝ}
    (hx : (Pi.single p X, s.1) ∈ dom) :
    ∃ L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ), Injective L ∧ (∀ v, L v p = v p) ∧
      (∀ v, fderiv ℝ (fun y ↦ ψ (y, pointParam)) (Pi.single p X) (L v) =
        fderiv ℝ (fun y ↦ φ (y, s.1)) (Pi.single p X) v) ∧
      ∀ v w, fderiv ℝ (fderiv ℝ fun y ↦ F (y, s.1)) (Pi.single p X) v w =
        fderiv ℝ (fderiv ℝ fun y ↦ G (y, pointParam)) (Pi.single p X) (L v) (L w) := by
  have hC : ∀ y ∈ ({φ (Pi.single p X, s.1)} : Set (Fin (k + (n + 1)) → ℝ)),
      ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := by
    rintro _ rfl
    exact hM ((h.mem_iff _ s).2 ⟨_, hx, rfl⟩)
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, -, hCV, -, h₁, -, hF₁, -, hφ₁⟩ :=
    exists_isBirthChart_near σ isOpen_univ (W₀ := univ) (by simpa using g) isCompact_singleton
      (subset_univ _) hC
  have hmem : ((0 : Fin 0 → ℝ), φ (Pi.single p X, s.1), s) ∈
      σ.M ∩ {y | (y.2.1, y.2.2.1) ∈ V} := ⟨hC _ rfl, hCV _ rfl⟩
  obtain ⟨hx₁, -, -⟩ := h.axisRestriction_eq hn h₁ hM inter_subset_left hx hmem
  obtain ⟨χ, -, hχp, hχv, hχH⟩ := h.hessian_eq_transition hn h₁ hM inter_subset_left hx hmem
  have e : fderiv ℝ (fun y ↦ ψ (y, pointParam)) (Pi.single p X) =
      fderiv ℝ (fun y ↦ φ₁ (y, s.1)) (Pi.single p X) :=
    EventuallyEq.fderiv_eq ((h₁.eventually_mem hx₁).mono fun u hu ↦ (hφ₁ _ hu rfl).2.symm)
  refine ⟨fderiv ℝ χ (Pi.single p X), fun u v huv ↦ ?_, hχp, fun v ↦ by rw [e]; exact hχv v, ?_⟩
  · refine h.injective_fderiv _ hx ?_
    show fderiv ℝ (fun y ↦ φ (y, s.1)) _ u = fderiv ℝ (fun y ↦ φ (y, s.1)) _ v
    rw [← hχv, ← hχv, huv]
  · intro v w
    rw [hχH v w, show (fun y ↦ F₁ (y, s.1)) = fun y ↦ G (y, pointParam) from funext hF₁]

end IsBirthChart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {ζ T : (Fin (l + 1) → ℝ) → ℝ}

/-- **The cuts of the contracted sheets**, when the fold over the new span and window meets the new
intervals only inside those of the family and the members have the bounds. -/
theorem alongCuts_of_hasAlongMargins (hn : 1 ≤ n) (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T)
    (hT' : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hcentre : ∀ s : ExtSimplex l,
      ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
    (hJ : ∀ i, axisDir k n ≤ i → ∀ (j : Fin (K' i + 1)) (s : ExtSimplex l) (X : ℝ),
      ∀ y ∈ foldPoints σ (X, s),
        X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) →
        y (Fin.last (k + n)) ∈
          Ioo ((J (Fin.last (k + n))).a 0 s) ((J (Fin.last (k + n))).b (Fin.last _) s) →
        y i ∈ Icc ((J i).a j s) ((J i).b j s) →
        ∃ c, y i ∈ Icc ((σ.I i).a c s) ((σ.I i).b c s))
    (hmargins : ∀ s, HasAlongMargins p σ J ζ s) : AlongCuts p σ J ζ T := by
  refine alongCuts_of_rows hn hζ hT hJ fun M dom φ F sh h hM x s r j hr hx hbox hy ↦ ?_
  obtain ⟨D, ψ, G, sg, W, ρ, δ, eps, g, -, hb⟩ := hmargins s
  set B : Fin (k + n) → ℝ := fun r ↦ if IsNarrowRow k n p r.castSucc then δ else eps
  have hhold : HoldsAxis p dom s.1 (ζ s.1) (T s.1) (x p) := hx
  set X' := ζ s.1 + T s.1 • (x p - ζ s.1) with hX'
  set y := alongPoint p φ F (ζ s.1) (T s.1) (x, s.1) with hy'
  have hax : y (axisDir k n) = x p := h.alongPoint_axisDir hn (q := (x, s.1)) hhold
  have hX : x p ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) :=
    hax ▸ mem_Ioo.2 (hbox (axisDir k n))
  have hXs : X' ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) :=
    (convex_Ioo _ _).add_smul_sub_mem (hcentre s) hX (hT' s)
  have hax' : ∀ {Y : ℝ}, (Pi.single p Y, s.1) ∈ dom → (Pi.single p Y, pointParam) ∈ D ∧
      ψ (Pi.single p Y, pointParam) = φ (Pi.single p Y, s.1) :=
    fun hY ↦ g.axis_eq_member h hn hM hY
  have hchord : axisChord (axisCurve p ψ pointParam) (ζ s.1) (T s.1) (x p) =
      axisChord (axisCurve p φ s.1) (ζ s.1) (T s.1) (x p) := by
    refine axisChord_congr ?_ (congrArg (horizontal k n) (hax' hhold.shrunk).2)
    filter_upwards [(h.isOpen.preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ)
      p).prodMk (continuous_const (y := s.1)))).eventually_mem hhold.centre] with Y hY
    exact congrArg (horizontal k n) (hax' hY).2
  obtain ⟨L, hL, hLp, hLv, hLH⟩ := h.exists_crossMap hn hM g hhold.shrunk
  set v := axisCross p x with hv
  have hvp : v p = 0 := axisCross_self p x
  have hLvp : L v p = 0 := (hLp v).trans hvp
  -- the height beyond the profile is the form of the member
  have hG : G (Pi.single p (x p), pointParam) = F (Pi.single p (x p), s.1) := by
    obtain ⟨hX₀, he⟩ := hax' hhold.1
    rw [← g.last_eq _ hX₀, ← h.last_eq _ hhold.1, he]
  have hyv : y = Fin.snoc (axisChord (axisCurve p φ s.1) (ζ s.1) (T s.1) (x p) +
      fderiv ℝ (fun y ↦ horizontal k n (φ (y, s.1))) (Pi.single p X') v)
        (F (Pi.single p (x p), s.1) + axisForm p F (X', s.1) x x) := rfl
  have hlast : y (Fin.last (k + n)) =
      G (Pi.single p (x p), pointParam) + axisForm p G (X', pointParam) (L v) (L v) := by
    rw [hyv]
    simp [hG, axisForm, axisCross_eq_self p hLvp]
    exact hLH v v
  have hW : |axisForm p G (X', pointParam) (L v) (L v)| ≤ W := by
    obtain ⟨h₁, h₂⟩ := hbox (Fin.last (k + n))
    obtain ⟨w₁, w₂⟩ := hb.window _ hX
    dsimp only at h₁ h₂
    rw [hlast] at h₁ h₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the horizontal coordinates over the chord are those of the vector across the axis
  have hhor : ∀ a : Fin (k + n), y a.castSucc -
      axisChord (axisCurve p ψ pointParam) (ζ s.1) (T s.1) (x p) a =
        fderiv ℝ (fun y ↦ ψ (y, pointParam)) (Pi.single p X') (L v) a.castSucc := fun a ↦ by
    have hh : fderiv ℝ (fun y ↦ horizontal k n (φ (y, s.1))) (Pi.single p X') =
        (horizontal k n).comp (fderiv ℝ (fun y ↦ φ (y, s.1)) (Pi.single p X')) :=
      ((horizontal k n).hasFDerivAt.comp _
        ((h.contDiffAt_slice hhold.shrunk).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hchord, hLv, hyv, hh, Fin.snoc_castSucc]
    simp [horizontal, X']
  have hrow : ∀ i (hi : i < p), (p : ℕ) + 1 ≤ n + i →
      L v i = x i ∧ y (rowOf k p i hi).castSucc -
        axisChord (axisCurve p ψ pointParam) (ζ s.1) (T s.1) (x p) (rowOf k p i hi) = L v i :=
    fun i hi hi' ↦ by
      refine ⟨?_, by rw [hhor, g.fderiv_rowOf (hax' hhold.shrunk).1 hi hi' hLvp]⟩
      have e := congrFun (hLv v) (rowOf k p i hi).castSucc
      rw [g.fderiv_rowOf (hax' hhold.shrunk).1 hi hi' hLvp,
        h.fderiv_rowOf hhold.shrunk hi hi' hvp] at e
      simpa [v, axisCross_apply, hi.ne] using e
  have hra : (r : ℕ) < k + n - 1 := Fin.lt_def.1 hr
  obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 (show r ≠ Fin.last (k + n) from
    fun e ↦ by subst e; simp at hra; omega)
  -- no value in an interval where the chord keeps the bound
  have hfar : |y r.castSucc - axisChord (axisCurve p ψ pointParam) (ζ s.1) (T s.1) (x p) r| ≤ B r →
      False := fun hle ↦ by
    obtain ⟨h₁, h₂⟩ := hy
    obtain ⟨l₁, l₂⟩ := abs_le.1 hle
    rcases hb.gap _ hX _ (hT' s) r hr j with e | e <;> linarith
  simp only [Fin.val_castSucc] at hra
  by_cases hk : (r : ℕ) < k ∨ (r : ℕ) + ((p : ℕ) + 1) < k + n
  · refine (hfar ?_).elim
    rw [hhor]
    refine hb.unread _ hXs (L v) hLvp hW (fun i hi hi' ↦ ?_) _ hr hk
    obtain ⟨e₁, e₂⟩ := hrow i hi hi'
    obtain ⟨b₁, b₂⟩ := hbox (rowOf k p i hi).castSucc
    obtain ⟨n₁, n₂⟩ := hb.narrow _ hX _ (hT' s) i hi hi'
    dsimp only at b₁ b₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  push Not at hk
  obtain ⟨hk₁, hk₂⟩ := hk
  have hc := h.along hn hζ hT (M' := {z | ∃ u, (u, z.2.2.1) ∈ alongDom p dom ζ T ∧
    alongPoint p φ F (ζ z.2.2.1) (T z.2.2.1) (u, z.2.2.1) = z.2.1})
    fun _ _ ↦ Iff.rfl
  by_cases hfold : ∃ u : Fin (n + 1) → ℝ, (∀ i, i ≤ p → u i = 0) ∧
      fderiv ℝ (fun y ↦ contractHeight p F ζ (T s.1) (y, s.1)) x u ≠ 0
  · obtain ⟨u, hu, hne⟩ := hfold
    exact hc.surjective_of_fderiv_ne_zero (q := (x, s.1)) hx hu hne hk₁ hk₂
  push Not at hfold
  refine (hfar ?_).elim
  -- the row reads a coordinate before the axis
  let i : Fin (n + 1) := ⟨(r : ℕ) + ((p : ℕ) + 1) - (k + n), by omega⟩
  have hi : i < p := Fin.lt_def.2 (by simp only [i]; omega)
  have hi' : (p : ℕ) + 1 ≤ n + i := by simp only [i]; omega
  have hri : r = rowOf k p i hi := Fin.ext (by simp only [rowOf, i]; omega)
  rw [hri, (hrow i hi hi').2]
  refine hb.rows _ hXs (L v) hLvp hW (fun u hu ↦ ?_) i hi hi'
  obtain ⟨u₀, rfl⟩ := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hL u
  simp only [ContinuousLinearMap.coe_coe] at hu ⊢
  have hu₀p : u₀ p = 0 := (hLp u₀).symm.trans (hu p le_rfl)
  have hu₀ : ∀ a, a ≤ p → u₀ a = 0 := fun a ha ↦ by
    rcases ha.eq_or_lt with rfl | ha'
    · exact hu₀p
    rcases Nat.lt_or_ge (p : ℕ) n with hp | hp
    swap
    · -- with the axis last only the origin lies after it
      have hz : L u₀ = 0 := funext fun b ↦ hu b (Fin.le_def.2 (by omega))
      simp [show u₀ = 0 from hL (hz.trans (map_zero L).symm)]
    have haa : (p : ℕ) + 1 ≤ n + a := by omega
    have e := congrFun (hLv u₀) (rowOf k p a ha').castSucc
    rw [g.fderiv_rowOf (hax' hhold.shrunk).1 ha' haa (hu p le_rfl),
      h.fderiv_rowOf hhold.shrunk ha' haa hu₀p] at e
    exact e.symm.trans (hu a ha)
  rw [← hLH, hv]
  exact ((fderiv_contractHeight h.contDiff_height (T s.1) s.1 x hu₀p hu₀p).1).symm.trans
    (hfold u₀ hu₀)

end TangleGeneral.Higher
