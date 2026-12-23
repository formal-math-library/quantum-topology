import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.BallChart
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.Moves
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.PillowPoints
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.PillowValue
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Boxes

/-!
# Diagrams joined by split tangles straighten onto pillows in balls

Two diagrams on the two sides of the pillow, joined by a split tangle in the box of each band,
move edge by edge onto pillows in disjoint balls: the tangle is squeezed onto the middle of the
box, and then everything over the slab slides to the two ports. So the link is worth its trivial
circles.
-/

noncomputable section

open Set Function Bundle Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open GraphSplitting (squashTo contDiff_squashTo squashTo_eq_self abs_squashTo_lt deriv_squashTo_pos)
open LineKink (Space framed)
open Encircling (SplitTangle HoldsInBoxes inBox axisRadiusSq)

/-- The coordinates of a box along almost all of a slab, as wide as the pillow. -/
def slabCoord (width c : ℝ) (p : Space) : Space :=
  !₂[39 / 20 * squashTo 1 (1 / 300) (p 1), 19 / 10 * c / width * squashTo 1 (1 / 300) (p 2),
    c / (2 * width) + 19 / 10 * c / width * squashTo 1 (1 / 300) (p 0)]

/-- The coordinates along a slab are affine on the cube. -/
theorem slabCoord_of_mem (width c : ℝ) {p : Space} (hp : p ∈ modelBox) :
    slabCoord width c p = !₂[39 / 20 * p 1, 19 / 10 * c / width * p 2,
      c / (2 * width) + 19 / 10 * c / width * p 0] := by
  simp only [slabCoord, squashTo_eq_self (show (0 : ℝ) < 1 / 300 by norm_num) (hp _).le]

/-- The coordinates along a slab are smooth. -/
theorem contDiff_slabCoord (width c : ℝ) : ContDiff ℝ ∞ (slabCoord width c) := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : Space => squashTo 1 (1 / 300) (p j) := fun j =>
    contDiff_squashTo.comp (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact contDiff_const.mul (h 1)
  · exact contDiff_const.mul (h 2)
  · exact contDiff_const.add (contDiff_const.mul (h 0))

/-- The derivative of the coordinates along a slab. -/
theorem fderiv_slabCoord (width c : ℝ) (q v : Space) :
    fderiv ℝ (slabCoord width c) q v =
      !₂[39 / 20 * deriv (squashTo 1 (1 / 300)) (q 1) * v 1,
        19 / 10 * c / width * deriv (squashTo 1 (1 / 300)) (q 2) * v 2,
        19 / 10 * c / width * deriv (squashTo 1 (1 / 300)) (q 0) * v 0] := by
  refine (((contDiff_slabCoord width c).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt
    v).unique ?_
  have hd : ∀ j : Fin 3, HasDerivAt (fun h : ℝ => squashTo 1 (1 / 300) (q j + h * v j))
      (deriv (squashTo 1 (1 / 300)) (q j) * v j) 0 := fun j =>
    ((contDiff_squashTo.differentiable (by simp) (q j)).hasDerivAt).comp_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (q j)) (by simp)
  have e : (fun h : ℝ => slabCoord width c (q + h • v)) = fun h =>
      (39 / 20 * squashTo 1 (1 / 300) (q 1 + h * v 1)) • (!₂[1, 0, 0] : Space) +
        (19 / 10 * c / width * squashTo 1 (1 / 300) (q 2 + h * v 2)) • (!₂[0, 1, 0] : Space) +
        (c / (2 * width) + 19 / 10 * c / width * squashTo 1 (1 / 300) (q 0 + h * v 0)) •
          (!₂[0, 0, 1] : Space) := by
    funext h
    ext i
    fin_cases i <;> simp [slabCoord]
  show HasDerivAt (fun h : ℝ => slabCoord width c (q + h • v)) _ 0
  rw [e]
  refine (((((hd 1).const_mul _).smul_const (!₂[1, 0, 0] : Space)).add
    (((hd 2).const_mul _).smul_const (!₂[0, 1, 0] : Space))).add
    ((((hd 0).const_mul _).const_add _).smul_const (!₂[0, 0, 1] : Space))).congr_deriv ?_
  ext i
  fin_cases i <;> simp [mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A framed point of an open piece, seen in the manifold. -/
theorem framed_val {U : TopologicalSpace.Opens M} {φ : Space → U} (hφ : ContMDiff (𝓡 3) I ∞ φ)
    {ψ : Space → M} (h : Subtype.val ∘ φ = ψ) (q : Space × Space) :
    tangentMap I I (Subtype.val : U → M) (framed I φ q) = framed I ψ q := by
  rw [framed, framed, ← h, tangentMap_comp_at _
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (hφ.mdifferentiableAt (by simp))]

namespace GraphModel

variable (Γ : GraphModel o)

/-- The box along almost all of the slab of an edge. -/
def slabChart (c : ℝ) (e : Γ.Edge) : Space → M :=
  Γ.tube e ∘ slabCoord Γ.width c

variable {Γ} {c : ℝ}

/-- The box along a slab is a positive embedding that stays in the open slab. -/
theorem slabChart_spec (hc : Γ.IsNarrow c) (e : Γ.Edge) :
    IsPositiveEmbedding o (Γ.slabChart c e) ∧ (∀ p, slabCoord Γ.width c p ∈ openSlab) ∧
      ∃ φ : Space → Γ.regionOpens, IsPositiveEmbedding (o.restrict Γ.regionOpens) φ ∧
        Subtype.val ∘ φ = Γ.slabChart c e := by
  have hw := Γ.width_pos
  have hδ : (0 : ℝ) < 1 / 300 := by norm_num
  have hk : 0 < 19 / 10 * c / Γ.width := by have := hc.pos; positivity
  have hd := fun x => deriv_squashTo_pos (a := 1) hδ x
  have hφ : IsPositiveEmbedding o (Γ.slabChart c e) := by
    refine (Γ.isPositiveEmbedding_tube e).comp_of_det_pos (contDiff_slabCoord _ _)
      (fun p q h => ?_) fun q => ?_
    · have h0 := congrArg (fun r : Space => r 0) h
      have h1 := congrArg (fun r : Space => r 1) h
      have h2 := congrArg (fun r : Space => r 2) h
      simp only [slabCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, add_right_inj] at h0 h1 h2
      ext i
      fin_cases i
      exacts [GraphSplitting.squashTo_injective hδ (mul_left_cancel₀ hk.ne' h2),
        GraphSplitting.squashTo_injective hδ (mul_left_cancel₀ (by norm_num) h0),
        GraphSplitting.squashTo_injective hδ (mul_left_cancel₀ hk.ne' h1)]
    · rw [Matrix.det_fin_three]
      simp [Matrix.of_apply, fderiv_slabCoord]
      have h0 := hd (q 0); have h1 := hd (q 1); have h2 := hd (q 2); have := hc.pos
      simp at h0 h1 h2
      positivity
  have hin : ∀ p, slabCoord Γ.width c p ∈ openSlab := fun p => by
    have hb := fun x => abs_lt.1 ((abs_squashTo_lt zero_le_one hδ x).trans_le
      (show (1 : ℝ) + 3 * (1 / 300) ≤ 101 / 100 by norm_num))
    have h1 : 19 / 10 * c / Γ.width ≤ 19 / 40 := by
      rw [div_le_iff₀ hw]; linarith [hc.le_width]
    have h2 : c / (2 * Γ.width) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith [hc.le_width]
    have h3 : 0 ≤ c / (2 * Γ.width) := by have := hc.pos; positivity
    simp only [openSlab, mem_ofPred_eq, slabCoord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, abs_lt]
    have := hb (p 0); have := hb (p 1); have := hb (p 2)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hmem : ∀ p, Γ.slabChart c e p ∈ Γ.regionOpens := fun p =>
    .inr (mem_iUnion.2 ⟨e, _, hin p, rfl⟩)
  let φ : Space → Γ.regionOpens := fun p => ⟨_, hmem p⟩
  exact ⟨hφ, hin, φ, hφ.of_comp (f := Subtype.val) (φ := φ) (fun p =>
      (ContMDiffWithinAt.subtypeVal_comp_iff _ φ univ p).1 (hφ.2.1 p))
    contMDiff_subtype_val Subtype.val_injective (o.isOrientationPreserving_restrict _), rfl⟩

/-- A framed point of the cube, as a framed point of the slab. -/
theorem framed_slabChart {p : Space} (hp : p ∈ modelBox) (c : ℝ) (e : Γ.Edge) (v : Space) :
    framed I (Γ.slabChart c e) (p, v) = framed I (Γ.tube e)
      (!₂[39 / 20 * p 1, 19 / 10 * c / Γ.width * p 2,
        c / (2 * Γ.width) + 19 / 10 * c / Γ.width * p 0],
      !₂[39 / 20 * v 1, 19 / 10 * c / Γ.width * v 2, 19 / 10 * c / Γ.width * v 0]) := by
  rw [framed, slabChart, tangentMap_comp_at _
    ((Γ.isPositiveEmbedding_tube e).2.1.mdifferentiableAt (by simp))
    ((contDiff_slabCoord _ _).contMDiff.mdifferentiableAt (by simp))]
  refine congrArg (tangentMap (𝓡 3) I (Γ.tube e)) (TotalSpace.ext (slabCoord_of_mem _ _ hp)
    (heq_of_eq ?_))
  rw [tangentMap, mfderiv_eq_fderiv]
  show fderiv ℝ (slabCoord Γ.width c) p v = _
  rw [fderiv_slabCoord]
  have hδ : (0 : ℝ) < 1 / 300 := by norm_num
  have h1 : ∀ i, deriv (squashTo 1 (1 / 300)) (p i) = 1 := fun i => by
    have he : squashTo 1 (1 / 300) =ᶠ[𝓝 (p i)] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (hp i)] with y hy
      exact squashTo_eq_self hδ (le_of_lt hy)
    rw [he.deriv_eq, deriv_id]
  simp only [h1, mul_one]

variable (Γ) {a a' : Γ.Edge → ℕ}

/-- A framed point that is on a pillow, or over an edge not in `S` still is a point of a strand
beside the box of the band or of the tangle in it. -/
def IsPlaced (c : ℝ) (T : ∀ e, SplitTangle (rowPos (a e) (a' e))) (S : Finset Γ.Edge)
    (z : TangentBundle I M) : Prop :=
  Γ.IsPillowPoint c z ∨ ∃ e ∉ S, Γ.IsSlabPoint c e {t | |t| ≤ 3 / 2 ∧ 1 / 4 ≤ |t - 3 / 4|} z ∨
    z ∈ framed I (Γ.rowChart c (a e + a' e) e) '' inBox (T e).framedPoints

variable {Γ}

/-- A framed point in a chart of the manifold has one coordinate pair. -/
theorem eq_of_framed_eq {φ : Space → M} (hφ : IsPositiveEmbedding o φ) {q q' : Space × Space}
    (h : framed I φ q = framed I φ q') : q = q' := by
  obtain ⟨h1, h2⟩ := TotalSpace.mk.inj
    (injective_tangentMap hφ.1.injective (fun x => (hφ.bijective_mfderiv x).injective) h)
  exact Prod.ext h1 (eq_of_heq h2)

/-- The closed slabs of different edges are apart. -/
theorem eq_of_tube_eq {e e' : Γ.Edge} {p p' : Space} (hp : p ∈ closedSlab) (hp' : p' ∈ closedSlab)
    (h : Γ.tube e p = Γ.tube e' p') : e' = e ∧ p' = p := by
  obtain rfl : e' = e := by
    by_contra hne
    exact (Γ.disjoint_tube e e' (Ne.symm hne)).le_bot ⟨⟨p, hp, rfl⟩, p', hp', h.symm⟩
  exact ⟨rfl, ((Γ.isPositiveEmbedding_tube e').1.injective h).symm⟩

/-- A point of the section is in the closed slab, as far along it as that allows. -/
theorem mem_closedSlab_of_isOnSection (hc : Γ.IsNarrow c) {p w : Space}
    (h : IsOnSection Γ.width c p w) (h0 : |p 0| ≤ 2) : p ∈ closedSlab := by
  have hw := Γ.width_pos
  obtain ⟨b2, b1⟩ := h.abs_le hc.pos
  rw [abs_le] at b1 b2
  refine ⟨h0, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    refine le_of_mul_le_mul_left ?_ hw <;> linarith [hc.le_width, hc.pos]

/-- A framed point of the slab that is on a section is on that of this slab, as itself. -/
theorem IsSlabPoint.eq_of_framed_tube (hc : Γ.IsNarrow c) {e e' : Γ.Edge} {S : Set ℝ}
    (hS : S ⊆ {t | |t| ≤ 2}) {p w : Space} (hp : p ∈ closedSlab)
    (h : Γ.IsSlabPoint c e' S (framed I (Γ.tube e) (p, w))) :
    e' = e ∧ p 0 ∈ S ∧ IsOnSection Γ.width c p w := by
  obtain ⟨p', w', he, h0, hsec⟩ := h
  obtain ⟨rfl, rfl⟩ := eq_of_tube_eq hp (mem_closedSlab_of_isOnSection hc hsec (hS h0))
    (congrArg (·.proj) he)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (eq_of_framed_eq (Γ.isPositiveEmbedding_tube e') he)
  exact ⟨rfl, h0, hsec⟩

/-- The box of a band lies over the middle of the outer half of its slab. -/
theorem exists_rowChart_eq_tube (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) (n : ℕ) (e : Γ.Edge)
    {q : Space} (hq : q ∈ modelBox) :
    ∃ p ∈ closedSlab, Γ.rowChart c n e q = Γ.tube e p ∧ |p 0 - 3 / 4| < 1 / 4 := by
  obtain ⟨p', hp', hp'q⟩ := Γ.range_rowChart_subset hc.pos hcw n e ⟨q, rfl⟩
  obtain ⟨p, ⟨h0, -, -⟩, hpq⟩ := (Γ.rowChart_image_modelBox hc.pos (by linarith [hc.le_one])
    n e).subset (mem_image_of_mem _ hq)
  obtain rfl := (Γ.isPositiveEmbedding_tube e).1.injective (hp'q.trans hpq.symm)
  exact ⟨p', ⟨hp'.1.le, hp'.2.1.le, hp'.2.2.le⟩, hp'q.symm, h0⟩

variable {T : ∀ e, SplitTangle (rowPos (a e) (a' e))} {S : Finset Γ.Edge}

/-- In the box of a band only its tangle is placed. -/
theorem IsPlaced.mem_framedPoints (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {e : Γ.Edge}
    {q : Space × Space} (hq : q.1 ∈ modelBox)
    (h : Γ.IsPlaced c T S (framed I (Γ.rowChart c (a e + a' e) e) q)) :
    q ∈ (T e).framedPoints := by
  obtain ⟨p, hp, hpe, hp0⟩ := exists_rowChart_eq_tube hc hcw (a e + a' e) e hq
  rcases h with hpill | ⟨e', -, hsl | ⟨q', hq', hqe⟩⟩
  · have := hpill.lt_abs_fst hc hp hpe
    obtain ⟨l, u⟩ := abs_lt.1 hp0
    rw [abs_of_pos (by linarith)] at this
    linarith
  · obtain ⟨p', w, he, ⟨h0, h1⟩, hsec⟩ := hsl
    obtain ⟨-, rfl⟩ := eq_of_tube_eq hp
      (mem_closedSlab_of_isOnSection hc hsec (h0.trans (by norm_num)))
      (hpe.symm.trans (congrArg (·.proj) he))
    linarith
  · obtain ⟨p', hp', hpe', -⟩ := exists_rowChart_eq_tube hc hcw (a e' + a' e') e' hq'.2
    obtain ⟨rfl, -⟩ := eq_of_tube_eq hp hp'
      (hpe.symm.trans ((congrArg (·.proj) hqe).symm.trans hpe'))
    obtain rfl := eq_of_framed_eq
      (Γ.isPositiveEmbedding_rowChart hc.pos (by linarith [hc.le_one]) _ e') hqe
    exact hq'.1

/-- A point of the middle plane of a box near the row lies on the section. -/
theorem isSlabPoint_rowChart_middle (hc : Γ.IsNarrow c) (n : ℕ) (e : Γ.Edge) {u τ η : ℝ}
    (hu : |u| ≤ rowBound n) (hτ : |τ| < 1) (hη : η ≤ |τ| / 4) :
    Γ.IsSlabPoint c e {t | |t| ≤ 3 / 2 ∧ η ≤ |t - 3 / 4|}
      (framed I (Γ.rowChart c n e) (!₂[u, τ, 0], vertical)) := by
  have hw := Γ.width_pos
  have h256 : 0 < 1 - 256 * u ^ 2 := by
    nlinarith [sq_abs u, abs_nonneg u, (rowBound_mem n).2]
  have hp : (!₂[u, τ, 0] : Space) ∈ modelBox := fun i => by
    fin_cases i
    · simp; linarith [(rowBound_mem n).2]
    · simpa using hτ
    · simp
  obtain ⟨e1, e2⟩ := bandCoord_row (c := c) Γ.width hc.pos.ne' hu τ
  rw [Γ.framed_rowChart hp, e1, e2]
  refine ⟨_, _, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp
    obtain ⟨h1, h2⟩ := abs_lt.1 hτ
    rw [abs_le]; constructor <;> linarith
  · simp [abs_div]
    linarith
  · simp
  · simp
    rw [show Γ.width * (c / (2 * Γ.width) + 8 * c / Γ.width * u) - c / 2 = 8 * c * u by
        field_simp; ring,
      show Γ.width * (c * √(1 - 256 * u ^ 2) / Γ.width) = c * √(1 - 256 * u ^ 2) by field_simp,
      show 2 * (8 * c * u) / c = 16 * u by field_simp [hc.pos.ne']; ring,
      show c * √(1 - 256 * u ^ 2) / c = √(1 - 256 * u ^ 2) by field_simp [hc.pos.ne'],
      Real.sq_sqrt h256.le]
    ring
  · simp [hw.ne']
    have := hc.pos; have := Real.sqrt_pos.2 h256
    positivity

/-- The box along a slab holds every point of the section over the middle part. -/
theorem IsSlabPoint.mem_slabChart (hc : Γ.IsNarrow c) {e : Γ.Edge} {z : TangentBundle I M}
    (h : Γ.IsSlabPoint c e {t | |t| ≤ 3 / 2} z) : z.proj ∈ Γ.slabChart c e '' modelBox := by
  have hw := Γ.width_pos
  set k := 19 / 10 * c / Γ.width with hk
  have hk0 : 0 < k := by have := hc.pos; rw [hk]; positivity
  have hwk : Γ.width * k = 19 / 10 * c := by rw [hk]; field_simp
  obtain ⟨p, w, he, h0, hsec⟩ := h
  replace h0 : |p 0| ≤ 3 / 2 := h0
  obtain ⟨b2, b1⟩ := hsec.abs_le hc.pos
  set q : Space := !₂[(p 2 - c / (2 * Γ.width)) / k, p 0 / (39 / 20), p 1 / k]
  have hq : q ∈ modelBox := fun i => by
    fin_cases i <;> simp only [q] <;> simp [abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
    · refine lt_of_mul_lt_mul_left ?_ hw.le
      rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw, mul_sub,
        show Γ.width * (c / (2 * Γ.width)) = c / 2 by field_simp, hwk]
      linarith [hc.pos]
    · linarith
    · refine lt_of_mul_lt_mul_left ?_ hw.le
      rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw, hwk]
      linarith [hc.pos]
  refine ⟨q, hq, ?_⟩
  rw [slabChart, comp_apply, slabCoord_of_mem _ _ hq]
  refine Eq.trans ?_ (congrArg (·.proj) he).symm
  show Γ.tube e _ = Γ.tube e p
  congr 1
  ext i
  fin_cases i <;> simp [q, ← hk] <;> field_simp
  ring

open Classical in
/-- In the box along a slab, once its band is squeezed, every placed point is on the section and
off the middle of the band. -/
theorem isOnSection_of_mem_slabBox (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {e : Γ.Edge}
    {η : ℝ} (hη : η ≤ 1 / 4) {q : Space × Space} (hq : q.1 ∈ modelBox)
    (h : Γ.IsPlaced c T (insert e S) (framed I (Γ.slabChart c e) q) ∨
      Γ.IsSlabPoint c e {t | |t| ≤ 3 / 2 ∧ η ≤ |t - 3 / 4|} (framed I (Γ.slabChart c e) q)) :
    let k := 19 / 10 * c / Γ.width
    IsOnSection Γ.width c !₂[39 / 20 * q.1 1, k * q.1 2, c / (2 * Γ.width) + k * q.1 0]
        !₂[39 / 20 * q.2 1, k * q.2 2, k * q.2 0] ∧
      η ≤ |39 / 20 * q.1 1 - 3 / 4| := by
  intro k
  have hw := Γ.width_pos
  have hk0 : 0 < k := by have := hc.pos; positivity
  have hwk : Γ.width * k = 19 / 10 * c := by simp only [k]; field_simp
  set p : Space := !₂[39 / 20 * q.1 1, k * q.1 2, c / (2 * Γ.width) + k * q.1 0] with hpdef
  set w : Space := !₂[39 / 20 * q.2 1, k * q.2 2, k * q.2 0]
  have hp : p ∈ openSlab := by
    rw [hpdef, ← slabCoord_of_mem Γ.width c hq]
    exact (slabChart_spec hc e).2.1 q.1
  have hps : p ∈ closedSlab := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  rw [show framed I (Γ.slabChart c e) q = framed I (Γ.tube e) (p, w) from
    Γ.framed_slabChart hq c e q.2] at h
  have hp1 : Γ.width * |p 1| ≤ 2 * c := by
    simp [p, abs_mul, abs_of_pos hk0]
    rw [← mul_assoc, hwk]
    nlinarith [hq 2, hc.pos, abs_nonneg (q.1 2)]
  suffices key : IsOnSection Γ.width c p w ∧ η ≤ |p 0 - 3 / 4| by simpa [p] using key
  rcases h with (hpill | ⟨e', he', hsl | ⟨q', hq', hqe⟩⟩) | hsl
  · obtain ⟨h1, h2⟩ := hpill.isOnSection hc hp hp1
    refine ⟨h1, hη.trans (le_abs.2 ?_)⟩
    rcases lt_abs.1 h2 with h | h
    · left; linarith
    · right; linarith
  · obtain ⟨rfl, -⟩ := hsl.eq_of_framed_tube hc (fun t ht => ht.1.trans (by norm_num)) hps
    exact absurd (Finset.mem_insert_self _ _) he'
  · obtain ⟨p', hp', hpe', -⟩ := exists_rowChart_eq_tube hc hcw (a e' + a' e') e' hq'.2
    obtain ⟨rfl, -⟩ := eq_of_tube_eq hps hp' ((congrArg (·.proj) hqe).symm.trans hpe')
    exact absurd (Finset.mem_insert_self _ _) he'
  · obtain ⟨-, ⟨-, h1⟩, h2⟩ :=
      hsl.eq_of_framed_tube hc (fun t ht => ht.1.trans (by norm_num)) hps
    exact ⟨h2, h1⟩

variable [T2Space M]

open Classical in
/-- The tangle of one band is squeezed onto the middle of its box. -/
theorem exists_squeezed (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {e : Γ.Edge}
    (L : FramedLink I Γ.regionOpens)
    (hL : ∀ z ∈ L.support, Γ.IsPlaced c T S (tangentMap I I Subtype.val z)) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 4), ∃ L₁ : FramedLink I Γ.regionOpens, L.IsIsotopic L₁ ∧
      ∀ z ∈ L₁.support, Γ.IsPlaced c T (insert e S) (tangentMap I I Subtype.val z) ∨
        Γ.IsSlabPoint c e {t | |t| ≤ 3 / 2 ∧ η ≤ |t - 3 / 4|} (tangentMap I I Subtype.val z) := by
  set n := a e + a' e
  obtain ⟨φ, hφ, hφv⟩ := Γ.exists_rowChart_lift hc.pos hcw n e
  have hframe := fun q => framed_val (I := I) hφ.2.1 hφv q
  have hρ : 0 < rowBound n := by
    refine div_pos (Real.sqrt_pos.2 ?_) (by norm_num)
    have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  obtain ⟨η, hη, L₁, hiso, hL₁⟩ := Encircling.exists_squeezeTangle hφ L (T e)
    (ρ := rowBound n) ⟨hρ, by linarith [(rowBound_mem n).2]⟩ abs_rowPos_lt
    fun q hq hqL => IsPlaced.mem_framedPoints hc hcw hq (hframe q ▸ hL _ hqL)
  refine ⟨min (η / 4) (1 / 4), ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩, L₁, hiso,
    fun z hz => ?_⟩
  rcases hL₁ z hz with ⟨hzL, hzb⟩ | ⟨u, τ, hu, hτ, hτ1, rfl⟩
  · rcases hL z hzL with hp | ⟨e', he', hp⟩
    · exact .inl (.inl hp)
    rcases eq_or_ne e' e with rfl | hne
    · rcases hp with ⟨p, w, he, ⟨h0, h1⟩, hsec⟩ | ⟨q, hq, hqe⟩
      · exact .inr ⟨p, w, he, ⟨h0, (min_le_right _ _).trans h1⟩, hsec⟩
      · refine absurd ⟨q.1, hq.2, Subtype.ext ?_⟩ hzb
        rw [show (φ q.1 : M) = Γ.rowChart c n e' q.1 from congrFun hφv q.1]
        exact congrArg (·.proj) hqe
    · exact .inl (.inr ⟨e', by simp [hne, he'], hp⟩)
  · rw [hframe]
    exact .inr (isSlabPoint_rowChart_middle hc n e hu hτ1
      ((min_le_left _ _).trans (by linarith)))

open Classical in
/-- One edge is straightened. -/
theorem exists_isPlaced_insert (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width) {e : Γ.Edge}
    (L : FramedLink I Γ.regionOpens)
    (hL : ∀ z ∈ L.support, Γ.IsPlaced c T S (tangentMap I I Subtype.val z)) :
    ∃ L' : FramedLink I Γ.regionOpens, L.IsIsotopic L' ∧
      ∀ z ∈ L'.support, Γ.IsPlaced c T (insert e S) (tangentMap I I Subtype.val z) := by
  obtain ⟨η, ⟨hη, hη4⟩, L₁, hiso₁, hL₁⟩ := exists_squeezed hc hcw (e := e) L hL
  obtain ⟨-, -, ψ, hψ, hψv⟩ := slabChart_spec hc e
  have hframe := fun q => framed_val (I := I) hψ.2.1 hψv q
  have hw := Γ.width_pos
  set k := 19 / 10 * c / Γ.width with hk
  have hwk : Γ.width * k = 19 / 10 * c := by rw [hk]; field_simp
  have hQ := fun (q : Space × Space) (hq : q.1 ∈ modelBox) (hqL : framed I ψ q ∈ L₁.support) =>
    isOnSection_of_mem_slabBox (T := T) (S := S) hc hcw hη4 hq (hframe q ▸ hL₁ _ hqL)
  obtain ⟨L₂, hiso₂, hL₂⟩ := Encircling.exists_slideApart hψ L₁ (η := η / 2) (by linarith)
    fun q hq hqL => by
      obtain ⟨hsec, hgap⟩ := hQ q hq hqL
      obtain ⟨b2, b1⟩ := hsec.abs_le hc.pos
      simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_zero] at b1 b2
      rw [← mul_assoc, hwk] at b1
      rw [mul_add, ← mul_assoc, hwk, show Γ.width * (c / (2 * Γ.width)) = c / 2 by field_simp,
        add_sub_cancel_left] at b2
      have hk1 : 0 < 19 / 10 * c := by linarith [hc.pos]
      rw [abs_mul, abs_of_pos hk1] at b1 b2
      refine ⟨?_, by simpa using hsec.1, ?_⟩
      · have h0 : |q.1 0| ≤ 5 / 19 := le_of_mul_le_mul_left (by linarith) hk1
        have h2 : |q.1 2| ≤ 10 / 19 := le_of_mul_le_mul_left (by linarith) hk1
        have := pow_le_pow_left₀ (abs_nonneg _) h0 2
        have := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at *
        unfold axisRadiusSq
        linarith
      · rw [show 39 / 20 * q.1 1 - 3 / 4 = 39 / 20 * (q.1 1 - 5 / 13) by ring, abs_mul,
          abs_of_pos (show (0 : ℝ) < 39 / 20 by norm_num)] at hgap
        linarith
  refine ⟨L₂, Relation.EqvGen.trans _ _ _ hiso₁ hiso₂, fun z hz => ?_⟩
  rcases hL₂ z hz with ⟨hzL, hzb⟩ | ⟨q, τ, hq, hqL, hlo, hhi, rfl⟩
  · rcases hL₁ z hzL with h | ⟨p, w, he, h0, hsec⟩
    · exact h
    · exfalso
      obtain ⟨r, hr, hre⟩ := IsSlabPoint.mem_slabChart hc (e := e) ⟨p, w, he, h0.1, hsec⟩
      exact hzb ⟨r, hr, Subtype.ext ((congrFun hψv r).trans hre)⟩
  · refine .inl (IsSlabPoint.isPillowPoint (e := e) hc ?_)
    have hq' : (!₂[q.1 0, τ, q.1 2] : Space) ∈ modelBox := fun i => by
      fin_cases i
      exacts [hq 0, hhi, hq 2]
    rw [hframe, Γ.framed_slabChart hq' c e]
    obtain ⟨⟨s0, s1, s2⟩, -⟩ := hQ q hq hqL
    refine ⟨_, _, rfl, ?_, ?_⟩
    · show 23 / 20 ≤ |39 / 20 * τ| ∧ |39 / 20 * τ| < 2
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 39 / 20 by norm_num)]
      constructor <;> linarith
    · exact ⟨by simpa using s0, by simpa [← hk] using s1, by simpa [← hk] using s2⟩

/-- Two diagrams joined by split tangles are worth their trivial circles. -/
theorem mk_eq_pow_numComponents (hc : Γ.IsNarrow c) (hcw : 32 * c ≤ Γ.width)
    (D : Γ.Diagram a) (D' : Γ.Diagram a') {R : Type*} [CommRing R] (A : Rˣ)
    (T : ∀ e, SplitTangle (rowPos (a e) (a' e))) (L : FramedLink I Γ.regionOpens)
    (hL : HoldsInBoxes (fun e => Γ.rowChart c (a e + a' e) e) (Γ.outerSupport c D D')
      (fun e => (T e).framedPoints) (pieceLink L)) :
    SkeinModule.mk (o.restrict Γ.regionOpens) R A L =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ L.numComponents •
        SkeinModule.mk (o.restrict Γ.regionOpens) R A (.emptyLink I Γ.regionOpens) := by
  classical
  set v := tangentMap I I (Subtype.val : Γ.regionOpens → M)
  have hc8 : c ≤ 1 / 8 := by linarith [hc.le_one]
  have hw := Γ.width_pos
  -- at the start
  have hstart : ∀ z ∈ L.support, Γ.IsPlaced c T ∅ (v z) := by
    intro z hz
    have hs : (pieceLink L).support = v '' L.support := FramedLink.support_map _ _ _ _
    rcases hL.2.subset (hs ▸ mem_image_of_mem v hz) with ⟨hout, hboxes⟩ | hQ
    · have key : ∀ {b : Γ.Edge → ℕ} {ν : ℝ}, (ν = 1 ∨ ν = -1) → ∀ G : Γ.Diagram b,
          v z ∈ Γ.diagramSupport c ν 1 G → Γ.IsPlaced c T ∅ (v z) := by
        intro b ν hν G h
        rcases h with h | h
        · obtain ⟨x, t, ht, hx⟩ := mem_iUnion.1 h
          obtain ⟨p, w, he, hp0, hsec⟩ := hx ▸ isSlabPoint_strandPiece hc hν x ht
          refine .inr ⟨x.1.1, by simp, .inl ⟨p, w, he, ⟨abs_le.2 hp0, ?_⟩, hsec⟩⟩
          by_contra hlt
          obtain ⟨b2, b1⟩ := hsec.abs_le hc.pos
          refine hboxes x.1.1 ?_
          rw [Γ.rowChart_image_modelBox hc.pos hc8]
          refine ⟨p, ⟨not_le.1 hlt, ?_, ?_⟩, (congrArg (·.proj) he).symm⟩ <;>
            rw [lt_div_iff₀ hw]
          · rw [mul_comm, ← abs_of_pos hw, ← abs_mul]
            linarith [hc.pos]
          · rw [mul_comm, ← abs_of_pos hw, ← abs_mul, mul_sub, abs_of_pos hw,
              show Γ.width * (c / (2 * Γ.width)) = c / 2 by field_simp]
            linarith [hc.pos]
        · obtain ⟨y, t, ht, hy⟩ := mem_iUnion.1 h
          exact hy ▸ .inl (isPillowPoint_arcPiece hc hν G y ht)
      rcases hout with h | h
      exacts [key (.inr rfl) D h, key (.inl rfl) D' h]
    · obtain ⟨e, he⟩ := mem_iUnion.1 hQ
      exact .inr ⟨e, by simp, .inr he⟩
  have hall : ∀ S : Finset Γ.Edge, ∃ L' : FramedLink I Γ.regionOpens, L.IsIsotopic L' ∧
      ∀ z ∈ L'.support, Γ.IsPlaced c T S (v z) := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨L, Relation.EqvGen.refl L, hstart⟩
    | insert e S _ ih =>
      obtain ⟨L₁, h₁, h₁'⟩ := ih
      obtain ⟨L₂, h₂, h₂'⟩ := exists_isPlaced_insert hc hcw (e := e) L₁ h₁'
      exact ⟨L₂, Relation.EqvGen.trans _ _ _ h₁ h₂, h₂'⟩
  obtain ⟨L', hiso, hL'⟩ := hall Finset.univ
  rw [show SkeinModule.mk (o.restrict Γ.regionOpens) R A L =
      SkeinModule.mk (o.restrict Γ.regionOpens) R A L' from
    congrArg Submodule.Quotient.mk (congrArg (Finsupp.single · 1) (Quotient.sound hiso)),
    hiso.numComponents_eq]
  choose β hβ hβ1 hβ2 using fun u : Γ.Vertex => Γ.exists_ballChart u (z := pillowCentre c) (by
    linarith [norm_pillowCentre hc.pos.le, hc.le_one, hc.pos])
  refine mk_eq_pow_smul_empty_of_pillow hβ hc.pos (r := 29 / 10) ?_
    (θ := fun u => Γ.portDirection u) (areSeparated_portDirection hc) L' fun z hz => ?_
  · intro u u' hne
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    refine (Γ.disjoint_ball u u' hne).le_bot ⟨⟨q, ?_, (hβ1 u q hq).symm⟩, q', ?_, ?_⟩
    · exact mem_closedBall_zero_iff.2
        (norm_le_three_of_near hc.pos.le hc.le_one (mem_closedBall_iff_norm.1 hq))
    · exact mem_closedBall_zero_iff.2
        (norm_le_three_of_near hc.pos.le hc.le_one (mem_closedBall_iff_norm.1 hq'))
    · rw [← hβ1 u' q' hq', he]
  · rcases hL' z hz with ⟨u, q, w, he, hq, hon⟩ | ⟨e, he, -⟩
    · refine ⟨u, q, w, ?_, hq, hon⟩
      refine injective_tangentMap Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold _) ?_
      rw [hβ2 u q hq w]
      exact he
    · exact absurd (Finset.mem_univ e) he

end GraphModel

end Canon.Skein
