/-
The convex pieces of the shadow of a diagram inside a loop.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopCells
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopStruts

/-!
# Pieces of a shadow inside a loop

The shadow of a diagram inside a loop consists of the cells of the region, in coordinates that
reverse the plane, and of one piece over each directed subsegment, made of wall and collar, in the
coordinates along the subsegment and upwards.  Pieces that meet along an edge of exactly two lie
on opposite sides of it: two walls as one subsegment starts where the other ends, a cell and a
wall as the subsegments on the border run with the region on the left.

* `HandleCalculus.Shadow.IsLoopDiagram.exists_loopPieces`: the pieces.
-/

noncomputable section

open Set Filter Topology
open Canon (IsPiecewiseAffineOn)
open Canon.Link (planeCross)
open Geometry.SimplicialComplex (IsCompactPolyhedron)

namespace HandleCalculus.Shadow

/-- The size of the height along a subsegment on which it does not change its sign. -/
def strutDepth (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) (s : ℝ) : ℝ :=
  |w.1.2| + s * (|w.2.2| - |w.1.2|)

/-- The sign of the height along such a subsegment. -/
def strutSign (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) : ℝ :=
  if 0 ≤ w.1.2 + w.2.2 then 1 else -1

/-- The coordinates of the wall and collar over a subsegment. -/
def strutDomain (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ -strutDepth w z.1 ≤ z.2 ∧ z.2 ≤ 1}

/-- The chart of the wall and collar over a subsegment. -/
def strutChart (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) (z : ℝ × ℝ) : Fin 4 → ℝ :=
  ![w.1.1.1 + z.1 * (w.2.1.1 - w.1.1.1), w.1.1.2 + z.1 * (w.2.1.2 - w.1.1.2),
    strutSign w * (strutDepth w z.1 + min z.2 0), max z.2 0]

/-- The chart of the plane that reverses it. -/
def plateChart (z : ℝ × ℝ) : Fin 4 → ℝ := ![z.2, z.1, 0, 0]

variable {w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} {u z : ℝ × ℝ}

theorem planePos_strutChart (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) (z : ℝ × ℝ) :
    planePos (strutChart w z) = (w.1 + z.1 • (w.2 - w.1)).1 := by
  simp [planePos, strutChart]
  refine Prod.ext ?_ ?_ <;> simp

@[simp] theorem planePos_plateChart (z : ℝ × ℝ) : planePos (plateChart z) = z.swap := rfl

theorem strutSign_cases (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :
    strutSign w = 1 ∨ strutSign w = -1 := by
  unfold strutSign
  split <;> simp

theorem strutSign_ne_zero (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) : strutSign w ≠ 0 := by
  rcases strutSign_cases w with h | h <;> simp [h]

/-- Sign and size give the height. -/
theorem strutSign_mul_depth (hw : 0 ≤ w.1.2 * w.2.2) (s : ℝ) :
    strutSign w * strutDepth w s = (w.1 + s • (w.2 - w.1)).2 := by
  have hab : (0 ≤ w.1.2 ∧ 0 ≤ w.2.2) ∨ (w.1.2 ≤ 0 ∧ w.2.2 ≤ 0) := mul_nonneg_iff.1 hw
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
  unfold strutSign strutDepth
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [if_pos (add_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb]
    ring
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    split
    · rw [show w.1.2 = 0 by linarith, show w.2.2 = 0 by linarith]
      ring
    · ring

/-- The size is not negative. -/
theorem strutDepth_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ strutDepth w s := by
  unfold strutDepth
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (abs_nonneg w.1.2),
    mul_nonneg hs.1 (abs_nonneg w.2.2)]

/-- A point at the foot of a wall. -/
theorem strutChart_foot (hz : strutChart w z 2 = 0) (hz' : strutChart w z 3 = 0) :
    z.2 = -strutDepth w z.1 := by
  simp [strutChart, strutSign_ne_zero] at hz hz'
  linarith [min_eq_left hz']

/-- The chart is injective. -/
theorem injective_strutChart (hw : w.1.1 ≠ w.2.1) : Function.Injective (strutChart w) := by
  intro z z' e
  have h1 : z.1 = z'.1 := by
    have := congrArg planePos e
    simp only [planePos_strutChart, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, add_right_inj]
      at this
    exact smul_left_injective ℝ (sub_ne_zero.2 hw.symm) this
  have h2 := congrFun e 2
  have h3 := congrFun e 3
  simp [strutChart, h1, strutSign_ne_zero] at h2 h3
  exact Prod.ext h1 (by linarith [min_add_max z.2 0, min_add_max z'.2 0])

/-- The chart goes onto the piece over the subsegment. -/
theorem image_strutChart (hw : 0 ≤ w.1.2 * w.2.2) :
    strutChart w '' strutDomain w = pieceOver (segment ℝ w.1 w.2) 1 := by
  have hsgn := strutSign_cases w
  ext y
  constructor
  · rintro ⟨z, ⟨hz0, hz1, hz2, hz3⟩, rfl⟩
    have hh := strutSign_mul_depth hw z.1
    refine ⟨strutSign w * strutDepth w z.1, ?_, ?_⟩
    · rw [hh, planePos_strutChart, segment_eq_image']
      exact ⟨z.1, ⟨hz0, hz1⟩, rfl⟩
    · rcases le_total z.2 0 with hn | hp
      · refine Or.inl ⟨by simp [strutChart, hn], ?_⟩
        simp only [strutChart, min_eq_left hn, Matrix.cons_val, IsBetweenZero]
        rcases hsgn with e | e <;> rw [e] <;> [left; right] <;> constructor <;> linarith
      · exact Or.inr ⟨by simp [strutChart, hp], by simp [strutChart],
          by simp [strutChart, hp, hz3]⟩
  · rintro ⟨h, hh, hy⟩
    rw [segment_eq_image'] at hh
    obtain ⟨s, hs, hsy⟩ := hh
    have e1 : (w.1 + s • (w.2 - w.1)).1 = planePos y := congrArg Prod.fst hsy
    have e2 : strutSign w * strutDepth w s = h :=
      (strutSign_mul_depth hw s).trans (congrArg Prod.snd hsy)
    have hd := strutDepth_nonneg (w := w) hs
    have hcoord : ∀ z : ℝ, -strutDepth w s ≤ z → z ≤ 1 →
        y 2 = strutSign w * (strutDepth w s + min z 0) → y 3 = max z 0 →
          y ∈ strutChart w '' strutDomain w := by
      refine fun z h1 h2 h3 h4 => ⟨(s, z), ⟨hs.1, hs.2, h1, h2⟩, ?_⟩
      have a := congrArg Prod.fst e1
      have b := congrArg Prod.snd e1
      simp [planePos] at a b
      ext i
      fin_cases i <;> simp [strutChart, a, b, h3, h4]
    rcases hy with ⟨h3, hb⟩ | ⟨h2, h3, h3'⟩
    · have hle : strutSign w * y 2 ≤ strutDepth w s ∧ 0 ≤ strutSign w * y 2 := by
        rcases hsgn with e | e <;> rw [e] at e2 ⊢ <;>
          rcases hb with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
      have hmin : min (strutSign w * y 2 - strutDepth w s) 0 = strutSign w * y 2 - strutDepth w s :=
        min_eq_left (by linarith)
      refine hcoord (strutSign w * y 2 - strutDepth w s) (by linarith) (by linarith) ?_
        (h3.trans (max_eq_right (by linarith)).symm)
      rw [hmin]
      rcases hsgn with e | e <;> rw [e] <;> ring
    · refine hcoord (y 3) (by linarith) h3' ?_ (max_eq_left h3).symm
      rw [min_eq_right h3, add_zero, e2, h2]

/-- The coordinates of a wall and collar make a compact convex set with interior. -/
theorem strutDomain_properties (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :
    IsCompactPolyhedron (strutDomain w) ∧ Convex ℝ (strutDomain w) ∧
      (interior (strutDomain w)).Nonempty := by
  classical
  let F := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let G := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let K := ContinuousAffineMap.const ℝ (ℝ × ℝ) (Q := ℝ)
  have hset : strutDomain w = Canon.halfSpaceInter {F, K 1 - F,
      G + K |w.1.2| + (|w.2.2| - |w.1.2|) • F, K 1 - G} := by
    ext z
    simp [strutDomain, strutDepth, Canon.halfSpaceInter, F, G, K]
    intros
    constructor <;> intro <;> linarith
  have hb : Bornology.IsBounded (strutDomain w) := by
    refine (Metric.isBounded_Icc ((0 : ℝ), -(|w.1.2| + |w.2.2|)) (1, 1)).subset ?_
    rintro z ⟨h0, h1, h2, h3⟩
    refine ⟨⟨h0, ?_⟩, h1, h3⟩
    simp only [strutDepth] at h2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (abs_nonneg w.2.2), mul_nonneg h0 (abs_nonneg w.1.2)]
  refine ⟨hset ▸ Canon.GluingSpines.isCompactPolyhedron_halfSpaceInter _ (hset ▸ hb),
    hset ▸ Canon.convex_halfSpaceInter _, (1 / 2, 1 / 2), mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)) (Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num))] with z ⟨h1, h2⟩
  have := strutDepth_nonneg (w := w) (s := z.1) ⟨h1.1.le, h1.2.le⟩
  exact ⟨h1.1.le, h1.2.le, by linarith [h2.1], h2.2.le⟩

/-- Inside its coordinates a wall and collar lies over the open subsegment, off the plane. -/
theorem mem_interior_strutDomain (hz : z ∈ interior (strutDomain w)) :
    z.1 ∈ Ioo (0 : ℝ) 1 ∧ -strutDepth w z.1 < z.2 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have hmem : ∀ d : ℝ × ℝ, ‖d‖ < ε → z + d ∈ strutDomain w := fun d hd =>
    hb (by simpa [dist_eq_norm] using hd)
  have h1 := hmem (ε / 2, 0) (by simp [Prod.norm_def, hε, abs_of_pos hε])
  have h2 := hmem (-(ε / 2), 0) (by simp [Prod.norm_def, hε, abs_of_pos hε])
  have h3 := hmem (0, -(ε / 2)) (by simp [Prod.norm_def, hε, abs_of_pos hε])
  simp only [strutDomain, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero] at h1 h2 h3
  exact ⟨⟨by linarith [h2.1], by linarith [h1.2.1]⟩, by linarith [h3.2.2.1]⟩

/-- The chart is piecewise affine. -/
theorem isPiecewiseAffineOn_strutChart (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) (s : Set (ℝ × ℝ)) :
    IsPiecewiseAffineOn (strutChart w) s := by
  have hline : ∀ a b : ℝ, IsPiecewiseAffineOn (fun z : ℝ × ℝ => a + z.1 * b) s := fun a b => by
    simpa [mul_comm b] using Canon.Ends.isPiecewiseAffineOn_add
      (Canon.Ends.isPiecewiseAffineOn_const a s) (Canon.Ends.isPiecewiseAffineOn_const_mul b
        (isPiecewiseAffineOn_fst (s := s)))
  refine Canon.isPiecewiseAffineOn_pi fun i => ?_
  fin_cases i
  · exact hline _ _
  · exact hline _ _
  · exact Canon.Ends.isPiecewiseAffineOn_const_mul _ (Canon.Ends.isPiecewiseAffineOn_add (hline _ _)
      (isPiecewiseAffineOn_snd.min (Canon.Ends.isPiecewiseAffineOn_const 0 _)))
  · exact isPiecewiseAffineOn_snd.max (Canon.Ends.isPiecewiseAffineOn_const 0 _)

/-- The chart of the plane is piecewise affine. -/
theorem isPiecewiseAffineOn_plateChart (s : Set (ℝ × ℝ)) : IsPiecewiseAffineOn plateChart s := by
  refine Canon.isPiecewiseAffineOn_pi fun i => ?_
  fin_cases i
  · exact isPiecewiseAffineOn_snd
  · exact isPiecewiseAffineOn_fst
  · exact Canon.Ends.isPiecewiseAffineOn_const 0 _
  · exact Canon.Ends.isPiecewiseAffineOn_const 0 _

/-- The crossing of the loop is one point. -/
theorem IsLoopShape.crossing_subsingleton {c : Fin 7 → ℝ × ℝ} (hc : IsLoopShape c) :
    {q | loopSide c 3 q = 0 ∧ loopSide c 4 q = 0}.Subsingleton := by
  have h1 := hc.inner 4 (by decide)
  have h2 := hc.corner.2.2.1
  have e3 := (loopSide_eq c).2.2.2.1
  rintro q ⟨q3, q4⟩ q' ⟨q3', q4'⟩
  have hne : c 1 ≠ c 2 := hc.corner_ne (k := 1) (by decide)
  obtain ⟨t, rfl⟩ := exists_param hne (e3 ▸ q3 : leftOf (c 1) (c 2) q = 0)
  obtain ⟨t', rfl⟩ := exists_param hne (e3 ▸ q3' : leftOf (c 1) (c 2) q' = 0)
  rw [apply_add_smul] at q4 q4'
  rw [mul_right_cancel₀ (sub_ne_zero.2 (h2.trans h1).ne')
    (show t * (loopSide c 4 (c 1) - loopSide c 4 (c 2)) =
      t' * (loopSide c 4 (c 1) - loopSide c 4 (c 2)) by linear_combination q4' - q4)]

variable {σ ρ : ℝ} {c : Fin 7 → ℝ × ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)}
  {g : ℝ × ℝ → ℝ} {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))}
  {W : Finset (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ))} {w' : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)}
  {v u' v' z' : ℝ × ℝ} {J : Set (Fin 4 → ℝ)}

/-- Two walls that share an edge of their own lie on opposite sides of it. -/
theorem IsStrutFamily.opposite_struts (hW : IsStrutFamily S g 𝒜 W) (hg : Continuous g)
    (h : IsLoopDiagram σ ρ c S) (h𝒜 : IsFlow (highGraph S g) ∅ 0 𝒜) (hw : w ∈ W) (hw' : w' ∈ W)
    (hne : w ≠ w') (hu : u ∈ strutDomain w) (hv : v ∈ strutDomain w) (hu' : u' ∈ strutDomain w')
    (hv' : v' ∈ strutDomain w') (heu : strutChart w u = strutChart w' u')
    (hev : strutChart w v = strutChart w' v') (hJ : J.Infinite)
    (hJw : J ⊆ pieceOver (segment ℝ w.1 w.2) 1) (hJw' : J ⊆ pieceOver (segment ℝ w'.1 w'.2) 1)
    (honly : ∀ x ∈ W, x ≠ w → x ≠ w' → Disjoint J (pieceOver (segment ℝ x.1 x.2) 1))
    (hz : z ∈ strutDomain w) (hz' : z' ∈ strutDomain w') :
    planeCross (v - u) (z - u) * planeCross (v' - u') (z' - u') ≤ 0 := by
  have hpos : ∀ y x, y ∈ pieceOver (segment ℝ (x : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)).1 x.2) 1 →
      planePos y ∈ segment ℝ x.1.1 x.2.1 := fun y x ⟨k, hk, _⟩ =>
    image_fst_segment x.1 x.2 ▸ mem_image_of_mem Prod.fst hk
  -- a point of `J` off the plane
  obtain ⟨y, hyJ, hy⟩ : ∃ y ∈ J, ¬ (y 2 = 0 ∧ y 3 = 0) := by
    by_contra! hall
    refine hJ (Set.Subsingleton.finite fun y hy y' hy' => ?_)
    obtain ⟨k, hk, -⟩ := hJw hy
    obtain ⟨k', hk', -⟩ := hJw hy'
    have e := congrArg Prod.fst (hW.eq_of_fst_mem hw hw' hne hk hk' (hpos y w' (hJw' hy))
      (hpos y' w' (hJw' hy')))
    ext i
    fin_cases i
    exacts [congrArg Prod.fst e, congrArg Prod.snd e, (hall y hy).1.trans (hall y' hy').1.symm,
      (hall y hy).2.trans (hall y' hy').2.symm]
  obtain ⟨k, hk, hky⟩ := hJw hyJ
  obtain ⟨k', hk', hky'⟩ := hJw' hyJ
  obtain ⟨hend, hcase⟩ := hW.meet w hw w' hw' hne _ hk _ hk' rfl
  obtain ⟨hend', -⟩ := hW.meet w' hw' w hw hne.symm _ hk' _ hk rfl
  have hkk : k = k' := by
    refine congrArg Prod.snd (hcase.resolve_right fun hlt => ?_)
    simp only at hlt
    rcases mul_neg_iff.1 hlt with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases hky with ⟨h3, ⟨p1, p2⟩ | ⟨p1, p2⟩⟩ | ⟨p1, p2, -⟩ <;>
      rcases hky' with ⟨h3', ⟨r1, r2⟩ | ⟨r1, r2⟩⟩ | ⟨r1, r2, -⟩ <;>
      first
        | linarith
        | exact hy ⟨by linarith, h3⟩
  subst hkk
  set p : (ℝ × ℝ) × ℝ := (planePos y, k)
  have hstart := hW.start_iff hg h h𝒜 hw hw' hne hend hend' fun x hx hpx => by
    by_contra! hx'
    exact Set.disjoint_left.1 (honly x hx hx'.1 hx'.2) hyJ ⟨k, mem_segment_of_end hpx, hky⟩
  obtain ⟨t, ht, htp⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ w.1 + t • (w.2 - w.1) = p := by
    rcases hend with e | e
    exacts [⟨0, Or.inl rfl, by simp [e]⟩, ⟨1, Or.inr rfl, by simp [e]⟩]
  obtain ⟨t', ht', htp'⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ w'.1 + t • (w'.2 - w'.1) = p := by
    rcases hend' with e | e
    exacts [⟨0, Or.inl rfl, by simp [e]⟩, ⟨1, Or.inr rfl, by simp [e]⟩]
  -- both given points lie over `p`
  have hparam : ∀ a ∈ strutDomain w, ∀ a' ∈ strutDomain w', strutChart w a = strutChart w' a' →
      a.1 = t ∧ a'.1 = t' ∧ a.2 = a'.2 := by
    intro a ha a' ha' e
    have hq : ∀ x, ∀ b ∈ strutDomain x,
        (x : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)).1 + b.1 • (x.2 - x.1) ∈ segment ℝ x.1 x.2 :=
      fun x b hb => by rw [segment_eq_image']; exact ⟨b.1, ⟨hb.1, hb.2.1⟩, rfl⟩
    have e0 : (w.1 + a.1 • (w.2 - w.1)).1 = (w'.1 + a'.1 • (w'.2 - w'.1)).1 := by
      rw [← planePos_strutChart, ← planePos_strutChart, e]
    have hwp := hW.eq_of_fst_mem hw hw' hne (hq w a ha) hk
      (by rw [e0, ← image_fst_segment]; exact mem_image_of_mem _ (hq w' a' ha'))
      (hpos y w' (hJw' hyJ))
    have hcancel : ∀ x ∈ W, ∀ r r' : ℝ,
        (x.1 + r • (x.2 - x.1)).1 = (x.1 + r' • (x.2 - x.1)).1 → r = r' := fun x hx r r' er => by
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, add_right_inj] at er
      exact smul_left_injective ℝ (sub_ne_zero.2 (hW.fst_ne x hx).symm) er
    obtain rfl := hcancel w hw a.1 t (by rw [htp]; exact congrArg Prod.fst hwp)
    obtain rfl := hcancel w' hw' a'.1 t' (by rw [htp', ← e0]; exact congrArg Prod.fst hwp)
    refine ⟨rfl, rfl, ?_⟩
    have d := strutSign_mul_depth (hW.heights w hw).1 a.1
    have d' := strutSign_mul_depth (hW.heights w' hw').1 a'.1
    rw [htp] at d
    rw [htp'] at d'
    have c3 : max a.2 0 = max a'.2 0 := congrFun e 3
    have c2 : strutSign w * (strutDepth w a.1 + min a.2 0) =
        strutSign w' * (strutDepth w' a'.1 + min a'.2 0) := congrFun e 2
    have hmin : min a.2 0 = min a'.2 0 := by
      by_cases h0 : p.2 = 0
      · have d0 : strutDepth w a.1 = 0 := by
          simpa [h0, strutSign_ne_zero] using d
        have d0' : strutDepth w' a'.1 = 0 := by
          simpa [h0, strutSign_ne_zero] using d'
        rw [min_eq_right (by linarith [ha.2.2.1]), min_eq_right (by linarith [ha'.2.2.1])]
      · have hd := strutDepth_nonneg (w := w) (s := a.1) ⟨ha.1, ha.2.1⟩
        have hd' := strutDepth_nonneg (w := w') (s := a'.1) ⟨ha'.1, ha'.2.1⟩
        rcases strutSign_cases w with s1 | s1 <;> rcases strutSign_cases w' with s2 | s2 <;>
          rw [s1] at d c2 <;> rw [s2] at d' c2 <;>
          first
            | linarith
            | exact absurd (by linarith) h0
    linarith [min_add_max a.2 0, min_add_max a'.2 0]
  obtain ⟨u1, u1', u2⟩ := hparam u hu u' hu' heu
  obtain ⟨v1, v1', v2⟩ := hparam v hv v' hv' hev
  have key : planeCross (v - u) (z - u) * planeCross (v' - u') (z' - u') =
      (v.2 - u.2) ^ 2 * ((z.1 - t) * (z'.1 - t')) := by
    simp [planeCross, u1, u1', v1, v1', ← u2, ← v2]
    ring
  rw [key]
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
  have hw12 : w.1 ≠ w.2 := fun e => hW.fst_ne w hw (congrArg Prod.fst e)
  have hw12' : w'.1 ≠ w'.2 := fun e => hW.fst_ne w' hw' (congrArg Prod.fst e)
  rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
    simp only [zero_smul, one_smul, add_zero, add_sub_cancel] at htp htp'
  · exact absurd (htp'.trans (hstart.1 htp.symm)) hw12'
  · nlinarith [mul_nonneg hz.1 (sub_nonneg.2 hz'.2.1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hz.2.1) hz'.1]
  · exact absurd ((hstart.2 htp'.symm).symm.trans htp.symm) hw12

/-- A cell and a wall that share an edge of their own lie on opposite sides of it. -/
theorem IsStrutFamily.opposite_cell (hW : IsStrutFamily S g 𝒜 W) (h : IsLoopDiagram σ ρ c S)
    (hdir : ∀ k : Fin 6, k ≠ 0 → ∀ e ∈ S,
      segment ℝ e.1.1.1 e.1.2.1 ⊆ segment ℝ (c k.castSucc) (c k.succ) →
      ∀ a ∈ 𝒜, ∀ p ∈ liftedEdge e, ∀ p' ∈ liftedEdge e, graphPoint g p ∈ a.1 →
        graphPoint g p' ∈ a.1 → ∀ t : ℝ, 0 < t → p'.1 = p.1 + t • (c k.succ - c k.castSucc) →
          a.2 (graphPoint g p) < a.2 (graphPoint g p'))
    {𝔓 : Set (Set (ℝ × ℝ))} (h𝔓 : 𝔓.Finite) (hcl : ∀ Q ∈ 𝔓, IsClosed Q)
    (hcov : ⋃₀ 𝔓 = loopRegion c)
    (hseg : ∀ Q ∈ 𝔓, ∀ e ∈ S, Disjoint (interior Q) (segment ℝ e.1.1.1 e.1.2.1))
    {P : Set (ℝ × ℝ)} (hP : P ∈ 𝔓) (hPc : Convex ℝ P) (hw : w ∈ W)
    (heu : strutChart w u = plateChart u') (hev : strutChart w v = plateChart v')
    (hJ : J.Infinite) (hJw : J ⊆ pieceOver (segment ℝ w.1 w.2) 1)
    (hJP : J ⊆ plateChart '' (Prod.swap ⁻¹' P))
    (honly : ∀ Q ∈ 𝔓, Q ≠ P → Disjoint J (plateChart '' (Prod.swap ⁻¹' Q)))
    (hz : z ∈ strutDomain w) (hz' : z'.swap ∈ P) :
    planeCross (v - u) (z - u) * planeCross (v' - u') (z' - u') ≤ 0 := by
  -- a point of the open subsegment in this cell only, away from the crossing
  have hinj : InjOn planePos J := fun y hy y' hy' e => by
    obtain ⟨a, -, rfl⟩ := hJP hy
    obtain ⟨a', -, rfl⟩ := hJP hy'
    rw [planePos_plateChart, planePos_plateChart, Prod.swap_inj] at e
    rw [e]
  obtain ⟨q, ⟨y, hyJ, rfl⟩, hq⟩ := ((hJ.image hinj).sdiff
    ((toFinite {w.1.1, w.2.1}).union h.shape.crossing_subsingleton.finite)).nonempty
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, not_or, not_and] at hq
  obtain ⟨⟨hq1, hq2⟩, hcross⟩ := hq
  obtain ⟨k₀, hk₀, -⟩ := hJw hyJ
  have hqw : planePos y ∈ openSegment ℝ w.1.1 w.2.1 :=
    mem_openSegment_of_ne_left_right (Ne.symm hq1) (Ne.symm hq2)
      (image_fst_segment w.1 w.2 ▸ mem_image_of_mem Prod.fst hk₀)
  have hqP : planePos y ∈ P := by
    obtain ⟨a, ha, rfl⟩ := hJP hyJ
    exact ha
  have hother : ∀ Q ∈ 𝔓, Q ≠ P → planePos y ∉ Q := fun Q hQ hne hqQ =>
    Set.disjoint_left.1 (honly Q hQ hne) hyJ (by
      obtain ⟨a, -, rfl⟩ := hJP hyJ
      exact ⟨a, hqQ, rfl⟩)
  obtain ⟨e, he, hesub⟩ := hW.edge w hw
  have hplane : segment ℝ w.1.1 w.2.1 ⊆ segment ℝ e.1.1.1 e.1.2.1 := by
    rw [← image_fst_segment, ← image_fst_segment]
    exact image_mono hesub
  have hqe := hplane (openSegment_subset_segment ℝ _ _ hqw)
  -- it is on the border
  have hnint : planePos y ∉ interior (loopRegion c) := fun hint => by
    have hU : IsOpen (⋃ Q ∈ 𝔓 \ {P}, Q)ᶜ :=
      ((h𝔓.subset sdiff_subset).isClosed_biUnion fun Q hQ => hcl Q hQ.1).isOpen_compl
    refine Set.disjoint_left.1 (hseg P hP e he) (mem_interior_iff_mem_nhds.2 ?_) hqe
    filter_upwards [(hU.inter isOpen_interior).mem_nhds
      ⟨fun hm => by
        obtain ⟨Q, hQ, hqQ⟩ := mem_iUnion₂.1 hm
        exact hother Q hQ.1 hQ.2 hqQ, hint⟩] with r ⟨hr1, hr2⟩
    obtain ⟨Q, hQ, hrQ⟩ := mem_sUnion.1 (hcov.symm ▸ interior_subset hr2 : r ∈ ⋃₀ 𝔓)
    by_contra hrP
    exact hr1 (mem_iUnion₂.2 ⟨Q, ⟨hQ, fun e => hrP (e ▸ hrQ)⟩, hrQ⟩)
  obtain ⟨k, hk, hek⟩ := (h.cover e he).resolve_right fun hi => hnint (hi hqe)
  obtain ⟨α, hα, hαw⟩ : ∃ α ∈ Icc (0 : ℝ) 1,
      c k.castSucc + α • (c k.succ - c k.castSucc) = w.1.1 := by
    simpa [segment_eq_image'] using hek (hplane (left_mem_segment ℝ _ _))
  obtain ⟨β, hβ, hβw⟩ : ∃ β ∈ Icc (0 : ℝ) 1,
      c k.castSucc + β • (c k.succ - c k.castSucc) = w.2.1 := by
    simpa [segment_eq_image'] using hek (hplane (right_mem_segment ℝ _ _))
  have hd : w.2.1 - w.1.1 = (β - α) • (c k.succ - c k.castSucc) := by
    rw [← hαw, ← hβw]
    module
  have hαβ : α ≠ β := fun e => hW.fst_ne w hw (by rw [← hαw, ← hβw, e])
  have hqk : planePos y ∈ openSegment ℝ (c k.castSucc) (c k.succ) := by
    rw [openSegment_eq_image'] at hqw ⊢
    obtain ⟨r, hr, hry⟩ := hqw
    refine ⟨α + r * (β - α), ⟨?_, ?_⟩, ?_⟩
    · rcases hαβ.lt_or_gt with h1 | h1 <;> nlinarith [hr.1, hr.2, hα.1, hβ.1]
    · rcases hαβ.lt_or_gt with h1 | h1 <;> nlinarith [hr.1, hr.2, hα.2, hβ.2]
    · rw [← hry, hd, ← hαw]
      module
  rcases (h.shape.border hk hqk).2 with hi | ⟨-, h3, h4, -⟩ | hev'
  · exact absurd hi hnint
  · exact absurd h4 (hcross h3)
  set L := leftOf (c k.castSucc) (c k.succ)
  have hLq : L (planePos y) = 0 := by
    rw [openSegment_eq_image'] at hqk
    obtain ⟨r, -, hr⟩ := hqk
    rw [← hr]
    exact leftOf_self _ _ r
  -- the cell is on the left
  have hside : ∀ r ∈ P, 0 ≤ L r := fun r hr => by
    obtain ⟨s, hs, hs'⟩ := ((((show Continuous fun s : ℝ => planePos y + s • (r - planePos y) by
      fun_prop).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds).eventually hev' |>.and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    have h0 := hs.1 (hcov ▸ mem_sUnion_of_mem
      (hPc.add_smul_sub_mem hqP hr ⟨hs'.1.le, hs'.2.le⟩) hP)
    rw [apply_add_smul, hLq, mul_zero, zero_add] at h0
    exact nonneg_of_mul_nonneg_right h0 hs'.1
  -- the subsegment runs forwards
  have hmu : 0 < β - α := by
    by_contra! hle
    obtain ⟨a, ha, hwa⟩ := hW.arc w hw
    have h1 : graphPoint g w.1 ∈ a.1 := hwa _ (left_mem_segment ℝ _ _)
    have h2 : graphPoint g w.2 ∈ a.1 := hwa _ (right_mem_segment ℝ _ _)
    have hinc := hW.increase w hw a ha 0 (by simp) 1 (by simp) one_pos (by simpa using h1)
      (by simpa using h2)
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hinc
    refine hinc.not_gt (hdir k hk e he hek a ha _ (hesub (right_mem_segment ℝ _ _)) _
      (hesub (left_mem_segment ℝ _ _)) h2 h1 (α - β)
      ((sub_pos.2 (lt_of_le_of_ne (by linarith) hαβ.symm))) ?_)
    rw [← hαw, ← hβw]
    module
  have hfoot : ∀ a a', strutChart w a = plateChart a' → a.2 = -strutDepth w a.1 ∧
      a' = (c k.castSucc + (α + a.1 * (β - α)) • (c k.succ - c k.castSucc)).swap := by
    intro a a' ea
    refine ⟨strutChart_foot (by rw [ea]; rfl) (by rw [ea]; rfl), ?_⟩
    have e1 := congrArg planePos ea
    rw [planePos_strutChart, planePos_plateChart, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, hd,
      ← hαw] at e1
    rw [← Prod.swap_swap a', ← e1]
    congr 1
    module
  obtain ⟨hu2, rfl⟩ := hfoot u u' heu
  obtain ⟨hv2, rfl⟩ := hfoot v v' hev
  have hzl := hside _ hz'
  simp only [L, leftOf_apply] at hzl
  have key : planeCross (v - u) (z - u) *
      planeCross
        ((c k.castSucc + (α + v.1 * (β - α)) • (c k.succ - c k.castSucc)).swap -
          (c k.castSucc + (α + u.1 * (β - α)) • (c k.succ - c k.castSucc)).swap)
        (z' - (c k.castSucc + (α + u.1 * (β - α)) • (c k.succ - c k.castSucc)).swap) =
      -((v.1 - u.1) ^ 2 * (β - α) * ((z.2 + strutDepth w z.1) *
        planeCross (c k.succ - c k.castSucc) (z'.swap - c k.castSucc))) := by
    simp [planeCross, strutDepth, hu2, hv2]
    ring
  rw [key, neg_nonpos]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hmu.le) (mul_nonneg (by linarith [hz.2.2.1]) hzl)

/-- If the product of the sides of two convex sets is nowhere positive and the first is on the
left, the second is on the right. -/
theorem planeCross_nonpos_of_mul_nonpos {C D : Set (ℝ × ℝ)} (hint : (interior C).Nonempty)
    (huv : u ≠ v) (hleft : ∀ z ∈ C, 0 ≤ planeCross (v - u) (z - u))
    (hmul : ∀ z ∈ C, ∀ z' ∈ D, planeCross (v - u) (z - u) * planeCross (v' - u') (z' - u') ≤ 0)
    {z : ℝ × ℝ} (hz : z ∈ D) : planeCross (v' - u') (z - u') ≤ 0 := by
  obtain ⟨o, ho, hol⟩ := exists_notMem_planeLine isOpen_interior hint huv
  exact nonpos_of_mul_nonpos_right (hmul o (interior_subset ho) z hz)
    ((hleft o (interior_subset ho)).lt_of_ne' hol)

/-- The sheared shadow of a diagram inside a loop consists of convex pieces, on opposite sides of
each segment that only two of them share, with the arcs increasing along their tops. -/
theorem IsLoopDiagram.exists_loopPieces (h : IsLoopDiagram σ ρ c S)
    (hg : IsPiecewiseAffineOn g univ) (h𝒜 : IsFlow (highGraph S g) ∅ 0 𝒜)
    (hdir : ∀ k : Fin 6, k ≠ 0 → ∀ e ∈ S,
      segment ℝ e.1.1.1 e.1.2.1 ⊆ segment ℝ (c k.castSucc) (c k.succ) →
      ∀ a ∈ 𝒜, ∀ p ∈ liftedEdge e, ∀ p' ∈ liftedEdge e, graphPoint g p ∈ a.1 →
        graphPoint g p' ∈ a.1 → ∀ t : ℝ, 0 < t → p'.1 = p.1 + t • (c k.succ - c k.castSucc) →
          a.2 (graphPoint g p) < a.2 (graphPoint g p')) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → Set (ℝ × ℝ)) (G : ι → ℝ × ℝ → Fin 4 → ℝ),
      (∀ i, IsCompactPolyhedron (C i) ∧ Convex ℝ (C i) ∧ (interior (C i)).Nonempty) ∧
      (∀ i, IsPiecewiseAffineOn (G i) (C i) ∧ InjOn (G i) (C i)) ∧
      ⋃ i, G i '' C i = heightShear g '' loopSpace c S ∧
      (∀ i j, i ≠ j → Disjoint (G i '' interior (C i)) (G j '' C j)) ∧
      (∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C i, ∀ u' ∈ C j, ∀ v' ∈ C j,
        G i u = G j u' → G i v = G j v' → u ≠ v →
        ∀ J : Set (Fin 4 → ℝ), IsPreconnected J → J ⊆ G i '' C i ∩ G j '' C j →
          G i u ∈ closure J → G i v ∈ closure J →
          (∀ k, k ≠ i → k ≠ j → Disjoint J (G k '' C k)) →
          (∀ z ∈ C i, 0 ≤ planeCross (v - u) (z - u)) →
            ∀ z ∈ C j, planeCross (v' - u') (z - u') ≤ 0) ∧
      (∀ i, ∀ u ∈ C i, u.2 ≤ 1 ∧ (G i u 3 = 1 ↔ u.2 = 1)) ∧
      ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, u.2 = 1 → v.2 = 1 → u.1 < v.1 → ∀ a ∈ 𝒜,
        (Fin.init (G i u) : Fin 3 → ℝ) ∈ a.1 → (Fin.init (G i v) : Fin 3 → ℝ) ∈ a.1 →
          a.2 (Fin.init (G i u)) < a.2 (Fin.init (G i v)) := by
  obtain ⟨𝔓, h𝔓, hcell, hcov, hdis, hseg⟩ := h.exists_plateCells
  have hgc : Continuous g := continuousOn_univ.1 hg.1
  obtain ⟨W, hW⟩ := h.exists_struts hgc h𝒜
  have : Finite 𝔓 := h𝔓.to_subtype
  have hcl : ∀ Q ∈ 𝔓, IsClosed Q := fun Q hQ =>
    (Canon.GluingSpines.isCompact_of_isCompactPolyhedron (hcell Q hQ).1).isClosed
  set Φ := heightShear g
  have hΦ := isPLAut_heightShear hg
  let C : ↥𝔓 ⊕ ↥W → Set (ℝ × ℝ) :=
    Sum.elim (fun P => Prod.swap ⁻¹' (P : Set (ℝ × ℝ))) fun w => strutDomain w
  let K : ↥𝔓 ⊕ ↥W → ℝ × ℝ → Fin 4 → ℝ := Sum.elim (fun _ => plateChart) fun w => strutChart w
  have hKinj : ∀ i, InjOn (K i) (C i) := by
    rintro (P | w)
    · exact fun z _ z' _ e => Prod.swap_injective (congrArg planePos e)
    · exact (injective_strutChart (hW.fst_ne w w.2)).injOn
  have hswap : ∀ P : Set (ℝ × ℝ), interior (Prod.swap ⁻¹' P) = Prod.swap ⁻¹' interior P :=
    fun P => ((Homeomorph.prodComm ℝ ℝ).preimage_interior P).symm
  have hCc : ∀ i, IsCompactPolyhedron (C i) ∧ Convex ℝ (C i) ∧ (interior (C i)).Nonempty := by
    rintro (⟨P, hP⟩ | w)
    · obtain ⟨h1, h2, o, ho⟩ := hcell P hP
      refine ⟨?_, h2.linear_preimage (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap, ?_⟩
      · show IsCompactPolyhedron (Prod.swap ⁻¹' P)
        rw [← image_swap_eq_preimage_swap]
        exact Canon.GluingSpines.isCompactPolyhedron_image h1
          (isPiecewiseAffineOn_snd.prodMk isPiecewiseAffineOn_fst)
      · show (interior (Prod.swap ⁻¹' P)).Nonempty
        rw [hswap]
        exact ⟨o.swap, by simpa using ho⟩
    · exact strutDomain_properties _
  have hKplate : ∀ (P : Set (ℝ × ℝ)) (y : Fin 4 → ℝ),
      y ∈ plateChart '' (Prod.swap ⁻¹' P) ↔ planePos y ∈ P ∧ y 2 = 0 ∧ y 3 = 0 := by
    refine fun P y => ⟨?_, fun hy => ⟨(y 1, y 0), hy.1, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, rfl, rfl⟩
    · ext i
      fin_cases i
      exacts [rfl, rfl, hy.2.1.symm, hy.2.2.symm]
  refine ⟨↥𝔓 ⊕ ↥W, inferInstance, C, fun i => Φ ∘ K i, hCc,
    fun i => ⟨hΦ.1.comp ?_ (mapsTo_univ _ _),
      fun z hz z' hz' e => hKinj i hz hz' (Φ.injective e)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rcases i with P | w
    exacts [isPiecewiseAffineOn_plateChart _, isPiecewiseAffineOn_strutChart _ _]
  · simp only [image_comp, ← image_iUnion]
    congr 1
    ext y
    simp only [mem_iUnion, mem_loopSpace_iff, Sum.exists]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨P, hy⟩
      obtain ⟨hy1, hy2⟩ := (hKplate P y).1 hy
      exact ⟨hcov ▸ mem_sUnion_of_mem hy1 P.2, hy2⟩
    · rintro ⟨hy1, hy2⟩
      obtain ⟨P, hP, hyP⟩ := mem_sUnion.1 (hcov.symm ▸ hy1 : planePos y ∈ ⋃₀ 𝔓)
      exact ⟨⟨P, hP⟩, (hKplate P y).2 ⟨hyP, hy2⟩⟩
    · rintro ⟨w, hy⟩
      obtain ⟨k, hk, hky⟩ := (image_strutChart (hW.heights w w.2).1).subset hy
      obtain ⟨e, he, hsub⟩ := hW.edge w w.2
      exact ⟨e, he, k, hsub hk, by simpa [edgeTop, h.high e he] using hky⟩
    · rintro ⟨e, he, k, hk, hky⟩
      obtain ⟨w, hw, hwk⟩ := hW.cover e he _ hk
      exact ⟨⟨w, hw⟩, (image_strutChart (hW.heights w hw).1).symm.subset
        ⟨k, hwk, by simpa [edgeTop, h.high e he] using hky⟩⟩
  · intro i j hij
    simp only [image_comp, Set.disjoint_image_iff Φ.injective]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzj
    rcases i with ⟨P, hP⟩ | ⟨w, hw⟩
    · change z ∈ interior (Prod.swap ⁻¹' P) at hz
      rw [hswap] at hz
      rcases j with ⟨Q, hQ⟩ | ⟨x, hx⟩
      · exact Set.disjoint_left.1 (hdis P hP Q hQ fun e => hij (by subst e; rfl)) hz
          ((hKplate Q (plateChart z)).1 hzj).1
      · obtain ⟨e, he, hsub⟩ := hW.edge x hx
        obtain ⟨k, hk, -⟩ := (image_strutChart (hW.heights x hx).1).subset hzj
        exact Set.disjoint_left.1 (hseg P hP e he) hz
          (mem_planeSegment_iff.2 ⟨_, hsub hk, rfl⟩)
    · obtain ⟨hz1, hz2⟩ := mem_interior_strutDomain hz
      rcases j with ⟨Q, hQ⟩ | ⟨x, hx⟩
      · obtain ⟨-, e2, e3⟩ := (hKplate Q (strutChart w z)).1 hzj
        exact hz2.ne' (strutChart_foot e2 e3)
      · obtain ⟨k, hk, -⟩ := (image_strutChart (hW.heights x hx).1).subset hzj
        change (planePos (strutChart w z), k) ∈ _ at hk
        rw [planePos_strutChart] at hk
        obtain ⟨hend, -⟩ := hW.meet w hw x hx (fun e => hij (by subst e; rfl))
          (w.1 + z.1 • (w.2 - w.1))
          (by rw [segment_eq_image']; exact ⟨z.1, ⟨hz1.1.le, hz1.2.le⟩, rfl⟩) _ hk rfl
        have hd : w.2.1 - w.1.1 ≠ 0 := sub_ne_zero.2 (hW.fst_ne w hw).symm
        rcases hend with e | e <;> have e' := congrArg Prod.fst e <;> simp at e'
        · exact e'.elim hz1.1.ne' hd
        · exact hd ((smul_eq_zero.1 (show (z.1 - 1) • (w.2.1 - w.1.1) = 0 by
            linear_combination (norm := module) e')).resolve_left (sub_ne_zero.2 hz1.2.ne))
  · intro i j hij u hu v hv u' hu' v' hv' heu hev huv J hJ hJsub hJu hJv honly hleft
    have heu' : K i u = K j u' := Φ.injective heu
    have hev' : K i v = K j v' := Φ.injective hev
    have hJinf : J.Infinite := hJ.infinite_of_nontrivial <| Set.not_subsingleton_iff.1 fun hs =>
      huv (hKinj i hu hv (Φ.injective (hs (hs.finite.isClosed.closure_eq.subset hJu)
        (hs.finite.isClosed.closure_eq.subset hJv))))
    -- the same before the shear
    set J' := Φ.symm '' J
    have hJ'inf : J'.Infinite := hJinf.image Φ.symm.injective.injOn
    have hJ' : ∀ k, Disjoint J ((Φ ∘ K k) '' C k) → Disjoint J' (K k '' C k) := fun k hk => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨a, ha, e⟩
      exact Set.disjoint_left.1 hk hy ⟨a, ha, by simp [e]⟩
    have hJsub' : J' ⊆ K i '' C i ∩ K j '' C j := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨⟨a, ha, hay⟩, b, hb, hby⟩ := hJsub hy
      exact ⟨⟨a, ha, (Φ.symm_apply_eq.2 hay.symm).symm⟩, b, hb, (Φ.symm_apply_eq.2 hby.symm).symm⟩
    intro z hz
    rcases i with ⟨P, hP⟩ | ⟨w, hw⟩ <;> rcases j with ⟨Q, hQ⟩ | ⟨x, hx⟩
    · obtain rfl : u = u' := Prod.swap_injective (congrArg planePos heu')
      obtain rfl : v = v' := Prod.swap_injective (congrArg planePos hev')
      refine planeCross_nonpos_of_disjoint_interior (hCc (Sum.inl ⟨P, hP⟩)).2.1
        (hCc (Sum.inl ⟨Q, hQ⟩)).2.1 (hCc (Sum.inl ⟨P, hP⟩)).2.2 ?_ huv hu hv hu' hv' hleft hz
      refine disjoint_left.2 fun o ho ho' => ?_
      change o ∈ interior (Prod.swap ⁻¹' P) at ho
      rw [hswap] at ho
      exact Set.disjoint_left.1 (hdis P hP Q hQ fun e => hij (by subst e; rfl)) ho ho'
    · refine planeCross_nonpos_of_mul_nonpos (hCc (Sum.inl ⟨P, hP⟩)).2.2 huv hleft
        (fun a ha b hb => ?_) hz
      rw [mul_comm]
      exact hW.opposite_cell h hdir h𝔓 hcl hcov hseg hP (hcell P hP).2.1 hx heu'.symm hev'.symm
        hJ'inf (fun y hy => (image_strutChart (hW.heights x hx).1).subset (hJsub' hy).2)
        (fun y hy => (hJsub' hy).1)
        (fun R hR hne => hJ' (Sum.inl ⟨R, hR⟩) (honly _ (by simpa using hne) (by simp))) hb ha
    · refine planeCross_nonpos_of_mul_nonpos (hCc (Sum.inr ⟨w, hw⟩)).2.2 huv hleft
        (fun a ha b hb => ?_) hz
      exact hW.opposite_cell h hdir h𝔓 hcl hcov hseg hQ (hcell Q hQ).2.1 hw heu' hev' hJ'inf
        (fun y hy => (image_strutChart (hW.heights w hw).1).subset (hJsub' hy).1)
        (fun y hy => (hJsub' hy).2)
        (fun R hR hne => hJ' (Sum.inl ⟨R, hR⟩) (honly _ (by simp) (by simpa using hne))) ha hb
    · refine planeCross_nonpos_of_mul_nonpos (hCc (Sum.inr ⟨w, hw⟩)).2.2 huv hleft
        (fun a ha b hb => ?_) hz
      exact hW.opposite_struts hgc h h𝒜 hw hx (fun e => hij (by subst e; rfl)) hu hv hu' hv'
        heu' hev' hJ'inf
        (fun y hy => (image_strutChart (hW.heights w hw).1).subset (hJsub' hy).1)
        (fun y hy => (image_strutChart (hW.heights x hx).1).subset (hJsub' hy).2)
        (fun r hr hr1 hr2 => image_strutChart (hW.heights r hr).1 ▸
          hJ' (Sum.inr ⟨r, hr⟩) (honly _ (by simpa using hr1) (by simpa using hr2))) ha hb
  · rintro (⟨P, hP⟩ | ⟨w, hw⟩) u hu
    · have hb := h.shape.abs_lt (p := u.swap) (hcov ▸ mem_sUnion_of_mem hu hP)
      have : u.2 < 1 := by linarith [(abs_lt.1 (show |u.2| < 9 / 10 from hb.1)).2]
      exact ⟨this.le, by simp [Φ, heightShear_apply, K, plateChart, this.ne]⟩
    · refine ⟨hu.2.2.2, ?_⟩
      have e : (Φ ∘ K (Sum.inr ⟨w, hw⟩)) u 3 = max u.2 0 := by
        simp [Φ, heightShear_apply, K, strutChart]
      change (Φ ∘ K (Sum.inr ⟨w, hw⟩)) u 3 = 1 ↔ _
      rw [e]
      rcases le_total u.2 0 with hn | hp
      · rw [max_eq_right hn]
        constructor <;> intro <;> linarith
      · rw [max_eq_left hp]
  rintro (⟨P, hP⟩ | ⟨w, hw⟩) u hu v hv hu2 hv2 huv a ha hua hva
  · have hb := h.shape.abs_lt (p := u.swap) (hcov ▸ mem_sUnion_of_mem hu hP)
    exact absurd hu2 (ne_of_lt (by linarith [(abs_lt.1 (show |u.2| < 9 / 10 from hb.1)).2]))
  · have key : ∀ z : ℝ × ℝ, z.2 = 1 → (Fin.init ((Φ ∘ K (Sum.inr ⟨w, hw⟩)) z) : Fin 3 → ℝ) =
        graphPoint g (w.1 + z.1 • (w.2 - w.1)) := fun z hz => by
      have e := strutSign_mul_depth (hW.heights w hw).1 z.1
      have e1 : (strutChart w z 0, strutChart w z 1) = (w.1 + z.1 • (w.2 - w.1)).1 :=
        planePos_strutChart w z
      simp [strutChart] at e1
      ext i
      fin_cases i <;>
        simp [Φ, heightShear_apply, K, graphPoint, Fin.init, planePos, strutChart, hz, e, e1]
    rw [key u hu2] at hua ⊢
    rw [key v hv2] at hva ⊢
    exact hW.increase w hw a ha u.1 ⟨hu.1, hu.2.1⟩ v.1 ⟨hv.1, hv.2.1⟩ huv hua hva

end HandleCalculus.Shadow
