/-
The two arcs of the marked annulus have one class each, from either of their two faces.
-/
import Canon.Lemmas.Skein.EdgeClass.FaceUnique
import Canon.Lemmas.Skein.EdgeClass.SideUnique
import Canon.Skein.Muller.Witnesses.AnnulusTriangles

/-!
# The arcs between the marked points of the annulus

On the annulus with one marked point on each circle the two arcs between the marked points are
interior edges.  Each face extends along such a side to a chart of the open side and its two
corners, so the arc has one class, whichever face it is pushed into; the circles, which are
sides of one face, have one class as well.

## Main results

* `Skein.AnnulusTriangles.isCornerPairChart_point_union_side`: the chart along an interior side;
* `Skein.AnnulusTriangles.eq_of_isEdgeClass`: each of the four edges has at most one class.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.AnnulusTriangles

open Surface Surface.CutExamples

/-- Each face is a chart of the open side and the two corners of a side on an interior edge. -/
theorem isCornerPairChart_point_union_side {f : Fin 2} {k : Fin 3}
    (h : side f k = 0 ∨ side f k = 1) :
    IsCornerPairChart (fun p => point (planePoint f p))
      (openPlaneTriangle ∪ {p | OnPlaneSide k p}) (planeVertex k) (planeVertex (k + 1)) := by
  set K := openPlaneTriangle ∪ {p | OnPlaneSide k p}
  have hnn : ∀ p ∈ insert (planeVertex k) (insert (planeVertex (k + 1)) K),
      ∀ i, 0 ≤ planeToTriangle p i := by
    rintro p (rfl | rfl | hp | hp) i
    · rw [planeToTriangle_planeVertex]; split_ifs <;> norm_num
    · rw [planeToTriangle_planeVertex]; split_ifs <;> norm_num
    · exact (hp i).le
    · exact hp.nonneg i
  have hside : ∀ p, OnPlaneSide k p → planePoint f p 1 ∈ Ioo (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨h1, h2⟩ := idealTriangle_pos_of_side hp.1 hp.2
    have h3 := hp.2
    simp [planeToTriangle] at h1 h2 h3
    fin_cases f <;> fin_cases k <;> simp [side] at h <;>
      simp at h1 h2 h3 <;> simp [planePoint, squarePoint, planeToTriangle] <;>
      constructor <;> linarith
  have hin : ∀ p ∈ K, planePoint f p 1 ∈ Ioo (0 : ℝ) 1 := by
    rintro p (hp | hp)
    · have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
      simp [planeToTriangle] at h0 h1 h2
      fin_cases f <;> simp [planePoint, squarePoint, planeToTriangle] <;>
        constructor <;> linarith
    · exact hside p hp
  have hmem : ∀ p ∈ K, planeToTriangle p ∈ idealTriangle := by
    rintro p (hp | hp)
    exacts [planeToTriangle_mem_of_pos hp, hp.1]
  refine ⟨contMDiffOn_point.comp (contDiff_planePoint f).contMDiff.contMDiffOn
    fun p hp => planePoint_mem (hnn p hp), fun x hx => ?_, fun p hp q hq e => ?_,
    fun p hp hb => ?_, compl_opens_subset_boundary (point_planeVertex_notMem f k),
    compl_opens_subset_boundary (point_planeVertex_notMem f (k + 1)),
    fun hp => hp.elim (planeVertex_notMem k) fun hp => ?_,
    fun hp => hp.elim (planeVertex_notMem (k + 1)) fun hp => ?_⟩
  · set u₀ := planePoint f x 0
    -- the inverse of the covering map near `x`, in polar coordinates
    set c : ℂ := Complex.exp ((-(2 * Real.pi * u₀) : ℝ) * Complex.I) with hc
    set back : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![id, fun r : EuclideanSpace ℝ (Fin 2) => !₂[r 0 + r 1 - 1, 1 - r 0]] f with hback
    have hbs : ContDiff ℝ ∞ back := by
      rw [hback]
      fin_cases f
      · exact contDiff_id
      · rw [contDiff_euclidean]
        intro i
        fin_cases i <;> simp <;> fun_prop
    set g : ℂ → EuclideanSpace ℝ (Fin 2) :=
      fun w => !₂[u₀ + Complex.arg (w * c) / (2 * Real.pi), 2 - ‖w‖] with hg
    have hpol : ∀ r, planePoint f r ∈ strip → |planePoint f r 0 - u₀| < 1 / 2 →
        g (toComplex (point (planePoint f r))) = planePoint f r ∧
          toComplex (point (planePoint f r)) * c ∈ Complex.slitPlane := by
      intro r hr hru
      have hπ := Real.pi_pos
      have e : toComplex (point (planePoint f r)) * c = ((2 - planePoint f r 1 : ℝ) : ℂ) *
          Complex.exp ((2 * Real.pi * (planePoint f r 0 - u₀) : ℝ) * Complex.I) := by
        rw [toComplex_point hr, hc, mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have harg : Complex.arg (toComplex (point (planePoint f r)) * c) =
          2 * Real.pi * (planePoint f r 0 - u₀) := by
        rw [e, Complex.exp_mul_I]
        exact Complex.arg_mul_cos_add_sin_mul_I (by linarith [hr.2])
          ⟨by nlinarith [(abs_lt.1 hru).1], by nlinarith [(abs_lt.1 hru).2]⟩
      have hnorm : ‖toComplex (point (planePoint f r))‖ = 2 - planePoint f r 1 := by
        rw [toComplex_point hr, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
          mul_one, Real.norm_of_nonneg (by linarith [hr.2])]
      refine ⟨?_, ?_⟩
      · simp only [hg, harg, hnorm]
        ext i
        fin_cases i
        · simp
        · simp
      · rw [Complex.mem_slitPlane_iff_arg, harg]
        refine ⟨fun h => ?_, ?_⟩
        · have := (abs_lt.1 hru).2
          nlinarith
        · rw [e]
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [hr.2]))
            (Complex.exp_ne_zero _)
    obtain ⟨-, hslit⟩ := hpol x (planePoint_mem (hnn x hx)) (by simp [u₀])
    have hne0 : toComplex (point (planePoint f x)) ≠ 0 := fun h => by
      rw [h, zero_mul] at hslit
      exact Complex.slitPlane_ne_zero hslit rfl
    have hgs : ContDiffAt ℝ ∞ g (toComplex (point (planePoint f x))) := by
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      · exact contDiffAt_const.add (((Manifold.contDiffAt_arg hslit).comp
          (toComplex (point (planePoint f x))) (contDiffAt_id.mul contDiffAt_const)).div_const _)
      · exact contDiffAt_const.sub (contDiffAt_norm ℝ hne0)
    refine ⟨fun y => back (g (toComplex y)),
      (hbs.contDiffAt.comp _ hgs).comp_contMDiffAt (contMDiff_toComplex _), ?_⟩
    have hev : ∀ᶠ r in 𝓝 x, |planePoint f r 0 - u₀| < 1 / 2 :=
      (((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).comp
        (contDiff_planePoint f).continuous |>.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (by simp)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with r hr hrs
    rw [(hpol r (planePoint_mem (hnn r hrs)) hr).1, hback]
    fin_cases f <;> (ext i; fin_cases i <;> simp [planePoint, squarePoint, planeToTriangle])
  · have e' : triangulation.faceMap f ⟨_, hmem p hp⟩ = triangulation.faceMap f ⟨_, hmem q hq⟩ :=
      Subtype.ext ((faceMap_coe f ⟨_, hmem p hp⟩).trans
        (e.trans (faceMap_coe f ⟨_, hmem q hq⟩).symm))
    rcases triangulation.faceMap_eq_faceMap_iff.1 e' with ⟨-, h'⟩ | ⟨l, l', hll, hs, hl, hl', -⟩
    · rw [← triangleToPlane_planeToTriangle p, ← triangleToPlane_planeToTriangle q]
      exact congrArg (fun x : idealTriangle => triangleToPlane (x : Fin 3 → ℝ)) h'
    · -- both points would be on sides of the face on one edge
      have key : ∀ r ∈ K, ∀ j, planeToTriangle r (j + 2) = 0 → j = k := by
        rintro r (hr | hr) j hj
        · exact absurd hj (hr (j + 2)).ne'
        · by_contra hjk
          exact (hr.pos fun h => hjk (add_right_cancel h)).ne' hj
      exact absurd (by rw [key p hp l hl, key q hq l' hl']) hll
  · have h := annulusHeight_eq_of_mem_boundary hb
    have hb' := hin p hp
    rw [point, annulusHeight_equiv, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hb')] at h
    rcases h with h | h
    · exact hb'.1.ne' h
    · exact hb'.2.ne h
  · exact hp.1.2 k (by simp [planeToTriangle_planeVertex])
  · exact hp.1.2 (k + 1) (by simp [planeToTriangle_planeVertex])

/-- **Each of the four edges of the marked annulus has at most one class**, for either
orientation, whatever the face, the arc and the heights of the ends. -/
theorem eq_of_isEdgeClass {R : Type*} [CommRing R] {v : Rˣ}
    {o : Manifold.Orientation (𝓡∂ 2) Annulus} {e : Fin 4}
    {x y : MullerSkein o ((opens : Set Annulus)ᶜ) R (v ^ 2)}
    (hx : MullerSkein.IsEdgeClass o v triangulation e x)
    (hy : MullerSkein.IsEdgeClass o v triangulation e y) : x = y := by
  have hfin : ((opens : Set Annulus)ᶜ).Finite := by
    rw [compl_opens]
    exact toFinite _
  by_cases he : e = 0 ∨ e = 1
  · exact MullerSkein.IsEdgeClass.eq_of_sideChart hfin (fun f k hk =>
      ⟨_, isCornerPairChart_point_union_side (show side f k = 0 ∨ side f k = 1 by
        rw [show side f k = e from hk]; exact he),
      fun p hp => (faceMap_coe f ⟨_, hp⟩).symm⟩) hx hy
  have hone : ∀ e : Fin 4, ¬(e = 0 ∨ e = 1) →
      ∃ f k, side f k = e ∧ ∀ g l, side g l = e → g = f ∧ l = k := by
    unfold side
    decide
  obtain ⟨f, k, -, honly⟩ := hone e he
  exact MullerSkein.IsEdgeClass.eq_of_cornerPairChart hfin (isCornerPairChart_point f k)
    (fun p hp => (faceMap_coe f ⟨_, planeToTriangle_mem_of_pos hp⟩).symm) honly hx hy

end Skein.AnnulusTriangles
