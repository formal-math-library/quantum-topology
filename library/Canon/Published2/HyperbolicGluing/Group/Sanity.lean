/-
Tests for the group of the face pairings of a gluing of ideal tetrahedra.
-/
import Canon.Lemmas.Links2.HyperbolicGluing.Group
import Canon.Lemmas.Links2.HyperbolicGluing.FigureEight
import Canon.Lemmas.Links2.MoebiusValues
import Canon.Published2.FigureEightTetrahedra.Sanity
import Canon.Published2.HyperbolicGluing.Group
import Canon.Published2.HyperbolicGluing.Sanity
import Canon.Published2.IdealTetrahedron.DihedralAngle.Sanity

/-!
# Tests for the group of the face pairings

The main example is the complement of the figure-eight knot: two ideal tetrahedra with the edge
invariants `z` and `w`, glued as in this complement, fit together around the edges exactly when
`z (z - 1) w (w - 1) = 1`. Regular tetrahedra solve the equation, and two of them side by side have
the face pairings that Thurston found. Two examples fail: in one the sum of the angles around the
edge is `4π`, in the other the cycle transformation of an edge is a dilation, and the natural map to
the orbit space is not injective.
-/

namespace Published2.HyperbolicGluing.Group.Sanity

open Hyperbolic IdealTetrahedron IdealTetrahedron.Sanity HyperbolicGluing.Sanity EdgeDegree
open scoped MatrixGroups OnePoint

universe u

variable {τ : Type u}

/-! ### The gluing equations of the figure-eight knot complement -/

/-- The edges of the figure-eight knot complement. -/
private def lab (x : Corner (Fin 2)) : Fin 2 × Fin 3 :=
  (x.1.1, if x.1.1 = 0 then
    ![![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]] x.1.2.1 x.1.2.2 else
    ![![0, 1, 2, 0], ![1, 0, 0, 2], ![2, 0, 0, 1], ![0, 2, 1, 0]] x.1.2.1 x.1.2.2)

private theorem lab_next (x : Corner (Fin 2)) :
    (Multiset.range 6).map (fun i => lab ((next FigureEightKnot.gluing)^[i] x)) =
        {(0, 0), (0, 0), (0, 2), (1, 0), (1, 0), (1, 2)} ∨
      (Multiset.range 6).map (fun i => lab ((next FigureEightKnot.gluing)^[i] x)) =
        {(0, 1), (0, 1), (0, 2), (1, 1), (1, 1), (1, 2)} := by
  revert x
  decide +kernel

/-- An edge at which six dihedral angles meet. -/
private theorem minimalPeriod_next {T : TetrahedralGluing (Fin 2)} (x : Corner (Fin 2))
    (h : (next T)^[6] x = x ∧ (next T)^[3] x ≠ x ∧ (next T)^[2] x ≠ x) :
    Function.minimalPeriod (next T) x = 6 := by
  obtain ⟨h6, h3, h2⟩ := h
  have hd := Function.IsPeriodicPt.minimalPeriod_dvd h6
  replace h3 := mt Function.isPeriodicPt_iff_minimalPeriod_dvd.2 h3
  replace h2 := mt Function.isPeriodicPt_iff_minimalPeriod_dvd.2 h2
  generalize Function.minimalPeriod (next T) x = n at *
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> revert hd h3 h2 <;> decide

/-- The three angles of the link triangle. -/
private theorem sum_arg_edgeParameters {z : ℂ} (hz : 0 < z.im) :
    (∀ k, 0 < (_root_.UpperHalfSpace.edgeParameters z k).arg) ∧
      (_root_.UpperHalfSpace.edgeParameters z 0).arg +
        (_root_.UpperHalfSpace.edgeParameters z 1).arg +
        (_root_.UpperHalfSpace.edgeParameters z 2).arg = Real.pi := by
  obtain ⟨h0, h1, h2⟩ := dihedralAngle_eq_angle hz
  simp only [dihedralAngle, edgeInvariant_eq_edgeParameters hz (show (2 : Fin 4) ≠ 3 by decide),
    edgeInvariant_eq_edgeParameters hz (show (1 : Fin 4) ≠ 3 by decide),
    edgeInvariant_eq_edgeParameters hz (show (1 : Fin 4) ≠ 2 by decide)] at h0 h1 h2
  constructor
  · intro k
    have hk := im_edgeParameters_pos hz k
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hk.le)
      fun h => hk.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  · refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2).trans ?_
    rw [← EuclideanGeometry.angle_add_angle_add_angle_eq_pi z (zero_ne_one (α := ℂ))]
    ring

/-- The sum of the arguments of complex numbers with the product `1` is a multiple of `2π`. -/
private theorem exists_sum_arg_eq {α : Type*} {ζ : α → ℂ} (hζ : ∀ p, ζ p ≠ 0) {s : Multiset α}
    (h : (s.map ζ).prod = 1) : ∃ n : ℤ, (s.map fun p => (ζ p).arg).sum = n * (2 * Real.pi) := by
  have key : ∀ s : Multiset α, (((s.map fun p => (ζ p).arg).sum : ℝ) : Real.Angle) =
      ((s.map ζ).prod.arg : ℝ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Real.Angle.coe_add, ih, Multiset.map_cons,
        Multiset.prod_cons, Complex.arg_mul_coe_angle (hζ a)]
      exact Multiset.prod_ne_zero fun h => by
        obtain ⟨p, -, hp⟩ := Multiset.mem_map.1 h
        exact hζ p hp
  have h0 := key s
  rw [h, Complex.arg_one, Real.Angle.coe_zero, Real.Angle.coe_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩

/-- Value. The gluing equations of the figure-eight knot complement are the single equation
`z (z - 1) w (w - 1) = 1` for the edge invariants `z` and `w` of the two tetrahedra. -/
theorem isProper_figureEight_iff {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    {G : HyperbolicGluing (Fin 2)} (hG : G.toTetrahedralGluing = FigureEightKnot.gluing)
    (hv : G.idealVertex = ![![∞, (0 : ℂ), (1 : ℂ), z], ![∞, (1 : ℂ), w, (0 : ℂ)]]) :
    G.IsProper ↔ z * (z - 1) * (w * (w - 1)) = 1 := by
  set ζ : Fin 2 × Fin 3 → ℂ :=
    fun p => _root_.UpperHalfSpace.edgeParameters (![z, w] p.1) p.2 with hζ
  have hlab : ∀ x : Corner (Fin 2),
      edgeInvariant (G.idealVertex x.1.1) x.1.2.1 x.1.2.2 = ζ (lab x) := by
    rintro ⟨⟨t, a, b⟩, hab⟩
    rw [hv]
    fin_cases t
    · exact edgeInvariant_eq_edgeParameters hz hab
    · let σ : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
      have e : ![∞, ((1 : ℂ) : OnePoint ℂ), (w : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)] =
          ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (w : OnePoint ℂ)] ∘ σ := by
        funext i
        fin_cases i <;> rfl
      change edgeInvariant
        ![∞, ((1 : ℂ) : OnePoint ℂ), (w : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)] a b = _
      rw [e, edgeInvariant_comp_perm ((isIdealTetrahedron_iff_im_ne_zero _).2
        ⟨injective_vertices hw.ne', by rw [shapeParameter_infty_zero_one]; exact hw.ne'⟩) σ hab,
        edgeInvariant_eq_edgeParameters hw (σ.injective.ne hab)]
      refine congrArg _ ?_
      revert a b
      decide
  have h6 : ∀ x, Function.minimalPeriod (next FigureEightKnot.gluing) x = 6 := fun x =>
    minimalPeriod_next x (by revert x; decide)
  have key : ∀ x, (∃ m, G.IsEdgeCycle x m) ↔
      (((Multiset.range 6).map fun i => lab ((next FigureEightKnot.gluing)^[i] x)).map ζ).prod = 1 ∧
      (((Multiset.range 6).map fun i => lab ((next FigureEightKnot.gluing)^[i] x)).map
        fun p => (ζ p).arg).sum = 2 * Real.pi := by
    intro x
    have h := fun m => G.isEdgeCycle_iff x m
    simp only [hG, h6, hlab] at h
    simp only [h, exists_eq_left', Multiset.map_map]
    rfl
  obtain ⟨hα, hα'⟩ := sum_arg_edgeParameters hz
  obtain ⟨hβ, hβ'⟩ := sum_arg_edgeParameters hw
  have hne : ∀ p, ζ p ≠ 0 := by
    rintro ⟨t, k⟩ h
    fin_cases t
    · exact (im_edgeParameters_pos hz k).ne' (congrArg Complex.im h)
    · exact (im_edgeParameters_pos hw k).ne' (congrArg Complex.im h)
  have hz0 : z ≠ 0 := hne (0, 0)
  have hw0 : w ≠ 0 := hne (1, 0)
  have hz1 : z - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at hz
  have hw1 : w - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at hw
  have hz1' : 1 - z ≠ 0 := fun h => hz1 (by linear_combination -h)
  have hw1' : 1 - w ≠ 0 := fun h => hw1 (by linear_combination -h)
  have hA : (Multiset.map ζ {(0, 0), (0, 0), (0, 2), (1, 0), (1, 0), (1, 2)}).prod =
      z * (z - 1) * (w * (w - 1)) := by
    simp [hζ, _root_.UpperHalfSpace.edgeParameters]
    field_simp
  have hB : (Multiset.map ζ {(0, 1), (0, 1), (0, 2), (1, 1), (1, 1), (1, 2)}).prod =
      (z * (z - 1) * (w * (w - 1)))⁻¹ := by
    simp [hζ, _root_.UpperHalfSpace.edgeParameters]
    field_simp
    ring
  have hπ : ∀ (s : ℝ) (n : ℤ), s = n * (2 * Real.pi) → 0 < s → s < 4 * Real.pi →
      s = 2 * Real.pi := by
    intro s n hs h0 h4
    have h1 : (0 : ℝ) < n := by
      rw [hs] at h0
      exact pos_of_mul_pos_left h0 (by positivity)
    have h2 : (n : ℝ) < 2 := by
      rw [hs] at h4
      nlinarith [Real.pi_pos]
    have h3 : n = 1 := by
      have h1' : 0 < n := by exact_mod_cast h1
      have h2' : n < 2 := by exact_mod_cast h2
      omega
    rw [hs, h3, Int.cast_one, one_mul]
  have hα0 := hα 0
  have hα1 := hα 1
  have hα2 := hα 2
  have hβ0 := hβ 0
  have hβ1 := hβ 1
  have hβ2 := hβ 2
  constructor
  · intro h
    have h1 := ((key ⟨(0, 0, 1), by decide⟩).1 (h _)).1
    rcases lab_next ⟨(0, 0, 1), by decide⟩ with e | e <;> rw [e] at h1
    · exact hA.symm.trans h1
    · exact inv_eq_one.1 (hB.symm.trans h1)
  · intro h x
    rw [key]
    rcases lab_next x with e | e <;> rw [e]
    · refine ⟨hA.trans h, ?_⟩
      obtain ⟨n, hn⟩ := exists_sum_arg_eq hne (hA.trans h)
      refine hπ _ n hn ?_ ?_ <;>
      · simp [hζ]
        linarith
    · have h' := hB.trans (inv_eq_one.2 h)
      refine ⟨h', ?_⟩
      obtain ⟨n, hn⟩ := exists_sum_arg_eq hne h'
      refine hπ _ n hn ?_ ?_ <;>
      · simp [hζ]
        linarith

/-- Example. Two regular ideal tetrahedra, glued as in the complement of the figure-eight knot, fit
together around the edges. -/
theorem exists_isProper_figureEight :
    ∃ G : HyperbolicGluing (Fin 2),
      G.toTetrahedralGluing = FigureEightKnot.gluing ∧ G.IsProper := by
  have hω := im_omega_pos
  obtain ⟨G, hG, hv⟩ := exists_figureEight_shapes hω hω
  refine ⟨G, hG, (isProper_figureEight_iff hω hω hG hv).2 ?_⟩
  rw [omega_mul]
  norm_num

/-- Example. Other tetrahedra do not: the equation fails for `z = w = i`. -/
theorem exists_not_isProper_figureEight :
    ∃ G : HyperbolicGluing (Fin 2),
      G.toTetrahedralGluing = FigureEightKnot.gluing ∧ ¬ G.IsProper := by
  have hI : 0 < Complex.I.im := by simp
  obtain ⟨G, hG, hv⟩ := exists_figureEight_shapes hI hI
  refine ⟨G, hG, fun h => ?_⟩
  have := congrArg Complex.re ((isProper_figureEight_iff hI hI hG hv).1 h)
  norm_num at this

private def oneEdgePerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
    ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩]

/-- Two tetrahedra glued in such a way that all their edges become one. -/
private def oneEdgeGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1 + 1, ![0, 2, 1, 3] f.2)
  vertexMap f := if f.1 = 0 then oneEdgePerm f.2 else (oneEdgePerm (![0, 2, 1, 3] f.2))⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- Example. Two regular ideal tetrahedra all of whose edges become one edge do not fit together
around it, although the cycle transformation is the identity: the sum of the angles is `4π`. -/
theorem exists_cycleElement_eq_one_not_isProper :
    ∃ G : HyperbolicGluing (Fin 2), (∀ x, (next G.toTetrahedralGluing)^[12] x = x ∧
      G.cycleElement x 12 = 1) ∧ ∀ x m, ¬ G.IsEdgeCycle x m := by
  have hω := im_omega_pos
  obtain ⟨G, hG, hv⟩ := exists_hyperbolicGluing oneEdgeGluing
    (v := fun _ => ![∞, (0 : ℂ), (1 : ℂ), (⟨1 / 2, √3 / 2⟩ : ℂ)])
    (fun _ => injective_vertices hω.ne')
    (fun _ => by rw [shapeParameter_infty_zero_one]; exact hω.ne') (fun f => by
      have : Equiv.Perm.sign (oneEdgeGluing.vertexMap f) = -1 := by
        revert f
        decide
      rw [this, shapeParameter_infty_zero_one]
      have := mul_pos hω hω
      push_cast
      linarith)
  have hper : ∀ x : Corner (Fin 2), (next oneEdgeGluing)^[12] x = x ∧
      (next oneEdgeGluing)^[6] x ≠ x ∧ (next oneEdgeGluing)^[4] x ≠ x := by
    decide
  have hmin : ∀ x, Function.minimalPeriod (next oneEdgeGluing) x = 12 := by
    intro x
    obtain ⟨h12, h6, h4⟩ := hper x
    have hd := Function.IsPeriodicPt.minimalPeriod_dvd h12
    replace h6 := mt Function.isPeriodicPt_iff_minimalPeriod_dvd.2 h6
    replace h4 := mt Function.isPeriodicPt_iff_minimalPeriod_dvd.2 h4
    generalize Function.minimalPeriod (next oneEdgeGluing) x = n at *
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases n <;> revert hd h6 h4 <;> decide
  refine ⟨G, fun x => ?_, fun x m h => ?_⟩
  · have hx : (next G.toTetrahedralGluing)^[12] x = x := by
      rw [hG]
      exact (hper x).1
    refine ⟨hx, (G.cycleElement_eq_one_iff x hx).2 ?_⟩
    simp only [hv]
    rw [Finset.prod_congr rfl fun i _ =>
      edgeInvariant_regular ((next G.toTetrahedralGluing)^[i] x).2, Finset.prod_const,
      Finset.card_range]
    have h3 : (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 3 = -1 := by
      linear_combination ((⟨1 / 2, √3 / 2⟩ : ℂ) + 1) * omega_mul
    rw [show 12 = 3 * 4 from rfl, pow_mul, h3]
    norm_num
  · obtain ⟨hm, -, h⟩ := h
    rw [hG, hmin] at hm
    simp only [hv] at h
    rw [Finset.sum_congr rfl fun i _ =>
      dihedralAngle_regular ((next G.toTetrahedralGluing)^[i] x).2, Finset.sum_const,
      Finset.card_range, ← hm] at h
    norm_num at h
    linarith [Real.pi_pos]

/-- Three tetrahedra around a common edge. The two other faces of each of them are folded onto each
other. -/
private def ringGluing : TetrahedralGluing (Fin 3) where
  partner f := ![(f.1, 1), (f.1, 0), (f.1 + 2, 3), (f.1 + 1, 2)] f.2
  vertexMap f := ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- Example. The tetrahedra can fit together around one edge and not around another one. Here three
tetrahedra with the dihedral angle `2π / 3` at a common edge fill the space around it, but each of
them has another edge that belongs to no other tetrahedron. -/
theorem exists_isEdgeCycle_not_isProper :
    ∃ G : HyperbolicGluing (Fin 3), (∃ x m, G.IsEdgeCycle x m) ∧ ¬ G.IsProper := by
  obtain ⟨ζ, hζ, hζ3, hζ1, harg⟩ :
      ∃ ζ : ℂ, 0 < ζ.im ∧ ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ 3 * ζ.arg = 2 * Real.pi := by
    have h := omega_mul
    have harg := arg_omega
    have him := im_omega_pos
    generalize (⟨1 / 2, √3 / 2⟩ : ℂ) = ω at h harg him
    have h0 : ω ≠ 0 := fun h => by simp [h] at him
    refine ⟨ω * ω, ?_, ?_, fun h1 => ?_, ?_⟩
    · rw [show ω * ω = ω - 1 by linear_combination h]
      simpa using him
    · linear_combination (ω ^ 4 + ω ^ 3 - ω - 1) * h
    · simp [show ω = 2 by linear_combination h1 - h] at him
    · rw [(Complex.arg_mul_eq_add_arg_iff h0 h0).2, harg]
      · ring
      · rw [harg]
        constructor <;> linarith [Real.pi_pos]
  obtain ⟨G, hG, hv⟩ := exists_hyperbolicGluing ringGluing
    (v := fun _ => ![∞, (0 : ℂ), (1 : ℂ), ζ]) (fun _ => injective_vertices hζ.ne')
    (fun _ => by rw [shapeParameter_infty_zero_one]; exact hζ.ne') (fun f => by
      have : Equiv.Perm.sign (ringGluing.vertexMap f) = -1 := by
        revert f
        decide
      rw [this, shapeParameter_infty_zero_one]
      have := mul_pos hζ hζ
      push_cast
      linarith)
  refine ⟨G, ⟨⟨(0, 2, 3), by decide⟩, 3, (G.isEdgeCycle_iff _ _).2 ?_⟩, fun h => ?_⟩
  · have hx : ∀ i, edgeInvariant
        (G.idealVertex ((next G.toTetrahedralGluing)^[i] ⟨(0, 2, 3), by decide⟩).1.1)
        ((next G.toTetrahedralGluing)^[i] ⟨(0, 2, 3), by decide⟩).1.2.1
        ((next G.toTetrahedralGluing)^[i] ⟨(0, 2, 3), by decide⟩).1.2.2 = ζ := by
      intro i
      have : ((next G.toTetrahedralGluing)^[i] ⟨(0, 2, 3), by decide⟩).1.2 = (2, 3) := by
        rw [hG]
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          generalize (next ringGluing)^[i] ⟨(0, 2, 3), by decide⟩ = y at ih
          revert y
          decide
      rw [this, hv]
      exact edgeInvariant_eq_edgeParameters hζ (by decide)
    refine ⟨?_, ?_, ?_⟩
    · rw [hG]
      exact Function.minimalPeriod_eq_prime (by decide) (by decide)
    · simp [hx, hζ3]
    · simp [hx, harg]
  · obtain ⟨m, hm⟩ := h ⟨(0, 0, 1), by decide⟩
    obtain ⟨h1, h2, -⟩ := (G.isEdgeCycle_iff _ _).1 hm
    have hfix : Function.IsFixedPt (next G.toTetrahedralGluing) ⟨(0, 0, 1), by decide⟩ := by
      rw [hG]
      decide
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 hfix] at h1
    rw [← h1, Finset.prod_range_one, hv] at h2
    exact hζ1 ((edgeInvariant_eq_edgeParameters hζ (show (0 : Fin 4) ≠ 1 by decide)).symm.trans h2)

/-! ### The face pairings and their group -/

variable (G : HyperbolicGluing τ)

/-- Property. Two consecutive tetrahedra of the ring around an edge meet in the face between
them. -/
theorem cycleElement_image_inter (x : Corner τ) (n : ℕ) :
    let y (i : ℕ) : τ × Fin 4 × Fin 4 := ((next G.toTetrahedralGluing)^[i] x).1
    G.cycleElement x n '' idealSimplex (G.idealVertex (y n).1) ∩
        G.cycleElement x (n + 1) '' idealSimplex (G.idealVertex (y (n + 1)).1) =
      G.cycleElement x n '' face (G.idealVertex (y n).1) (y n).2.2 := by
  intro y
  set f : τ × Fin 4 := ((y n).1, (y n).2.2)
  have hy : (y (n + 1)).1 = (G.partner f).1 := by
    simp only [y, Function.iterate_succ_apply']
    rfl
  have hk : ∀ S, G.cycleElement x n '' S =
      G.cycleElement x (n + 1) '' (moebius (G.pairing f) '' S) := by
    intro S
    rw [← Set.image_comp]
    refine Set.image_congr fun p _ => ?_
    exact (congrArg (G.cycleElement x n) ((moebius (G.pairing f)).symm_apply_apply p)).symm
  rw [hy, hk, hk, ← Set.image_inter (G.cycleElement x (n + 1)).injective]
  exact congrArg _ ((G.image_inter f).trans (G.image_face f).symm)

section FigureEightTetrahedra

open FigureEightTetrahedra FigureEightTetrahedraSanity

/-- The combinatorics of Thurston's face pairings of the two tetrahedra. -/
private def thurstonGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1 + 1, f.2 + 2)
  vertexMap f :=
    let σ : Fin 4 → Equiv.Perm (Fin 4) :=
      ![⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
        ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
        ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
        ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩]
    if f.1 = 0 then σ f.2 else (σ (f.2 + 2))⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

private theorem omega_eq : omega = ⟨1 / 2, √3 / 2⟩ := by
  apply Complex.ext <;> simp [omega]

/-- Each of the two tetrahedra is the regular one, up to an isometry and the order of the
vertices. -/
private theorem exists_vertex_eq (t : Fin 2) : ∃ (σ : Equiv.Perm (Fin 4)) (g : SL(2, ℂ)),
    Equiv.Perm.sign σ = (![-1, 1] : Fin 2 → ℤˣ) t ∧ vertex t = fun i => moebiusAtInfinity g
      (![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (omega : OnePoint ℂ)] (σ i)) := by
  fin_cases t
  · refine ⟨⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩, 1, by decide, funext fun i => ?_⟩
    simp only [moebiusAtInfinity, map_one, one_smul]
    fin_cases i <;> rfl
  · refine ⟨⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩,
      ⟨!![Complex.I, -Complex.I * (omega + 1); 0, -Complex.I], by simp⟩, by decide,
      funext fun i => ?_⟩
    fin_cases i
    · exact (moebius_coe rfl (x := omega) (y := 1) (by simp) (by ring)).symm
    · exact (moebius_coe rfl (x := 1) (y := omega) (by simp) (by ring)).symm
    · exact (moebius_coe rfl (x := 0) (y := omega + 1) (by simp) (by ring)).symm
    · exact (moebius_infty_eq_infty rfl rfl).symm

/-- Example. The two regular ideal tetrahedra of the figure-eight knot complement in their places
side by side, with the face pairings that Thurston found, are a proper gluing, and the face pairings
generate its group. -/
theorem exists_figureEightTetrahedra : ∃ G : HyperbolicGluing (Fin 2), G.idealVertex = vertex ∧
    (∀ j, moebius (G.pairing (0, j)) = moebius (facePairing j)) ∧ G.IsProper ∧
      G.group = Subgroup.closure (Set.range fun j => moebius (facePairing j)) := by
  have hω : 0 < omega.im := omega_im_pos
  set V : Fin 4 → OnePoint ℂ := ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
    (omega : OnePoint ℂ)] with hV
  have hVi : Function.Injective V := injective_vertices hω.ne'
  have hVs : Hyperbolic.shapeParameter V = omega := shapeParameter_infty_zero_one omega
  have hv : ∀ t, Function.Injective (vertex t) := by
    intro t
    obtain ⟨σ, g, -, h⟩ := exists_vertex_eq t
    rw [h]
    exact (MulAction.injective _).comp (hVi.comp σ.injective)
  have hs : ∀ t, 0 < ((![-1, 1] : Fin 2 → ℤˣ) t : ℤ) *
      (Hyperbolic.shapeParameter (vertex t)).im := by
    intro t
    obtain ⟨σ, g, hσ, h⟩ := exists_vertex_eq t
    obtain ⟨c, hc, e⟩ := exists_im_shapeParameter_comp_perm σ V hVi
    have e' : Hyperbolic.shapeParameter (vertex t) = Hyperbolic.shapeParameter (V ∘ σ) := by
      rw [h]
      exact shapeParameter_smul g (V ∘ σ)
    rw [e', e, hσ, hVs]
    rcases Int.units_eq_one_or ((![-1, 1] : Fin 2 → ℤˣ) t) with h | h <;> rw [h] <;>
      simpa using mul_pos hc hω
  have hne : ∀ t, (Hyperbolic.shapeParameter (vertex t)).im ≠ 0 := fun t =>
    right_ne_zero_of_mul (hs t).ne'
  obtain ⟨G, hG, hGv⟩ := exists_hyperbolicGluing thurstonGluing hv hne fun f => by
    have h1 : Equiv.Perm.sign (thurstonGluing.vertexMap f) = 1 ∧ (![-1, 1] : Fin 2 → ℤˣ) f.1 *
        (![-1, 1] : Fin 2 → ℤˣ) (thurstonGluing.partner f).1 = -1 := by
      revert f
      decide
    have h2 := mul_pos (hs f.1) (hs (thurstonGluing.partner f).1)
    have h3 := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) h1.2
    push_cast at h3
    rw [h1.1]
    push_cast
    rw [mul_mul_mul_comm, h3] at h2
    linarith
  have hpair : ∀ j, moebius (G.pairing (0, j)) = moebius (facePairing j) := by
    intro j
    refine moebius_eq_of_eq (G.idealVertex_injective 0) j fun i hi => ?_
    rw [G.pairing_idealVertex (0, j) i hi, hG, hGv, facePairing_vertex hi]
    refine congrArg (vertex 1) ?_
    revert i j
    decide
  refine ⟨G, hGv, hpair, fun x => ⟨6, ?_⟩, ?_⟩
  · have he : ∀ (t : Fin 2) {a b : Fin 4}, a ≠ b → edgeInvariant (G.idealVertex t) a b = omega := by
      intro t a b hab
      obtain ⟨σ, g, -, h⟩ := exists_vertex_eq t
      have hVt : IsIdealTetrahedron (idealSimplex V) :=
        (isIdealTetrahedron_iff_im_ne_zero V).2 ⟨hVi, by rw [hVs]; exact hω.ne'⟩
      rw [hGv, h]
      refine (edgeInvariant_moebius (v := V ∘ σ) (by rwa [idealSimplex_comp_equiv]) g hab).trans ?_
      rw [edgeInvariant_comp_perm hVt σ hab, hV, omega_eq]
      exact edgeInvariant_regular (σ.injective.ne hab)
    refine (G.isEdgeCycle_iff x 6).2 ⟨?_, ?_, ?_⟩
    · rw [hG]
      refine minimalPeriod_next x ?_
      revert x
      decide
    · refine (Finset.prod_congr rfl fun i _ =>
        he _ ((next G.toTetrahedralGluing)^[i] x).2).trans ?_
      rw [Finset.prod_const, Finset.card_range]
      linear_combination (omega ^ 3 - 1) * omega_pow_three
    · refine (Finset.sum_congr rfl fun i _ => congrArg Complex.arg
        (he _ ((next G.toTetrahedralGluing)^[i] x).2)).trans ?_
      rw [Finset.sum_const, Finset.card_range, omega_eq, arg_omega, nsmul_eq_mul]
      push_cast
      ring
  · refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
    · have h : ∀ j, moebius (G.pairing (0, j)) ∈
          Subgroup.closure (Set.range fun j => moebius (facePairing j)) := fun j => by
        rw [hpair]
        exact Subgroup.subset_closure ⟨j, rfl⟩
      rintro _ ⟨⟨t, b⟩, rfl⟩
      fin_cases t
      · exact h b
      · have e := G.moebius_pairing_partner (G.partner (1, b))
        have e' : G.partner (1, b) = (0, b + 2) := by rw [hG]; rfl
        rw [G.partner_partner, e'] at e
        change moebius (G.pairing (1, b)) ∈ _
        rw [e]
        exact inv_mem (h _)
    · rintro _ ⟨j, rfl⟩
      exact Subgroup.subset_closure ⟨(0, j), hpair j⟩

end FigureEightTetrahedra

/-! ### The glued space and the orbit space -/

/-- Value. The natural map takes a point of a tetrahedron to its orbit. -/
theorem toOrbitSpace_toSpace (t : τ) (p : idealSimplex (G.idealVertex t)) :
    G.toOrbitSpace (G.toSpace ⟨t, p⟩) = Quotient.mk _ p.1 :=
  rfl

/-- Property. The natural map is continuous. -/
theorem continuous_toOrbitSpace : Continuous G.toOrbitSpace :=
  continuous_quot_lift _ (continuous_quotient_mk'.comp (continuous_sigma fun _ =>
    continuous_subtype_val))

/-- Property. The natural map is surjective exactly when the images of the tetrahedra under the
group cover hyperbolic space. -/
theorem surjective_toOrbitSpace_iff : Function.Surjective G.toOrbitSpace ↔
    ∀ p, ∃ g ∈ G.group, ∃ t, g p ∈ idealSimplex (G.idealVertex t) := by
  constructor
  · intro h p
    obtain ⟨x, hx⟩ := h (Quotient.mk _ p)
    induction x using Quot.ind with
    | mk x =>
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hx)
      have hg' : g.1 p = x.2.1 := hg
      exact ⟨g.1, g.2, x.1, hg' ▸ x.2.2⟩
  · intro h q
    induction q using Quotient.ind with
    | _ p =>
      obtain ⟨g, hg, t, hp⟩ := h p
      exact ⟨Quot.mk _ ⟨t, g p, hp⟩, Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨g, hg⟩, rfl⟩)⟩

/-- The coefficients of a point of an ideal tetrahedron are determined. -/
private theorem coeff_eq (t : τ) {c d : Fin 4 → ℝ}
    (h : ∑ i, c i • idealPointMatrix (G.idealVertex t i) =
      ∑ i, d i • idealPointMatrix (G.idealVertex t i)) : c = d := by
  obtain ⟨w, hw, e⟩ := G.isIdealTetrahedron t
  have hli := Fintype.linearIndependent_iff.1
    (linearIndependent_idealPointMatrix_of_idealSimplex_eq hw e) (fun i => c i - d i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact funext fun i => sub_eq_zero.1 (hli i)

private theorem mem_face_partner_iff {f : τ × Fin 4} {p : Hyperbolic.UpperHalfSpace}
    (hp : ∀ b, p ∈ face (G.idealVertex f.1) b ↔ b = f.2) (b : Fin 4) :
    moebius (G.pairing f) p ∈ face (G.idealVertex (G.partner f).1) b ↔ b = (G.partner f).2 := by
  have h0 : moebius (G.pairing f) p ∈ face (G.idealVertex (G.partner f).1) (G.partner f).2 := by
    rw [← G.image_face]
    exact ⟨p, (hp _).2 rfl, rfl⟩
  refine ⟨?_, fun h => h ▸ h0⟩
  rintro ⟨c, hc, hcb, e⟩
  obtain ⟨d, -, hda, e'⟩ := h0
  obtain rfl := coeff_eq G _ (e.symm.trans e')
  obtain ⟨j, rfl⟩ := (G.vertexMap f).surjective b
  have h : moebius (G.pairing f) p ∈
      face (fun i => moebiusAtInfinity (G.pairing f) (G.idealVertex f.1 i)) j := by
    refine ⟨c ∘ G.vertexMap f, fun i => hc _, hcb, e.trans ?_⟩
    rw [← Equiv.sum_comp (G.vertexMap f)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = f.2
    · rw [hi, Function.comp_apply, G.vertexMap_self, hda, zero_smul, zero_smul]
    · rw [← G.pairing_idealVertex f i hi]
      rfl
  rw [← moebius_image_face] at h
  obtain ⟨q, hq, hqp⟩ := h
  rw [(moebius (G.pairing f)).injective hqp, hp] at hq
  rw [hq, G.vertexMap_self]

/-- Property. A point that is on one face only is identified with one other point of the
tetrahedra: its image under the face pairing. -/
theorem toSpace_eq_toSpace_iff {x y : Σ t, idealSimplex (G.idealVertex t)} {a : Fin 4}
    (hx : ∀ b, x.2.1 ∈ face (G.idealVertex x.1) b ↔ b = a) :
    G.toSpace x = G.toSpace y ↔ y = x ∨
      y.1 = (G.partner (x.1, a)).1 ∧ y.2.1 = moebius (G.pairing (x.1, a)) x.2.1 := by
  constructor
  · have key : ∀ f : τ × Fin 4, ∀ p : Hyperbolic.UpperHalfSpace,
        moebius (G.pairing (G.partner f)) (moebius (G.pairing f) p) = p := by
      intro f p
      rw [G.moebius_pairing_partner]
      exact (moebius (G.pairing f)).symm_apply_apply p
    have hr : ∀ u v, G.Glued u v → G.Glued v u := by
      rintro ⟨s, p, hp⟩ ⟨t, q, hq⟩ ⟨b, hb, rfl, rfl⟩
      refine ⟨(G.partner (s, b)).2, ?_, congrArg Prod.fst (G.partner_partner (s, b)), key (s, b) p⟩
      rw [← G.image_face (s, b)]
      exact ⟨p, hb, rfl⟩
    let P : (Σ t, idealSimplex (G.idealVertex t)) → Prop := fun z => z = x ∨
      z.1 = (G.partner (x.1, a)).1 ∧ z.2.1 = moebius (G.pairing (x.1, a)) x.2.1
    have hP : ∀ u v, G.Glued u v → P u → P v := by
      rintro u v ⟨b, hb, h1, h2⟩ (rfl | ⟨h3, h4⟩)
      · obtain rfl := (hx b).1 hb
        exact Or.inr ⟨h1.symm, h2.symm⟩
      · obtain ⟨s, p, hp⟩ := u
        obtain ⟨t, q, hq⟩ := v
        obtain ⟨w, z, hz⟩ := x
        dsimp only at *
        subst h3 h4
        obtain rfl := (mem_face_partner_iff G (f := (w, a)) hx b).1 hb
        obtain rfl : w = t := (congrArg Prod.fst (G.partner_partner (w, a))).symm.trans h1
        obtain rfl : z = q := (key (w, a) z).symm.trans h2
        exact Or.inl rfl
    intro h
    have : (Quot.lift P fun u v h => propext ⟨hP u v h, hP v u (hr u v h)⟩ : G.Space → Prop)
        (G.toSpace x) := Or.inl rfl
    rw [h] at this
    exact this
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · exact Quot.sound ⟨a, (hx a).2 rfl, h1.symm, h2.symm⟩

/-- Property. A point that is on no face is identified with no other point of the tetrahedra. -/
theorem eq_of_toSpace_eq {x y : Σ t, idealSimplex (G.idealVertex t)}
    (hx : ∀ a, x.2.1 ∉ face (G.idealVertex x.1) a) (h : G.toSpace x = G.toSpace y) :
    y = x := by
  let P : G.Space → Prop := Quot.lift (fun z => z = x) (by
    rintro u ⟨t, q⟩ ⟨a, hu, rfl, hq⟩
    refine propext ⟨?_, ?_⟩
    · rintro rfl
      exact absurd hu (hx a)
    · rintro rfl
      refine absurd ?_ (hx (G.partner (u.1, a)).2)
      rw [← G.image_face (u.1, a)]
      exact ⟨u.2, hu, hq⟩)
  have hP : P (G.toSpace x) := rfl
  rw [h] at hP
  exact hP

/-- One tetrahedron whose faces are glued in pairs by folding along two opposite edges. -/
private def foldGluing : TetrahedralGluing Unit where
  partner f := (f.1, ![1, 0, 3, 2] f.2)
  vertexMap f := ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- A point of the tetrahedron with the vertices `∞`, `0`, `1`, `z` that is high enough over the
interior of the triangle `0`, `1`, `z` is in the interior. -/
private theorem exists_pos_of_weights {z : ℂ} {p : Hyperbolic.UpperHalfSpace} {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hxy : x + y < 1) (hre : p.z.re = x + y * z.re) (him : p.z.im = y * z.im)
    (ht : 1 + Complex.normSq z < p.t) :
    ∃ c : Fin 4 → ℝ, (∀ i, 0 < c i) ∧ HalfSpaceAux.herm p.z p.t = ∑ i, c i • idealPointMatrix
      (![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] i) := by
  have hp := p.t_pos
  have hz := Complex.normSq_nonneg z
  have hpz := Complex.normSq_nonneg p.z
  refine ⟨![(Complex.normSq p.z + p.t ^ 2 - x - y * Complex.normSq z) / p.t, (1 - x - y) / p.t,
    x / p.t, y / p.t], fun i => ?_, ?_⟩
  · fin_cases i
    · exact div_pos (by nlinarith) hp
    · exact div_pos (by linarith) hp
    · exact div_pos hx hp
    · exact div_pos hy hp
  · rw [sum_smul_idealPointMatrix_infty]
    have htc : (p.t : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hz' : p.z = x + y * z := by apply Complex.ext <;> simp [hre, him]
    have hz'' := congrArg (starRingEnd ℂ) hz'
    simp only [map_add, map_mul, Complex.conj_ofReal] at hz''
    ext i j
    fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm]
    · field_simp
      ring
    · rw [hz']
      field_simp
    · rw [hz'']
      field_simp
    · field_simp
      ring

/-- Example. If the tetrahedra do not fit together, the natural map need not be injective: folding
the tetrahedron with the vertices `∞`, `0`, `1`, `2i` gives a group that contains the dilation by `1
/ 16`, which moves points of the interior to other ones. -/
theorem exists_not_injective_toOrbitSpace :
    ∃ G : HyperbolicGluing Unit, ¬ G.IsProper ∧ ¬ Function.Injective G.toOrbitSpace := by
  have hz : 0 < (2 * Complex.I).im := by simp
  obtain ⟨G, hG, hv⟩ := exists_hyperbolicGluing foldGluing
    (v := fun _ => ![∞, (0 : ℂ), (1 : ℂ), (2 * Complex.I : ℂ)])
    (fun _ => injective_vertices hz.ne')
    (fun _ => by rw [shapeParameter_infty_zero_one]; exact hz.ne') (fun f => by
      have : Equiv.Perm.sign (foldGluing.vertexMap f) = -1 := by
        revert f
        decide
      rw [this, shapeParameter_infty_zero_one]
      have := mul_pos hz hz
      push_cast
      linarith)
  let M : SL(2, ℂ) := ⟨!![(1 - Complex.I) / 2, 0; 0, 1 + Complex.I], by
    rw [Matrix.det_fin_two_of]
    linear_combination -(1 / 2 : ℂ) * Complex.I_sq⟩
  have hne : 1 + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hM : moebius (G.pairing ((), 2)) = moebius M := by
    refine moebius_eq_of_eq (G.idealVertex_injective ()) 2 fun i hi => ?_
    rw [G.pairing_idealVertex ((), 2) i hi, hG, hv]
    fin_cases i
    · exact (moebius_infty_eq_infty rfl rfl).symm
    · exact (moebius_coe rfl (by simpa using hne) (by simp)).symm
    · exact absurd rfl hi
    · refine (moebius_coe rfl (by simpa using hne) ?_).symm
      linear_combination -Complex.I_sq
  refine ⟨G, fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, hm⟩ := h ⟨((), 3, 2), by decide⟩
    obtain ⟨h1, h2, -⟩ := (G.isEdgeCycle_iff _ _).1 hm
    have hfix : Function.IsFixedPt (next G.toTetrahedralGluing) ⟨((), 3, 2), by decide⟩ := by
      rw [hG]
      decide
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 hfix] at h1
    rw [← h1, Finset.prod_range_one, hv] at h2
    have := (edgeInvariant_eq_edgeParameters hz (show (3 : Fin 4) ≠ 2 by decide)).symm.trans h2
    simpa [_root_.UpperHalfSpace.edgeParameters] using congrArg Complex.im this
  · let N : SL(2, ℂ) := ⟨!![-1 / 4, 0; 0, -4], by rw [Matrix.det_fin_two_of]; norm_num⟩
    have h4 : M ^ 4 = N := by
      have e1 : ((1 - Complex.I) / 2) ^ 4 = -1 / 4 := by
        linear_combination (Complex.I ^ 2 / 16 - Complex.I / 4 + 5 / 16) * Complex.I_sq
      have e2 : (1 + Complex.I) ^ 4 = -4 := by
        linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * Complex.I_sq
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_pow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, N, pow_succ] at e1 e2 ⊢
      · exact e1
      · exact e2
    set p := Hyperbolic.UpperHalfSpace.mk ⟨1 / 4, 1 / 4⟩ 160 (by norm_num)
    set q := Hyperbolic.UpperHalfSpace.mk ⟨1 / 64, 1 / 64⟩ 10 (by norm_num)
    have hpq : (moebius M ^ 4) p = q := by
      rw [← map_pow, h4, moebius_apply]
      refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
      · have e : (⟨1 / 64, 1 / 64⟩ : ℂ) = 1 / 16 * ⟨1 / 4, 1 / 4⟩ := by
          apply Complex.ext <;> norm_num
        rw [Hyperbolic.UpperHalfSpace.smul_z]
        change _ = (⟨1 / 64, 1 / 64⟩ : ℂ)
        rw [e]
        simp [Hyperbolic.UpperHalfSpace.denom, p, N, Complex.conj_ofNat]
        ring
      · rw [Hyperbolic.UpperHalfSpace.smul_t]
        norm_num [Hyperbolic.UpperHalfSpace.denom, p, q, N]
    obtain ⟨c, hc, hp⟩ := exists_pos_of_weights (z := 2 * Complex.I) (p := p) (x := 1 / 4)
      (y := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by simp [p]) (by simp [p]; norm_num)
      (by simp [p]; norm_num)
    obtain ⟨d, hd, hq⟩ := exists_pos_of_weights (z := 2 * Complex.I) (p := q) (x := 1 / 64)
      (y := 1 / 128) (by norm_num) (by norm_num) (by norm_num) (by simp [q]) (by simp [q]; norm_num)
      (by simp [q]; norm_num)
    rw [← congrFun hv ()] at hp hq
    have hMG : moebius M ∈ G.group := Subgroup.subset_closure ⟨((), 2), hM⟩
    have hpq' : (⟨(), q, d, fun i => (hd i).le, hq⟩ : Σ t, idealSimplex (G.idealVertex t)) =
        ⟨(), p, c, fun i => (hc i).le, hp⟩ := by
      refine eq_of_toSpace_eq G (fun a ha => ?_) (h ?_)
      · obtain ⟨e, -, he, hpe⟩ := ha
        obtain rfl := coeff_eq G () (hp.symm.trans hpe)
        exact (hc a).ne' he
      · exact (Quotient.sound (MulAction.orbitRel_apply.2
          ⟨⟨moebius M ^ 4, pow_mem hMG 4⟩, hpq⟩)).symm
    have := congrArg (fun x => x.2.1.t) hpq'
    norm_num [p, q] at this

end Published2.HyperbolicGluing.Group.Sanity
