import Canon.Topology.Category.DeltaGenerated.Quillen.Cube
import Canon.Topology.Category.DeltaGenerated.Quillen.Lift

universe u

namespace DeltaGeneratedQuillen

open Topology unitInterval

/-- The open box `Iⁿ × {0} ∪ ∂Iⁿ × I` inside the cylinder `Iⁿ × I`. -/
def openBox (n : ℕ) : Set ((I^(Fin n)) × I) := {z | z.2 = 0 ∨ z.1 ∈ Cube.boundary (Fin n)}

/-- Centred coordinates `2 c - 1 ∈ [-1, 1]ⁿ` of a point `c` of `Iⁿ`. -/
noncomputable def centred {n : ℕ} (c : I^(Fin n)) : Fin n → ℝ := fun k => 2 * (c k : ℝ) - 1

/-- The centred coordinates are continuous. -/
theorem continuous_centred (n : ℕ) : Continuous (centred (n := n)) :=
  continuous_pi fun k =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply k))).sub
      continuous_const

/-- Each centred coordinate lies in `[-1, 1]`. -/
theorem abs_centred_le {n : ℕ} (c : I^(Fin n)) (k : Fin n) : |centred c k| ≤ 1 := by
  have h0 := unitInterval.nonneg (c k)
  have h1 := unitInterval.le_one (c k)
  rw [abs_le]
  constructor <;> simp only [centred] <;> linarith

/-- The sup norm of the centred coordinates is at most `1`. -/
theorem norm_centred_le {n : ℕ} (c : I^(Fin n)) : ‖centred c‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    rw [Real.norm_eq_abs]
    exact abs_centred_le c k

/-- Each centred coordinate is bounded by the sup norm. -/
theorem abs_centred_le_norm {n : ℕ} (c : I^(Fin n)) (k : Fin n) :
    |centred c k| ≤ ‖centred c‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (centred c) k

/-- The ray parameter of a point `z = (c, t)` of the cylinder: the point is `(1 - λ) w + λ P`
for the point `w` where the ray from `P` through `z` meets the open box, with
`λ = min (t / 2) (1 - ‖2 c - 1‖)`. -/
noncomputable def rayParam {n : ℕ} (z : (I^(Fin n)) × I) : ℝ :=
  min ((z.2 : ℝ) / 2) (1 - ‖centred z.1‖)

/-- The ray parameter is continuous. -/
theorem continuous_rayParam (n : ℕ) : Continuous (rayParam (n := n)) :=
  ((continuous_subtype_val.comp continuous_snd).div_const 2).min
    (continuous_const.sub (continuous_norm.comp ((continuous_centred n).comp continuous_fst)))

/-- The ray parameter is nonnegative. -/
theorem rayParam_nonneg {n : ℕ} (z : (I^(Fin n)) × I) : 0 ≤ rayParam z :=
  le_min (by linarith [unitInterval.nonneg z.2]) (by linarith [norm_centred_le z.1])

/-- The ray parameter is at most half the height. -/
theorem rayParam_le_half_height {n : ℕ} (z : (I^(Fin n)) × I) : rayParam z ≤ (z.2 : ℝ) / 2 :=
  min_le_left _ _

/-- The ray parameter is at most `1 - ‖2 c - 1‖`. -/
theorem rayParam_le_norm {n : ℕ} (z : (I^(Fin n)) × I) : rayParam z ≤ 1 - ‖centred z.1‖ :=
  min_le_right _ _

/-- The ray parameter is at most `1 / 2`. -/
theorem rayParam_le_half {n : ℕ} (z : (I^(Fin n)) × I) : rayParam z ≤ 1 / 2 := by
  linarith [rayParam_le_half_height z, unitInterval.le_one z.2]

/-- The ray parameter vanishes on the open box. -/
theorem rayParam_eq_zero {n : ℕ} {z : (I^(Fin n)) × I} (hz : z ∈ openBox n) : rayParam z = 0 := by
  refine le_antisymm ?_ (rayParam_nonneg z)
  rcases hz with h | ⟨k, hk⟩
  · refine (rayParam_le_half_height z).trans ?_
    rw [h, Set.Icc.coe_zero, zero_div]
  · refine (rayParam_le_norm z).trans ?_
    have hk1 : 1 ≤ |centred z.1 k| := by
      rcases hk with h | h <;> norm_num [centred, h]
    linarith [abs_centred_le_norm z.1 k]

/-- `1 - λ` is positive. -/
theorem one_sub_rayParam_pos {n : ℕ} (z : (I^(Fin n)) × I) : 0 < 1 - rayParam z := by
  linarith [rayParam_le_half z]

/-- The first coordinates of `boxProj`, before clamping: `(c - λ / 2) / (1 - λ)`. -/
noncomputable def boxProjSide {n : ℕ} (z : (I^(Fin n)) × I) (k : Fin n) : ℝ :=
  ((z.1 k : ℝ) - rayParam z / 2) / (1 - rayParam z)

/-- The last coordinate of `boxProj`, before clamping: `(t - 2 λ) / (1 - λ)`. -/
noncomputable def boxProjHeight {n : ℕ} (z : (I^(Fin n)) × I) : ℝ :=
  ((z.2 : ℝ) - 2 * rayParam z) / (1 - rayParam z)

/-- The side coordinates of `boxProj` lie in `[0, 1]` before clamping. -/
theorem boxProjSide_mem {n : ℕ} (z : (I^(Fin n)) × I) (k : Fin n) :
    0 ≤ boxProjSide z k ∧ boxProjSide z k ≤ 1 := by
  have hpos := one_sub_rayParam_pos z
  have hk := (abs_le.1 ((abs_centred_le_norm z.1 k).trans
    (by linarith [rayParam_le_norm z] : ‖centred z.1‖ ≤ 1 - rayParam z)))
  simp only [centred] at hk
  refine ⟨div_nonneg (by linarith [hk.1]) hpos.le, (div_le_one hpos).2 (by linarith [hk.2])⟩

/-- The height of `boxProj` lies in `[0, 1]` before clamping. -/
theorem boxProjHeight_mem {n : ℕ} (z : (I^(Fin n)) × I) :
    0 ≤ boxProjHeight z ∧ boxProjHeight z ≤ 1 := by
  have hpos := one_sub_rayParam_pos z
  have h1 := rayParam_le_half_height z
  have h2 := rayParam_nonneg z
  have h3 := unitInterval.le_one z.2
  exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩

/-- The radial projection of the cylinder onto the open box, from the point `P`. -/
noncomputable def boxProj (n : ℕ) : C((I^(Fin n)) × I, (I^(Fin n)) × I) :=
  ⟨fun z => (fun k => clamp (boxProjSide z k), clamp (boxProjHeight z)), by
    have hne : ∀ z : (I^(Fin n)) × I, 1 - rayParam z ≠ 0 := fun z =>
      (one_sub_rayParam_pos z).ne'
    have hc : Continuous fun z : (I^(Fin n)) × I => 1 - rayParam z :=
      continuous_const.sub (continuous_rayParam n)
    refine Continuous.prodMk (continuous_pi fun k => clamp.continuous.comp ?_)
      (clamp.continuous.comp ?_)
    · exact ((continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)).sub
        ((continuous_rayParam n).div_const 2)).div hc hne
    · exact ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_const.mul (continuous_rayParam n))).div hc hne⟩

/-- `boxProj` on the side coordinates, as a real number. -/
theorem coe_boxProj_fst {n : ℕ} (z : (I^(Fin n)) × I) (k : Fin n) :
    ((boxProj n z).1 k : ℝ) = boxProjSide z k :=
  coe_clamp_of_mem (boxProjSide_mem z k).1 (boxProjSide_mem z k).2

/-- `boxProj` on the height, as a real number. -/
theorem coe_boxProj_snd {n : ℕ} (z : (I^(Fin n)) × I) :
    ((boxProj n z).2 : ℝ) = boxProjHeight z :=
  coe_clamp_of_mem (boxProjHeight_mem z).1 (boxProjHeight_mem z).2

/-- `boxProj` is the identity on the open box. -/
theorem boxProj_of_mem {n : ℕ} {z : (I^(Fin n)) × I} (hz : z ∈ openBox n) : boxProj n z = z := by
  have h0 := rayParam_eq_zero hz
  refine Prod.ext (funext fun k => Subtype.ext ?_) (Subtype.ext ?_)
  · rw [coe_boxProj_fst, boxProjSide, h0]
    ring
  · rw [coe_boxProj_snd, boxProjHeight, h0]
    ring

/-- If the sup norm of the centred coordinates exceeds `1 / 2`, some coordinate attains it. -/
theorem exists_abs_centred_eq {n : ℕ} (c : I^(Fin n)) (h : 1 / 2 < ‖centred c‖) :
    ∃ k, |centred c k| = ‖centred c‖ := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have : ‖centred c‖ ≤ 0 := (pi_norm_le_iff_of_nonneg le_rfl).2 fun k => isEmptyElim k
    linarith
  · obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => |centred c k|)
      Finset.univ_nonempty
    refine ⟨k, le_antisymm (abs_centred_le_norm c k) ?_⟩
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact hk j (Finset.mem_univ j)

/-- `boxProj` lands in the open box. -/
theorem boxProj_mem {n : ℕ} (z : (I^(Fin n)) × I) : boxProj n z ∈ openBox n := by
  by_cases h : (z.2 : ℝ) / 2 ≤ 1 - ‖centred z.1‖
  · have hl : rayParam z = (z.2 : ℝ) / 2 := min_eq_left h
    left
    apply Subtype.ext
    rw [coe_boxProj_snd, boxProjHeight, hl, Set.Icc.coe_zero]
    ring
  · rw [not_le] at h
    have hl : rayParam z = 1 - ‖centred z.1‖ := min_eq_right h.le
    have hN : 1 / 2 < ‖centred z.1‖ := by linarith [unitInterval.le_one z.2]
    obtain ⟨k, hk⟩ := exists_abs_centred_eq z.1 hN
    right
    refine ⟨k, ?_⟩
    have hpos : 0 < ‖centred z.1‖ := by linarith
    rcases (abs_eq hpos.le).1 hk with h1 | h1
    · right
      apply Subtype.ext
      rw [coe_boxProj_fst, boxProjSide, hl, Set.Icc.coe_one]
      simp only [centred] at h1
      rw [show 1 - (1 - ‖centred z.1‖) = ‖centred z.1‖ by ring, div_eq_one_iff_eq hpos.ne']
      linarith
    · left
      apply Subtype.ext
      rw [coe_boxProj_fst, boxProjSide, hl, Set.Icc.coe_zero]
      simp only [centred] at h1
      rw [div_eq_zero_iff]
      left
      linarith

/-- The sweep `(w, s) ↦ (1 - s / 2) boxProj w + (s / 2) P`, clamped into the cylinder. -/
noncomputable def raySweep (n : ℕ) : C(((I^(Fin n)) × I) × I, (I^(Fin n)) × I) :=
  ⟨fun q => (fun k => clamp ((1 - (q.2 : ℝ) / 2) * ((boxProj n q.1).1 k : ℝ) + (q.2 : ℝ) / 4),
    clamp ((1 - (q.2 : ℝ) / 2) * ((boxProj n q.1).2 : ℝ) + (q.2 : ℝ))), by
    have hb := (boxProj n).continuous.comp (continuous_fst (X := (I^(Fin n)) × I) (Y := I))
    have hs : Continuous fun q : ((I^(Fin n)) × I) × I => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.prodMk (continuous_pi fun k => clamp.continuous.comp ?_)
      (clamp.continuous.comp ?_)
    · exact ((continuous_const.sub (hs.div_const 2)).mul (continuous_subtype_val.comp
        ((continuous_apply k).comp (continuous_fst.comp hb)))).add (hs.div_const 4)
    · exact ((continuous_const.sub (hs.div_const 2)).mul
        (continuous_subtype_val.comp (continuous_snd.comp hb))).add hs⟩

/-- At the sweep time `0`, the sweep is the projection onto the open box. -/
theorem raySweep_zero {n : ℕ} (w : (I^(Fin n)) × I) : raySweep n (w, 0) = boxProj n w := by
  refine Prod.ext (funext fun k => ?_) ?_
  · change clamp ((1 - ((0 : I) : ℝ) / 2) * ((boxProj n w).1 k : ℝ) + ((0 : I) : ℝ) / 4) = _
    rw [Set.Icc.coe_zero, show (1 - (0 : ℝ) / 2) * ((boxProj n w).1 k : ℝ) + 0 / 4 =
      ((boxProj n w).1 k : ℝ) by ring, clamp_val]
  · change clamp ((1 - ((0 : I) : ℝ) / 2) * ((boxProj n w).2 : ℝ) + ((0 : I) : ℝ)) = _
    rw [Set.Icc.coe_zero, show (1 - (0 : ℝ) / 2) * ((boxProj n w).2 : ℝ) + 0 =
      ((boxProj n w).2 : ℝ) by ring, clamp_val]

/-- The sweep time of a point: twice its ray parameter. -/
noncomputable def sweepTime {n : ℕ} (z : (I^(Fin n)) × I) : I := clamp (2 * rayParam z)

/-- The sweep time, as a real number. -/
theorem coe_sweepTime {n : ℕ} (z : (I^(Fin n)) × I) : (sweepTime z : ℝ) = 2 * rayParam z :=
  coe_clamp_of_mem (by linarith [rayParam_nonneg z]) (by linarith [rayParam_le_half z])

/-- Every point of the cylinder is swept from its projection at its sweep time. -/
theorem raySweep_boxProj {n : ℕ} (z : (I^(Fin n)) × I) :
    raySweep n (boxProj n z, sweepTime z) = z := by
  have hb := boxProj_of_mem (boxProj_mem z)
  have hne := (one_sub_rayParam_pos z).ne'
  refine Prod.ext (funext fun k => ?_) ?_
  · change clamp ((1 - (sweepTime z : ℝ) / 2) * ((boxProj n (boxProj n z)).1 k : ℝ) +
      (sweepTime z : ℝ) / 4) = z.1 k
    rw [hb, coe_sweepTime, coe_boxProj_fst, boxProjSide]
    rw [show (1 - 2 * rayParam z / 2) * (((z.1 k : ℝ) - rayParam z / 2) / (1 - rayParam z)) +
      2 * rayParam z / 4 = (z.1 k : ℝ) by field_simp; ring, clamp_val]
  · change clamp ((1 - (sweepTime z : ℝ) / 2) * ((boxProj n (boxProj n z)).2 : ℝ) +
      (sweepTime z : ℝ)) = z.2
    rw [hb, coe_sweepTime, coe_boxProj_snd, boxProjHeight]
    rw [show (1 - 2 * rayParam z / 2) * (((z.2 : ℝ) - 2 * rayParam z) / (1 - rayParam z)) +
      2 * rayParam z = (z.2 : ℝ) by field_simp; ring, clamp_val]

/-- The sweep time vanishes on the open box. -/
theorem sweepTime_eq_zero {n : ℕ} {z : (I^(Fin n)) × I} (hz : z ∈ openBox n) : sweepTime z = 0 := by
  rw [sweepTime, rayParam_eq_zero hz, mul_zero, clamp_zero]

/-- The sweep time is continuous. -/
theorem continuous_sweepTime (n : ℕ) : Continuous (sweepTime (n := n)) :=
  clamp.continuous.comp (continuous_const.mul (continuous_rayParam n))

/-- The relative homotopy lifting property of a Serre fibration: a map of the cylinder `Iⁿ × I`
whose restriction to the open box `Iⁿ × {0} ∪ ∂Iⁿ × I` is lifted lifts, with the same values on
the open box. -/
theorem exists_lift_openBox {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : IsSerreFibration p) (n : ℕ) (f : C(openBox n, X))
    (F : C((I^(Fin n)) × I, Y)) (h : ∀ z : openBox n, F z = p (f z)) :
    ∃ L : C((I^(Fin n)) × I, X), (∀ z : openBox n, L z = f z) ∧ p.comp L = F := by
  let e : C((I^(Fin n)) × I, I^(Fin (n + 1))) :=
    ⟨fun z => cubeCons z.2 z.1, (continuous_cubeCons n).comp (continuous_snd.prodMk continuous_fst)⟩
  let e' : C(I^(Fin (n + 1)), (I^(Fin n)) × I) := ⟨fun w => (fun k => w k.succ, w 0), by fun_prop⟩
  have he : ∀ z, e' (e z) = z := fun _ => rfl
  let bp : C((I^(Fin n)) × I, openBox n) :=
    ⟨fun z => ⟨boxProj n z, boxProj_mem z⟩, (boxProj n).continuous.subtype_mk _⟩
  let sw : C((I^(Fin n)) × I, (I^(Fin (n + 1))) × I) :=
    ⟨fun z => (e (boxProj n z), sweepTime z),
      (e.continuous.comp (boxProj n).continuous).prodMk (continuous_sweepTime n)⟩
  obtain ⟨G, hG0, hG⟩ := hp (n + 1) (f.comp (bp.comp e'))
    (F.comp ((raySweep n).comp (e'.prodMap (ContinuousMap.id I)))) (fun w => by
      change F (raySweep n (e' w, 0)) = p (f (bp (e' w)))
      rw [raySweep_zero]
      exact h (bp (e' w)))
  refine ⟨G.comp sw, fun z => ?_, ?_⟩
  · change G (e (boxProj n z.1), sweepTime z.1) = f z
    rw [sweepTime_eq_zero z.2, hG0]
    change f (bp (e' (e (boxProj n z.1)))) = f z
    rw [he]
    refine congrArg f (Subtype.ext ?_)
    change boxProj n (boxProj n z.1) = z.1
    rw [boxProj_of_mem z.2, boxProj_of_mem z.2]
  · ext z
    change (p.comp G) (e (boxProj n z), sweepTime z) = F z
    rw [hG]
    change F (raySweep n (e' (e (boxProj n z)), sweepTime z)) = F z
    rw [he, raySweep_boxProj]

/-- A Serre fibration lifts a homotopy fixed on `∂Iⁿ` from `p ∘ L` to `F` to a map `L'` with
`p ∘ L' = F` that agrees with `L` on `∂Iⁿ`. -/
theorem exists_lift_of_homotopyRel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : IsSerreFibration p) (n : ℕ) (L : C(I^(Fin n), X)) (F : C(I^(Fin n), Y))
    (K : (p.comp L).HomotopyRel F (Cube.boundary (Fin n))) :
    ∃ L' : C(I^(Fin n), X), (∀ b ∈ Cube.boundary (Fin n), L' b = L b) ∧ p.comp L' = F := by
  obtain ⟨G, hG, hpG⟩ := exists_lift_openBox hp n
    (L.comp (ContinuousMap.fst.comp ⟨Subtype.val, continuous_subtype_val⟩))
    ⟨fun z => K (z.2, z.1), K.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
    (fun z => by
      rcases z.2 with h | h
      · change K (z.1.2, z.1.1) = p (L z.1.1)
        rw [h]
        exact K.apply_zero _
      · exact K.eq_fst _ h)
  refine ⟨G.comp ⟨fun c => (c, 1), by fun_prop⟩, fun b hb => hG ⟨(b, 1), Or.inr hb⟩, ?_⟩
  ext c
  change (p.comp G) (c, 1) = F c
  rw [hpG]
  exact K.apply_one c

end DeltaGeneratedQuillen
