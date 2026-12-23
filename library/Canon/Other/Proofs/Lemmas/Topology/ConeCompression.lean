import Canon.Other.Proofs.Lemmas.Topology.ConeCells
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# General position in the cone of a wedge of spheres

A map of a cube of dimension at most `p` to the cone of a wedge of `p`-spheres is moved off the
centres of the cells, by a smooth approximation missing a point, and then pushed radially into the
target, keeping fixed what already lies there. So attaching cells of dimension `p + 1` keeps trivial
homotopy groups trivial up to degree `p`, and kills degree `p` when every loop of dimension `p`
is one of the attaching loops.

## Main statements

* `Canon.MappingCone.exists_avoids_cellCentres`: general position.
* `Canon.MappingCone.exists_homotopicRel_of_avoids`: the radial push into the target.
* `Canon.MappingCone.exists_homotopicRel_target`: compression into the target.
* `Canon.MappingCone.subsingleton_homotopyGroup`,
  `Canon.MappingCone.subsingleton_homotopyGroup_of_attaches`: the homotopy groups.
-/

noncomputable section

open Set Metric Module
open scoped unitInterval Topology Topology.Homotopy

namespace Canon

namespace MappingCone

open LinkHomology CubeLoop

variable {p : ℕ} {R X : Type} [TopologicalSpace X] {g : C(SphereWedge p R, X)} {x₀ : X}
  (hg : g SphereWedge.base = x₀)

/-- Moving the coordinates about the centre by a vector, less and less towards the rim. -/
def shiftFamily (n : ℕ) : C((Fin n → ℝ) × (Fin n → ℝ), Fin n → ℝ) :=
  ⟨fun a => a.2 + rimCutoff ‖a.2‖ • a.1, by unfold rimCutoff; fun_prop⟩

theorem shiftFamily_of_half {n : ℕ} (d v : Fin n → ℝ) (hv : ‖v‖ = 1 / 2) :
    shiftFamily n (d, v) = v := by
  show v + rimCutoff ‖v‖ • d = v
  rw [hv, rimCutoff, max_eq_left ((min_le_right _ _).trans (by norm_num)), zero_smul, add_zero]

theorem toUnitCube_eq_half {n : ℕ} {v : Fin n → ℝ}
    (h : ∀ i, (toUnitCube n (fun i => v i + 1 / 2) i : ℝ) = 1 / 2) : v = 0 := by
  refine funext fun i => ?_
  have hi : max 0 (min 1 (v i + 1 / 2)) = 1 / 2 := h i
  rcases le_total (v i + 1 / 2) 1 with h1 | h1
  · rw [min_eq_right h1] at hi
    rcases le_total (v i + 1 / 2) 0 with h0 | h0
    · rw [max_eq_left h0] at hi; norm_num at hi
    · rw [max_eq_right h0] at hi; exact by simpa using hi
  · rw [min_eq_left h1] at hi; norm_num at hi

/-- A continuous map of a cube to a higher-dimensional space is near one that misses zero. -/
theorem exists_approx_ne_zero {j n : ℕ} (hjn : j < n) (U : C(Fin j → I, Fin n → ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ L : C(Fin j → I, Fin n → ℝ), ∀ x, ‖L x - U x‖ ≤ ε ∧ L x ≠ 0 := by
  obtain ⟨P, hP, hPU, -⟩ := ((map_continuous U).comp (toUnitCube j).continuous
    ).exists_contDiff_approx 1 (ε := fun _ => ε / 2) continuous_const fun _ => half_pos hε
  obtain ⟨c, hc, hcε⟩ := (hP.dense_compl_range_of_finrank_lt_finrank
    (by simpa using hjn)).exists_dist_lt (0 : Fin n → ℝ) (half_pos hε)
  rw [dist_comm, dist_zero_right] at hcε
  refine ⟨⟨fun x => P (cubeCoe j x) - c,
    (hP.continuous.comp (cubeCoe j).continuous).sub continuous_const⟩, fun x => ⟨?_, fun h => ?_⟩⟩
  · show ‖P (cubeCoe j x) - c - U x‖ ≤ ε
    have h1 := hPU (cubeCoe j x)
    simp only [Function.comp_apply, toUnitCube_cubeCoe, dist_eq_norm] at h1
    rw [show P (cubeCoe j x) - c - U x = P (cubeCoe j x) - U x - c by abel]
    linarith [norm_sub_le (P (cubeCoe j x) - U x) c]
  · exact hc ⟨cubeCoe j x, sub_eq_zero.1 h⟩

/-- General position: a map of a cube of dimension at most `p` is moved off the centres of the
cells, keeping fixed what lies in the target. -/
theorem exists_avoids_cellCentres {j : ℕ} (hj : j ≤ p)
    (f : C(Fin j → I, MappingCone g SphereWedge.base x₀)) :
    ∃ f', (∀ x, f' x ∉ cellCentres hg) ∧
      f.HomotopicRel f' (f ⁻¹' range (ofTarget g SphereWedge.base x₀)) := by
  let U : C(Fin j → I, Fin (p + 1) → ℝ) :=
    (centreCoordinates (p + 1)).comp ((cellFold hg).comp f)
  obtain ⟨L, hL⟩ := exists_approx_ne_zero (Nat.lt_succ_of_le hj) U
    (show (0 : ℝ) < 1 / 8 by norm_num)
  let d : C(Fin j → I, Fin (p + 1) → ℝ) :=
    ⟨fun x => L x - U x, (map_continuous L).sub (map_continuous U)⟩
  let M := cellFamily hg (shiftFamily (p + 1)) shiftFamily_of_half
  let H : C(I × (Fin j → I), MappingCone g SphereWedge.base x₀) :=
    M.comp ⟨fun a => (f a.2, (a.1 : ℝ) • d a.2), ((map_continuous f).comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).smul ((map_continuous d).comp continuous_snd))⟩
  refine ⟨H.comp ⟨fun x => (1, x), by fun_prop⟩, fun x => ?_, ⟨⟨⟨H, fun x => ?_, fun x => rfl⟩,
    fun t x hx => ?_⟩⟩⟩
  · show M (f x, ((1 : I) : ℝ) • d x) ∉ cellCentres hg
    rw [Set.Icc.coe_one, one_smul]
    rcases exists_cell_or_target (f x) with ⟨r, y, hy⟩ | ⟨a, ha⟩
    · rw [hy, cellFamily_cell]
      intro hc
      have h0 : shiftFamily (p + 1) (d x, cubeOffset (p + 1) y) = 0 :=
        toUnitCube_eq_half ((cell_mem_cellCentres_iff hg r _).1 hc)
      change cubeOffset (p + 1) y + rimCutoff ‖cubeOffset (p + 1) y‖ • d x = 0 at h0
      by_cases hnear : ‖cubeOffset (p + 1) y‖ ≤ 1 / 4
      · have hU : U x = cubeOffset (p + 1) y := by
          show centreCoordinates (p + 1) (cellFold hg (f x)) = _
          rw [hy, cellFold_cell, centreCoordinates_mk hnear]
          rfl
        rw [rimCutoff, min_eq_left (by linarith), max_eq_right zero_le_one, one_smul,
          show d x = L x - U x from rfl, hU, add_sub_cancel] at h0
        exact (hL x).2 h0
      · have h1 : ‖cubeOffset (p + 1) y‖ = ‖rimCutoff ‖cubeOffset (p + 1) y‖ • d x‖ :=
          (congrArg norm (eq_neg_of_add_eq_zero_left h0)).trans (norm_neg _)
        have h2 : |rimCutoff ‖cubeOffset (p + 1) y‖| ≤ 1 := by
          rw [rimCutoff, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _)
        have h3 : ‖rimCutoff ‖cubeOffset (p + 1) y‖ • d x‖ ≤ 1 / 8 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (hL x).1
        linarith [not_le.1 hnear]
    · rw [ha, cellFamily_target]
      exact target_notMem_cellCentres hg a
  · show M (f x, ((0 : I) : ℝ) • d x) = f x
    refine cellFamily_eq_self hg _ _ (fun v _ => ?_) _
    show v + rimCutoff ‖v‖ • ((0 : I) : ℝ) • d x = v
    rw [Set.Icc.coe_zero, zero_smul, smul_zero, add_zero]
  · obtain ⟨a, ha⟩ := hx
    show M (f x, (t : ℝ) • d x) = f x
    rw [← ha, cellFamily_target]

/-- The radial stretch about the centre, up to the rim where it reaches the factor `1 / δ`. -/
def stretchFamily (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : C(I × (Fin n → ℝ), Fin n → ℝ) :=
  ⟨fun a => (max (1 - (a.1 : ℝ) * (1 - min δ 1)) (2 * ‖a.2‖))⁻¹ • a.2, by
    refine (Continuous.inv₀ ((continuous_const.sub ((continuous_subtype_val.comp
      continuous_fst).mul continuous_const)).max (continuous_const.mul continuous_snd.norm))
        fun a => ne_of_gt ?_).smul continuous_snd
    refine lt_max_of_lt_left ?_
    have h1 : 0 < min δ 1 := lt_min hδ one_pos
    have h2 : min δ 1 ≤ 1 := min_le_right _ _
    show 0 < 1 - (a.1 : ℝ) * (1 - min δ 1)
    nlinarith [a.1.2.2, mul_le_mul_of_nonneg_right a.1.2.2 (sub_nonneg.2 h2)]⟩

theorem stretchFamily_of_half {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (t : I) (v : Fin n → ℝ)
    (hv : ‖v‖ = 1 / 2) : stretchFamily n δ hδ (t, v) = v := by
  show (max (1 - (t : ℝ) * (1 - min δ 1)) (2 * ‖v‖))⁻¹ • v = v
  have h : 0 ≤ (t : ℝ) * (1 - min δ 1) := mul_nonneg t.2.1 (sub_nonneg.2 (min_le_right _ _))
  rw [hv, show (2 : ℝ) * (1 / 2) = 1 by norm_num, max_eq_right (by linarith), inv_one, one_smul]

/-- The radial projection of a nonzero vector about the centre is on the boundary of the cube. -/
theorem toUnitCube_radial_mem_boundary {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    toUnitCube (n + 1) (fun i => ((2 * ‖v‖)⁻¹ • v) i + 1 / 2) ∈ Cube.boundary (Fin (n + 1)) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (n + 1)))
    Finset.univ_nonempty fun i => ‖v i‖₊
  have hi' : |v i| = ‖v‖ := by rw [Pi.norm_def, hi, coe_nnnorm, Real.norm_eq_abs]
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨i, ?_⟩
  rcases abs_choice (v i) with h | h <;> rw [h] at hi'
  · refine .inr (projIcc_of_right_le zero_le_one ?_)
    show (1 : ℝ) ≤ (2 * ‖v‖)⁻¹ * v i + 1 / 2
    rw [hi', inv_mul_eq_div, div_mul_cancel_right₀ hv0]
    norm_num
  · refine .inl (projIcc_of_le_left zero_le_one ?_)
    show (2 * ‖v‖)⁻¹ * v i + 1 / 2 ≤ (0 : ℝ)
    rw [show v i = -‖v‖ by linarith, mul_neg, inv_mul_eq_div, div_mul_cancel_right₀ hv0]
    norm_num

/-- The radial push: a map of a compact space off the centres of the cells is moved into the
target, keeping fixed what lies there. -/
theorem exists_homotopicRel_of_avoids {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y, MappingCone g SphereWedge.base x₀)) (hf : ∀ x, f x ∉ cellCentres hg) :
    ∃ f', (∀ x, f' x ∈ range (ofTarget g SphereWedge.base x₀)) ∧
      f.HomotopicRel f' (f ⁻¹' range (ofTarget g SphereWedge.base x₀)) := by
  let D : C(Y, ℝ) := (centreDistance (p + 1)).comp ((cellFold hg).comp f)
  have hD : ∀ x, 0 < D x := fun x => by
    refine lt_of_le_of_ne ?_ (Ne.symm (hf x))
    show 0 ≤ centreDistance (p + 1) (cellFold hg (f x))
    rcases eq_base_or_mk (cellFold hg (f x)) with h | ⟨q, h⟩
    · rw [h]; show (0 : ℝ) ≤ 1 / 2; norm_num
    · rw [h, centreDistance_mk]; exact norm_nonneg _
  obtain ⟨c, hc, hcD⟩ := isCompact_univ.exists_forall_le' (map_continuous D).continuousOn
    (a := 0) fun x _ => hD x
  let S := cellFamily hg (stretchFamily (p + 1) (2 * c) (by positivity))
    (stretchFamily_of_half _ _)
  let H : C(I × Y, MappingCone g SphereWedge.base x₀) :=
    S.comp ⟨fun a => (f a.2, a.1), ((map_continuous f).comp continuous_snd).prodMk continuous_fst⟩
  refine ⟨H.comp ⟨fun x => (1, x), by fun_prop⟩, fun x => ?_, ⟨⟨⟨H, fun x => ?_, fun x => rfl⟩,
    fun t x hx => ?_⟩⟩⟩
  · show S (f x, 1) ∈ _
    rcases exists_cell_or_target (f x) with ⟨r, y, hy⟩ | ⟨a, ha⟩
    · rw [hy, cellFamily_cell]
      refine cell_mem_range r ?_
      have hy' : c ≤ ‖cubeOffset (p + 1) y‖ := by
        have := hcD x (mem_univ _)
        change c ≤ centreDistance (p + 1) (cellFold hg (f x)) at this
        rwa [hy, cellFold_cell, centreDistance_mk] at this
      set v := cubeOffset (p + 1) y
      have hv0 : 0 < ‖v‖ := hc.trans_le hy'
      have hval : stretchFamily (p + 1) (2 * c) (by positivity) (1, v) = (2 * ‖v‖)⁻¹ • v := by
        show (max (1 - ((1 : I) : ℝ) * (1 - min (2 * c) 1)) (2 * ‖v‖))⁻¹ • v = _
        rw [Set.Icc.coe_one, one_mul, sub_sub_cancel,
          max_eq_right ((min_le_left _ _).trans (by linarith))]
      show toUnitCube (p + 1) (fun i => stretchFamily (p + 1) (2 * c) _ (1, v) i + 1 / 2) ∈ _
      rw [hval]
      exact toUnitCube_radial_mem_boundary (norm_pos_iff.1 hv0)
    · exact ⟨a, by rw [ha, cellFamily_target]⟩
  · show S (f x, 0) = f x
    refine cellFamily_eq_self hg _ _ (fun v hv => ?_) _
    show (max (1 - ((0 : I) : ℝ) * (1 - min (2 * c) 1)) (2 * ‖v‖))⁻¹ • v = v
    rw [Set.Icc.coe_zero, zero_mul, sub_zero, max_eq_left (by linarith), inv_one, one_smul]
  · obtain ⟨a, ha⟩ := hx
    show S (f x, t) = f x
    rw [← ha, cellFamily_target]

include hg

/-- Compression: a map of a cube of dimension at most `p` is homotopic to one of the target,
keeping fixed what lies there. -/
theorem exists_homotopicRel_target {j : ℕ} (hj : j ≤ p)
    (f : C(Fin j → I, MappingCone g SphereWedge.base x₀)) :
    ∃ f₀ : C(Fin j → I, X), f.HomotopicRel ((ofTarget g _ x₀).comp f₀)
      (f ⁻¹' range (ofTarget g SphereWedge.base x₀)) := by
  obtain ⟨f₁, hf₁, h₁⟩ := exists_avoids_cellCentres hg hj f
  obtain ⟨f₂, hf₂, h₂⟩ := exists_homotopicRel_of_avoids hg f₁ hf₁
  obtain ⟨f₀, rfl⟩ := exists_lift_target hg f₂ hf₂
  obtain ⟨G₁⟩ := h₁
  obtain ⟨G₂⟩ := h₂
  refine ⟨f₀, ⟨G₁.trans ⟨G₂.toHomotopy, fun t x hx => G₂.eq_fst t ?_⟩⟩⟩
  show f₁ x ∈ range (ofTarget g SphereWedge.base x₀)
  exact (G₁.fst_eq_snd hx).symm ▸ hx

/-- Adding the cells keeps a homotopy group of degree at most `p` trivial. -/
theorem subsingleton_homotopyGroup {j : ℕ} (hj : j ≤ p) (hπ : Subsingleton (π_ j X x₀)) :
    Subsingleton (π_ j (MappingCone g SphereWedge.base x₀) (ofTarget g _ x₀ x₀)) := by
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ c : π_ j (MappingCone g SphereWedge.base x₀) (ofTarget g _ x₀ x₀),
      c = Quotient.mk _ GenLoop.const from (h a).trans (h b).symm
  intro c
  induction c using Quotient.ind with
  | _ l =>
    obtain ⟨f₀, hf₀⟩ := exists_homotopicRel_target hg hj l.1
    have hsub : Cube.boundary (Fin j) ⊆ l.1 ⁻¹' range (ofTarget g SphereWedge.base x₀) :=
      fun y hy => ⟨x₀, (l.2 y hy).symm⟩
    have hb : ∀ y ∈ Cube.boundary (Fin j), f₀ y = x₀ := fun y hy => injective_ofTarget hg (by
      obtain ⟨G⟩ := hf₀
      exact ((G.fst_eq_snd (hsub hy)).symm.trans (l.2 y hy)))
    obtain ⟨K⟩ := Quotient.exact (hπ.elim
      (Quotient.mk _ (⟨f₀, hb⟩ : Ω^ (Fin j) X x₀)) (Quotient.mk _ GenLoop.const))
    obtain ⟨G⟩ := hf₀
    let G' : l.1.HomotopyRel ((ofTarget g SphereWedge.base x₀).comp f₀) (Cube.boundary (Fin j)) :=
      ⟨G.toHomotopy, fun t y hy => G.eq_fst t (hsub hy)⟩
    exact Quotient.sound
      ⟨G'.trans (K.compContinuousMap (ofTarget g SphereWedge.base x₀))⟩

/-- Coning all the loops of dimension `p` kills that homotopy group. -/
theorem subsingleton_homotopyGroup_of_attaches
    (hall : ∀ l : Ω^ (Fin p) X x₀, ∃ r, ∀ w, g (SphereWedge.mk r w) = l w) :
    Subsingleton (π_ p (MappingCone g SphereWedge.base x₀) (ofTarget g _ x₀ x₀)) := by
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ c : π_ p (MappingCone g SphereWedge.base x₀) (ofTarget g _ x₀ x₀),
      c = Quotient.mk _ GenLoop.const from (h a).trans (h b).symm
  intro c
  induction c using Quotient.ind with
  | _ l =>
    obtain ⟨f₀, hf₀⟩ := exists_homotopicRel_target hg le_rfl l.1
    obtain ⟨G⟩ := hf₀
    have hsub : Cube.boundary (Fin p) ⊆ l.1 ⁻¹' range (ofTarget g SphereWedge.base x₀) :=
      fun y hy => ⟨x₀, (l.2 y hy).symm⟩
    have hb : ∀ y ∈ Cube.boundary (Fin p), f₀ y = x₀ := fun y hy => injective_ofTarget hg
      ((G.fst_eq_snd (hsub hy)).symm.trans (l.2 y hy))
    obtain ⟨r, hr⟩ := hall ⟨f₀, hb⟩
    let K : C(I × (Fin p → I), MappingCone g SphereWedge.base x₀) :=
      (cell g x₀ r).comp ⟨fun a => Fin.cons a.1 a.2,
        Continuous.finCons (A := fun _ : Fin (p + 1) => I) continuous_fst continuous_snd⟩
    have hK : ((ofTarget g SphereWedge.base x₀).comp f₀).HomotopicRel
        (ContinuousMap.const _ (ofTarget g _ x₀ x₀)) (Cube.boundary (Fin p)) :=
      ⟨⟨⟨K, fun w => (cell_cons_zero r w).trans (congrArg _ (hr w)),
        fun w => cell_eq_base r (.inl (Fin.cons_zero (α := fun _ => I) (1 : I) w))⟩,
        fun t w hw => by
        show cell g x₀ r (Fin.cons t w) = ofTarget g _ x₀ (f₀ w)
        obtain ⟨i, hi⟩ := hw
        rw [hb w ⟨i, hi⟩, cell_eq_base r (.inr ⟨i, by simpa using hi⟩)]⟩⟩
    obtain ⟨K'⟩ := hK
    let G' : l.1.HomotopyRel ((ofTarget g SphereWedge.base x₀).comp f₀) (Cube.boundary (Fin p)) :=
      ⟨G.toHomotopy, fun t y hy => G.eq_fst t (hsub hy)⟩
    exact Quotient.sound ⟨G'.trans K'⟩

/-- Adding the cells keeps a path-connected space path-connected. -/
theorem pathConnectedSpace [PathConnectedSpace X] :
    PathConnectedSpace (MappingCone g SphereWedge.base x₀) := by
  refine pathConnectedSpace_iff_univ.2 ⟨ofTarget g _ x₀ x₀, mem_univ _, fun {z} _ => ?_⟩
  obtain ⟨f₀, ⟨G⟩⟩ := exists_homotopicRel_target hg (Nat.zero_le p)
    (ContinuousMap.const (Fin 0 → I) z)
  let path : Path z (ofTarget g _ x₀ (f₀ default)) :=
    ⟨G.toHomotopy.toContinuousMap.comp ⟨fun t => (t, default), by fun_prop⟩,
      G.apply_zero default, G.apply_one default⟩
  exact (joinedIn_univ).2 (Joined.symm (Joined.trans (⟨path⟩ : Joined z _)
    ((PathConnectedSpace.joined (f₀ default) x₀).map
      (ofTarget g SphereWedge.base x₀).continuous)))

end MappingCone

end Canon

end
