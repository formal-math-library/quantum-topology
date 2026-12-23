import Canon.Topology.ThreeManifold.HeegaardSplitting
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Manifold3.Heegaard
import Canon.Topology.ThreeManifold.HeegaardSplitting.Witnesses.Clifford
import Canon.Topology.ThreeManifold.HeegaardSplitting.Witnesses.Handlebody
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝕊³" => Metric.sphere (0 : E4) 1

namespace HeegaardSanity

open Set Metric

theorem standardHandlebody_zero : standardHandlebody 0 = closedBall (0 : E3) 1 := by
  ext x; simp [standardHandlebody]

theorem frontier_standardHandlebody_zero : frontier (standardHandlebody 0) = sphere (0 : E3) 1 := by
  rw [standardHandlebody_zero, frontier_closedBall (0 : E3) one_ne_zero]

def proj3 (x : E4) : E3 := WithLp.toLp 2 ![x 1, x 2, x 3]

def lift4 (ε : ℝ) (y : E3) : E4 := WithLp.toLp 2 ![ε * √(1 - ‖y‖ ^ 2), y 0, y 1, y 2]

lemma norm_sq4 (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖proj3 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_three]
  simp [proj3]; ring

lemma norm_sq_lift4 (ε : ℝ) (hε : ε * ε = 1) (y : E3) (hy : ‖y‖ ≤ 1) : ‖lift4 ε y‖ ^ 2 = 1 := by
  have h0 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hy2 := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at hy2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [lift4, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [mul_pow, Real.sq_sqrt h0]; nlinarith

def hemisphere (ε : ℝ) : Set 𝕊³ := {x | 0 ≤ ε * (x : E4) 0}

def hemiHomeo (ε : ℝ) (hε : ε * ε = 1) : hemisphere ε ≃ₜ standardHandlebody 0 where
  toFun x := ⟨proj3 x.1.1, by
    rw [standardHandlebody_zero, mem_closedBall_zero_iff]
    have h := norm_sq4 x.1.1
    rw [mem_sphere_zero_iff_norm.1 x.1.2] at h
    nlinarith [norm_nonneg (proj3 x.1.1)]⟩
  invFun y := ⟨⟨lift4 ε y.1, by
    have hy : ‖y.1‖ ≤ 1 := y.2.1
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_sq_lift4 ε hε y.1 hy, norm_nonneg (lift4 ε y.1)]⟩, by
    change 0 ≤ ε * (ε * √(1 - ‖y.1‖ ^ 2))
    rw [← mul_assoc, hε, one_mul]; exact Real.sqrt_nonneg _⟩
  left_inv x := by
    have hx : 0 ≤ ε * (x.1.1 : E4) 0 := x.2
    have h := norm_sq4 x.1.1
    rw [mem_sphere_zero_iff_norm.1 x.1.2] at h
    have hs : √(1 - ‖proj3 x.1.1‖ ^ 2) = ε * (x.1.1 : E4) 0 := by
      rw [show 1 - ‖proj3 x.1.1‖ ^ 2 = (ε * (x.1.1 : E4) 0) ^ 2 by nlinarith]
      exact Real.sqrt_sq hx
    apply Subtype.ext; apply Subtype.ext
    ext i; fin_cases i
    · change ε * √(1 - ‖proj3 x.1.1‖ ^ 2) = _
      rw [hs, ← mul_assoc, hε, one_mul]; rfl
    all_goals rfl
  right_inv y := by
    apply Subtype.ext; ext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)

lemma proj3_mem_sphere_iff (x : 𝕊³) : proj3 x.1 ∈ sphere (0 : E3) 1 ↔ (x : E4) 0 = 0 := by
  have h := norm_sq4 x.1
  rw [mem_sphere_zero_iff_norm.1 x.2] at h
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h1; rw [h1] at h; nlinarith
  · intro h0; rw [h0] at h
    nlinarith [norm_nonneg (proj3 x.1), sq_nonneg (‖proj3 x.1‖ - 1)]

def sphereSplitting : HeegaardSplitting 𝕊³ 0 where
  inner := hemisphere 1
  outer := hemisphere (-1)
  isClosed_inner := isClosed_le continuous_const (by fun_prop)
  isClosed_outer := isClosed_le continuous_const (by fun_prop)
  union_eq := by
    ext x; simp only [mem_union, mem_univ, iff_true]
    exact (le_total 0 ((x : E4) 0)).imp (fun h => by change (0 : ℝ) ≤ 1 * (x : E4) 0; linarith)
      (fun h => by change (0 : ℝ) ≤ -1 * (x : E4) 0; linarith)
  innerHomeo := hemiHomeo 1 (by norm_num)
  outerHomeo := hemiHomeo (-1) (by norm_num)
  mem_outer_iff x := by
    have hx : 0 ≤ 1 * (x.1 : E4) 0 := x.2
    change 0 ≤ -1 * (x.1 : E4) 0 ↔ proj3 x.1.1 ∈ frontier (standardHandlebody 0)
    rw [frontier_standardHandlebody_zero, proj3_mem_sphere_iff]
    constructor <;> intro h <;> linarith
  mem_inner_iff x := by
    have hx : 0 ≤ -1 * (x.1 : E4) 0 := x.2
    change 0 ≤ 1 * (x.1 : E4) 0 ↔ proj3 x.1.1 ∈ frontier (standardHandlebody 0)
    rw [frontier_standardHandlebody_zero, proj3_mem_sphere_iff]
    constructor <;> intro h <;> linarith

theorem sphere_has_genus_zero_splitting : Nonempty (HeegaardSplitting 𝕊³ 0) := ⟨sphereSplitting⟩

theorem exists_not_mem_outer {M : Type*} [TopologicalSpace M] (S : HeegaardSplitting M 0) :
    ∃ x, x ∉ S.outer := by
  have h0 : (0 : E3) ∈ standardHandlebody 0 := by rw [standardHandlebody_zero]; simp
  refine ⟨S.innerHomeo.symm ⟨0, h0⟩, fun h => ?_⟩
  have := (S.mem_outer_iff (S.innerHomeo.symm ⟨0, h0⟩)).1 h
  rw [Homeomorph.apply_symm_apply, frontier_standardHandlebody_zero] at this
  simp at this

def tunnelAxisPoint {g : ℕ} (k : Fin g) : E3 :=
  WithLp.toLp 2 ![(2 * k + 1) / g - 1, 0, 0]

theorem tunnelAxisPoint_not_mem {g : ℕ} (k : Fin g) : tunnelAxisPoint k ∉ standardHandlebody g := by
  rintro ⟨-, h⟩
  have hg : (0 : ℝ) < g := by exact_mod_cast k.pos
  have h1 := h k
  simp only [tunnelAxisPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self] at h1
  have : 0 < (1 / (2 * g : ℝ)) ^ 2 := by positivity
  linarith

lemma exists_not_mem_standardHandlebody (g : ℕ) : (standardHandlebody g)ᶜ.Nonempty :=
  ⟨WithLp.toLp 2 ![3, 0, 0], fun h => by
    have := (PiLp.norm_apply_le (WithLp.toLp 2 ![(3 : ℝ), 0, 0]) 0).trans h.1
    norm_num at this⟩

lemma infDist_compl_eq_zero_iff {g : ℕ} {y : E3} (hy : y ∈ standardHandlebody g) :
    infDist y (standardHandlebody g)ᶜ = 0 ↔ y ∈ frontier (standardHandlebody g) := by
  rw [← mem_closure_iff_infDist_zero (exists_not_mem_standardHandlebody g),
    frontier_eq_closure_inter_closure]
  exact ⟨fun h => ⟨subset_closure hy, h⟩, fun h => h.2⟩

def handlebodyDouble (g : ℕ) : Set (ℝ × E3) :=
  {p | p.2 ∈ standardHandlebody g ∧ |p.1| = infDist p.2 (standardHandlebody g)ᶜ}

def sheet (g : ℕ) (ε : ℝ) : Set (handlebodyDouble g) := {p | 0 ≤ ε * (p : ℝ × E3).1}

def sheetHomeo (g : ℕ) (ε : ℝ) (hε : ε * ε = 1) : sheet g ε ≃ₜ standardHandlebody g where
  toFun p := ⟨(p.1 : ℝ × E3).2, p.1.2.1⟩
  invFun y := ⟨⟨(ε * infDist y.1 (standardHandlebody g)ᶜ, y.1), y.2, by
    rw [abs_mul, abs_of_nonneg infDist_nonneg]
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp⟩, by
    change 0 ≤ ε * (ε * _)
    rw [← mul_assoc, hε, one_mul]; exact infDist_nonneg⟩
  left_inv p := by
    have hp : 0 ≤ ε * (p.1 : ℝ × E3).1 := p.2
    have hd := p.1.2.2
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ rfl
    change ε * infDist (p.1 : ℝ × E3).2 _ = (p.1 : ℝ × E3).1
    rw [← hd]
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · rw [one_mul] at hp; rw [one_mul, abs_of_nonneg hp]
    · rw [neg_one_mul] at hp; rw [abs_of_nonpos (by linarith)]; ring
  right_inv y := rfl
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_const.mul (continuous_infDist_pt _ |>.comp continuous_subtype_val)).prodMk
      continuous_subtype_val

lemma mem_sheet_neg_iff (g : ℕ) (ε : ℝ) (hε : ε * ε = 1) (p : sheet g ε) :
    (p : handlebodyDouble g) ∈ sheet g (-ε) ↔
      (sheetHomeo g ε hε p : E3) ∈ frontier (standardHandlebody g) := by
  have hp : 0 ≤ ε * (p.1 : ℝ × E3).1 := p.2
  change 0 ≤ -ε * (p.1 : ℝ × E3).1 ↔ (p.1 : ℝ × E3).2 ∈ frontier (standardHandlebody g)
  rw [← infDist_compl_eq_zero_iff p.1.2.1, ← p.1.2.2, abs_eq_zero]
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

def doubleSplitting (g : ℕ) : HeegaardSplitting (handlebodyDouble g) g where
  inner := sheet g 1
  outer := sheet g (-1)
  isClosed_inner := isClosed_le continuous_const (by fun_prop)
  isClosed_outer := isClosed_le continuous_const (by fun_prop)
  union_eq := by
    ext p; simp only [mem_union, mem_univ, iff_true]
    exact (le_total 0 (p : ℝ × E3).1).imp (fun h => by change (0 : ℝ) ≤ 1 * _; linarith)
      (fun h => by change (0 : ℝ) ≤ -1 * _; linarith)
  innerHomeo := sheetHomeo g 1 (by norm_num)
  outerHomeo := sheetHomeo g (-1) (by norm_num)
  mem_outer_iff := mem_sheet_neg_iff g 1 (by norm_num)
  mem_inner_iff p := by
    have := mem_sheet_neg_iff g (-1) (by norm_num) p
    rwa [neg_neg] at this

theorem nonempty_doubleSplitting (g : ℕ) : Nonempty (HeegaardSplitting (handlebodyDouble g) g) :=
  ⟨doubleSplitting g⟩

theorem tunnelAxisPoint_not_mem_double {g : ℕ} (k : Fin g) (t : ℝ) :
    (t, tunnelAxisPoint k) ∉ handlebodyDouble g :=
  fun h => tunnelAxisPoint_not_mem k h.1

def solidTorusDoubleSplitting : HeegaardSplitting (handlebodyDouble 1) 1 := doubleSplitting 1

theorem solidTorusDoubleSplitting_genus :
    (0 : E3) ∈ standardHandlebody 0 ∧ (0 : E3) ∉ standardHandlebody 1 := by
  refine ⟨by rw [standardHandlebody_zero]; exact mem_closedBall_self zero_le_one, ?_⟩
  have h := tunnelAxisPoint_not_mem (0 : Fin 1)
  have h0 : tunnelAxisPoint (0 : Fin 1) = 0 := by
    ext i; fin_cases i <;> simp [tunnelAxisPoint]
  rwa [h0] at h

def solidTorusPoint : E3 := WithLp.toLp 2 ![3 / 4, 0, 0]

lemma norm_solidTorusPoint : ‖solidTorusPoint‖ = 3 / 4 := by
  have h : ‖solidTorusPoint‖ ^ 2 = (3 / 4) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [solidTorusPoint]
  nlinarith [norm_nonneg solidTorusPoint]

lemma ball_solidTorusPoint_subset : ball solidTorusPoint (1 / 8) ⊆ standardHandlebody 1 := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have h0 : |z 0 - 3 / 4| ≤ ‖z - solidTorusPoint‖ := by
    have := PiLp.norm_apply_le (z - solidTorusPoint) 0
    simpa [solidTorusPoint, Real.norm_eq_abs] using this
  have hn : ‖z‖ ≤ ‖solidTorusPoint‖ + ‖z - solidTorusPoint‖ := by
    have := norm_add_le solidTorusPoint (z - solidTorusPoint)
    rwa [add_sub_cancel] at this
  rw [norm_solidTorusPoint] at hn
  refine ⟨by linarith, fun k => ?_⟩
  rw [Fin.fin_one_eq_zero k]
  have h1 : 5 / 8 ≤ z 0 := by linarith [(abs_le.1 h0).1]
  norm_num
  nlinarith [sq_nonneg (z 1)]

lemma solidTorusPoint_mem_interior : solidTorusPoint ∈ interior (standardHandlebody 1) :=
  mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (ball_mem_nhds _ (by norm_num))
    ball_solidTorusPoint_subset)

theorem solidTorusDoubleSplitting_nonempty :
    solidTorusDoubleSplitting.inner.Nonempty ∧ solidTorusDoubleSplitting.outer.Nonempty :=
  ⟨⟨_, (solidTorusDoubleSplitting.innerHomeo.symm
      ⟨solidTorusPoint, interior_subset solidTorusPoint_mem_interior⟩).2⟩,
    ⟨_, (solidTorusDoubleSplitting.outerHomeo.symm
      ⟨solidTorusPoint, interior_subset solidTorusPoint_mem_interior⟩).2⟩⟩

theorem solidTorusDoubleSplitting_surface :
    (∀ x : solidTorusDoubleSplitting.inner, (x : handlebodyDouble 1) ∈
        solidTorusDoubleSplitting.inner ∩ solidTorusDoubleSplitting.outer ↔
      (solidTorusDoubleSplitting.innerHomeo x : E3) ∈ frontier (standardHandlebody 1)) ∧
    ∀ x : solidTorusDoubleSplitting.outer, (x : handlebodyDouble 1) ∈
        solidTorusDoubleSplitting.inner ∩ solidTorusDoubleSplitting.outer ↔
      (solidTorusDoubleSplitting.outerHomeo x : E3) ∈ frontier (standardHandlebody 1) :=
  ⟨fun x => (and_iff_right x.2).trans (solidTorusDoubleSplitting.mem_outer_iff x),
    fun x => (and_iff_left x.2).trans (solidTorusDoubleSplitting.mem_inner_iff x)⟩

theorem solidTorusDoubleSplitting_frontier_inner_subset :
    frontier solidTorusDoubleSplitting.inner ⊆
      solidTorusDoubleSplitting.inner ∩ solidTorusDoubleSplitting.outer := by
  intro x hx
  refine ⟨solidTorusDoubleSplitting.isClosed_inner.frontier_subset hx, ?_⟩
  have hc : solidTorusDoubleSplitting.innerᶜ ⊆ solidTorusDoubleSplitting.outer := fun y hy => by
    have hu : y ∈ solidTorusDoubleSplitting.inner ∪ solidTorusDoubleSplitting.outer := by
      rw [solidTorusDoubleSplitting.union_eq]; exact mem_univ y
    exact hu.resolve_left hy
  rw [frontier_eq_closure_inter_closure] at hx
  exact closure_minimal hc solidTorusDoubleSplitting.isClosed_outer hx.2

lemma mem_standardHandlebody_one (x : E3) :
    x ∈ standardHandlebody 1 ↔ ‖x‖ ≤ 1 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  simp only [standardHandlebody, Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.val_zero,
    Nat.cast_zero, Nat.cast_one]
  norm_num

lemma norm_sq3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma meridian_bounds {r : ℝ} (h2 : 1 / 2 ≤ r) (h1 : r ≤ 1) :
    1 / 2 < (5 / 4 - r ^ 2 / 2) * r ∧ (5 / 4 - r ^ 2 / 2) * r < 1 := by
  have hu : 0 ≤ r - 1 / 2 := by linarith
  have hv : 0 ≤ 1 - r := by linarith
  constructor
  · nlinarith [mul_nonneg hu hv, mul_nonneg (mul_nonneg hu hu) hv, mul_nonneg hu hu]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (sq_nonneg (r - 9 / 10)), sq_nonneg (r - 1)]

lemma segment_norm_lt {r z s q : ℝ} (hr1 : r ≤ 1) (hz : r ^ 2 + z ^ 2 ≤ 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ((1 - s) * r + s * q) ^ 2 + ((1 - s) * z) ^ 2 < 1 := by
  have h1 : (1 - s) ^ 2 * (r ^ 2 + z ^ 2) ≤ (1 - s) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) hz
  have h2 : 2 * s * (1 - s) * (r * q) ≤ 2 * s * (1 - s) :=
    mul_le_of_le_one_right (by nlinarith) (mul_le_one₀ hr1 hq0 hq1.le)
  have h3 : s ^ 2 * q ^ 2 < s ^ 2 :=
    mul_lt_of_lt_one_right (by positivity) (by nlinarith)
  calc ((1 - s) * r + s * q) ^ 2 + ((1 - s) * z) ^ 2
      = (1 - s) ^ 2 * (r ^ 2 + z ^ 2) + 2 * s * (1 - s) * (r * q) + s ^ 2 * q ^ 2 := by ring
    _ < (1 - s) ^ 2 + 2 * s * (1 - s) + s ^ 2 := by linarith
    _ = 1 := by ring

lemma push_mem_real {u v w s m : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (h1 : 1 / 4 ≤ u ^ 2 + v ^ 2)
    (h2 : u ^ 2 + v ^ 2 + w ^ 2 ≤ 1) (hm : m = 1 - s + s * (5 / 4 - (u ^ 2 + v ^ 2) / 2)) :
    1 / 4 < (m * u) ^ 2 + (m * v) ^ 2 ∧ (m * u) ^ 2 + (m * v) ^ 2 + ((1 - s) * w) ^ 2 < 1 := by
  obtain ⟨r, hr0, hra⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = u ^ 2 + v ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hz : r ^ 2 + w ^ 2 ≤ 1 := by rw [hra]; exact h2
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg w]
  have hr2 : 1 / 2 ≤ r := by nlinarith
  obtain ⟨hq1, hq2⟩ := meridian_bounds hr2 hr1
  have hmr : m * r = (1 - s) * r + s * ((5 / 4 - r ^ 2 / 2) * r) := by rw [hm, hra]; ring
  have hy0 : (m * u) ^ 2 + (m * v) ^ 2 = (m * r) ^ 2 := by rw [mul_pow m r, hra]; ring
  rw [hy0]
  have hlt := segment_norm_lt hr1 hz hs0 hs1 (by linarith) hq2
  rw [← hmr] at hlt
  refine ⟨?_, hlt⟩
  rw [hmr]
  nlinarith [mul_pos hs0 (sub_pos.2 hq1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hr2)]

lemma push_dist_real {u v w s m : ℝ} (h1 : 1 / 4 ≤ u ^ 2 + v ^ 2)
    (h2 : u ^ 2 + v ^ 2 + w ^ 2 ≤ 1) (hm : m = 1 - s + s * (5 / 4 - (u ^ 2 + v ^ 2) / 2)) :
    ((1 - m) * u) ^ 2 + ((1 - m) * v) ^ 2 + (s * w) ^ 2 ≤ 2 * s ^ 2 := by
  have e : 1 - m = s * ((u ^ 2 + v ^ 2) / 2 - 1 / 4) := by rw [hm]; ring
  have hb : ((u ^ 2 + v ^ 2) / 2 - 1 / 4) ^ 2 ≤ 1 := by nlinarith [sq_nonneg w]
  have hm1 : (1 - m) ^ 2 ≤ s ^ 2 := by
    rw [e, mul_pow]; exact mul_le_of_le_one_right (sq_nonneg s) hb
  have ha1 : u ^ 2 + v ^ 2 ≤ 1 := by nlinarith [sq_nonneg w]
  have hz1 : w ^ 2 ≤ 1 := by nlinarith [sq_nonneg u, sq_nonneg v]
  have e2 : ((1 - m) * u) ^ 2 + ((1 - m) * v) ^ 2 + (s * w) ^ 2 =
      (1 - m) ^ 2 * (u ^ 2 + v ^ 2) + s ^ 2 * w ^ 2 := by ring
  rw [e2]
  nlinarith [mul_le_mul hm1 ha1 (by positivity) (sq_nonneg s),
    mul_le_mul_of_nonneg_left hz1 (sq_nonneg s)]

lemma standardHandlebody_one_subset_closure_interior :
    standardHandlebody 1 ⊆ closure (interior (standardHandlebody 1)) := by
  intro x hx
  obtain ⟨hn, ha⟩ := (mem_standardHandlebody_one x).1 hx
  have h2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := by nlinarith [norm_sq3 x, norm_nonneg x]
  have hU : {y : E3 | ‖y‖ < 1 ∧ 1 / 4 < y 0 ^ 2 + y 1 ^ 2} ⊆ interior (standardHandlebody 1) :=
    interior_maximal (fun y hy => (mem_standardHandlebody_one y).2 ⟨hy.1.le, hy.2.le⟩)
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (g := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) continuous_const (by fun_prop)))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs0, hs1, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ ε / 2 :=
    ⟨min 1 (ε / 2), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 1 - s + s * (5 / 4 - (x 0 ^ 2 + x 1 ^ 2) / 2) := ⟨_, rfl⟩
  obtain ⟨hi1, hi2⟩ := push_mem_real hs0 hs1 ha h2 hm
  refine ⟨WithLp.toLp 2 ![m * x 0, m * x 1, (1 - s) * x 2], hU ⟨?_, hi1⟩, ?_⟩
  · have h := norm_sq3 (WithLp.toLp 2 ![m * x 0, m * x 1, (1 - s) * x 2] : E3)
    change _ = (m * x 0) ^ 2 + (m * x 1) ^ 2 + ((1 - s) * x 2) ^ 2 at h
    rw [← h] at hi2
    nlinarith [norm_nonneg (WithLp.toLp 2 ![m * x 0, m * x 1, (1 - s) * x 2] : E3)]
  · have hxy : x - WithLp.toLp 2 ![m * x 0, m * x 1, (1 - s) * x 2] =
        WithLp.toLp 2 ![(1 - m) * x 0, (1 - m) * x 1, s * x 2] := by
      ext i; fin_cases i <;> simp [PiLp.sub_apply] <;> ring
    rw [dist_eq_norm, hxy]
    have h := norm_sq3 (WithLp.toLp 2 ![(1 - m) * x 0, (1 - m) * x 1, s * x 2] : E3)
    change _ = ((1 - m) * x 0) ^ 2 + ((1 - m) * x 1) ^ 2 + (s * x 2) ^ 2 at h
    have hd := push_dist_real ha h2 hm
    rw [← h] at hd
    have hs2 : 2 * s ^ 2 < ε ^ 2 := by nlinarith [mul_le_mul hsε hsε hs0.le (by linarith)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hd.trans_lt hs2)

theorem solidTorusDoubleSplitting_frontier_inner :
    frontier solidTorusDoubleSplitting.inner =
      solidTorusDoubleSplitting.inner ∩ solidTorusDoubleSplitting.outer := by
  refine (solidTorusDoubleSplitting_frontier_inner_subset).antisymm fun p hp => ?_
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hp.1, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  have ht1 : 0 ≤ 1 * (p : ℝ × E3).1 := hp.1
  have ht2 : 0 ≤ -1 * (p : ℝ × E3).1 := hp.2
  have hx := p.2.1
  have hdx : infDist (p : ℝ × E3).2 (standardHandlebody 1)ᶜ = 0 := by
    rw [← p.2.2, abs_eq_zero]; linarith
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1
    (standardHandlebody_one_subset_closure_interior hx) ε hε
  have hdy : 0 < infDist y (standardHandlebody 1)ᶜ := by
    refine lt_of_le_of_ne infDist_nonneg fun h => ?_
    have hc := (mem_closure_iff_infDist_zero (exists_not_mem_standardHandlebody 1)).2 h.symm
    rw [closure_compl] at hc
    exact hc hy
  have hyd : infDist y (standardHandlebody 1)ᶜ ≤ dist (p : ℝ × E3).2 y := by
    have := infDist_le_infDist_add_dist (x := y) (y := (p : ℝ × E3).2)
      (s := (standardHandlebody 1)ᶜ)
    rw [hdx, zero_add, dist_comm] at this
    exact this
  refine ⟨⟨(-infDist y (standardHandlebody 1)ᶜ, y), interior_subset hy, by
    rw [abs_neg, abs_of_nonneg infDist_nonneg]⟩, fun h => ?_, ?_⟩
  · have h' : 0 ≤ 1 * -infDist y (standardHandlebody 1)ᶜ := h
    linarith
  · rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hxy⟩
    have hp1 : (p : ℝ × E3).1 = 0 := by linarith
    rw [hp1, Real.dist_eq]
    change |0 - -infDist y (standardHandlebody 1)ᶜ| < ε
    rw [zero_sub, neg_neg, abs_of_nonneg infDist_nonneg]
    linarith

theorem solidTorusDoubleSplitting_not_mem_outer_iff_inner :
    ¬ ∀ x : solidTorusDoubleSplitting.inner,
      (x : handlebodyDouble 1) ∈ solidTorusDoubleSplitting.inner ↔
        (solidTorusDoubleSplitting.innerHomeo x : E3) ∈ frontier (standardHandlebody 1) := by
  intro h
  have hy := interior_subset solidTorusPoint_mem_interior
  have := (h (solidTorusDoubleSplitting.innerHomeo.symm ⟨solidTorusPoint, hy⟩)).1
    (solidTorusDoubleSplitting.innerHomeo.symm ⟨solidTorusPoint, hy⟩).2
  rw [Homeomorph.apply_symm_apply] at this
  exact this.2 solidTorusPoint_mem_interior

theorem standardHandlebody_denom_ne_zero {g : ℕ} (k : Fin g) :
    (g : ℝ) ≠ 0 ∧ (2 * g : ℝ) ≠ 0 := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 k.pos
  exact ⟨hg.ne', by positivity⟩

theorem standardHandlebody_one_ne_closedBall : standardHandlebody 1 ≠ closedBall (0 : E3) 1 := by
  intro h
  have h1 := solidTorusDoubleSplitting_genus.2
  rw [h] at h1
  exact h1 (mem_closedBall_self zero_le_one)

theorem origin_mem_standardHandlebody_two : (0 : E3) ∈ standardHandlebody 2 := by
  rw [standardHandlebody, Set.mem_ofPred_eq]
  refine ⟨by simp, fun k => ?_⟩
  fin_cases k <;> norm_num

theorem tunnelAxisPoint_denom_ne_zero {g : ℕ} (k : Fin g) : (g : ℝ) ≠ 0 :=
  (Nat.cast_pos.2 k.pos).ne'

theorem tunnelAxisPoint_zero_two : tunnelAxisPoint (0 : Fin 2) 0 = -1 / 2 := by
  norm_num [tunnelAxisPoint]

theorem lift4_one_zero_fst : lift4 1 (0 : E3) 0 = 1 := by
  simp [lift4]

theorem lift4_fallback_fst : lift4 1 (WithLp.toLp 2 ![(2 : ℝ), 0, 0] : E3) 0 = 0 := by
  have h : ‖(WithLp.toLp 2 ![(2 : ℝ), 0, 0] : E3)‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  simp only [lift4, PiLp.toLp_apply, Matrix.cons_val_zero, one_mul, h]
  exact Real.sqrt_eq_zero_of_nonpos (by norm_num)

/-- The model handlebody is a compact subset of `ℝ³`: it is closed and lies in the unit ball. -/
theorem isCompact_standardHandlebody (g : ℕ) : IsCompact (standardHandlebody g) := by
  have hc : IsClosed (standardHandlebody g) := by
    have h1 : IsClosed {x : E3 | ‖x‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    have h2 : IsClosed {x : E3 | ∀ k : Fin g,
        (1 / (2 * g : ℝ)) ^ 2 ≤ (x 0 - ((2 * k + 1) / g - 1)) ^ 2 + x 1 ^ 2} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
    exact h1.inter h2
  refine (isCompact_closedBall (0 : E3) 1).of_isClosed_subset hc fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  exact hx.1

/-- Both handlebodies of a Heegaard splitting are compact. -/
theorem isCompact_inner_and_outer {M : Type*} [TopologicalSpace M] {g : ℕ}
    (S : HeegaardSplitting M g) : IsCompact S.inner ∧ IsCompact S.outer := by
  have : CompactSpace (standardHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_standardHandlebody g)
  exact ⟨isCompact_iff_compactSpace.2 S.innerHomeo.symm.compactSpace,
    isCompact_iff_compactSpace.2 S.outerHomeo.symm.compactSpace⟩

/-- A space with a Heegaard splitting is compact, being the union of two compact handlebodies. -/
theorem compactSpace_of_heegaardSplitting {M : Type*} [TopologicalSpace M] {g : ℕ}
    (S : HeegaardSplitting M g) : CompactSpace M := by
  obtain ⟨hi, ho⟩ := isCompact_inner_and_outer S
  exact isCompact_univ_iff.1 (S.union_eq ▸ hi.union ho)

/-- Euclidean three-space is not compact, so it has no Heegaard splitting of any genus. -/
theorem isEmpty_heegaardSplitting_euclidean (g : ℕ) : IsEmpty (HeegaardSplitting E3 g) :=
  ⟨fun S => not_compactSpace_iff.2 inferInstance (compactSpace_of_heegaardSplitting S)⟩

/-- The centre of the ball is not on the boundary sphere, so in a splitting of genus `0` the
point of the first ball over the centre does not lie in the second ball. -/
theorem center_not_mem_outer {M : Type*} [TopologicalSpace M] (S : HeegaardSplitting M 0)
    (x : S.inner) (hx : (S.innerHomeo x : E3) = 0) : (x : M) ∉ S.outer := by
  intro h
  have h0 := (S.mem_outer_iff x).1 h
  rw [hx, frontier_standardHandlebody_zero] at h0
  simp at h0

/-- The two handlebodies of a Heegaard splitting may be exchanged. -/
def swap {M : Type*} [TopologicalSpace M] {g : ℕ} (S : HeegaardSplitting M g) :
    HeegaardSplitting M g where
  inner := S.outer
  outer := S.inner
  union_eq := by rw [union_comm]; exact S.union_eq
  innerHomeo := S.outerHomeo
  outerHomeo := S.innerHomeo
  mem_outer_iff := S.mem_inner_iff
  mem_inner_iff := S.mem_outer_iff
  isClosed_inner := S.isClosed_outer
  isClosed_outer := S.isClosed_inner

/-- Exchanging the handlebodies twice gives the splitting back. -/
theorem swap_swap {M : Type*} [TopologicalSpace M] {g : ℕ} (S : HeegaardSplitting M g) :
    swap (swap S) = S := rfl

/-- The splitting surface `inner ∩ outer` is homeomorphic to the boundary surface of the model
handlebody, the frontier of `standardHandlebody g` in `ℝ³`. -/
def surfaceHomeo {M : Type*} [TopologicalSpace M] {g : ℕ} (S : HeegaardSplitting M g) :
    (S.inner ∩ S.outer : Set M) ≃ₜ frontier (standardHandlebody g) where
  toFun x := ⟨S.innerHomeo ⟨x.1, x.2.1⟩, (S.mem_outer_iff ⟨x.1, x.2.1⟩).1 x.2.2⟩
  invFun y := ⟨S.innerHomeo.symm ⟨y.1, (isCompact_standardHandlebody g).isClosed.frontier_subset y.2⟩,
    (S.innerHomeo.symm ⟨y.1, (isCompact_standardHandlebody g).isClosed.frontier_subset y.2⟩).2,
    (S.mem_outer_iff _).2 (by rw [Homeomorph.apply_symm_apply]; exact y.2)⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (S.innerHomeo.continuous.comp ?_)) _
    exact Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (S.innerHomeo.symm.continuous.comp ?_)) _
    exact Continuous.subtype_mk continuous_subtype_val _

/-- The homeomorphism of the splitting surface with the boundary of the model restricts the
homeomorphism of the first handlebody with the model. -/
theorem surfaceHomeo_apply {M : Type*} [TopologicalSpace M] {g : ℕ} (S : HeegaardSplitting M g)
    (x : (S.inner ∩ S.outer : Set M)) :
    (surfaceHomeo S x : E3) = S.innerHomeo ⟨x.1, x.2.1⟩ := rfl

/-- The splitting surface of the genus-`0` splitting of the 3-sphere is a 2-sphere: it is
homeomorphic to the unit sphere of `ℝ³`. -/
theorem sphereSplitting_surface :
    Nonempty ((sphereSplitting.inner ∩ sphereSplitting.outer : Set 𝕊³) ≃ₜ sphere (0 : E3) 1) := by
  have h := surfaceHomeo sphereSplitting
  rw [frontier_standardHandlebody_zero] at h
  exact ⟨h⟩

/-- The tunnels are pairwise disjoint: a point of the closed unit ball that is missing from the
model handlebody lies in exactly one of the `g` open tunnels. -/
theorem removed_point_in_exactly_one_tunnel {g : ℕ} (x : E3) (h1 : ‖x‖ ≤ 1)
    (hx : x ∉ standardHandlebody g) :
    ∃! k : Fin g, (x 0 - ((2 * k + 1) / g - 1)) ^ 2 + x 1 ^ 2 < (1 / (2 * g : ℝ)) ^ 2 := by
  have hex : ∃ k : Fin g, (x 0 - ((2 * k + 1) / g - 1)) ^ 2 + x 1 ^ 2 < (1 / (2 * g : ℝ)) ^ 2 := by
    by_contra hne
    push Not at hne
    exact hx ⟨h1, hne⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun l hl => ?_⟩
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 k.pos
  have hr : (0 : ℝ) < 1 / (2 * g) := by positivity
  have hk' : |x 0 - ((2 * k + 1) / g - 1)| < 1 / (2 * g) :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (x 1)]) hr.le
  have hl' : |x 0 - ((2 * l + 1) / g - 1)| < 1 / (2 * g) :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (x 1)]) hr.le
  have hd : |((2 * (l : ℝ) + 1) / g - 1) - ((2 * k + 1) / g - 1)| < 1 / g := by
    have h3 := abs_sub_le ((2 * (l : ℝ) + 1) / g - 1) (x 0) ((2 * k + 1) / g - 1)
    rw [abs_sub_comm ((2 * (l : ℝ) + 1) / g - 1) (x 0)] at h3
    have h4 : (1 : ℝ) / (2 * g) + 1 / (2 * g) = 1 / g := by field_simp; ring
    linarith
  have he : ((2 * (l : ℝ) + 1) / g - 1) - ((2 * k + 1) / g - 1) = 2 * ((l : ℝ) - k) / g := by
    field_simp; ring
  rw [he, abs_div, abs_of_pos hg, div_lt_div_iff_of_pos_right hg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hd
  by_contra hne
  have hne' : (l : ℤ) - k ≠ 0 := fun h => hne (Fin.ext (by omega))
  have h5 : (1 : ℝ) ≤ |(l : ℝ) - k| := by
    have := Int.one_le_abs hne'
    exact_mod_cast this
  linarith

/-- The tunnels stay away from the rim of the ball: the horizontal unit circle lies in the model
handlebody of every genus. -/
theorem equator_mem_standardHandlebody (g : ℕ) (θ : ℝ) :
    (WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : E3) ∈ standardHandlebody g := by
  have hn : ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : E3)‖ ^ 2 = 1 := by
    rw [norm_sq3]
    simp [Real.cos_sq_add_sin_sq]
  refine ⟨by nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : E3)],
    fun k => ?_⟩
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 k.pos
  have hk : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * (k : ℕ) + 1) / g - 1 := ⟨_, rfl⟩
  have hc1 : c ≤ 1 - 1 / g := by
    have h2 : (2 * ((k : ℕ) : ℝ) + 1) / g + 1 / g ≤ 2 := by
      rw [← add_div, div_le_iff₀ hg]
      linarith
    rw [hc]
    linarith
  have hc2 : -(1 - 1 / g) ≤ c := by
    rw [hc]
    have : (1 : ℝ) / g ≤ (2 * (k : ℕ) + 1) / g := by gcongr; linarith
    linarith
  have hgi : (0 : ℝ) < 1 / g := by positivity
  have hgi1 : (1 : ℝ) / g ≤ 1 := by
    rw [div_le_one hg]; exact_mod_cast k.pos
  have hr : (1 / (2 * g : ℝ)) ^ 2 ≤ (1 / g) ^ 2 := by
    have : (1 : ℝ) / (2 * g) ≤ 1 / g := by gcongr; linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have hcos := Real.cos_sq_add_sin_sq θ
  have hcb := Real.neg_one_le_cos θ
  have hcb' := Real.cos_le_one θ
  change (1 / (2 * g : ℝ)) ^ 2 ≤ (Real.cos θ - ((2 * (k : ℕ) + 1) / g - 1)) ^ 2 + Real.sin θ ^ 2
  rw [← hc]
  have key : (1 / (g : ℝ)) ^ 2 ≤ (Real.cos θ - c) ^ 2 + Real.sin θ ^ 2 := by
    have e : (Real.cos θ - c) ^ 2 + Real.sin θ ^ 2 = 1 - 2 * c * Real.cos θ + c ^ 2 := by
      nlinarith
    rw [e]
    rcases le_total 0 c with h0 | h0
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 hcb'), sq_nonneg (1 - c - 1 / g)]
    · nlinarith [mul_nonneg (neg_nonneg.2 h0) (by linarith : (0 : ℝ) ≤ 1 + Real.cos θ),
        sq_nonneg (1 + c - 1 / g)]
  linarith

/-- The model handlebody of genus `1` is a solid torus: there is a homeomorphism from the product
`D² × S¹` of the closed unit disc and the unit circle onto it, under which the boundary torus
`∂D² × S¹` corresponds to the frontier of the model. -/
theorem exists_solidTorus_homeomorph_standardHandlebody_one :
    ∃ e : closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1 ≃ₜ standardHandlebody 1,
      ∀ p, (e p : E3) ∈ frontier (standardHandlebody 1) ↔ ‖(p.1 : ℂ)‖ = 1 :=
  ⟨_, HeegaardSplitting.GenusOne.solidTorusHomeo_mem_frontier⟩

/-- The boundary surface of the model handlebody of genus `1` is made of the part of the unit
sphere outside the tunnel and of the wall of the tunnel. -/
theorem mem_frontier_standardHandlebody_one (x : E3) :
    x ∈ frontier (standardHandlebody 1) ↔
      (‖x‖ = 1 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2) ∨ (‖x‖ ≤ 1 ∧ x 0 ^ 2 + x 1 ^ 2 = 1 / 4) := by
  rw [HeegaardSplitting.GenusOne.mem_frontier_model, mem_standardHandlebody_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h | h⟩
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h1, h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1.le, h2⟩, Or.inl h1⟩
    · exact ⟨⟨h1, h2.ge⟩, Or.inr h2⟩

/-- The 3-sphere has a Heegaard splitting of genus `1`: the unit sphere of `ℝ⁴` is cut along the
Clifford torus into the solid tori `x₀² + x₁² ≤ 1/2` and `x₂² + x₃² ≤ 1/2`. -/
theorem sphere_has_genus_one_splitting : Nonempty (HeegaardSplitting 𝕊³ 1) :=
  ⟨HeegaardSplitting.GenusOne.clifford⟩

/-- In the genus `1` splitting of the 3-sphere the boundary of a meridian disc of the first solid
torus is a longitude of the second, a circle round its tunnel; so the splitting is not glued by
the identity. The disc `x₃ = 0`, `x₂ > 0` of the first solid torus `x₀² + x₁² ≤ 1/2` is a
meridian disc: the first homeomorphism carries it into the half-plane `y₁ = 0`, `y₀ > 0` that
holds the cross-section of the model. Its boundary circle lies on the Clifford torus, and the
second homeomorphism carries it into one horizontal circle round the tunnel of the model. -/
theorem sphere_genus_one_splitting_meridian_longitude :
    ∃ S : HeegaardSplitting 𝕊³ 1,
      S.inner = {x : 𝕊³ | (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 ≤ 1 / 2} ∧
      S.outer = {x : 𝕊³ | (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 ≤ 1 / 2} ∧
      (∀ x : S.inner, ((x : 𝕊³) : E4) 3 = 0 → 0 < ((x : 𝕊³) : E4) 2 →
        (S.innerHomeo x : E3) 1 = 0 ∧ 0 < (S.innerHomeo x : E3) 0) ∧
      ∃ ρ ζ : ℝ, ∀ x : S.outer, ((x : 𝕊³) : E4) 0 ^ 2 + ((x : 𝕊³) : E4) 1 ^ 2 = 1 / 2 →
        ((x : 𝕊³) : E4) 3 = 0 → 0 < ((x : 𝕊³) : E4) 2 →
        (S.outerHomeo x : E3) 0 ^ 2 + (S.outerHomeo x : E3) 1 ^ 2 = ρ ^ 2 ∧
          (S.outerHomeo x : E3) 2 = ζ :=
  ⟨HeegaardSplitting.GenusOne.clifford, rfl, rfl,
    HeegaardSplitting.GenusOne.clifford_innerHomeo_meridian, _, _,
    HeegaardSplitting.GenusOne.clifford_outerHomeo_longitude⟩

/-- The genus of a Heegaard splitting is not determined by the space: the 3-sphere has
splittings of genus `0` and of genus `1`. -/
theorem sphere_has_splittings_of_genus_zero_and_one :
    Nonempty (HeegaardSplitting 𝕊³ 0) ∧ Nonempty (HeegaardSplitting 𝕊³ 1) :=
  ⟨sphere_has_genus_zero_splitting, sphere_has_genus_one_splitting⟩

/-- The splitting surface of a genus `1` splitting of the 3-sphere is a torus: it is
homeomorphic to the boundary torus `∂D² × S¹` of the solid torus. -/
theorem sphere_genus_one_splitting_surface :
    ∃ S : HeegaardSplitting 𝕊³ 1,
      Nonempty ((S.inner ∩ S.outer : Set 𝕊³) ≃ₜ sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) := by
  refine ⟨HeegaardSplitting.GenusOne.clifford, ⟨?_⟩⟩
  exact (surfaceHomeo HeegaardSplitting.GenusOne.clifford).trans
    HeegaardSplitting.GenusOne.frontierHomeo.symm

/-- Link with the second model of the library. In genus at most `1` the model
`standardHandlebody g` is homeomorphic to `Manifold3.handlebody g`, the product of a disc with
`g` holes and the unit interval, by a homeomorphism that carries frontier to frontier. -/
theorem exists_homeomorph_handlebody_standardHandlebody {g : ℕ} (hg : g ≤ 1) :
    ∃ φ : Manifold3.handlebody g ≃ₜ standardHandlebody g,
      ∀ x : Manifold3.handlebody g, (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) ↔
        (φ x : E3) ∈ frontier (standardHandlebody g) :=
  HeegaardSplitting.GenusOne.exists_homeomorph_handlebody hg

/-- Link with `Manifold3.IsHeegaardSplitting`. In genus at most `1` a pair of subsets of a
Hausdorff space is a Heegaard splitting in that sense exactly when it is the pair of pieces of
a `HeegaardSplitting`. -/
theorem isHeegaardSplitting_iff_exists_heegaardSplitting {M : Type*} [TopologicalSpace M]
    [T2Space M] {g : ℕ} (hg : g ≤ 1) (H₁ H₂ : Set M) :
    Manifold3.IsHeegaardSplitting g H₁ H₂ ↔
      ∃ S : HeegaardSplitting M g, S.inner = H₁ ∧ S.outer = H₂ := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_handlebody_standardHandlebody hg
  have hc : CompactSpace (Manifold3.handlebody g) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
  constructor
  · rintro ⟨hu, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
    exact ⟨{ inner := H₁
             outer := H₂
             union_eq := hu
             innerHomeo := e₁.trans φ
             outerHomeo := e₂.trans φ
             mem_outer_iff := fun x => (he₁ x).trans (hφ _)
             mem_inner_iff := fun x => (he₂ x).trans (hφ _)
             isClosed_inner := (isCompact_iff_compactSpace.2 e₁.symm.compactSpace).isClosed
             isClosed_outer := (isCompact_iff_compactSpace.2 e₂.symm.compactSpace).isClosed },
      rfl, rfl⟩
  · rintro ⟨S, rfl, rfl⟩
    refine ⟨S.union_eq, ⟨S.innerHomeo.trans φ.symm, fun x => ?_⟩,
      ⟨S.outerHomeo.trans φ.symm, fun x => ?_⟩⟩
    · rw [S.mem_outer_iff x, hφ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    · rw [S.mem_inner_iff x, hφ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

/-- Link with the cube with handles of the cobordisms of surfaces. In genus zero
`FiniteTypeFoundations.standardHandlebody` and `standardHandlebody` are homeomorphic: both are
compact convex bodies. -/
theorem exists_homeomorph_cubeWithHandles_zero :
    Nonempty (FiniteTypeFoundations.standardHandlebody 0 ≃ₜ standardHandlebody 0) := by
  have h0 : FiniteTypeFoundations.standardHandlebody 0 = FiniteTypeFoundations.lowerBox := by
    ext q
    exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.resolve_right fun ⟨_, i, _⟩ => i.elim0⟩,
      fun ⟨a, b, h⟩ => ⟨a, b, Or.inl h⟩⟩
  have hne : (interior FiniteTypeFoundations.lowerBox).Nonempty :=
    ⟨!₂[0, 0, -1], interior_maximal
      (fun q (hq : q ∈ FiniteTypeFoundations.lowerBoxInterior) =>
        (⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩ : q ∈ FiniteTypeFoundations.lowerBox))
      FiniteTypeFoundations.isOpen_lowerBoxInterior
      (by simp [FiniteTypeFoundations.lowerBoxInterior])⟩
  obtain ⟨h, -, h₂, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    FiniteTypeFoundations.convex_lowerBox hne FiniteTypeFoundations.isBounded_lowerBox
  rw [FiniteTypeFoundations.isClosed_lowerBox.closure_eq] at h₂
  exact ⟨(Homeomorph.setCongr h0).trans ((h.image FiniteTypeFoundations.lowerBox).trans
    (Homeomorph.setCongr (h₂.trans standardHandlebody_zero.symm)))⟩

end HeegaardSanity
