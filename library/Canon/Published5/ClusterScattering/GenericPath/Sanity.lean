import Canon.Models.Published5.ClusterScattering.Perturbation
import Canon.Published5.ClusterScattering.GenericPath
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests for generic paths

In the plane the general points are the points other than the origin; in space there are others that
are not general.  The generic paths for the walls of a scattering diagram are the paths along which
its path-ordered product is defined; a path may run in the hyperplane of a wall outside the wall,
but not through the boundary of the wall.

A straight path is generic for all rational hyperplanes exactly when its end points lie on none of
them and it runs through general points, and each of the conditions excludes a path that satisfies
the others. Such paths are generic for every scattering diagram, and any two different points on no
rational hyperplane are the ends of one.
-/

namespace Published5.Scattering.GenericPathSanity

open Cluster
open scoped ContDiff Topology

/-- In the plane, the general points are the points other than the origin. -/
theorem isGeneral_plane_iff (x : Fin 2 → ℝ) : IsGeneral x ↔ x ≠ 0 := by
  rw [isGeneral_iff]
  constructor
  · rintro h rfl
    have h1 := h ![1, 0] ![0, 1] (by decide) (by decide) (by simp [intPairing])
      (by simp [intPairing])
    have h2 := (Set.ext_iff.1 h1 ![0, 1]).1 (by simp [intPairing_fin_two])
    simp [intPairing_fin_two] at h2
  · exact fun hx n n' hn hn' h h' => Set.ext fun _ =>
      ⟨intPairing_eq_zero hx hn h h', intPairing_eq_zero hx hn' h' h⟩

/-- The points `(1, a, 0)` of the space with an integer `a` are not general: they lie on the
hyperplanes of `(a, -1, 0)` and of `(0, 0, 1)`. -/
theorem not_isGeneral_space (a : ℤ) : ¬ IsGeneral (![1, a, 0] : Fin 3 → ℝ) := by
  intro h
  have h1 := isGeneral_iff.1 h ![a, -1, 0] ![0, 0, 1] (fun h => by simpa using congrFun h 1)
    (by decide) (by simp [intPairing, dotProduct, Fin.sum_univ_three])
    (by simp [intPairing, dotProduct, Fin.sum_univ_three])
  have h2 := (Set.ext_iff.1 h1 ![0, 0, 1]).1
    (by simp [intPairing, dotProduct, Fin.sum_univ_three])
  simp [intPairing, dotProduct, Fin.sum_univ_three] at h2

/-- The point `(1, √2, 0)` of the space is general: the hyperplane of the third basis vector is
the only one that contains it. -/
theorem isGeneral_space : IsGeneral (![1, √2, 0] : Fin 3 → ℝ) := by
  have key : ∀ n : Fin 3 → ℤ, intPairing n ![1, √2, 0] = 0 → n 0 = 0 ∧ n 1 = 0 := fun n h =>
    eq_zero_of_add_mul_sqrt_two (by
      simpa [intPairing, dotProduct, Fin.sum_univ_three] using h)
  have hset : ∀ n : Fin 3 → ℤ, n ≠ 0 → intPairing n ![1, √2, 0] = 0 →
      {y : Fin 3 → ℝ | intPairing n y = 0} = {y | y 2 = 0} := by
    intro n hn h
    obtain ⟨h0, h1⟩ := key n h
    have h2 : n 2 ≠ 0 := fun h2 => hn (funext fun i => by fin_cases i <;> assumption)
    ext y
    simp [intPairing, dotProduct, Fin.sum_univ_three, h0, h1, h2]
  refine isGeneral_iff.2 fun n n' hn hn' h h' => ?_
  rw [hset n hn h, hset n' hn' h']

/-- The half-line of the points `(0, y)` with `0 ≤ y`, a wall in the plane. -/
def ray : Set (Fin 2 → ℝ) :=
  {x | x 0 = 0 ∧ 0 ≤ x 1}

/-- The half-line lies in the line `x₁ = 0`. -/
theorem apply_zero_of_mem_span_ray {x : Fin 2 → ℝ} (hx : x ∈ Submodule.span ℝ ray) : x 0 = 0 :=
  (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0))).2
    (fun _ hy => hy.1) hx

/-- A path that crosses the half-line is generic. -/
theorem isGenericPath_ray_of_crossing :
    IsGenericPath {ray} (AffineMap.lineMap ![1, 1] ![-1, 1] : ℝ → Fin 2 → ℝ) := by
  have hd : ∀ t : ℝ, deriv (AffineMap.lineMap ![1, 1] ![-1, 1] : ℝ → Fin 2 → ℝ) t = ![-2, 0] := by
    refine fun t => AffineMap.hasDerivAt_lineMap.deriv.trans (funext fun i => ?_)
    fin_cases i <;> norm_num
  have h1 : ∀ t : ℝ, (AffineMap.lineMap ![1, 1] ![-1, 1] t : Fin 2 → ℝ) 1 = 1 := fun t => by
    rw [AffineMap.lineMap_apply_module']
    norm_num
  refine ⟨AffineMap.contDiff_lineMap _ _, fun t _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact fun h => two_ne_zero (neg_eq_zero.1 (congrFun h 0))
  · rintro _ rfl h
    simpa using h.1
  · rintro _ rfl h
    simpa using h.1
  · rintro t - _ rfl h
    have hmem := intrinsicFrontier_subset ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 1))) h
    refine (notMem_intrinsicFrontier_iff hmem).2 ?_ h
    filter_upwards [(continuous_apply 1).continuousAt.eventually_const_lt
      (zero_lt_one.trans_eq (h1 t).symm)] with y hy hys
    exact ⟨apply_zero_of_mem_span_ray (affineSpan_subset_span hys), hy.le⟩
  · rintro t - _ rfl _ rfl h -
    rw [Set.inter_self, Fintype.card_fin, Nat.add_eq_right, Submodule.finrank_eq_zero,
      Submodule.span_eq_bot] at h
    exact one_ne_zero (congrFun (h ![0, 1] ⟨rfl, zero_le_one⟩) 1)
  · rintro t - _ rfl - h
    rw [hd] at h
    exact two_ne_zero (neg_eq_zero.1 (apply_zero_of_mem_span_ray h))

/-- A path in the line of the half-line, outside the half-line, is generic: it meets no wall. -/
theorem isGenericPath_ray_of_below :
    IsGenericPath {ray} (AffineMap.lineMap ![0, -2] ![0, -1] : ℝ → Fin 2 → ℝ) := by
  have hd : ∀ t : ℝ, deriv (AffineMap.lineMap ![0, -2] ![0, -1] : ℝ → Fin 2 → ℝ) t = ![0, 1] := by
    refine fun t => AffineMap.hasDerivAt_lineMap.deriv.trans (funext fun i => ?_)
    fin_cases i <;> norm_num
  have hr : ∀ t ≤ (1 : ℝ), (AffineMap.lineMap ![0, -2] ![0, -1] t : Fin 2 → ℝ) ∉ ray := by
    intro t ht h
    have h1 := h.2
    rw [AffineMap.lineMap_apply_module'] at h1
    norm_num at h1
    linarith
  have hcl : IsClosed ray :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 1))
  refine ⟨AffineMap.contDiff_lineMap _ _, fun t _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact fun h => one_ne_zero (congrFun h 1)
  · rintro _ rfl
    exact hr 0 zero_le_one
  · rintro _ rfl
    exact hr 1 le_rfl
  · rintro t ht _ rfl h
    exact hr t ht.2 (intrinsicFrontier_subset hcl h)
  · rintro t ht _ rfl _ _ _ h
    exact hr t ht.2 h.1
  · rintro t ht _ rfl h
    exact absurd h (hr t ht.2)

/-- A path through the end of the half-line is not generic for it. -/
theorem not_isGenericPath_ray_of_end :
    ¬ IsGenericPath {ray} (AffineMap.lineMap ![1, -1] ![-1, 1] : ℝ → Fin 2 → ℝ) := by
  intro h
  have h0 : (AffineMap.lineMap ![1, -1] ![-1, 1] (1 / 2 : ℝ) : Fin 2 → ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module']
    funext i
    fin_cases i <;> norm_num
  have h1 := h.notMem_intrinsicFrontier (1 / 2) ⟨by norm_num, by norm_num⟩ ray rfl
  rw [h0] at h1
  have h2 : Filter.Tendsto (fun s : ℝ => (![0, -s] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun s : ℝ => (![0, -s] : Fin 2 → ℝ) := by fun_prop
    have h4 := h3.tendsto 0
    rw [show (![0, -0] : Fin 2 → ℝ) = 0 by simp] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((h2.eventually ((notMem_intrinsicFrontier_iff
    (s := ray) ⟨rfl, le_rfl⟩).1 h1)).and self_mem_nhdsWithin).exists
  refine absurd (hs ?_).2 (by simpa using hs0)
  have h5 : (![0, -s] : Fin 2 → ℝ) = AffineMap.lineMap 0 ![0, 1] (-s) := by
    rw [AffineMap.lineMap_apply_module']
    simp
  rw [h5]
  exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ ⟨rfl, le_rfl⟩)
    (subset_affineSpan ℝ _ ⟨rfl, zero_le_one⟩)

/-- Without walls, the generic paths are the smooth immersions. -/
theorem isGenericPath_empty_iff {ι : Type*} [Fintype ι] {γ : ℝ → ι → ℝ} : IsGenericPath ∅ γ ↔
    ContDiff ℝ ∞ γ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0 :=
  ⟨fun h => ⟨h.contDiff, h.deriv_ne_zero⟩, fun h => ⟨h.1, h.2, fun _ h => h.elim, fun _ h => h.elim,
    fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩⟩

/-- The straight path between two different points is generic for all rational hyperplanes when the
two points lie on none of them and the segment between them runs through general points. -/
theorem isGenericPath_lineMap_iff {ι : Type*} [Fintype ι] {a b : ι → ℝ} :
    IsGenericPath (rationalHyperplanes ι) (AffineMap.lineMap a b) ↔
      a ≠ b ∧ (∀ n : ι → ℤ, n ≠ 0 → intPairing n a ≠ 0) ∧
        (∀ n : ι → ℤ, n ≠ 0 → intPairing n b ≠ 0) ∧ ∀ x ∈ segment ℝ a b, IsGeneral x := by
  have hd : ∀ t : ℝ, HasDerivAt (AffineMap.lineMap a b) (b - a) t := fun t =>
    AffineMap.hasDerivAt_lineMap
  rw [segment_eq_image_lineMap, Set.forall_mem_image, isGenericPath_rationalHyperplanes_iff,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  constructor
  · rintro ⟨-, h0, ha, hb, hgen, -⟩
    refine ⟨?_, ha, hb, hgen⟩
    have h1 := h0 0 ⟨le_rfl, zero_le_one⟩
    rwa [(hd 0).deriv, sub_ne_zero, ne_comm] at h1
  · rintro ⟨hab, ha, hb, hgen⟩
    refine ⟨?_, fun t _ => ?_, ha, hb, hgen, fun t _ n hn h => ?_⟩
    · exact AffineMap.contDiff_lineMap a b
    · rw [(hd t).deriv, sub_ne_zero]
      exact hab.symm
    · rw [(hd t).deriv]
      intro h0
      rw [AffineMap.lineMap_apply_module', intPairing_add_right, intPairing_smul_right, h0,
        mul_zero, zero_add] at h
      exact ha n hn h

/-- The straight path from `(1, √2)` to `(-1, √2)` is generic for all rational lines. -/
theorem isGenericPath_horizontal : IsGenericPath (rationalHyperplanes (Fin 2))
    (AffineMap.lineMap ![1, √2] ![-1, √2]) := by
  refine isGenericPath_lineMap_iff.2 ⟨fun h => ?_, ?_, ?_, ?_⟩
  · have := congrFun h 0
    norm_num at this
  · simpa using intPairing_mul_sqrt_two_ne_zero one_ne_zero one_ne_zero
  · simpa using intPairing_mul_sqrt_two_ne_zero (a := -1) (b := 1) (by decide) (by decide)
  · rintro x ⟨s, t, hs, ht, hst, rfl⟩
    refine (isGeneral_plane_iff _).2 fun h => ?_
    have h1 := congrFun h 1
    simp [← add_mul, hst] at h1

/-- The line `x i = 0` of the plane. -/
def axis (i : Fin 2) : Set (Fin 2 → ℝ) :=
  {x | x i = 0}

/-- The straight path from `(1, 1)` to `(-1, -1)` is not generic for the two coordinate lines: it
runs through the origin.  Its end points lie on neither line, and it is transversal to both. -/
theorem not_isGenericPath_through_zero :
    ¬ IsGenericPath {axis 0, axis 1} (AffineMap.lineMap ![1, 1] ![-1, -1]) := by
  intro h
  have h0 : (AffineMap.lineMap ![1, 1] ![-1, -1] (1 / 2 : ℝ) : Fin 2 → ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module']
    funext i
    fin_cases i <;> norm_num
  refine h.notMem_inter (1 / 2) ⟨by norm_num, by norm_num⟩ (axis 0) (Or.inl rfl) (axis 1)
    (Or.inr rfl) ?_
    (h0 ▸ ⟨rfl, rfl⟩)
  rw [Fintype.card_fin, Nat.add_eq_right, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  rintro x ⟨hx0, hx1⟩
  funext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- A path that ends on a wall is not generic. -/
theorem not_isGenericPath_of_target :
    ¬ IsGenericPath {axis 1} (AffineMap.lineMap ![1, 1] ![1, 0]) := fun h =>
  h.target_notMem _ rfl (by simp [axis])

/-- A path that begins on a wall is not generic. -/
theorem not_isGenericPath_of_source :
    ¬ IsGenericPath {axis 1} (AffineMap.lineMap ![1, 0] ![1, 1]) := fun h =>
  h.source_notMem _ rfl (by simp [axis])

/-- The function `x * |x|` is differentiable, with the derivative `2 * |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (g := fun x => 2 * |x|) (x := 0) (fun y hy => ?_)
    (by fun_prop) (by fun_prop) x
  refine ((hasDerivAt_id' y).fun_mul (hasDerivAt_abs hy)).congr_deriv ?_
  rw [self_mul_sign]
  ring

/-- A path that is only once continuously differentiable is not generic, for any walls. -/
theorem not_isGenericPath_of_not_smooth (𝒲 : Set (Set (Fin 2 → ℝ))) :
    ¬ IsGenericPath 𝒲 fun t => ![1 - 2 * t + (t - 1 / 2) * |t - 1 / 2|, √2] := by
  intro h
  have h1 : ContDiff ℝ 2 fun x : ℝ => x * |x| := by
    have h2 := (contDiff_infty.1 ((contDiff_pi.1 h.contDiff 0).comp
      (contDiff_id.add (contDiff_const (c := (1 / 2 : ℝ)))))) 2
    have h3 := h2.add (contDiff_const.mul contDiff_id : ContDiff ℝ 2 fun x : ℝ => 2 * x)
    have h4 : (fun x : ℝ => x * |x|) = fun x : ℝ => (![1 - 2 * (x + 1 / 2) +
        (x + 1 / 2 - 1 / 2) * |x + 1 / 2 - 1 / 2|, √2] : Fin 2 → ℝ) 0 + 2 * x := by
      funext x
      simp
      ring
    rw [h4]
    exact h3
  have h2 : deriv (fun x : ℝ => x * |x|) = fun x => 2 * |x| :=
    funext fun x => (hasDerivAt_mul_abs x).deriv
  have h3 := ((contDiff_succ_iff_deriv (n := 1)).1 h1).2.2.differentiable one_ne_zero 0
  rw [h2] at h3
  refine not_differentiableAt_abs_zero ?_
  simpa using h3.const_mul (1 / 2)

/-- A path that touches a wall without crossing it is not generic. -/
theorem not_isGenericPath_of_tangent :
    ¬ IsGenericPath {axis 1} fun t => ![t, (2 * t - 1) ^ 2] := by
  intro h
  refine h.transversal (1 / 2) ⟨by norm_num, by norm_num⟩ _ rfl (by simp [axis]) ?_
  have hd : HasDerivAt (fun t : ℝ => ![t, (2 * t - 1) ^ 2]) ![1, 0] (1 / 2) := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_id' _
    · exact ((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const 1).fun_pow 2).congr_deriv
        (by norm_num)
  rw [hd.deriv]
  exact Submodule.subset_span rfl

/-- A constant path is not generic, for any walls: generic paths are immersions. -/
theorem not_isGenericPath_const {ι : Type*} [Fintype ι] (𝒲 : Set (Set (ι → ℝ))) (x : ι → ℝ) :
    ¬ IsGenericPath 𝒲 fun _ => x := fun h =>
  h.deriv_ne_zero 0 ⟨le_rfl, zero_le_one⟩ (deriv_const 0 x)

section General

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- For the walls of a scattering diagram, the generic paths are the paths along which its
path-ordered product is defined. -/
theorem isGenericPath_supports_iff (𝔇 : ScatteringDiagram B k) (γ : ℝ → ι → ℝ) :
    IsGenericPath (Wall.support '' 𝔇.walls) γ ↔ 𝔇.IsAdmissiblePath γ :=
  Scattering.isGenericPath_supports_iff

/-- The path-ordered product of every scattering diagram is defined along a path that is generic for
all rational hyperplanes. -/
theorem isAdmissiblePath (𝔇 : ScatteringDiagram B k) {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath (rationalHyperplanes ι) γ) : 𝔇.IsAdmissiblePath γ :=
  hγ.isAdmissiblePath 𝔇

/-- Any two different points that lie on no rational hyperplane are the ends of a path that is
generic for all rational hyperplanes. -/
theorem exists_isGenericPath {a b : ι → ℝ} (hab : a ≠ b)
    (ha : ∀ n : ι → ℤ, n ≠ 0 → intPairing n a ≠ 0) (hb : ∀ n : ι → ℤ, n ≠ 0 → intPairing n b ≠ 0) :
    ∃ γ, IsGenericPath (rationalHyperplanes ι) γ ∧ γ 0 = a ∧ γ 1 = b := by
  obtain ⟨c, -, hc⟩ := exists_isGenericPath_push (γ := AffineMap.lineMap a b)
    (AffineMap.contDiff_lineMap a b)
    (fun t _ => by rw [AffineMap.hasDerivAt_lineMap.deriv, sub_ne_zero]; exact hab.symm)
    (by simpa using ha) (by simpa using hb) one_pos
  exact ⟨_, hc, by simp [push_zero], by simp [push_one]⟩

/-- A path that is generic for all rational hyperplanes meets each of them finitely often. -/
theorem finite_crossings {γ : ℝ → ι → ℝ} (hγ : IsGenericPath (rationalHyperplanes ι) γ) {n : ι → ℤ}
    (hn : n ≠ 0) : {t ∈ Set.Icc (0 : ℝ) 1 | intPairing n (γ t) = 0}.Finite :=
  hγ.finite_setOf hn

/-- The reverse of a generic path is generic. -/
theorem isGenericPath_reverse {𝒲 : Set (Set (ι → ℝ))} {γ : ℝ → ι → ℝ} (hγ : IsGenericPath 𝒲 γ) :
    IsGenericPath 𝒲 fun t => γ (1 - t) := by
  have hd : ∀ t, deriv (fun t => γ (1 - t)) t = -deriv γ (1 - t) := deriv_comp_const_sub γ 1
  have hI : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  refine ⟨hγ.contDiff.comp (contDiff_const.sub contDiff_id), fun t ht => ?_,
    by simpa using hγ.target_notMem, by simpa using hγ.source_notMem,
    fun t ht => hγ.notMem_intrinsicFrontier _ (hI t ht), fun t ht => hγ.notMem_inter _ (hI t ht),
    fun t ht 𝔡 h𝔡 h => ?_⟩
  · rw [hd, neg_ne_zero]
    exact hγ.deriv_ne_zero _ (hI t ht)
  · rw [hd, neg_mem_iff]
    exact hγ.transversal _ (hI t ht) 𝔡 h𝔡 h

end General

end Published5.Scattering.GenericPathSanity
