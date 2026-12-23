/-
Glued tetrahedra mapped straight near their vertices onto the future cone.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Equivariant
import Canon.Lemmas.SpineCalculus.EpsteinPenner.LightCone
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.GroupTheory.Perm.Sign

/-!
# Models of triangulations in the future cone

A model consists of glued tetrahedra, a deck element for each face and, for each tetrahedron, a map
of its simplex to the closed future cone that goes straight into the null site of each vertex. The
translates of the maps cover every ray of the open cone once up to gluing. A threshold is a small
value: a point has a site of smaller value only near the vertex at that site.

## Main definitions

* `SpineCalculus.Realisation.Model`
* `SpineCalculus.Realisation.Model.IsThreshold`
* `SpineCalculus.Realisation.Model.cornerValue`: where a ray from a vertex passes the threshold.

## Main results

* `SpineCalculus.Realisation.Model.exists_isThreshold`
* `SpineCalculus.Realisation.Model.value_iff`: the points above the threshold.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells

namespace SpineCalculus.Realisation

/-- One gluing step between points of the simplices. -/
def SimplexStep {Tet Face : Type} (side : Face × Bool ≃ Tet × Fin 4)
    (perm : Face → Equiv.Perm (Fin 4)) (p q : Tet × (Fin 4 → ℝ)) : Prop :=
  ∃ f, p.1 = (side (f, false)).1 ∧ p.2 (side (f, false)).2 = 0 ∧
    q.1 = (side (f, true)).1 ∧ q.2 = p.2 ∘ (perm f).symm

/-- Glued tetrahedra with equivariant maps to the future cone that are straight at the vertices. -/
structure Model {ι : Type*} (C : Sites ι) {G : Type*} [Group G] [MulAction G ι]
    (ρ : C.Action G) where
  /-- The tetrahedra. -/
  Tet : Type
  /-- The faces. -/
  Face : Type
  [fintypeTet : Fintype Tet]
  [fintypeFace : Fintype Face]
  /-- The two sides of a face. -/
  side : Face × Bool ≃ Tet × Fin 4
  /-- The gluing of a face. -/
  perm : Face → Equiv.Perm (Fin 4)
  perm_apex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2
  sign_perm : ∀ f, Equiv.Perm.sign (perm f) = -1
  /-- The element that moves the second tetrahedron of a face next to the first. -/
  deck : Face → G
  /-- The sites at the vertices. -/
  vertex : Tet → Fin 4 → ι
  vertex_glue : ∀ f b, b ≠ (side (f, false)).2 →
    deck f • vertex (side (f, true)).1 (perm f b) = vertex (side (f, false)).1 b
  /-- The map of a simplex. -/
  map : Tet → (Fin 4 → ℝ) → Space
  /-- The size of the corners in which the maps are straight. -/
  θ : ℝ
  θ_pos : 0 < θ
  θ_le : θ ≤ 1 / 3
  null : ∀ a, quad (C.site a) = 0
  one_le_polar : ∀ ⦃a b⦄, a ≠ b → 1 ≤ polar (C.site a) (C.site b)
  continuousOn_map : ∀ t, ContinuousOn (map t) (stdSimplex ℝ (Fin 4))
  map_corner : ∀ t a, ∀ x ∈ stdSimplex ℝ (Fin 4), 1 - θ ≤ x a → ∀ l ∈ Icc (0 : ℝ) 1,
    map t (l • x + (1 - l) • Pi.single a 1) =
      l • map t x + (1 - l) • C.site (vertex t a)
  map_mem_future : ∀ t, ∀ x ∈ stdSimplex ℝ (Fin 4), (∀ a, x a < 1) → map t x ∈ future
  map_glue : ∀ f, ∀ x ∈ stdSimplex ℝ (Fin 4), x (side (f, false)).2 = 0 →
    ρ.rep (deck f) (map (side (f, true)).1 (x ∘ (perm f).symm)) = map (side (f, false)).1 x
  exists_map_eq : ∀ y ∈ future, ∃ t, ∃ x ∈ stdSimplex ℝ (Fin 4), ∃ (γ : G) (c : ℝ),
    0 < c ∧ (∀ a, x a < 1) ∧ ρ.rep γ (map t x) = c • y
  eqvGen_of_map_eq : ∀ t t', ∀ x ∈ stdSimplex ℝ (Fin 4), ∀ x' ∈ stdSimplex ℝ (Fin 4),
    (∀ a, x a < 1) → (∀ a, x' a < 1) → ∀ (γ : G) (c : ℝ), 0 < c →
      ρ.rep γ (map t x) = c • map t' x' →
        Relation.EqvGen (SimplexStep side perm) (t, x) (t', x')

instance {ι : Type*} {C : Sites ι} {G : Type*} [Group G] [MulAction G ι] {ρ : C.Action G}
    (D : Model C ρ) : Fintype D.Tet :=
  D.fintypeTet

instance {ι : Type*} {C : Sites ι} {G : Type*} [Group G] [MulAction G ι] {ρ : C.Action G}
    (D : Model C ρ) : Fintype D.Face :=
  D.fintypeFace

namespace Model

variable {ι : Type*} {C : Sites ι} {G : Type*} [Group G] [MulAction G ι] {ρ : C.Action G}
  (D : Model C ρ) {ε : ℝ}

/-- The point at the distance `θ` from a vertex on the ray from it through a point. -/
def cornerPoint (a : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Pi.single a 1 + (D.θ / (1 - x a)) • (x - Pi.single a 1)

/-- The distance from the vertex at which its site has value `ε` on the ray through a point. -/
def cornerValue (ε : ℝ) (t : D.Tet) (a : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  let A := C.value (D.vertex t a) (D.map t (D.cornerPoint a x))
  let N := quad (D.map t (D.cornerPoint a x))
  D.θ * (ε ^ 2 * A / (A ^ 2 - ε ^ 2 * N + ε ^ 2 * A))

/-- The number `ε` is small for the model. -/
structure IsThreshold (ε : ℝ) : Prop where
  pos : 0 < ε
  lt_one : ε < 1
  lt_value : ∀ t, ∀ x ∈ stdSimplex ℝ (Fin 4), (∀ a, x a ≤ 1 - D.θ) → ∀ v,
    ε * √(quad (D.map t x)) < C.value v (D.map t x)
  mul_value_le : ∀ t a, ∀ x ∈ stdSimplex ℝ (Fin 4), (∀ b, x b ≤ 1 - D.θ) →
    ε * C.value (D.vertex t a) (D.map t x) ≤ 2 * √(quad (D.map t x))

variable {D}

/-- The point at distance `θ` lies in the simplex, at that distance. -/
theorem cornerPoint_mem {a : Fin 4} {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (ha : x a < 1) : D.cornerPoint a x ∈ stdSimplex ℝ (Fin 4) ∧
      D.cornerPoint a x a = 1 - D.θ ∧ ∀ b, D.cornerPoint a x b ≤ 1 - D.θ := by
  have hμ : 0 < 1 - x a := by linarith
  have hval : ∀ b, D.cornerPoint a x b =
      if b = a then 1 - D.θ else D.θ / (1 - x a) * x b := fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp only [cornerPoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
        smul_eq_mul, if_true]
      field_simp
      ring
    · simp [cornerPoint, hb]
  have hsum : ∑ b, D.cornerPoint a x b = 1 := by
    simp only [cornerPoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx.2]
    simp
  refine ⟨⟨fun b => ?_, hsum⟩, by rw [hval, if_pos rfl], fun b => ?_⟩
  · rw [hval]
    split_ifs
    exacts [by linarith [D.θ_le], mul_nonneg (div_nonneg D.θ_pos.le hμ.le) (hx.1 b)]
  · rw [hval]
    split_ifs with hb
    · exact le_rfl
    · have : x b ≤ 1 - x a := by
        have := Finset.add_le_sum (fun i _ => hx.1 i) (Finset.mem_univ a) (Finset.mem_univ b)
          (Ne.symm hb)
        rw [hx.2] at this
        linarith
      calc D.θ / (1 - x a) * x b ≤ D.θ / (1 - x a) * (1 - x a) :=
            mul_le_mul_of_nonneg_left this (div_nonneg D.θ_pos.le hμ.le)
        _ = D.θ := div_mul_cancel₀ _ hμ.ne'
        _ ≤ 1 - D.θ := by linarith [D.θ_le]

/-- The point at distance `θ` depends on the ray only. -/
theorem cornerPoint_ray {a : Fin 4} {x : Fin 4 → ℝ} (ha : x a < 1) {s : ℝ} (hs : 0 < s) :
    D.cornerPoint a (Pi.single a 1 + s • (x - Pi.single a 1)) = D.cornerPoint a x := by
  have hμ : 1 - x a ≠ 0 := by linarith
  simp only [cornerPoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
    smul_eq_mul, add_sub_cancel_left, smul_smul]
  congr 2
  rw [show 1 - (1 + s * (x a - 1)) = s * (1 - x a) by ring]
  field_simp

/-- The threshold distance is positive and less than `θ`. -/
theorem IsThreshold.cornerValue_mem (h : D.IsThreshold ε) (t : D.Tet) {a : Fin 4}
    {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (ha : x a < 1) :
    D.cornerValue ε t a x ∈ Ioo 0 D.θ := by
  obtain ⟨hp, -, hp'⟩ := cornerPoint_mem (D := D) hx ha
  have hfut := D.map_mem_future t _ hp fun b => by linarith [hp' b, D.θ_pos]
  have hlt := h.lt_value t _ hp hp' (D.vertex t a)
  set A := C.value (D.vertex t a) (D.map t (D.cornerPoint a x))
  set N := quad (D.map t (D.cornerPoint a x))
  have hA : 0 < A := (mul_pos h.pos (Real.sqrt_pos.2 hfut.2)).trans hlt
  have h2 : ε ^ 2 * N < A ^ 2 := by
    have := pow_lt_pow_left₀ hlt (mul_nonneg h.pos.le (Real.sqrt_nonneg _)) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hfut.2.le] at this
  have hd : 0 < A ^ 2 - ε ^ 2 * N + ε ^ 2 * A := by nlinarith [h.pos]
  refine ⟨mul_pos D.θ_pos (div_pos (mul_pos (pow_pos h.pos 2) hA) hd), ?_⟩
  show D.θ * _ < D.θ
  exact mul_lt_of_lt_one_right D.θ_pos ((div_lt_one hd).2 (by linarith))

/-- The point of a corner on the segment from the site to the point at distance `θ`. -/
theorem map_eq_of_corner (t : D.Tet) {a : Fin 4} {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) (ha : x a < 1) (hθ : 1 - x a ≤ D.θ) :
    D.map t x = ((1 - x a) / D.θ) • D.map t (D.cornerPoint a x) +
      (1 - (1 - x a) / D.θ) • C.site (D.vertex t a) := by
  obtain ⟨hp, hpa, -⟩ := cornerPoint_mem (D := D) hx ha
  rw [← D.map_corner t a _ hp hpa.ge _
    ⟨div_nonneg (by linarith) D.θ_pos.le, (div_le_one D.θ_pos).2 hθ⟩]
  congr 1
  rw [cornerPoint, smul_add, smul_smul,
    show (1 - x a) / D.θ * (D.θ / (1 - x a)) = 1 by
      field_simp [D.θ_pos.ne', show 1 - x a ≠ 0 by linarith],
    one_smul, sub_smul, one_smul]
  abel

/-- In a corner the values are compared by the distance from the vertex. -/
theorem IsThreshold.corner_spec (h : D.IsThreshold ε) (t : D.Tet) {a : Fin 4}
    {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (ha : x a < 1) (hθ : 1 - x a ≤ D.θ) :
    (ε * √(quad (D.map t x)) ≤ C.value (D.vertex t a) (D.map t x) ↔
      D.cornerValue ε t a x ≤ 1 - x a) ∧
    (ε * √(quad (D.map t x)) < C.value (D.vertex t a) (D.map t x) ↔
      D.cornerValue ε t a x < 1 - x a) ∧
    ∀ v, v ≠ D.vertex t a → ε * √(quad (D.map t x)) < C.value v (D.map t x) := by
  obtain ⟨hp, -, hp'⟩ := cornerPoint_mem (D := D) hx ha
  have hfut := D.map_mem_future t _ hp fun b => by linarith [hp' b, D.θ_pos]
  set r := (1 - x a) / D.θ with hr
  set P := D.map t (D.cornerPoint a x) with hP
  set w := C.site (D.vertex t a) with hw
  have hr0 : 0 < r := div_pos (by linarith) D.θ_pos
  have hr1 : r ≤ 1 := (div_le_one D.θ_pos).2 hθ
  have hy : D.map t x = r • P + (1 - r) • w := map_eq_of_corner t hx ha hθ
  set A := C.value (D.vertex t a) P with hA'
  set N := quad P
  have hN : 0 < N := hfut.2
  have hval : C.value (D.vertex t a) (D.map t x) = r * A := by
    rw [hy, map_add, map_smul, map_smul]
    show r * A + (1 - r) * polar w w = r * A
    rw [polar_self, D.null]
    ring
  have hq : quad (D.map t x) = r * ((1 - r) * A + r * N) := by
    rw [hy, quad_add, quad_smul, quad_smul, D.null, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, polar_comm P w, show polar w P = A from rfl]
    ring
  have hlt := h.lt_value t _ hp hp' (D.vertex t a)
  have hApos : 0 < A := (mul_pos h.pos (Real.sqrt_pos.2 hN)).trans hlt
  have hin : 0 < (1 - r) * A + r * N :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hApos.le) (mul_pos hr0 hN)
  have h2 : ε ^ 2 * N < A ^ 2 := by
    have := pow_lt_pow_left₀ hlt (mul_nonneg h.pos.le (Real.sqrt_nonneg _)) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hN.le] at this
  have hd : 0 < A ^ 2 - ε ^ 2 * N + ε ^ 2 * A := by nlinarith [h.pos]
  have hcv : D.cornerValue ε t a x = D.θ * (ε ^ 2 * A / (A ^ 2 - ε ^ 2 * N + ε ^ 2 * A)) := rfl
  have hμ : 1 - x a = D.θ * r := by rw [hr, mul_div_cancel₀ _ D.θ_pos.ne']
  have hle0 : 0 ≤ ε * √(r * ((1 - r) * A + r * N)) := mul_nonneg h.pos.le (Real.sqrt_nonneg _)
  have hsq : (ε * √(r * ((1 - r) * A + r * N))) ^ 2 = ε ^ 2 * (r * ((1 - r) * A + r * N)) := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hr0 hin).le]
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [hval, hq, hcv, hμ, mul_le_mul_iff_right₀ D.θ_pos, div_le_iff₀ hd,
      ← pow_le_pow_iff_left₀ hle0 (mul_nonneg hr0.le hApos.le) two_ne_zero, hsq]
    constructor <;> intro h' <;> nlinarith
  · rw [hval, hq, hcv, hμ, mul_lt_mul_iff_right₀ D.θ_pos, div_lt_iff₀ hd,
      ← pow_lt_pow_iff_left₀ hle0 (mul_nonneg hr0.le hApos.le) two_ne_zero, hsq]
    constructor <;> intro h' <;> nlinarith
  · have hv' := h.lt_value t _ hp hp' v
    have hπ := D.one_le_polar hv
    have hεA := h.mul_value_le t a _ hp hp'
    have hB : C.value v (D.map t x) =
        r * C.value v P + (1 - r) * polar (C.site v) w := by
      rw [hy, map_add, map_smul, map_smul]
      rfl
    rw [hB, hq]
    refine lt_of_le_of_lt ?_ (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv' hr0)
      (le_mul_of_one_le_right (by linarith : 0 ≤ 1 - r) hπ))
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg hr0.le
      (mul_nonneg h.pos.le (Real.sqrt_nonneg _))) (by linarith))
    rw [hsq, add_sq, mul_pow, mul_pow, Real.sq_sqrt hN.le]
    have h3 : ε * A * (ε * (r * (1 - r))) ≤ 2 * √N * (ε * (r * (1 - r))) :=
      mul_le_mul_of_nonneg_right hεA (mul_nonneg h.pos.le (mul_nonneg hr0.le (by linarith)))
    nlinarith [sq_nonneg (1 - r)]

/-- **The points above the threshold.** -/
theorem IsThreshold.value_iff (h : D.IsThreshold ε) (t : D.Tet) {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) (hlt : ∀ a, x a < 1) :
    ((∀ v, ε * √(quad (D.map t x)) ≤ C.value v (D.map t x)) ↔
      ∀ a, D.cornerValue ε t a x ≤ 1 - x a) ∧
    ((∀ v, ε * √(quad (D.map t x)) < C.value v (D.map t x)) ↔
      ∀ a, D.cornerValue ε t a x < 1 - x a) := by
  by_cases hc : ∃ a, 1 - x a ≤ D.θ
  · obtain ⟨a, ha⟩ := hc
    obtain ⟨h1, h2, h3⟩ := h.corner_spec t hx (hlt a) ha
    have hother : ∀ b, b ≠ a → D.cornerValue ε t b x < 1 - x b := fun b hb => by
      have := Finset.add_le_sum (fun i _ => hx.1 i) (Finset.mem_univ b) (Finset.mem_univ a) hb
      rw [hx.2] at this
      linarith [(h.cornerValue_mem t hx (hlt b)).2, D.θ_le]
    refine ⟨⟨fun H b => ?_, fun H v => ?_⟩, ⟨fun H b => ?_, fun H v => ?_⟩⟩
    · rcases eq_or_ne b a with rfl | hb
      exacts [h1.1 (H _), (hother b hb).le]
    · rcases eq_or_ne v (D.vertex t a) with rfl | hv
      exacts [h1.2 (H a), (h3 v hv).le]
    · rcases eq_or_ne b a with rfl | hb
      exacts [h2.1 (H _), hother b hb]
    · rcases eq_or_ne v (D.vertex t a) with rfl | hv
      exacts [h2.2 (H a), h3 v hv]
  · push Not at hc
    have hv := h.lt_value t x hx fun a => by linarith [hc a]
    have hμ : ∀ a, D.cornerValue ε t a x < 1 - x a := fun a =>
      (h.cornerValue_mem t hx (hlt a)).2.trans (hc a)
    exact ⟨iff_of_true (fun v => (hv v).le) fun a => (hμ a).le, iff_of_true hv hμ⟩

variable (D) in
/-- **Thresholds exist.** -/
theorem exists_isThreshold : ∃ ε, D.IsThreshold ε := by
  classical
  set B := {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a ≤ 1 - D.θ} with hB
  have hBc : IsCompact B := (isCompact_stdSimplex ℝ (Fin 4)).inter_right
    (isClosed_Iic (a := fun _ : Fin 4 => 1 - D.θ))
  set K := ⋃ t, D.map t '' B with hK
  have hKc : IsCompact K := isCompact_iUnion fun t =>
    hBc.image_of_continuousOn ((D.continuousOn_map t).mono fun _ hx => hx.1)
  have hKf : K ⊆ future := by
    rintro _ hy
    obtain ⟨t, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact D.map_mem_future t x hx.1 fun a => by linarith [hx.2 a, D.θ_pos]
  obtain ⟨q, hq⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => √(quad y)) (Real.continuous_sqrt.comp continuous_quad).continuousOn
  have hfin := C.finite_le K hKc hKf q
  have hpos : ∀ v, ∀ y ∈ K, 0 < C.value v y := fun v y hy =>
    (polar_pos (hKf hy) (C.site_mem v) (C.site_ne v)).trans_eq (polar_comm _ _)
  have hcont : ∀ v : ι, ContinuousOn (fun y => C.value v y / √(quad y)) K := fun v =>
    ((continuous_polar _).continuousOn).div
      (Real.continuous_sqrt.comp continuous_quad).continuousOn
      fun y hy => (Real.sqrt_pos.2 (hKf hy).2).ne'
  have hsmall : ∀ v ∈ hfin.toFinset, ∃ δ > 0, ∀ y ∈ K, δ ≤ C.value v y / √(quad y) := fun v hv => by
    obtain ⟨y₀, hy₀, -⟩ := hfin.mem_toFinset.1 hv
    obtain ⟨y, hy, hmin⟩ := hKc.exists_isMinOn ⟨y₀, hy₀⟩ (hcont v)
    exact ⟨_, div_pos (hpos v y hy) (Real.sqrt_pos.2 (hKf hy).2), fun z hz => hmin hz⟩
  choose δ hδ hδK using hsmall
  have hratio : ∀ t a, ∃ R, ∀ x ∈ B,
      C.value (D.vertex t a) (D.map t x) / √(quad (D.map t x)) ≤ R := fun t a => by
    obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn (hcont (D.vertex t a))
    exact ⟨R, fun x hx => (le_abs_self _).trans (hR _ (mem_iUnion.2 ⟨t, x, hx, rfl⟩))⟩
  choose R hR using hratio
  let M := 1 + ∑ t, ∑ a, |R t a|
  have hM : 0 < M := by positivity
  set s := (insert 1 (insert (2 / M) (hfin.toFinset.attach.image fun v => δ v.1 v.2))) with hs
  have hsne : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set η := s.min' hsne
  have hη : 0 < η := by
    refine (Finset.lt_min'_iff s hsne).2 fun y hy => ?_
    simp only [hs, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and] at hy
    rcases hy with rfl | rfl | ⟨v, rfl⟩
    exacts [one_pos, div_pos two_pos hM, hδ _ _]
  refine ⟨η / 2, half_pos hη, ?_, fun t x hx hxθ v => ?_, fun t a x hx hxθ => ?_⟩
  · linarith [s.min'_le 1 (Finset.mem_insert_self _ _)]
  · have hyK : D.map t x ∈ K := mem_iUnion.2 ⟨t, x, ⟨hx, hxθ⟩, rfl⟩
    have hq0 := Real.sqrt_pos.2 (hKf hyK).2
    by_cases hv : v ∈ hfin.toFinset
    · have h1 := (s.min'_le _ (by
        simp only [hs, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
        exact .inr (.inr ⟨⟨v, hv⟩, rfl⟩))).trans (hδK v hv _ hyK)
      rw [le_div_iff₀ hq0] at h1
      nlinarith
    · rw [hfin.mem_toFinset] at hv
      have h1 : q < C.value v (D.map t x) := not_le.1 fun hle => hv ⟨_, hyK, hle⟩
      have h2 : √(quad (D.map t x)) ≤ q := (le_abs_self _).trans (hq _ hyK)
      nlinarith [s.min'_le 1 (Finset.mem_insert_self _ _)]
  · have hyK : D.map t x ∈ K := mem_iUnion.2 ⟨t, x, ⟨hx, hxθ⟩, rfl⟩
    have hq0 := Real.sqrt_pos.2 (hKf hyK).2
    have h1 : C.value (D.vertex t a) (D.map t x) ≤ M * √(quad (D.map t x)) := by
      rw [← div_le_iff₀ hq0]
      refine (hR t a x ⟨hx, hxθ⟩).trans ((le_abs_self _).trans ?_)
      calc |R t a| ≤ ∑ b, |R t b| :=
            Finset.single_le_sum (f := fun b => |R t b|) (fun b _ => abs_nonneg _) (Finset.mem_univ
              a)
        _ ≤ ∑ t', ∑ b, |R t' b| := Finset.single_le_sum
            (f := fun t' => ∑ b, |R t' b|) (fun t' _ => by positivity) (Finset.mem_univ t)
        _ ≤ M := by simp [M]
    have h2 : η ≤ 2 / M := s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [le_div_iff₀ hM] at h2
    nlinarith [hpos (D.vertex t a) _ hyK]

end Model

end SpineCalculus.Realisation

end
