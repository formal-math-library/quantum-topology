/-
Bands across the sides of a listed surface.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.CutArcs

/-!
# Bands across the sides of a listed surface

Around the middle of each side there is a disc between the inner triangles beside it, or between
the inner triangle and the boundary.  The arcs across the side make up a crosscut of it.  Open
bands at different sides are disjoint and miss the inner triangles.

## Main definitions

* `NormalSurfaces.Conjugacy.bandRegion`: the part of the space that holds the open band.
* `NormalSurfaces.Conjugacy.bandMap`: the parametrisation of the band.
* `NormalSurfaces.Conjugacy.IsInnerEnd`: an end of the crosscut on an inner triangle.

## Main results

* `NormalSurfaces.Conjugacy.exists_band`: the band and its crosscut.
-/

open Set Metric Topology Canon Complex

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-- Both coordinates of the side exceed a quarter and the others are below a sixth. -/
def bandRegion (e : Finset (Fin (c.1 + 1))) : Set (Fin (c.1 + 1) → ℝ) :=
  {x | (∀ i ∈ e, 1 / 4 < x i) ∧ ∀ i ∉ e, x i < 1 / 6}

/-- The regions of different sides are disjoint. -/
theorem disjoint_bandRegion {e e' : Finset (Fin (c.1 + 1))} (h : e ≠ e') :
    Disjoint (bandRegion e) (bandRegion e') := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨i, ⟨hi, hi'⟩ | ⟨hi', hi⟩⟩ : ∃ i, (i ∈ e ∧ i ∉ e') ∨ (i ∈ e' ∧ i ∉ e) := by
    by_contra! hall
    exact h (Finset.ext fun i => ⟨(hall i).1, (hall i).2⟩)
  · linarith [hx.1 i hi, hx'.2 i hi']
  · linarith [hx'.1 i hi', hx.2 i hi]

/-- The region of a side misses the inner triangles. -/
theorem notMem_innerTriangle_of_mem_bandRegion {e t : Finset (Fin (c.1 + 1))}
    (ht : IsTriangle c t) (he : e.card = 2) {x : Fin (c.1 + 1) → ℝ} (hx : x ∈ bandRegion e) :
    x ∉ innerTriangle c t := fun ⟨_, _, h6⟩ => by
  obtain ⟨i, hit, hie⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show e.card < t.card by rw [he, ht.1]; norm_num)
  linarith [hx.2 i hie, h6 i hit]

/-- The end `P` of a crosscut of the band `δ` at the side `e` is on an inner triangle, outside
which the band fills a neighbourhood. -/
def IsInnerEnd (e : Finset (Fin (c.1 + 1)))
    (δ : C((closedBall (0 : ℂ) 1), (listComplex c).space)) (P : (closedBall (0 : ℂ) 1)) : Prop :=
  ∃ t w, IsTriangle c t ∧ w ∈ t ∧ t.erase w = e ∧ (δ P : _ → ℝ) ∈ innerTriangle c t ∧
    (δ P : _ → ℝ) ∈ closure ((listComplex c).space \ innerTriangle c t) ∧
    ∃ U, IsOpen U ∧ (δ P : _ → ℝ) ∈ U ∧ ((listComplex c).space ∩ U) \ innerTriangle c t ⊆
      (fun z => (δ z : _ → ℝ)) '' {z | ‖(z : ℂ)‖ < 1}

/-- A point supported on a triangle is given by its three coordinates. -/
theorem trianglePoint_eq_of {u : Finset (Fin (c.1 + 1))} {v a b : Fin (c.1 + 1)}
    (hu : u.erase v = {a, b}) {x : Fin (c.1 + 1) → ℝ} {α β ρ : ℝ} (h0 : ∀ i ∉ u, x i = 0)
    (hv : x v = α) (ha : x a = β) (hb : x b = ρ) : trianglePoint u v a α β ρ = x := by
  classical
  funext i
  by_cases hi : i ∈ u
  · simp only [trianglePoint, hi, not_true_eq_false, if_false]
    split_ifs with hiv hia
    · exact hiv ▸ hv.symm
    · exact hia ▸ ha.symm
    · have : i ∈ u.erase v := Finset.mem_erase.2 ⟨hiv, hi⟩
      rw [hu, Finset.mem_insert, Finset.mem_singleton] at this
      exact (this.resolve_left hia) ▸ hb.symm
  · rw [trianglePoint_off hi, h0 i hi]

/-- On the side itself the coordinates do not depend on the triangle. -/
theorem trianglePoint_side {t t' : Finset (Fin (c.1 + 1))} {w w' a b : Fin (c.1 + 1)}
    (he : t.erase w = {a, b}) (he' : t'.erase w' = {a, b}) (β ρ : ℝ) :
    trianglePoint t w a 0 β ρ = trianglePoint t' w' a 0 β ρ := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · funext i
    have hiff : ∀ (u : Finset (Fin (c.1 + 1))) v, u.erase v = {a, a} →
        ((i ≠ v ∧ i ∈ u) ↔ i = a) := fun u v h => by
      rw [← Finset.mem_erase, h, Finset.mem_insert, Finset.mem_singleton, or_self_iff]
    have h₁ := hiff t w he
    have h₂ := hiff t' w' he'
    simp only [trianglePoint]
    split_ifs <;> first | rfl | (exfalso; tauto)
  have hne : ∀ {u : Finset (Fin (c.1 + 1))} {v}, u.erase v = {a, b} →
      v ≠ a ∧ v ≠ b ∧ ∀ i ∉ u, i ≠ a ∧ i ≠ b := fun {u v} h => by
    have ha := Finset.mem_erase.1 (h ▸ Finset.mem_insert_self a {b} : a ∈ _)
    have hb := Finset.mem_erase.1
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b) : b ∈ _)
    exact ⟨ha.1.symm, hb.1.symm, fun i hi => ⟨fun h' => hi (h' ▸ ha.2), fun h' => hi (h' ▸ hb.2)⟩⟩
  let x : Fin (c.1 + 1) → ℝ := fun i => if i = a then β else if i = b then ρ else 0
  have key : ∀ {u : Finset (Fin (c.1 + 1))} {v}, u.erase v = {a, b} →
      trianglePoint u v a 0 β ρ = x := fun {u v} h => by
    obtain ⟨hva, hvb, hoff⟩ := hne h
    exact trianglePoint_eq_of h (fun i hi => by simp [x, hoff i hi]) (by simp [x, hva, hvb])
      (by simp [x]) (by simp [x, hab.symm])
  rw [key he, key he']

section Map

variable (t t' : Finset (Fin (c.1 + 1))) (w w' a : Fin (c.1 + 1))

/-- The point of the band with the parameter `z`: its real part moves along the side between `a`
and the other end, its imaginary part into `t` or `t'`. -/
noncomputable def bandMap (z : ℂ) : Fin (c.1 + 1) → ℝ :=
  if 0 ≤ z.im then
    trianglePoint t w a (z.im / 6) ((1 - z.im / 6 + z.re / 3) / 2) ((1 - z.im / 6 - z.re / 3) / 2)
  else
    trianglePoint t' w' a (-z.im / 6) ((1 + z.im / 6 + z.re / 3) / 2)
      ((1 + z.im / 6 - z.re / 3) / 2)

variable {t t' w w' a} {b : Fin (c.1 + 1)} (ht : IsTriangle c t) (ht' : IsTriangle c t')
  (hw : w ∈ t) (hw' : w' ∈ t') (he : t.erase w = {a, b}) (he' : t'.erase w' = {a, b})

omit ht ht' hw hw' in
include he he' in
/-- The band map is continuous. -/
theorem continuous_bandMap : Continuous (bandMap t t' w w' a) := by
  classical
  have hcont : ∀ (s : Finset (Fin (c.1 + 1))) (u : Fin (c.1 + 1)) (f g h : ℂ → ℝ), Continuous f →
      Continuous g → Continuous h →
      Continuous fun z => trianglePoint s u a (f z) (g z) (h z) := fun s u f g h hf hg hh => by
    refine continuous_pi fun i => ?_
    simp only [trianglePoint]
    split_ifs <;> fun_prop
  refine Continuous.if_le (hcont _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
    (hcont _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) continuous_const continuous_im
    fun z hz => ?_
  simp only [← hz, zero_div, sub_zero, neg_zero, add_zero]
  exact trianglePoint_side he he' _ _

include ht ht' hw hw' he he'

/-- The band lies in the space. -/
theorem bandMap_mem {z : ℂ} (hre : z.re ∈ Icc (-1 : ℝ) 1) (him : z.im ∈ Icc (-1 : ℝ) 1) :
    bandMap t t' w w' a z ∈ (listComplex c).space := by
  have ha : ∀ {s : Finset (Fin (c.1 + 1))} {u}, s.erase u = {a, b} → a ∈ s ∧ a ≠ u := fun h => by
    have := Finset.mem_erase.1 (h ▸ Finset.mem_insert_self a {b} : a ∈ _)
    exact ⟨this.2, this.1⟩
  obtain ⟨h₁, h₂⟩ := hre
  obtain ⟨h₃, h₄⟩ := him
  simp only [bandMap]
  split_ifs with h
  · exact ht.trianglePoint_mem hw (ha he).1 (by linarith) (by linarith) (by linarith)
      (fun _ => by ring) fun e => absurd e.symm (ha he).2
  · exact ht'.trianglePoint_mem hw' (ha he').1 (by linarith) (by linarith) (by linarith)
      (fun _ => by ring) fun e => absurd e.symm (ha he').2

omit ht ht' hw hw' in
/-- The coordinates at the side. -/
theorem bandMap_side (hab : a ≠ b) (z : ℂ) :
    bandMap t t' w w' a z a = (1 - |z.im| / 6 + z.re / 3) / 2 ∧
      bandMap t t' w w' a z b = (1 - |z.im| / 6 - z.re / 3) / 2 := by
  have hmem : ∀ {s : Finset (Fin (c.1 + 1))} {u}, s.erase u = {a, b} →
      (a ∈ s ∧ a ≠ u) ∧ b ∈ s ∧ b ≠ u := fun h => by
    have h₁ := Finset.mem_erase.1 (h ▸ Finset.mem_insert_self a {b} : a ∈ _)
    have h₂ := Finset.mem_erase.1
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b) : b ∈ _)
    exact ⟨⟨h₁.2, h₁.1⟩, h₂.2, h₂.1⟩
  obtain ⟨⟨ha, haw⟩, hb, hbw⟩ := hmem he
  obtain ⟨⟨ha', haw'⟩, hb', hbw'⟩ := hmem he'
  simp only [bandMap]
  split_ifs with h
  · rw [trianglePoint_snd ha haw.symm, trianglePoint_other hb hbw hab.symm, abs_of_nonneg h]
    exact ⟨rfl, rfl⟩
  · rw [trianglePoint_snd ha' haw'.symm, trianglePoint_other hb' hbw' hab.symm,
      abs_of_neg (not_le.1 h)]
    constructor <;> ring

omit ht ht' hw hw' in
/-- The inner band lies in its region. -/
theorem bandMap_mem_bandRegion (hab : a ≠ b) {z : ℂ} (hre : z.re ∈ Ioo (-1 : ℝ) 1)
    (him : z.im ∈ Ioo (-1 : ℝ) 1) : bandMap t t' w w' a z ∈ bandRegion {a, b} := by
  obtain ⟨h₁, h₂⟩ := hre
  have hab' := abs_lt.2 him
  obtain ⟨hva, hvb⟩ := bandMap_side he he' hab z
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [hva]
      linarith
    · rw [hvb]
      linarith
  · simp only [bandMap]
    split_ifs with h
    · simp only [trianglePoint]
      split_ifs with h₁ h₂ h₃
      · linarith [him.2]
      · simp [h₃] at hi
      · exact absurd (he ▸ Finset.mem_erase.2 ⟨h₂, h₁⟩) hi
      · norm_num
    · simp only [trianglePoint]
      split_ifs with h₁ h₂ h₃
      · linarith [him.1]
      · simp [h₃] at hi
      · exact absurd (he' ▸ Finset.mem_erase.2 ⟨h₂, h₁⟩) hi
      · norm_num

omit hw in
/-- The band map is injective, given two triangles or one half. -/
theorem bandMap_injOn (hab : a ≠ b) {lo : ℝ} (hlo : t ≠ t' ∨ 0 ≤ lo) :
    InjOn (bandMap t t' w w' a) {z | lo ≤ z.im} := by
  intro z hz z' hz' h
  obtain ⟨hva, hvb⟩ := bandMap_side he he' hab z
  obtain ⟨hva', hvb'⟩ := bandMap_side he he' hab z'
  rw [h] at hva hvb
  have habs : |z.im| = |z'.im| := by linarith
  refine Complex.ext (by linarith) ((abs_eq_abs.1 habs).elim id fun hneg => ?_)
  by_contra hne
  have hz0 : z'.im ≠ 0 := fun h0 => hne (by linarith)
  rcases hlo with htt | hlo
  · have hw'' : w' ∉ t := by
      intro hwt
      refine htt (Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [ht.1, ht'.1])).symm
      rcases eq_or_ne i w' with rfl | hne'
      · exact hwt
      · exact Finset.mem_of_mem_erase (he.symm ▸ he' ▸ Finset.mem_erase.2 ⟨hne', hi⟩ :
          i ∈ t.erase w)
    have hl := congrFun h w'
    simp only [bandMap] at hl
    rcases lt_or_gt_of_ne hz0 with hn | hp
    · rw [if_pos (by linarith : (0 : ℝ) ≤ z.im), if_neg (not_le.2 hn), trianglePoint_off hw'',
        trianglePoint_fst hw'] at hl
      linarith
    · rw [if_neg (by linarith : ¬ (0 : ℝ) ≤ z.im), if_pos hp.le, trianglePoint_off hw'',
        trianglePoint_fst hw'] at hl
      linarith
  · have h₁ : 0 ≤ z.im := hlo.trans hz
    have h₂ : 0 ≤ z'.im := hlo.trans hz'
    exact hz0 (by linarith)

/-- The middle line of the band runs through the arcs across the side. -/
theorem bandMap_middle {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bandMap t t' w w' a ⟨0, s⟩ = arcPoint (.inl ⟨(t, w), ht, hw⟩) s ∧
      bandMap t t' w w' a ⟨0, -s⟩ = arcPoint (.inl ⟨(t', w'), ht', hw'⟩) s := by
  classical
  have key : ∀ (u : Finset (Fin (c.1 + 1))) (v : Fin (c.1 + 1)), v ∈ u → u.erase v = {a, b} →
      trianglePoint u v a (s / 6) ((1 - s / 6) / 2) ((1 - s / 6) / 2) =
        trianglePoint u v v (s / 6) (s / 6) (1 / 2 - s / 12) := fun u v hv hu => by
    obtain ⟨ha, hb⟩ : a ∈ u.erase v ∧ b ∈ u.erase v := by simp [hu]
    rw [Finset.mem_erase] at ha hb
    refine trianglePoint_eq_of hu (fun i hi => trianglePoint_off hi) (trianglePoint_fst hv) ?_ ?_
    · rw [trianglePoint_other ha.2 ha.1 ha.1]
      ring
    · rw [trianglePoint_other hb.2 hb.1 hb.1]
      ring
  refine ⟨?_, ?_⟩
  · simp only [bandMap, if_pos hs.1, zero_div, add_zero, sub_zero]
    exact key t w hw he
  · refine Eq.trans ?_ (key t' w' hw' he')
    rcases hs.1.eq_or_lt with h0 | h0
    · simp only [bandMap, ← h0, neg_zero, le_refl, if_true, zero_div, add_zero, sub_zero]
      exact trianglePoint_side he he' _ _
    · simp only [bandMap, if_neg (not_le.2 (neg_lt_zero.2 h0)), neg_neg, neg_div,
        ← sub_eq_add_neg, zero_div, add_zero, sub_zero]

omit ht ht' hw hw' he he' in
/-- The coordinates of a point of a triangle at the side sum to one. -/
theorem add_side_eq_one (hab : a ≠ b) {x : Fin (c.1 + 1) → ℝ} (hx : x ∈ (listComplex c).space)
    {u : Finset (Fin (c.1 + 1))} {v : Fin (c.1 + 1)} (hv : v ∈ u) (hu : u.erase v = {a, b})
    (h0 : ∀ i ∉ u, x i = 0) : x v + x a + x b = 1 := by
  rw [← sum_eq_one hx h0, ← Finset.add_sum_erase u x hv, hu, Finset.sum_pair hab, add_assoc]

omit ht ht' hw hw' he he' in
/-- A point near the side in one of its triangles is the value at its coordinates. -/
theorem bandMap_coordinates (hab : a ≠ b) {x : Fin (c.1 + 1) → ℝ}
    (hx : x ∈ (listComplex c).space) {u : Finset (Fin (c.1 + 1))} {v : Fin (c.1 + 1)} {σ : ℝ}
    (hv : v ∈ u) (hu : u.erase v = {a, b}) (h0 : ∀ i ∉ u, x i = 0)
    (hcase' : (u = t ∧ v = w ∧ σ = 1) ∨ (u = t' ∧ v = w' ∧ σ = -1 ∧ 0 < x v)) :
    bandMap t t' w w' a ⟨3 * (x a - x b), σ * (6 * x v)⟩ = x := by
  have hs := add_side_eq_one hab hx hv hu h0
  have hv0 := nonneg_of_mem hx v
  rcases hcase' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hpos⟩ <;> simp only [bandMap]
  · rw [if_pos (by linarith)]
    exact trianglePoint_eq_of hu h0 (by linarith) (by linarith) (by linarith)
  · rw [if_neg (by linarith)]
    exact trianglePoint_eq_of hu h0 (by linarith) (by linarith) (by linarith)

end Map

variable (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
include hM

/-- An end of the crosscut on an inner triangle, with the points near it in the band. -/
theorem isInnerEnd_of_cover {a b : Fin (c.1 + 1)} (hab : a ≠ b) {e : Finset (Fin (c.1 + 1))}
    (he : e = {a, b}) {u : Finset (Fin (c.1 + 1))} {v : Fin (c.1 + 1)} (hu : IsTriangle c u)
    (hv : v ∈ u) (hue : u.erase v = {a, b})
    {δ : C((closedBall (0 : ℂ) 1), (listComplex c).space)} {z : (closedBall (0 : ℂ) 1)}
    (hz' : (δ z : Fin (c.1 + 1) → ℝ) = arcPoint (.inl ⟨(u, v), hu, hv⟩) 1)
    (hcov : ∀ x ∈ (listComplex c).space, (∀ i ∉ u, x i = 0) → |x a - x b| < 1 / 3 → 0 < x v →
      x v < 1 / 6 → x ∈ (fun y => (δ y : Fin (c.1 + 1) → ℝ)) '' {y | ‖(y : ℂ)‖ < 1}) :
    IsInnerEnd e δ z := by
  classical
  obtain ⟨ha, hbm⟩ : a ∈ u.erase v ∧ b ∈ u.erase v := by simp [hue]
  rw [Finset.mem_erase] at ha hbm
  have hin : ∀ s, 0 ≤ s → s < 1 →
      arcPoint (.inl ⟨(u, v), hu, hv⟩) s ∈ (listComplex c).space \ innerTriangle c u :=
    fun s h0 h1 => ⟨arcPoint_mem _ h0 h1.le, fun hin => by
      have := hin.2.2 v hv
      simp only [arcPoint, trianglePoint_fst hv] at this
      linarith⟩
  refine ⟨u, v, hu, hv, hue.trans he.symm, hz' ▸ ⟨arcPoint_mem _ zero_le_one le_rfl,
    fun i hi => trianglePoint_off hi, fun i hi => ?_⟩, ?_,
    {x | |x a - x b| < 1 / 3 ∧ 0 < x a ∧ 0 < x b ∧ 0 < x v ∧ x v < 1 / 4}, ?_, ?_, ?_⟩
  · simp only [arcPoint, trianglePoint, hi, not_true_eq_false, if_false]
    split_ifs <;> norm_num
  · rw [hz']
    have hc : Continuous fun s => arcPoint (.inl ⟨(u, v), hu, hv⟩) s := by
      rw [show (fun s => arcPoint (.inl ⟨(u, v), hu, hv⟩) s) = fun s => _ from
        funext fun s => arcPoint_eq (.inl ⟨(u, v), hu, hv⟩) s]
      fun_prop
    refine map_mem_closure hc (show (1 : ℝ) ∈ closure (Ico 0 1) from ?_)
      fun s hs => hin s hs.1 hs.2
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  · exact (isOpen_lt ((continuous_apply a).sub (continuous_apply b)).abs continuous_const).and
      ((isOpen_lt continuous_const (continuous_apply a)).and
      ((isOpen_lt continuous_const (continuous_apply b)).and
      ((isOpen_lt continuous_const (continuous_apply v)).and
      (isOpen_lt (continuous_apply v) continuous_const))))
  · rw [hz']
    simp only [mem_ofPred_eq, arcPoint, trianglePoint_fst hv,
      trianglePoint_other ha.2 ha.1 ha.1, trianglePoint_other hbm.2 hbm.1 hbm.1]
    norm_num
  · rintro x ⟨⟨hxK, hx⟩, hxn⟩
    obtain ⟨hd, hxa, hxb, hxv, hxv'⟩ := hx
    obtain ⟨hd₁, hd₂⟩ := abs_lt.1 hd
    obtain ⟨u', hu', hx0'⟩ := exists_isTriangle hM hxK
    obtain rfl : u = u' := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => by_contra fun hi' => ?_)
        (by rw [hu.1, hu'.1])
      have := hx0' i hi'
      rcases eq_or_ne i v with rfl | hne
      · linarith
      · have : i ∈ u.erase v := Finset.mem_erase.2 ⟨hne, hi⟩
        rw [hue, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> linarith
    have hs := add_side_eq_one hab hxK hv hue hx0'
    have hv6 : x v < 1 / 6 := by
      by_contra hv6
      refine hxn ⟨hxK, hx0', fun i hi => ?_⟩
      rcases eq_or_ne i v with rfl | hne
      · linarith
      · have : i ∈ u.erase v := Finset.mem_erase.2 ⟨hne, hi⟩
        rw [hue, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> linarith
    exact hcov x hxK hx0' hd hxv hv6

omit hM in
/-- The triangle beyond a side, or the same triangle at the boundary, with the least height of the
band on that side. -/
theorem exists_beyond_side {t : Finset (Fin (c.1 + 1))} {w : Fin (c.1 + 1)} (ht : IsTriangle c t)
    (hw : w ∈ t) :
    ∃ t' w', ∃ lo : ℝ, IsTriangle c t' ∧ w' ∈ t' ∧ t'.erase w' = t.erase w ∧
      ((t' = t ∧ lo = 0 ∧ IsBoundarySide c t w) ∨ (t' ≠ t ∧ lo = -1)) := by
  classical
  by_cases hb : IsBoundarySide c t w
  · exact ⟨t, w, 0, ht, hw, rfl, Or.inl ⟨rfl, rfl, hb⟩⟩
  · simp only [IsBoundarySide, not_forall] at hb
    obtain ⟨t', ht', hsub, hne⟩ := hb
    obtain ⟨w', hw't, hw'e⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (t.erase w).card < t'.card by rw [Finset.card_erase_of_mem hw, ht.1, ht'.1]; norm_num)
    refine ⟨t', w', -1, ht', hw't, (Finset.eq_of_subset_of_card_le (fun i hi =>
      Finset.mem_erase.2 ⟨fun h : i = w' => hw'e (h ▸ hi), hsub hi⟩) ?_).symm,
      Or.inr ⟨hne, rfl⟩⟩
    rw [Finset.card_erase_of_mem hw't, Finset.card_erase_of_mem hw, ht.1, ht'.1]

omit hM in
/-- A closed disc onto the parameters of the band, the open disc onto the open rectangle, and
its rim points at the ends of the middle line. -/
theorem exists_band_param {lo : ℝ} (hlo : lo ≤ 0) :
    ∃ (η : C(closedBall (0 : ℂ) 1, ℂ)) (P Q : closedBall (0 : ℂ) 1), Function.Injective η ∧
      range η = Icc (-1 : ℝ) 1 ×ℂ Icc lo 1 ∧
      η '' {z | ‖(z : ℂ)‖ < 1} = Ioo (-1 : ℝ) 1 ×ℂ Ioo lo 1 ∧
      η P = ⟨0, 1⟩ ∧ η Q = ⟨0, lo⟩ ∧ ‖(P : ℂ)‖ = 1 ∧ ‖(Q : ℂ)‖ = 1 := by
  have hRo : IsOpen (Ioo (-1 : ℝ) 1 ×ℂ Ioo lo 1) := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨η, hη, hηr, hηo⟩ := exists_closedBall_map (s := Ioo (-1 : ℝ) 1 ×ℂ Ioo lo 1)
    (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm))
    (by
      rw [hRo.interior_eq]
      refine ⟨⟨0, (lo + 1) / 2⟩, ⟨by norm_num, ?_⟩⟩
      constructor <;> dsimp <;> linarith)
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _))
  rw [hRo.interior_eq] at hηo
  rw [Complex.closure_reProdIm, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
    closure_Ioo (by linarith : lo ≠ 1)] at hηr
  have hrim : ∀ (z : closedBall (0 : ℂ) 1) u, η z = ⟨0, u⟩ → u ∉ Ioo lo 1 → ‖(z : ℂ)‖ = 1 :=
    fun z u hz hu => (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun h => hu (by
      have := (hηo.subset ⟨z, h, rfl⟩).2
      rwa [hz] at this)
  have hzero : ∀ u ∈ Icc lo (1 : ℝ), (⟨0, u⟩ : ℂ) ∈ range η :=
    fun u hu => hηr.superset ⟨by norm_num, hu⟩
  obtain ⟨P, hP⟩ := hzero 1 (right_mem_Icc.2 (by linarith))
  obtain ⟨Q, hQ⟩ := hzero lo (left_mem_Icc.2 (by linarith))
  exact ⟨η, P, Q, hη, hηr, hηo, hP, hQ, hrim P 1 hP fun h => lt_irrefl _ h.2,
    hrim Q lo hQ fun h => lt_irrefl _ h.1⟩

omit hM in
/-- The middle line of the band is an arc. -/
theorem isArc_middle {f : ℂ → Fin (c.1 + 1) → ℝ} (hf : Continuous f) {lo : ℝ} (hlo : lo < 1)
    (hinj : InjOn f {z | lo ≤ z.im}) :
    Jordan.IsArc ((fun s : ℝ => f ⟨0, s⟩) '' Icc lo 1) (f ⟨0, 1⟩) (f ⟨0, lo⟩) := by
  refine ⟨fun s => f ⟨0, 1 - s * (1 - lo)⟩, ?_, fun s hs s' hs' h => ?_, ?_, ?_, ?_⟩
  · exact hf.comp_continuousOn
      (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun s : ℝ => ((0 : ℝ), 1 - s * (1 - lo)))).continuousOn
  · have := congrArg Complex.im (hinj (show lo ≤ _ by nlinarith [hs.2])
      (show lo ≤ _ by nlinarith [hs'.2]) h)
    exact mul_right_cancel₀ (by linarith : 1 - lo ≠ 0) (by dsimp at this; linarith)
  · ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(1 - u) / (1 - lo), ⟨div_nonneg (by linarith [hu.2]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hu.1])⟩, ?_⟩
      simp [div_mul_cancel₀ _ (show 1 - lo ≠ 0 by linarith)]
  · simp
  · simp

/-- The arcs across a side lie on the middle line of its band. -/
theorem arcPoint_mem_middle {t t' : Finset (Fin (c.1 + 1))} {w w' a b : Fin (c.1 + 1)}
    (ht : IsTriangle c t) (ht' : IsTriangle c t') (hw : w ∈ t) (hw' : w' ∈ t') (hab : a ≠ b)
    (he : t.erase w = {a, b}) (he' : t'.erase w' = {a, b}) {lo : ℝ}
    (hcase : (t' = t ∧ lo = 0 ∧ IsBoundarySide c t w) ∨ (t' ≠ t ∧ lo = -1)) {p : CornerPair c}
    (hp : p.1.1.erase p.1.2 = t.erase w) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    arcPoint (.inl p) s ∈ (fun r : ℝ => bandMap t t' w w' a ⟨0, r⟩) '' Icc lo 1 := by
  classical
  obtain ⟨⟨u, v⟩, hu, hv⟩ := p
  simp only at hp hv hu
  have hsig := bandMap_middle ht ht' hw hw' he he' hs
  have hlo1 : -1 ≤ lo ∧ lo ≤ 0 := by rcases hcase with ⟨-, h, -⟩ | ⟨-, h⟩ <;> norm_num [h]
  have hcorner : ∀ u' v', v' ∈ u' → u'.erase v' = t.erase w → u = u' → v = v' :=
    fun u' v' hv' hue' huu => by
      subst huu
      by_contra hne
      exact Finset.notMem_erase v u (hp ▸ hue' ▸ Finset.mem_erase.2 ⟨hne, hv⟩)
  have hmem : ∀ i ∈ ({a, b} : Finset _), i ∈ u ∧ i ∈ t ∧ i ∈ t' := fun i hi =>
    ⟨Finset.mem_of_mem_erase (hp.trans he ▸ hi : i ∈ u.erase v),
      Finset.mem_of_mem_erase (he ▸ hi : i ∈ t.erase w),
      Finset.mem_of_mem_erase (he' ▸ hi : i ∈ t'.erase w')⟩
  have ha := hmem a (by simp)
  have hb := hmem b (by simp)
  have hcases : u = t ∨ lo = -1 ∧ u = t' := by
    rcases hcase with ⟨-, -, hbd⟩ | ⟨hne', hl⟩
    · exact Or.inl (hbd u hu (hp ▸ Finset.erase_subset v u))
    · rcases eq_or_eq_or_eq hM hab hu ht ht' ⟨ha.1, ha.2.1, ha.2.2⟩ ⟨hb.1, hb.2.1, hb.2.2⟩
        with h | h | h
      exacts [Or.inl h, Or.inr ⟨hl, h⟩, absurd h.symm hne']
  rcases hcases with rfl | ⟨hl, rfl⟩
  · obtain rfl := hcorner u w hw rfl rfl
    exact ⟨s, ⟨by linarith [hs.1, hlo1.2], hs.2⟩, hsig.1⟩
  · obtain rfl := hcorner u w' hw' (he'.trans he.symm) rfl
    exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hsig.2⟩

/-- Beside a boundary side the band fills a neighbourhood of the end of its middle line. -/
theorem exists_boundary_end {t : Finset (Fin (c.1 + 1))} {w a b : Fin (c.1 + 1)}
    (ht : IsTriangle c t) (hw : w ∈ t) (hab : a ≠ b) (he : t.erase w = {a, b})
    (hbd : IsBoundarySide c t w) :
    ∃ U, IsOpen U ∧ bandMap t t w w a ⟨0, 0⟩ ∈ U ∧
      (listComplex c).space ∩ U ⊆ bandMap t t w w a '' (Icc (-1 : ℝ) 1 ×ℂ Icc 0 1) := by
  classical
  refine ⟨{x | |x a - x b| < 1 / 3 ∧ 0 < x a ∧ 0 < x b ∧ x w < 1 / 6}, ?_, ?_, ?_⟩
  · exact (isOpen_lt ((continuous_apply a).sub (continuous_apply b)).abs continuous_const).and
      ((isOpen_lt continuous_const (continuous_apply a)).and
      ((isOpen_lt continuous_const (continuous_apply b)).and
      (isOpen_lt (continuous_apply w) continuous_const)))
  · rw [(bandMap_middle ht ht hw hw he he (show (0 : ℝ) ∈ Icc 0 1 by norm_num)).1]
    obtain ⟨ha, hb⟩ : a ∈ t.erase w ∧ b ∈ t.erase w := by simp [he]
    rw [Finset.mem_erase] at ha hb
    simp only [mem_ofPred_eq, arcPoint, trianglePoint_fst hw,
      trianglePoint_other ha.2 ha.1 ha.1, trianglePoint_other hb.2 hb.1 hb.1]
    norm_num
  · rintro x ⟨hxK, hd, hxa, hxb, hxw⟩
    obtain ⟨hd₁, hd₂⟩ := abs_lt.1 hd
    obtain ⟨u, hu, hx0⟩ := exists_isTriangle hM hxK
    obtain rfl : u = t := hbd u hu fun i hi => by_contra fun hiu => by
      have := hx0 i hiu
      rw [he, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> linarith
    refine ⟨⟨3 * (x a - x b), 1 * (6 * x w)⟩, ⟨⟨by linarith, by linarith⟩,
      by linarith [nonneg_of_mem hxK w], by linarith⟩, ?_⟩
    exact bandMap_coordinates hab hxK hw he hx0 (σ := 1) (Or.inl ⟨rfl, rfl, rfl⟩)

/-- **The band at a side**, with a crosscut made of the arcs across the side. -/
theorem exists_band {e : Finset (Fin (c.1 + 1))}
    (he : ∃ t w, IsTriangle c t ∧ w ∈ t ∧ t.erase w = e) :
    ∃ (δ : C((closedBall (0 : ℂ) 1), (listComplex c).space)) (P Q : (closedBall (0 : ℂ) 1))
      (A : Set (Fin (c.1 + 1) → ℝ)), Function.Injective δ ∧ ‖(P : ℂ)‖ = 1 ∧ ‖(Q : ℂ)‖ = 1 ∧
      (fun z => (δ z : _ → ℝ)) '' {z | ‖(z : ℂ)‖ < 1} ⊆ bandRegion e ∧
      Jordan.IsArc A (δ P) (δ Q) ∧
      A ⊆ (fun z => (δ z : _ → ℝ)) '' {z | ‖(z : ℂ)‖ < 1} ∪ {(δ P : _ → ℝ), (δ Q : _ → ℝ)} ∧
      (∀ p : CornerPair c, p.1.1.erase p.1.2 = e → ∀ s ∈ Icc (0 : ℝ) 1,
        arcPoint (.inl p) s ∈ A) ∧
      IsInnerEnd e δ P ∧
      (IsInnerEnd e δ Q ∨ ∃ U, IsOpen U ∧ (δ Q : _ → ℝ) ∈ U ∧
        (listComplex c).space ∩ U ⊆ range fun z => (δ z : _ → ℝ)) := by
  classical
  obtain ⟨t, w, ht, hw, rfl⟩ := he
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1
    (show (t.erase w).card = 2 by rw [Finset.card_erase_of_mem hw, ht.1])
  obtain ⟨t', w', lo, ht', hw', he', hcase⟩ := exists_beyond_side ht hw
  have hlo1 : -1 ≤ lo ∧ lo ≤ 0 := by rcases hcase with ⟨-, h, -⟩ | ⟨-, h⟩ <;> norm_num [h]
  rw [he] at he'
  have hne : t ≠ t' ∨ 0 ≤ lo := hcase.symm.imp (fun h => h.1.symm) fun h => h.2.1.ge
  set Φ := bandMap t t' w w' a
  obtain ⟨η, P, Q, hη, hηr, hηo, hP, hQ, hP1, hQ1⟩ := exists_band_param hlo1.2
  have hηmem : ∀ z, η z ∈ Icc (-1 : ℝ) 1 ×ℂ Icc lo 1 := fun z =>
    hηr.subset (mem_range_self z)
  let δ : C((closedBall (0 : ℂ) 1), (listComplex c).space) := ⟨fun z => ⟨Φ (η z),
    bandMap_mem ht ht' hw hw' he he' (hηmem z).1 ⟨hlo1.1.trans (hηmem z).2.1, (hηmem z).2.2⟩⟩,
    ((continuous_bandMap he he').comp η.continuous).subtype_mk _⟩
  have hinj := bandMap_injOn ht ht' hw' he he' hab hne
  have hopen : ∀ u ∈ Ioo (-1 : ℝ) 1 ×ℂ Ioo lo 1,
      Φ u ∈ (fun z => (δ z : _ → ℝ)) '' {z | ‖(z : ℂ)‖ < 1} := fun u hu => by
    obtain ⟨z, hz, rfl⟩ := hηo.superset hu
    exact ⟨z, hz, rfl⟩
  have hfst : ∀ (u : Finset (Fin (c.1 + 1))) v (σ : ℝ), (hu : IsTriangle c u) → (hv : v ∈ u) →
      u.erase v = {a, b} → (z : (closedBall (0 : ℂ) 1)) → η z = ⟨0, σ⟩ →
      ((u = t ∧ v = w ∧ σ = 1) ∨ (u = t' ∧ v = w' ∧ σ = -1 ∧ lo = -1)) →
      IsInnerEnd (t.erase w) δ z := by
    intro u v σ hu hv hue z hz hcase'
    refine isInnerEnd_of_cover hM hab he hu hv hue ?_ fun x hxK hx0 hd hxv hv6 => ?_
    · show Φ (η z) = _
      rw [hz]
      have hsig := bandMap_middle ht ht' hw hw' he he' (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      rcases hcase' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, -⟩
      exacts [hsig.1, hsig.2]
    obtain ⟨hd₁, hd₂⟩ := abs_lt.1 hd
    rw [← bandMap_coordinates (t := t) (t' := t') (w := w) (w' := w') hab hxK hv hue hx0
      (hcase'.imp_right fun h => ⟨h.1, h.2.1, h.2.2.1, hxv⟩)]
    refine hopen _ ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases hcase' with ⟨-, -, rfl⟩ | ⟨-, -, rfl, hl⟩
    · exact ⟨by linarith [hlo1.2], by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  refine ⟨δ, P, Q, (fun s => Φ ⟨0, s⟩) '' Icc lo 1, ?_, hP1, hQ1, ?_, ?_, ?_,
    fun p hp s hs => arcPoint_mem_middle hM ht ht' hw hw' hab he he' hcase hp hs,
    hfst t w 1 ht hw he P hP (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
  · exact fun z z' h => hη (hinj (hηmem z).2.1 (hηmem z').2.1 (congrArg Subtype.val h :))
  · rintro _ ⟨z, hz, rfl⟩
    have hzR := hηo.subset ⟨z, hz, rfl⟩
    rw [he]
    exact bandMap_mem_bandRegion he he' hab hzR.1 ⟨hlo1.1.trans_lt hzR.2.1, hzR.2.2⟩
  · show Jordan.IsArc _ (Φ (η P)) (Φ (η Q))
    rw [hP, hQ]
    exact isArc_middle (continuous_bandMap he he') (by linarith [hlo1.2]) hinj
  · rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.eq_or_lt with rfl | hu1
    · exact Or.inr (Or.inl (congrArg Φ hP.symm))
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact Or.inr (Or.inr (congrArg Φ hQ.symm))
    · exact Or.inl (hopen _ ⟨⟨by norm_num, by norm_num⟩, hu0, hu1⟩)
  · rcases hcase with ⟨rfl, rfl, hbd⟩ | ⟨-, rfl⟩
    · obtain rfl : w' = w := by
        by_contra h
        exact Finset.notMem_erase w' t' ((he'.trans he.symm).symm ▸ Finset.mem_erase.2 ⟨h, hw'⟩)
      obtain ⟨U, hU, h0, hsub⟩ := exists_boundary_end hM ht hw' hab he hbd
      refine Or.inr ⟨U, hU, show Φ (η Q) ∈ U from hQ ▸ h0, hsub.trans ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, rfl⟩ := hηr.superset hu
      exact ⟨z, rfl⟩
    · exact Or.inl (hfst t' w' (-1) ht' hw' he' Q hQ (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

end NormalSurfaces.Conjugacy
