/-
Subdivisions of signed complexes are signed.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedComplex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Subdivisions of signed complexes

A triangle of a subdivision gets the sign of the triangle around it times the sign of the
determinant of the coordinates of its vertices there.  Inside a triangle an edge of a subdivision
has one triangle on each side, on a side of the triangle one in each triangle around that side.

* `HandleCalculus.Shadow.IsSignedCore.subdivision`: the subdivision is signed.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon

namespace HandleCalculus.Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K R : SimplicialComplex ℝ E}

/-- The determinant of the coordinates of the points `v j` with respect to the vertices `p i`. -/
def baryDet (K : SimplicialComplex ℝ E) (p v : Fin 3 → E) : ℝ :=
  Matrix.det (Matrix.of fun i j => bary K (p i) (v j))

theorem baryDet_comp_left (p v : Fin 3 → E) (π : Equiv.Perm (Fin 3)) :
    baryDet K (p ∘ π) v = (Equiv.Perm.sign π : ℤ) * baryDet K p v :=
  Matrix.det_permute π (Matrix.of fun i j => bary K (p i) (v j))

theorem baryDet_comp_right (p v : Fin 3 → E) (π : Equiv.Perm (Fin 3)) :
    baryDet K p (v ∘ π) = (Equiv.Perm.sign π : ℤ) * baryDet K p v :=
  Matrix.det_permute' π (Matrix.of fun i j => bary K (p i) (v j))

/-- A point of the hull of a face with positive weights there has all vertices in any face around
it: a face of a refinement lies in the faces that hold one of its inner points. -/
theorem convexHull_subset_of_mem_openFace
    (href : ∀ r ∈ R.faces, ∃ t ∈ K.faces, (r : Set E) ⊆ convexHull ℝ (t : Set E))
    {r t : Finset E} (hr : r ∈ R.faces) (ht : t ∈ K.faces) {x : E} (hx : x ∈ openFace r)
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    convexHull ℝ (r : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨t', ht', hrt'⟩ := href r hr
  obtain ⟨w, hw, hw1, hwx⟩ := hx
  refine convexHull_min (fun v hv => ?_) (convex_convexHull ℝ _)
  have hzero : ∀ u, u ∉ t → bary K u v = 0 := by
    intro u hu
    have hxu : bary K u x = 0 := (bary_spec ht hxt).2.1 u hu
    have hb : ∀ y ∈ r, y ∈ convexHull ℝ (t' : Set E) := fun y hy => hrt' hy
    have hcomb : bary K u x = ∑ y ∈ r, w y * bary K u y := by
      have h := bary_eq (K := K) ht' (w := fun z => ∑ y ∈ r, w y * bary K z y)
        (fun z _ => Finset.sum_nonneg fun y hy => mul_nonneg (hw y hy).le ((bary_spec ht' (hb y hy)).1 z))
        (by rw [Finset.sum_comm, ← hw1]
            exact Finset.sum_congr rfl fun y hy => by
              rw [← Finset.mul_sum, (bary_spec ht' (hb y hy)).2.2.1, mul_one]) u
      rw [show ∑ z ∈ t', (∑ y ∈ r, w y * bary K z y) • z = x by
        simp_rw [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm, ← hwx]
        exact Finset.sum_congr rfl fun y hy => by
          rw [← Finset.smul_sum, (bary_spec ht' (hb y hy)).2.2.2]] at h
      rw [h]
      split_ifs with hu'
      · rfl
      · exact (Finset.sum_eq_zero fun y hy => by
          rw [(bary_spec ht' (hb y hy)).2.1 u hu', mul_zero]).symm
    have h0 : ∀ y ∈ r, 0 ≤ w y * bary K u y := fun y hy =>
      mul_nonneg (hw y hy).le ((bary_spec ht' (hb y hy)).1 u)
    have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 (hcomb.symm.trans hxu) v hv
    exact (mul_eq_zero.1 this).resolve_left (hw v hv).ne'
  obtain ⟨h0, h0', h1, h2⟩ := bary_spec ht' (hrt' hv)
  rw [← h2, ← Finset.sum_filter_of_ne (p := (· ∈ t)) fun u _ hu => by
    by_contra hut
    exact hu (by rw [hzero u hut, zero_smul])]
  refine (convex_convexHull ℝ _).sum_mem (fun u _ => h0 u) ?_
    fun u hu => subset_convexHull ℝ _ (Finset.mem_filter.1 hu).2
  rw [Finset.sum_filter_of_ne fun u _ hu => by_contra fun hut => hu (hzero u hut), h1]

/-- The coordinates of affinely independent points of a triangle are independent. -/
theorem baryDet_ne_zero {t : Finset E} (ht : t ∈ K.faces) {p v : Fin 3 → E}
    (hp : Function.Injective p) (hpt : ∀ z ∈ t, ∃ i, p i = z) (hp' : ∀ i, p i ∈ t)
    (hv : ∀ j, v j ∈ convexHull ℝ (t : Set E)) (hind : AffineIndependent ℝ v) :
    baryDet K p v ≠ 0 := by
  classical
  intro h
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have himg : t = Finset.univ.image p := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hpt z, fun ⟨i, hi⟩ => hi ▸ hp' i⟩
  have hj : ∀ j, ∑ i, bary K (p i) (v j) = 1 ∧ ∑ i, bary K (p i) (v j) • p i = v j := fun j => by
    obtain ⟨-, -, h1, h2⟩ := bary_spec ht (hv j)
    rw [himg, Finset.sum_image fun a _ b _ e => hp e] at h1 h2
    exact ⟨h1, h2⟩
  have hrow : ∀ i, ∑ j, bary K (p i) (v j) * c j = 0 := fun i => congrFun hc0 i
  have hs : ∑ j, c j = 0 := by
    calc ∑ j, c j = ∑ j, (∑ i, bary K (p i) (v j)) * c j := by simp [(hj _).1]
      _ = ∑ i, ∑ j, bary K (p i) (v j) * c j := by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = 0 := by simp [hrow]
  have hs' : ∑ j, c j • v j = 0 := by
    calc ∑ j, c j • v j = ∑ j, ∑ i, (bary K (p i) (v j) * c j) • p i :=
        Finset.sum_congr rfl fun j _ => by
          conv_lhs => rw [← (hj j).2, Finset.smul_sum]
          simp [smul_smul, mul_comm]
      _ = ∑ i, (∑ j, bary K (p i) (v j) * c j) • p i := by
        simp only [Finset.sum_smul]; rw [Finset.sum_comm]
      _ = 0 := by simp [hrow]
  exact hc (funext fun j => hind.eq_zero_of_sum_eq_zero hs hs' j (Finset.mem_univ j))

/-- The determinant with one point moving, through the vertices of the triangle. -/
theorem baryDet_expand [DecidableEq E] {t : Finset E} (ht : t ∈ K.faces) {p : Fin 3 → E}
    (hp : Function.Injective p) (hpt : t = Finset.univ.image p) (z x y : E) :
    baryDet K p ![z, x, y] = ∑ i, bary K (p i) z * baryDet K p ![p i, x, y] := by
  have hb : ∀ i j, bary K (p i) (p j) = if i = j then 1 else 0 := fun i j => by
    have hj : p j ∈ t := hpt ▸ Finset.mem_image_of_mem p (Finset.mem_univ j)
    have := bary_eq (K := K) (K.down_closed ht (Finset.singleton_subset_iff.2 hj)
      (Finset.singleton_nonempty _)) (w := fun _ => 1) (fun _ _ => zero_le_one) (by simp) (p i)
    simpa [hp.eq_iff] using this
  simp [baryDet, Matrix.det_fin_three, Fin.sum_univ_three, hb]
  ring

/-- The sign of a number that is not zero. -/
def unitSign (d : ℝ) : ℤ := if 0 < d then 1 else -1

theorem unitSign_eq_one_or (d : ℝ) : unitSign d = 1 ∨ unitSign d = -1 := by
  unfold unitSign
  split_ifs <;> simp

theorem unitSign_mul {d : ℝ} (hd : d ≠ 0) (π : Equiv.Perm (Fin 3)) :
    unitSign ((Equiv.Perm.sign π : ℤ) * d) = (Equiv.Perm.sign π : ℤ) * unitSign d := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> rw [e] <;>
    rcases hd.lt_or_gt with h | h <;> simp [unitSign, h, h.not_gt]

variable [DecidableEq E]

/-- The triangles of a finite refinement at an edge inside a triangle: one on each side where
the triangle extends. -/
theorem exists_side_triangle (hR : R.faces.Finite) (hspace : R.space = K.space)
    (href : ∀ r ∈ R.faces, ∃ t ∈ K.faces, (r : Set E) ⊆ convexHull ℝ (t : Set E))
    {t : Finset E} (ht : t ∈ K.faces) {p : Fin 3 → E}
    (hp : Function.Injective p) (hpt : t = Finset.univ.image p)
    {x y : E} (hxy : x ≠ y) (hr : ({x, y} : Finset E) ∈ R.faces)
    (hrt : convexHull ℝ (({x, y} : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E))
    (k : Fin 3) {c : ℝ} (hc : 0 < c * baryDet K p ![p k, x, y]) :
    ∃! a, R.IsOrderedFace ![a, x, y] ∧ a ∈ convexHull ℝ (t : Set E) ∧
      0 < c * baryDet K p ![a, x, y] := by
  have hx : x ∈ convexHull ℝ (t : Set E) := hrt (subset_convexHull ℝ _ (by simp))
  have hy : y ∈ convexHull ℝ (t : Set E) := hrt (subset_convexHull ℝ _ (by simp))
  have hlin : ∀ (S : Finset E) (w : E → ℝ), (∀ z ∈ S, 0 ≤ w z) → ∑ z ∈ S, w z = 1 →
      (∀ z ∈ S, z ∈ convexHull ℝ (t : Set E)) →
        baryDet K p ![∑ z ∈ S, w z • z, x, y] = ∑ z ∈ S, w z * baryDet K p ![z, x, y] := by
    intro S w hw hw1 hS
    have hb : ∀ u, bary K u (∑ z ∈ S, w z • z) = ∑ z ∈ S, w z * bary K u z := by
      intro u
      have h := bary_eq (K := K) ht (w := fun u => ∑ z ∈ S, w z * bary K u z)
        (fun u _ => Finset.sum_nonneg fun z hz => mul_nonneg (hw z hz) ((bary_spec ht (hS z hz)).1 u))
        (by rw [Finset.sum_comm, ← hw1]
            exact Finset.sum_congr rfl fun z hz => by
              rw [← Finset.mul_sum, (bary_spec ht (hS z hz)).2.2.1, mul_one]) u
      rw [show ∑ u ∈ t, (∑ z ∈ S, w z * bary K u z) • u = ∑ z ∈ S, w z • z by
        simp_rw [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z hz => by
          rw [← Finset.smul_sum, (bary_spec ht (hS z hz)).2.2.2]] at h
      rw [h]
      split_ifs with hu'
      · rfl
      · exact (Finset.sum_eq_zero fun z hz => by
          rw [(bary_spec ht (hS z hz)).2.1 u hu', mul_zero]).symm
    rw [baryDet_expand ht hp hpt (∑ z ∈ S, w z • z) x y]
    simp only [hb, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [baryDet_expand ht hp hpt z x y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have hdx : baryDet K p ![x, x, y] = 0 := by
    simp [baryDet, Matrix.det_fin_three]
  have hdy : baryDet K p ![y, x, y] = 0 := by
    simp [baryDet, Matrix.det_fin_three]
  have hzero : ∀ {a : E}, 0 < c * baryDet K p ![a, x, y] → a ≠ x ∧ a ≠ y := fun {a} ha =>
    ⟨fun h => by rw [h, hdx, mul_zero] at ha; exact lt_irrefl _ ha,
      fun h => by rw [h, hdy, mul_zero] at ha; exact lt_irrefl _ ha⟩
  set m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y with hm
  have hmo : m ∈ openFace ({x, y} : Finset E) :=
    ⟨fun _ => 1 / 2, fun _ _ => by norm_num, by norm_num [Finset.sum_pair hxy],
      by rw [Finset.sum_pair hxy]⟩
  -- existence
  obtain ⟨U, hU, hmU, hstar⟩ := exists_star_nhds hR hr hmo
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), m + e • (p k - m) ∈ U :=
    ((Continuous.tendsto' (by fun_prop) 0 m (by simp)).eventually
      (hU.mem_nhds hmU)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, hqU, he0, he1⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  set q := m + e • (p k - m)
  have hpk : p k ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ _ (by simp [hpt])
  have hmt : m ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _) hx hy (by norm_num) (by norm_num) (by norm_num)
  have hqt : q ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _).add_smul_sub_mem hmt hpk ⟨he0.le, he1.le⟩
  have hqd : baryDet K p ![q, x, y] = e * baryDet K p ![p k, x, y] := by
    have hk : p k ≠ x ∧ p k ≠ y := hzero hc
    have hsum := hlin {p k, x, y} (fun z => if z = p k then e else (1 - e) / 2)
      (fun z _ => by split_ifs <;> linarith)
      (by rw [Finset.sum_insert (by simp [hk.1, hk.2]), Finset.sum_pair hxy, if_pos rfl,
            if_neg hk.1.symm, if_neg hk.2.symm]; ring)
      (by simp [hpk, hx, hy])
    simp only [Finset.sum_insert (show p k ∉ ({x, y} : Finset E) by simp [hk.1, hk.2]),
      Finset.sum_pair hxy, if_neg hk.1.symm, if_neg hk.2.symm, if_true, hdx, hdy, mul_zero,
      add_zero] at hsum
    rw [show q = e • p k + (((1 - e) / 2) • x + ((1 - e) / 2) • y) by
      simp only [q, hm]; module]
    exact hsum
  obtain ⟨r, hrR, hxyr, hqr⟩ := hstar q ⟨hspace ▸ K.convexHull_subset_space ht hqt, hqU⟩
  have hrsub := convexHull_subset_of_mem_openFace href hrR ht hqr hqt
  obtain ⟨a, ha, hca⟩ : ∃ a ∈ r, 0 < c * baryDet K p ![a, x, y] := by
    by_contra! hcon
    obtain ⟨w, hw, hw1, hwq⟩ := hqr
    have hsum := hlin r w (fun z hz => (hw z hz).le) hw1 fun z hz =>
      hrsub (subset_convexHull ℝ _ hz)
    rw [hwq, hqd] at hsum
    have : c * (e * baryDet K p ![p k, x, y]) ≤ 0 := by
      rw [hsum, Finset.mul_sum]
      exact Finset.sum_nonpos fun z hz => by
        rw [mul_left_comm]
        exact mul_nonpos_of_nonneg_of_nonpos (hw z hz).le (hcon z hz)
    nlinarith [mul_pos he0 hc]
  have hord : ∀ a, a ≠ x → a ≠ y → ({a, x, y} : Finset E) ∈ R.faces →
      R.IsOrderedFace ![a, x, y] := fun a h1 h2 h => by
    refine ⟨fun i j hij => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · convert h using 1
      ext z
      simp [Fin.exists_fin_succ, eq_comm]
  obtain ⟨hax, hay⟩ := hzero hca
  refine ⟨a, ⟨hord a hax hay (R.down_closed hrR (Finset.insert_subset ha hxyr)
    (Finset.insert_nonempty _ _)), hrsub (subset_convexHull ℝ _ ha), hca⟩, ?_⟩
  -- uniqueness
  rintro b ⟨hb, hbt, hcb⟩
  by_contra hne
  obtain ⟨hbx, hby⟩ := hzero hcb
  have hfa : ({a, x, y} : Finset E) ∈ R.faces :=
    R.down_closed hrR (Finset.insert_subset ha hxyr) (Finset.insert_nonempty _ _)
  have hfb : ({b, x, y} : Finset E) ∈ R.faces := by
    convert hb.2 using 1
    ext z
    simp [Fin.exists_fin_succ, eq_comm]
  have hat : a ∈ convexHull ℝ (t : Set E) := hrsub (subset_convexHull ℝ _ ha)
  have hall : ∀ i, ![a, x, y] i ∈ convexHull ℝ (t : Set E) := fun i => by
    fin_cases i <;> assumption
  -- the coordinates of `b` in those of `a`, `x`, `y`
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → ℝ, ∀ i, bary K (p i) b = ∑ j, bary K (p i) (![a, x, y] j) * g j := by
    have hd : baryDet K p ![a, x, y] ≠ 0 := (mul_ne_zero_iff.1 hca.ne').2
    have hu : IsUnit (Matrix.of fun i j => bary K (p i) (![a, x, y] j)) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    obtain ⟨g, hg⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu fun i => bary K (p i) b
    exact ⟨g, fun i => (congrFun hg i).symm⟩
  have hp1 : ∀ z ∈ convexHull ℝ (t : Set E),
      ∑ i, bary K (p i) z = 1 ∧ ∑ i, bary K (p i) z • p i = z := fun z hz => by
    obtain ⟨-, -, h1, h2⟩ := bary_spec ht hz
    rw [hpt, Finset.sum_image fun a _ b _ e => hp e] at h1 h2
    exact ⟨h1, h2⟩
  have hg1 : ∑ j, g j = 1 := by
    have := (hp1 b hbt).1
    simp_rw [hg] at this
    rw [Finset.sum_comm] at this
    simp_rw [← Finset.sum_mul, (hp1 _ (hall _)).1, one_mul] at this
    exact this
  have hgb : ∑ j, g j • ![a, x, y] j = b := by
    conv_rhs => rw [← (hp1 b hbt).2]
    simp_rw [hg, Finset.sum_smul, mul_comm (bary K _ _) (g _), mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, (hp1 _ (hall _)).2]
  have hg0 : 0 < g 0 := by
    have hbd : baryDet K p ![b, x, y] = g 0 * baryDet K p ![a, x, y] := by
      simp only [baryDet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hg,
        Fin.sum_univ_three]
      ring
    rw [hbd, mul_left_comm] at hcb
    exact (mul_pos_iff_of_pos_right hca).1 hcb
  -- a point inside both triangles
  obtain ⟨s, hs0, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 0 < (1 - s) / 2 + s * g 1 ∧
      0 < (1 - s) / 2 + s * g 2 := by
    have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 ∧ 0 < (1 - s) / 2 + s * g 1 ∧
        0 < (1 - s) / 2 + s * g 2 := by
      refine Eventually.filter_mono nhdsWithin_le_nhds ((gt_mem_nhds one_pos).and ?_)
      exact ((Continuous.tendsto' (by fun_prop) 0 (1 / 2) (by norm_num)).eventually
          (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        ((Continuous.tendsto' (by fun_prop) 0 (1 / 2) (by norm_num)).eventually
          (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨s, h, hs⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨s, hs, h⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hgb
  have hpb : s • b + (((1 - s) / 2) • x + ((1 - s) / 2) • y) ∈ openFace ({b, x, y} : Finset E) := by
    refine ⟨fun z => if z = b then s else (1 - s) / 2, fun z _ => by beta_reduce; split_ifs <;> linarith, ?_, ?_⟩
    · beta_reduce
      rw [Finset.sum_insert (by simp [hbx, hby]), Finset.sum_pair hxy, if_pos rfl,
        if_neg hbx.symm, if_neg hby.symm]
      ring
    · beta_reduce
      rw [Finset.sum_insert (by simp [hbx, hby]), Finset.sum_pair hxy, if_pos rfl,
        if_neg hbx.symm, if_neg hby.symm]
  have hpa : s • b + (((1 - s) / 2) • x + ((1 - s) / 2) • y) ∈ openFace ({a, x, y} : Finset E) := by
    refine ⟨fun z => if z = a then s * g 0 else if z = x then (1 - s) / 2 + s * g 1
      else (1 - s) / 2 + s * g 2, fun z _ => by beta_reduce; split_ifs <;> positivity, ?_, ?_⟩
    · beta_reduce
      rw [Finset.sum_insert (by simp [hax, hay]), Finset.sum_pair hxy, if_pos rfl,
        if_neg hax.symm, if_neg hay.symm, if_pos rfl, if_neg hxy.symm]
      rw [Fin.sum_univ_three] at hg1
      linear_combination s * hg1
    · beta_reduce
      rw [Finset.sum_insert (by simp [hax, hay]), Finset.sum_pair hxy, if_pos rfl,
        if_neg hax.symm, if_neg hay.symm, if_pos rfl, if_neg hxy.symm, ← hgb]
      module
  have : b ∈ ({a, x, y} : Finset E) :=
    face_eq_of_mem_openFace hfb hfa hpb hpa ▸ Finset.mem_insert_self b _
  simp [hne, hbx, hby] at this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A listing of a triangle. -/
theorem exists_listing {t : Finset E} (ht : t.card = 3) :
    ∃ p : Fin 3 → E, Function.Injective p ∧ Finset.univ.image p = t := by
  refine ⟨fun i => (t.equivFinOfCardEq ht).symm i,
    Subtype.val_injective.comp (t.equivFinOfCardEq ht).symm.injective, ?_⟩
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ ((t.equivFinOfCardEq ht).symm i).2,
    fun hz => ⟨t.equivFinOfCardEq ht ⟨z, hz⟩, by simp⟩⟩

/-- The signs on the triangles of a refinement, through the triangles around them. -/
theorem nonempty_regionOrientation_of_carrier (h : IsSignedCore K) (hK : K.faces.Finite)
    (hR : R.faces.Finite) (hspace : R.space = K.space)
    (href : ∀ r ∈ R.faces, ∃ t ∈ K.faces, (r : Set E) ⊆ convexHull ℝ (t : Set E))
    (σ : Finset E → Finset E)
    (hσ : ∀ r ∈ R.faces, σ r ∈ K.faces) (hσcard : ∀ r ∈ R.faces, r.card ≤ (σ r).card)
    (hσsub : ∀ r ∈ R.faces, convexHull ℝ (r : Set E) ⊆ convexHull ℝ (σ r : Set E))
    (hσiff : ∀ r ∈ R.faces, ∀ t ∈ K.faces,
      convexHull ℝ (r : Set E) ⊆ convexHull ℝ (t : Set E) ↔ σ r ⊆ t)
    (hcount : ∀ x y, x ≠ y → ({x, y} : Finset E) ∈ R.faces →
      {t | t ∈ K.faces ∧ t.card = 3 ∧
          convexHull ℝ (({x, y} : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E)}.ncard ≤
        {r | r ∈ R.faces ∧ r.card = 3 ∧ x ∈ r ∧ y ∈ r}.ncard) :
    Nonempty R.RegionOrientation := by
  classical
  obtain ⟨O⟩ := h.orientable
  have htri : ∀ r ∈ R.faces, r.card = 3 → (σ r).card = 3 := fun r hr h3 =>
    le_antisymm (h.card_le _ (hσ r hr)) (h3 ▸ hσcard r hr)
  have mkface : ∀ a x y, R.IsOrderedFace ![a, x, y] →
      ({a, x, y} : Finset E) ∈ R.faces ∧ ({a, x, y} : Finset E).card = 3 := fun a x y h => by
    have e : Finset.univ.image ![a, x, y] = ({a, x, y} : Finset E) := by
      ext z; simp [Fin.exists_fin_succ, eq_comm]
    exact e ▸ ⟨h.2, Finset.card_image_of_injective _ h.1⟩
  have hlist : ∀ v : Fin 3 → E, R.IsOrderedFace v → ∃ p : Fin 3 → E,
      Function.Injective p ∧ Finset.univ.image p = σ (Finset.univ.image v) := fun v hv =>
    exists_listing (htri _ hv.2 (by rw [Finset.card_image_of_injective _ hv.1]; simp))
  choose! P hP hPimg using hlist
  let f : (Fin 3 → E) → ℤ := fun v => O.toFun (P v) * unitSign (baryDet K (P v) v)
  have hO : ∀ v : Fin 3 → E, R.IsOrderedFace v → ∀ p : Fin 3 → E, Function.Injective p →
      Finset.univ.image p = σ (Finset.univ.image v) →
        K.IsOrderedFace p ∧ baryDet K p v ≠ 0 ∧ f v = O.toFun p * unitSign (baryDet K p v) := by
    intro v hv p hp hpimg
    have hpf : K.IsOrderedFace p := ⟨hp, hpimg ▸ hσ _ hv.2⟩
    have hne : ∀ p : Fin 3 → E, Function.Injective p →
        Finset.univ.image p = σ (Finset.univ.image v) → baryDet K p v ≠ 0 := fun p hp hpimg => by
      refine baryDet_ne_zero (hσ _ hv.2) hp (fun z hz => ?_) (fun i => hpimg ▸
        Finset.mem_image_of_mem p (Finset.mem_univ i)) (fun j => hσsub _ hv.2
          (subset_convexHull ℝ _ (by simp))) ?_
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hpimg ▸ hz)
        exact ⟨i, hi⟩
      · exact (R.indep hv.2).comp_embedding
          ⟨fun i => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩,
            fun i j h => hv.1 (congrArg Subtype.val h)⟩
    refine ⟨hpf, hne p hp hpimg, ?_⟩
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 3), P v = p ∘ π := by
      have hmem : ∀ i, ∃ j, p j = P v i := fun i => by
        have := (hPimg v hv).trans hpimg.symm ▸ Finset.mem_image_of_mem (P v) (Finset.mem_univ i)
        simpa using this
      choose j hj using hmem
      have hji : Function.Injective j := fun a b h => hP v hv (by rw [← hj a, ← hj b, h])
      exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.1 hji),
        funext fun i => (hj i).symm⟩
    simp only [f]
    rw [hπ, O.toFun_comp_perm, baryDet_comp_left, unitSign_mul (hne p hp hpimg)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
  refine ⟨{
    toFun := fun v => if R.IsOrderedFace v then f v else 0
    toFun_eq_zero := fun v hv => if_neg hv
    toFun_eq_one_or := fun v hv => ?_
    toFun_comp_perm := fun v π => ?_
    opposite := fun a b x y hab hns ha hb => ?_ }⟩
  · obtain ⟨hpf, -, -⟩ := hO v hv _ (hP v hv) (hPimg v hv)
    rw [if_pos hv]
    rcases O.toFun_eq_one_or _ hpf with e | e <;>
      rcases unitSign_eq_one_or (baryDet K (P v) v) with e' | e' <;> simp [f, e, e']
  · by_cases hv : R.IsOrderedFace v
    · have himg : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
        rw [← Finset.image_image, Finset.image_univ_equiv]
      have hv' : R.IsOrderedFace (v ∘ π) := ⟨hv.1.comp π.injective, himg ▸ hv.2⟩
      obtain ⟨-, hne, e1⟩ := hO v hv _ (hP v hv) (hPimg v hv)
      obtain ⟨-, -, e2⟩ := hO _ hv' _ (hP v hv) ((hPimg v hv).trans (by rw [himg]))
      rw [if_pos hv, if_pos hv', e1, e2, baryDet_comp_right, unitSign_mul hne]
      ring
    · rw [if_neg hv, if_neg (fun h' => hv ⟨(Function.Injective.of_comp_iff' v π.bijective).1 h'.1,
        by have := h'.2; rwa [← Finset.image_image, Finset.image_univ_equiv] at this⟩), mul_zero]
  · have ha' := mkface a x y ha
    have hb' := mkface b x y hb
    have hxy : x ≠ y := fun e => absurd (ha.1 (show ![a, x, y] 1 = ![a, x, y] 2 from e)) (by decide)
    have hr : ({x, y} : Finset E) ∈ R.faces :=
      R.down_closed ha'.1 (Finset.subset_insert _ _) (Finset.insert_nonempty _ _)
    have eimg : ∀ a, Finset.univ.image ![a, x, y] = ({a, x, y} : Finset E) := fun a => by
      ext z; simp [Fin.exists_fin_succ, eq_comm]
    rw [if_pos ha, if_pos hb]
    have hta := htri _ ha'.1 ha'.2
    have htb := htri _ hb'.1 hb'.2
    have hea : convexHull ℝ (({x, y} : Finset E) : Set E) ⊆
        convexHull ℝ (σ {a, x, y} : Set E) :=
      (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))).trans (hσsub _ ha'.1)
    have heb : convexHull ℝ (({x, y} : Finset E) : Set E) ⊆
        convexHull ℝ (σ {b, x, y} : Set E) :=
      (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))).trans (hσsub _ hb'.1)
    by_cases heq : σ {a, x, y} = σ {b, x, y}
    · -- both in one triangle: on opposite sides
      obtain ⟨p, hp, hpt⟩ := exists_listing hta
      obtain ⟨hpf, hna, e1⟩ := hO _ ha p hp (hpt.trans (by rw [eimg]))
      obtain ⟨-, hnb, e2⟩ := hO _ hb p hp ((hpt.trans heq).trans (by rw [eimg]))
      rw [e1, e2]
      have hlt : baryDet K p ![a, x, y] * baryDet K p ![b, x, y] < 0 := by
        by_contra hge
        obtain ⟨k, hk⟩ : ∃ k, 0 < baryDet K p ![a, x, y] * baryDet K p ![p k, x, y] := by
          by_contra! hcon
          have := mul_self_pos.2 hna
          nth_rw 2 [baryDet_expand (hσ _ ha'.1) hp hpt.symm] at this
          rw [Finset.mul_sum] at this
          refine this.not_ge (Finset.sum_nonpos fun i _ => ?_)
          rw [mul_left_comm]
          exact mul_nonpos_of_nonneg_of_nonpos ((bary_spec (hσ _ ha'.1)
            (hσsub _ ha'.1 (subset_convexHull ℝ _ (by simp : a ∈ _)))).1 _) (hcon i)
        obtain ⟨q, -, huniq⟩ := exists_side_triangle hR hspace href (hσ _ ha'.1) hp hpt.symm
          hxy hr hea k hk
        exact hab ((huniq a ⟨ha, hσsub _ ha'.1 (subset_convexHull ℝ _ (by simp)),
          mul_self_pos.2 hna⟩).trans (huniq b ⟨hb, heq ▸ hσsub _ hb'.1
            (subset_convexHull ℝ _ (by simp)),
            (not_lt.1 hge).lt_of_ne (mul_ne_zero hna hnb).symm⟩).symm)
      rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [unitSign, h1, h2, h1.not_gt, h2.not_gt]
    · -- the edge is on the common side of two triangles
      have hsa := (hσiff _ hr _ (hσ _ ha'.1)).1 hea
      have hsb := (hσiff _ hr _ (hσ _ hb'.1)).1 heb
      have hc2 : 2 ≤ (σ {x, y}).card := (Finset.card_pair hxy) ▸ hσcard _ hr
      have hs2 : (σ {x, y}).card = 2 := by
        by_contra hne
        have h3 : (σ {x, y}).card = 3 := by
          have := h.card_le _ (hσ _ hr); omega
        exact heq ((Finset.eq_of_subset_of_card_le hsa (by rw [hta, h3])).symm.trans
          (Finset.eq_of_subset_of_card_le hsb (by rw [htb, h3])))
      obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.1 hs2
      have hxs := hσsub _ hr (subset_convexHull ℝ _ (show x ∈ (({x, y} : Finset E) : Set E) by simp))
      have hys := hσsub _ hr (subset_convexHull ℝ _ (show y ∈ (({x, y} : Finset E) : Set E) by simp))
      set m := bary K u x * bary K v y - bary K u y * bary K v x with hm
      have key : ∀ c, R.IsOrderedFace ![c, x, y] → σ {x, y} ⊆ σ {c, x, y} →
          ∃ z, z ≠ u ∧ z ≠ v ∧ z ∈ σ {c, x, y} ∧ K.IsOrderedFace ![z, u, v] ∧
            f ![c, x, y] = O.toFun ![z, u, v] * unitSign m := by
        intro c hc hsc
        obtain ⟨hcf, hc3⟩ := mkface c x y hc
        have h3 := htri _ hcf hc3
        obtain ⟨z, hz, hzs⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (σ {x, y}).card < (σ {c, x, y}).card by omega)
        obtain ⟨hzu, hzv⟩ : z ≠ u ∧ z ≠ v := by simpa [he] using hzs
        have hinj : Function.Injective ![z, u, v] := fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp_all
        have himg : Finset.univ.image ![z, u, v] = σ (Finset.univ.image ![c, x, y]) := by
          rw [eimg]
          refine Finset.eq_of_subset_of_card_le ?_ (by
            rw [h3, Finset.card_image_of_injective _ hinj]; simp)
          intro w hw
          simp [Fin.exists_fin_succ] at hw
          rcases hw with rfl | rfl | rfl
          exacts [hz, hsc (he ▸ by simp), hsc (he ▸ by simp)]
        obtain ⟨hpf, hne, hf⟩ := hO _ hc _ hinj himg
        refine ⟨z, hzu, hzv, hz, hpf, hf.trans ?_⟩
        have hz0 : bary K z x = 0 ∧ bary K z y = 0 :=
          ⟨(bary_spec (hσ _ hr) hxs).2.1 z hzs, (bary_spec (hσ _ hr) hys).2.1 z hzs⟩
        have hd : baryDet K ![z, u, v] ![c, x, y] = bary K z c * m := by
          simp [baryDet, Matrix.det_fin_three, hz0.1, hz0.2, hm]
          ring
        have hzc : 0 < bary K z c := by
          refine lt_of_le_of_ne ((bary_spec (hσ _ hcf)
            (hσsub _ hcf (subset_convexHull ℝ _ (by simp : c ∈ _)))).1 z) fun e => hne ?_
          rw [hd, ← e, zero_mul]
        congr 1
        rw [hd]
        simp only [unitSign, mul_pos_iff_of_pos_left hzc]
      obtain ⟨za, -, -, hza, hfa, e1⟩ := key a ha hsa
      obtain ⟨zb, -, -, hzb, hfb, e2⟩ := key b hb hsb
      rw [e1, e2, ← neg_mul]
      congr 1
      refine O.opposite za zb u v ?_ ?_ hfa hfb
      · rintro rfl
        refine heq ?_
        have h1 : ∀ c, σ {x, y} ⊆ σ {c, x, y} → za ∈ σ {c, x, y} → (σ {c, x, y}).card = 3 →
            σ {c, x, y} = {za, u, v} := fun c h1 h2 h3 =>
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset h2 (he ▸ h1)) (by
            rw [h3]
            have hi := hfa.1
            refine le_of_eq_of_le (Eq.symm ?_) (Finset.card_le_card
              (s := Finset.univ.image ![za, u, v]) fun w hw => ?_)
            · exact (Finset.card_image_of_injective Finset.univ hi).trans (by simp)
            simpa [Fin.exists_fin_succ, eq_comm] using hw)).symm
        rw [h1 a hsa hza hta, h1 b hsb hzb htb]
      · rintro ⟨-, hK3⟩
        rw [← (hK.subset fun t ht => ht.1 :
          {t | t ∈ K.faces ∧ t.card = 3 ∧ u ∈ t ∧ v ∈ t}.Finite).cast_ncard_eq] at hK3
        refine hns ⟨hxy, ?_⟩
        rw [← (hR.subset fun t ht => ht.1 :
          {t | t ∈ R.faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t}.Finite).cast_ncard_eq]
        refine hK3.trans (Nat.cast_le.2 ((Set.ncard_le_ncard ?_ (hK.subset fun t ht => ht.1)).trans
          (hcount x y hxy hr)))
        rintro t ⟨ht, ht3, hu, hv⟩
        exact ⟨ht, ht3, (hσiff _ hr t ht).2 (he ▸ by simp [Finset.insert_subset_iff, hu, hv])⟩


/-- A finite complex on the space of a signed complex whose faces lie in faces of it is signed. -/
theorem IsSignedCore.subdivision (h : IsSignedCore K) (hK : K.faces.Finite) (hR : R.faces.Finite)
    (hspace : R.space = K.space)
    (href : ∀ r ∈ R.faces, ∃ t ∈ K.faces, (r : Set E) ⊆ convexHull ℝ (t : Set E)) :
    IsSignedCore R := by
  classical
  have hR3 : ∀ r ∈ R.faces, r.card ≤ 3 := fun r hr => by
    obtain ⟨t, ht, hrt⟩ := href r hr
    exact ((R.indep hr).card_le_card_of_subset_affineSpan
      (hrt.trans (convexHull_subset_affineSpan _))).trans (h.card_le t ht)
  have hcentre : ∀ r ∈ R.faces, ∑ v ∈ r, (r.card : ℝ)⁻¹ • v ∈ openFace r := fun r hr => by
    have hn : (0 : ℝ) < r.card := Nat.cast_pos.2 (R.nonempty_of_mem_faces hr).card_pos
    exact ⟨fun _ => (r.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hn, by simp [hn.ne'], rfl⟩
  -- the carrier of a face
  have hcar : ∀ r ∈ R.faces, ∃ s ∈ K.faces, r.card ≤ s.card ∧
      convexHull ℝ (r : Set E) ⊆ convexHull ℝ (s : Set E) ∧
        ∀ t ∈ K.faces, convexHull ℝ (r : Set E) ⊆ convexHull ℝ (t : Set E) ↔ s ⊆ t := by
    intro r hr
    have hmem := openFace_subset_space (K := R) hr (hcentre r hr)
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hspace ▸ hmem)
    have hsub := convexHull_subset_of_mem_openFace href hr hs (hcentre r hr)
      (openFace_subset_convexHull s hxs)
    refine ⟨s, hs, (R.indep hr).card_le_card_of_subset_affineSpan
      (((subset_convexHull ℝ _).trans hsub).trans (convexHull_subset_affineSpan _)), hsub,
      fun t ht => ⟨fun hrt => face_subset_of_mem hs ht hxs
        (hrt (openFace_subset_convexHull r (hcentre r hr))),
        fun hst => hsub.trans (convexHull_mono (Finset.coe_subset.2 hst))⟩⟩
  choose! σ hσ hσcard hσsub hσiff using hcar
  have htri : ∀ r ∈ R.faces, r.card = 3 → (σ r).card = 3 := fun r hr h3 =>
    le_antisymm (h.card_le _ (hσ r hr)) (h3 ▸ hσcard r hr)
  have htri' : ∀ r ∈ R.faces, r.card = 3 → ∀ t ∈ K.faces, t.card = 3 →
      convexHull ℝ (r : Set E) ⊆ convexHull ℝ (t : Set E) → t = σ r := fun r hr h3 t ht ht3 hrt =>
    (Finset.eq_of_subset_of_card_le ((hσiff r hr t ht).1 hrt) (by rw [ht3, htri r hr h3])).symm
  -- a triangle at each edge inside each triangle around it, on each side
  have side : ∀ x y, x ≠ y → ({x, y} : Finset E) ∈ R.faces → ∀ t ∈ K.faces, ∀ p : Fin 3 → E,
      Function.Injective p → Finset.univ.image p = t →
      convexHull ℝ (({x, y} : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) →
        ∃ k, baryDet K p ![p k, x, y] ≠ 0 := by
    intro x y hxy hr t ht p hp hpt hrt
    by_contra! hcon
    have hb : ∀ i j, bary K (p i) (p j) = if i = j then 1 else 0 := fun i j => by
      have hj : p j ∈ t := hpt ▸ Finset.mem_image_of_mem p (Finset.mem_univ j)
      have := bary_eq (K := K) (K.down_closed ht (Finset.singleton_subset_iff.2 hj)
        (Finset.singleton_nonempty _)) (w := fun _ => 1) (fun _ _ => zero_le_one) (by simp) (p i)
      simpa [hp.eq_iff] using this
    have hx := hrt (subset_convexHull ℝ _ (show x ∈ (({x, y} : Finset E) : Set E) by simp))
    have hy := hrt (subset_convexHull ℝ _ (show y ∈ (({x, y} : Finset E) : Set E) by simp))
    have key : ∀ z ∈ convexHull ℝ (t : Set E),
        ∑ i, bary K (p i) z = 1 ∧ ∑ i, bary K (p i) z • p i = z := fun z hz => by
      obtain ⟨-, -, h1, h2⟩ := bary_spec ht hz
      rw [← hpt, Finset.sum_image fun a _ b _ e => hp e] at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨hx1, hxe⟩ := key x hx
    obtain ⟨hy1, hye⟩ := key y hy
    have c0 := hcon 0
    have c1 := hcon 1
    have c2 := hcon 2
    simp [baryDet, Matrix.det_fin_three, hb] at c0 c1 c2
    simp only [Fin.sum_univ_three] at hx1 hy1 hxe hye
    have e0 : bary K (p 0) x = bary K (p 0) y := by
      linear_combination (-(bary K (p 0) x)) * hy1 + (bary K (p 0) y) * hx1 - c1 + c2
    have e1 : bary K (p 1) x = bary K (p 1) y := by
      linear_combination (-(bary K (p 1) x)) * hy1 + (bary K (p 1) y) * hx1 + c0 - c2
    have e2 : bary K (p 2) x = bary K (p 2) y := by linarith
    rw [e0, e1, e2] at hxe
    exact hxy (hxe.symm.trans hye)
  have mkface : ∀ a x y, R.IsOrderedFace ![a, x, y] →
      ({a, x, y} : Finset E) ∈ R.faces ∧ ({a, x, y} : Finset E).card = 3 := fun a x y h => by
    have e : Finset.univ.image ![a, x, y] = ({a, x, y} : Finset E) := by
      ext z; simp [Fin.exists_fin_succ, eq_comm]
    exact e ▸ ⟨h.2, Finset.card_image_of_injective _ h.1⟩
  have inside : ∀ x y, x ≠ y → ({x, y} : Finset E) ∈ R.faces → ∀ t ∈ K.faces, t.card = 3 →
      convexHull ℝ (({x, y} : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) →
      ∃ a, R.IsOrderedFace ![a, x, y] ∧ σ {a, x, y} = t := by
    intro x y hxy hr t ht ht3 hrt
    obtain ⟨p, hp, hpt⟩ := exists_listing ht3
    obtain ⟨k, hk⟩ := side x y hxy hr t ht p hp hpt hrt
    obtain ⟨a, ⟨ha, hat, -⟩, -⟩ := exists_side_triangle hR hspace href ht hp hpt.symm hxy hr hrt
      k (c := baryDet K p ![p k, x, y]) (mul_self_pos.2 hk)
    refine ⟨a, ha, (htri' _ (mkface a x y ha).1 (mkface a x y ha).2 t ht ht3
      (convexHull_min ?_ (convex_convexHull ℝ _))).symm⟩
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hat, hrt (subset_convexHull ℝ _ (by simp)), hrt (subset_convexHull ℝ _ (by simp))]
  have hcount : ∀ x y, x ≠ y → ({x, y} : Finset E) ∈ R.faces →
      {t | t ∈ K.faces ∧ t.card = 3 ∧
          convexHull ℝ (({x, y} : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E)}.ncard ≤
        {r | r ∈ R.faces ∧ r.card = 3 ∧ x ∈ r ∧ y ∈ r}.ncard := by
    intro x y hxy hr
    refine (Set.ncard_le_ncard (t := σ '' {r | r ∈ R.faces ∧ r.card = 3 ∧ x ∈ r ∧ y ∈ r}) ?_
      ((hR.subset fun r h => h.1).image _)).trans (Set.ncard_image_le (hR.subset fun r h => h.1))
    rintro t ⟨ht, ht3, hrt⟩
    obtain ⟨a, ha, hat⟩ := inside x y hxy hr t ht ht3 hrt
    exact ⟨{a, x, y}, ⟨(mkface a x y ha).1, (mkface a x y ha).2, by simp, by simp⟩, hat⟩
  -- a triangle around each face
  have edge_tri : ∀ x y, x ≠ y → ({x, y} : Finset E) ∈ R.faces →
      ∃ r ∈ R.faces, r.card = 3 ∧ x ∈ r ∧ y ∈ r := fun x y hxy hr => by
    obtain ⟨t, ht, ht3, hst⟩ := h.exists_triangle _ (hσ _ hr)
    obtain ⟨a, ha, -⟩ := inside x y hxy hr t ht ht3 ((hσiff _ hr t ht).2 hst)
    exact ⟨_, (mkface a x y ha).1, (mkface a x y ha).2, by simp, by simp⟩
  refine ⟨hR3, fun r hr => ?_, fun x y hxy hr => ?_, ?_⟩
  · obtain ⟨r', hrr', hmax⟩ := hR.exists_le_maximal hr
    have hle := hR3 r' hmax.prop
    rcases (show r'.card = 3 ∨ r'.card = 2 ∨ r'.card = 1 by
      have := (R.nonempty_of_mem_faces hmax.prop).card_pos; omega) with h3 | h2 | h1
    · exact ⟨r', hmax.prop, h3, hrr'⟩
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
      obtain ⟨u, hu, hu3, hxu, hyu⟩ := edge_tri x y hxy hmax.prop
      exact ⟨u, hu, hu3, hrr'.trans (by simp [Finset.insert_subset_iff, hxu, hyu])⟩
    · exfalso
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      obtain ⟨t, ht, ht3, hst⟩ := h.exists_triangle _ (hσ _ hmax.prop)
      have hxt : x ∈ convexHull ℝ (t : Set E) :=
        (hσiff _ hmax.prop t ht).2 hst (subset_convexHull ℝ _ (by simp))
      obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) x
      obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hR hmax.prop
        (x := x) ⟨fun _ => 1, fun _ _ => one_pos, by simp, by simp⟩
      have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • (z - x) ∈ U :=
        ((Continuous.tendsto' (by fun_prop) 0 x (by simp)).eventually
          (hU.mem_nhds hxU)).filter_mono nhdsWithin_le_nhds
      obtain ⟨e, heU, he0, he1⟩ :=
        (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
      obtain ⟨u, hu, hxu, hqu⟩ := hstar _ ⟨hspace ▸ K.convexHull_subset_space ht
        ((convex_convexHull ℝ _).add_smul_sub_mem hxt (subset_convexHull ℝ _ hz) ⟨he0.le, he1.le⟩),
        heU⟩
      rw [← hmax.eq_of_le hu hxu, openFace, mem_ofPred_eq] at hqu
      obtain ⟨w, -, hw1, hw⟩ := hqu
      rw [Finset.sum_singleton] at hw1 hw
      rw [hw1, one_smul, eq_comm, add_eq_left, smul_eq_zero, sub_eq_zero] at hw
      exact hw.elim he0.ne' hzx
  · have hsig := hσiff _ hr
    have hc2 : 2 ≤ (σ {x, y}).card := (Finset.card_pair hxy) ▸ hσcard _ hr
    rcases (show (σ {x, y}).card = 2 ∨ (σ {x, y}).card = 3 by
      have := h.card_le _ (hσ _ hr); omega) with hs | hs
    · obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.1 hs
      refine le_trans ?_ (hcount x y hxy hr)
      refine (h.two_le u v huv (he ▸ hσ _ hr)).trans (Set.ncard_le_ncard ?_
        (hK.subset fun t ht => ht.1))
      rintro t ⟨ht, ht3, hu, hv⟩
      exact ⟨ht, ht3, (hsig t ht).2 (he ▸ by simp [Finset.insert_subset_iff, hu, hv])⟩
    · obtain ⟨p, hp, hpt⟩ := exists_listing hs
      have hrt := hσsub _ hr
      obtain ⟨k, hk⟩ := side x y hxy hr _ (hσ _ hr) p hp hpt hrt
      obtain ⟨k', hk'⟩ : ∃ k',
          baryDet K p ![p k, x, y] * baryDet K p ![p k', x, y] < 0 := by
        by_contra! hcon
        set m := ∑ v ∈ ({x, y} : Finset E), (({x, y} : Finset E).card : ℝ)⁻¹ • v
        have hmo := hcentre _ hr
        obtain ⟨u, hu, hmu⟩ := exists_face_mem_openFace K
          (hspace ▸ openFace_subset_space (K := R) hr hmo)
        have hus : u = σ {x, y} := le_antisymm
          (face_subset_of_mem hu (hσ _ hr) hmu (hrt (openFace_subset_convexHull _ hmo)))
          ((hsig u hu).1 (convexHull_subset_of_mem_openFace href hr hu hmo
            (openFace_subset_convexHull u hmu)))
        have hpos : ∀ i, 0 < bary K (p i) m := fun i => (bary_pos_iff hu hmu (p i)).2
          (hus ▸ hpt ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
        have hm0 : baryDet K p ![m, x, y] = 0 := by
          have hb : ∀ v, bary K v m = (bary K v x + bary K v y) / 2 := by
            intro v
            have hx := hrt (subset_convexHull ℝ _ (show x ∈ (({x, y} : Finset E) : Set E) by simp))
            have hy := hrt (subset_convexHull ℝ _ (show y ∈ (({x, y} : Finset E) : Set E) by simp))
            obtain ⟨x0, xz, x1, xe⟩ := bary_spec (hσ _ hr) hx
            obtain ⟨y0, yz, y1, ye⟩ := bary_spec (hσ _ hr) hy
            have h := bary_eq (K := K) (hσ _ hr)
              (w := fun v => (bary K v x + bary K v y) / 2)
              (fun v _ => by linarith [x0 v, y0 v])
              (by rw [← Finset.sum_div, Finset.sum_add_distrib, x1, y1]; norm_num) v
            have hm' : ∑ v ∈ σ {x, y}, ((bary K v x + bary K v y) / 2) • v = m := by
              simp only [m, Finset.sum_pair hxy, Finset.card_pair hxy, add_smul,
                Finset.sum_add_distrib, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, xe, ye]
              norm_num
            rw [hm'] at h
            rw [h]
            split_ifs with hv
            · rfl
            · rw [xz v hv, yz v hv]; norm_num
          simp [baryDet, Matrix.det_fin_three, hb]
          ring
        rw [baryDet_expand (hσ _ hr) hp hpt.symm] at hm0
        have h1 : 0 < ∑ i, bary K (p i) m * (baryDet K p ![p k, x, y] * baryDet K p ![p i, x, y]) :=
          Finset.sum_pos' (fun i _ => mul_nonneg (hpos i).le (hcon i))
            ⟨k, Finset.mem_univ k, mul_pos (hpos k) (mul_self_pos.2 hk)⟩
        simp_rw [mul_left_comm _ (baryDet K p ![p k, x, y]), ← Finset.mul_sum, hm0, mul_zero] at h1
        exact lt_irrefl _ h1
      obtain ⟨a, ⟨ha, -, hca⟩, -⟩ := exists_side_triangle hR hspace href (hσ _ hr) hp hpt.symm
        hxy hr hrt k (c := baryDet K p ![p k, x, y]) (mul_self_pos.2 hk)
      obtain ⟨b, ⟨hb, -, hcb⟩, -⟩ := exists_side_triangle hR hspace href (hσ _ hr) hp hpt.symm
        hxy hr hrt k' (c := -baryDet K p ![p k, x, y]) (by linarith)
      refine (Set.one_lt_ncard (hR.subset fun r h => h.1)).2 ⟨_, ⟨(mkface a x y ha).1,
        (mkface a x y ha).2, by simp, by simp⟩, _, ⟨(mkface b x y hb).1, (mkface b x y hb).2,
          by simp, by simp⟩, fun e => ?_⟩
      have hab : a ∈ ({b, x, y} : Finset E) := e ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab with rfl | rfl | rfl
      · linarith
      · exact ha.1.ne (show (0 : Fin 3) ≠ 1 by decide) rfl
      · exact ha.1.ne (show (0 : Fin 3) ≠ 2 by decide) rfl
  · exact nonempty_regionOrientation_of_carrier h hK hR hspace href σ hσ hσcard hσsub hσiff
      hcount

end HandleCalculus.Shadow
