/-
Tests of `TangleB.SingularStringLink` and `TangleB.SingularStringLink.IsResolution`: a strand with a
kink as a singular long knot, its unfoldings of both signs and its complete resolution; string
links as singular string links without double points; a tangential contact is no double point;
the number of double points; every singular string link has a complete resolution, and any two
complete resolutions consist of isotopic string links; a singular braid on two strings whose
double point joins the two strings, and the skein relation of the linking number: it grows by one
from the negative to the positive resolution of a double point of two different strings;
resolving one double point of a singular string link, of an unfolding and of a complete
resolution.
-/
import Canon.Tangle.SingularStringLink
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Tangle.KinkSingular
import Canon.Lemmas.Tangle.PassSingular
import Canon.Lemmas.Tangle.ResolutionIsotopy
import Canon.Lemmas.Tangle.StrandLinking

namespace TangleB

open Set

/-! ### The triple product -/

/-- The triple product in coordinates. -/
theorem tripleProduct_apply (a b c : ℝ × ℝ × ℝ) :
    tripleProduct a b c = a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
      a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1) := by
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one]
  simp
  ring

/-- The standard basis is positively oriented. -/
theorem tripleProduct_standard : tripleProduct (1, 0, 0) (0, 1, 0) (0, 0, 1) = 1 := by
  simp [tripleProduct_apply]

/-- Exchanging two vectors changes the sign of the triple product. -/
theorem tripleProduct_swap (a b c : ℝ × ℝ × ℝ) : tripleProduct b a c = -tripleProduct a b c := by
  simp only [tripleProduct_apply]
  ring

/-- The sign of a crossing does not depend on which branch is called the first: exchanging the
two velocities and reversing the vector between the branches leaves the triple product
unchanged. -/
theorem tripleProduct_swap_neg (a b c : ℝ × ℝ × ℝ) : tripleProduct b a (-c) = tripleProduct a b c := by
  simp only [tripleProduct_apply, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The standard positive crossing, seen from the side of negative `y` with `x` to the right and
`z` upwards: the upper branch runs to the upper right, the lower branch to the upper left, and the
vector from the lower to the upper branch points towards the viewer. -/
theorem tripleProduct_positive_crossing : 0 < tripleProduct (1, 0, 1) (-1, 0, 1) (0, -1, 0) := by
  simp [tripleProduct_apply]

/-- The standard negative crossing: the upper branch runs to the upper left and the lower branch
to the upper right. -/
theorem tripleProduct_negative_crossing : tripleProduct (-1, 0, 1) (1, 0, 1) (0, -1, 0) < 0 := by
  simp [tripleProduct_apply]

/-! ### A singular long knot -/

/-- A strand with a kink is a singular string link on one string with one double point, that is,
a singular long knot: a nodal cubic in the plane `y = 0` that runs from `(3/4, 0, h)` to
`(3/4, 0, 0)` and crosses itself once, at the point `(1/2, 0, h/2)`, for the parameters `1/4` and
`3/4`. -/
theorem exists_singularStringLink_kink (h : ℝ) (hh : 0 < h) :
    ∃ K : SingularStringLink ![3 / 4] 1, K.height = h ∧
      (∀ t, K.strand 0 t = (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12, 0,
        h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1)))) ∧
      K.branch 0 true = (0, 1 / 4) ∧ K.branch 0 false = (0, 3 / 4) :=
  ⟨kinkSingular h hh, rfl, fun _ => rfl, kinkBranch_true (0 : Fin 1), kinkBranch_false (0 : Fin 1)⟩

/-! ### String links are the singular string links without double points -/

/-- The strings of a singular string link without double points are the arcs of a string link
over the same points, in a box of the same height. -/
theorem SingularStringLink.exists_isStringLink {n : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p 0) :
    ∃ T : TangleB n 0, T.IsStringLink p ∧ T.height = K.height ∧ ∀ i, T.arc i = K.strand i := by
  refine ⟨ofStrands 1 K.height one_pos K.height_pos K.strand K.strand_contDiff
    K.strand_deriv_ne_zero ?_ K.strand_mem_openBox ?_ ?_, ⟨rfl, fun i => ?_⟩, rfl, fun i => rfl⟩
  · intro i i' t ht t' ht' heq
    rcases (K.strand_eq_iff (i, t) (i', t') ht ht').mp heq with h | ⟨j, -⟩
    · exact Prod.mk.inj h
    · exact j.elim0
  · intro i
    rw [K.strand_zero]
    exact ⟨(K.point_mem i).1, (K.point_mem i).2, rfl, Or.inr rfl⟩
  · intro i
    rw [K.strand_one]
    exact ⟨(K.point_mem i).1, (K.point_mem i).2, rfl, Or.inl rfl⟩
  · exact ⟨K.strand_zero i, K.strand_one i⟩

/-- Every string link is a singular string link without double points. -/
theorem IsStringLink.exists_singularStringLink {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) :
    ∃ K : SingularStringLink p 0, K.height = T.height ∧ ∀ i, K.strand i = T.arc i := by
  exact ⟨hT.toSingular, rfl, fun _ => rfl⟩

/-! ### Double points -/

/-- The two preimages of a double point are distinct parameter points. -/
theorem SingularStringLink.branch_true_ne_false {n k : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p k) (j : Fin k) : K.branch j true ≠ K.branch j false := fun h => by
  simpa using (K.branch_injective j true j false h).2

/-- The two preimages of a double point have the same image. -/
theorem SingularStringLink.strand_branch {n k : ℕ} {p : Fin n → ℝ} (K : SingularStringLink p k)
    (j : Fin k) : K.strand (K.branch j true).1 (K.branch j true).2 =
      K.strand (K.branch j false).1 (K.branch j false).2 :=
  (K.strand_eq_iff _ _ (Ioo_subset_Icc_self (K.branch_mem j true))
    (Ioo_subset_Icc_self (K.branch_mem j false))).mpr (Or.inr ⟨j, true, rfl, rfl⟩)

/-- A double point has exactly two preimages, its two branches: no triple points. -/
theorem SingularStringLink.preimage_doublePoint {n k : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p k) (j : Fin k) :
    {q : Fin n × ℝ | q.2 ∈ Icc (0 : ℝ) 1 ∧
      K.strand q.1 q.2 = K.strand (K.branch j true).1 (K.branch j true).2} =
      {K.branch j true, K.branch j false} := by
  have h1 := Ioo_subset_Icc_self (K.branch_mem j true)
  have h2 := Ioo_subset_Icc_self (K.branch_mem j false)
  ext q
  rw [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hq, heq⟩
    rcases (K.strand_eq_iff q (K.branch j true) hq h1).mp heq with h | ⟨j', b, hb, hb'⟩
    · exact Or.inl h
    · obtain ⟨rfl, hbb⟩ := K.branch_injective _ _ _ _ hb'
      have : b = false := by simpa using hbb.symm
      exact Or.inr (this ▸ hb)
  · rintro (rfl | rfl)
    · exact ⟨h1, rfl⟩
    · exact ⟨h2, (K.strand_eq_iff _ _ h2 h1).mpr (Or.inr ⟨j, false, rfl, rfl⟩)⟩

/-- Distinct labels name distinct double points. -/
theorem SingularStringLink.doublePoint_injective {n k : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p k) :
    Function.Injective fun j : Fin k => K.strand (K.branch j true).1 (K.branch j true).2 := by
  intro j j' h
  rcases (K.strand_eq_iff _ _ (Ioo_subset_Icc_self (K.branch_mem j true))
    (Ioo_subset_Icc_self (K.branch_mem j' true))).mp h with h' | ⟨j'', b, h1, h2⟩
  · exact (K.branch_injective _ _ _ _ h').1
  · have e1 := (K.branch_injective _ _ _ _ h1).2
    have e2 := (K.branch_injective _ _ _ _ h2).2
    subst e1
    simp at e2

/-- The double points lie in the open box. -/
theorem SingularStringLink.doublePoint_mem_openBox {n k : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p k) (j : Fin k) (b : Bool) :
    K.strand (K.branch j b).1 (K.branch j b).2 ∈ TangleB.openBox 1 K.height :=
  K.strand_mem_openBox _ _ (K.branch_mem j b)

/-- The points under a singular string link are distinct. -/
theorem SingularStringLink.injective {n k : ℕ} {p : Fin n → ℝ} (K : SingularStringLink p k) :
    Function.Injective p := by
  intro i i' h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have heq : K.strand i 0 = K.strand i' 0 := by rw [K.strand_zero, K.strand_zero, h]
  rcases (K.strand_eq_iff (i, 0) (i', 0) h0 h0).mp heq with h' | ⟨j, b, hb, -⟩
  · exact (Prod.mk.inj h').1
  · have hmem := (K.branch_mem j b).1
    rw [← hb] at hmem
    exact absurd hmem (lt_irrefl _)

/-- The number `k` is the number of double points: exactly `k` points of the box are the image of
more than one parameter point. -/
theorem SingularStringLink.ncard_doublePoints {n k : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p k) :
    {x : ℝ × ℝ × ℝ | ∃ q q' : Fin n × ℝ, q.2 ∈ Icc (0 : ℝ) 1 ∧ q'.2 ∈ Icc (0 : ℝ) 1 ∧ q ≠ q' ∧
      K.strand q.1 q.2 = x ∧ K.strand q'.1 q'.2 = x}.ncard = k := by
  have hset : {x : ℝ × ℝ × ℝ | ∃ q q' : Fin n × ℝ, q.2 ∈ Icc (0 : ℝ) 1 ∧ q'.2 ∈ Icc (0 : ℝ) 1 ∧
      q ≠ q' ∧ K.strand q.1 q.2 = x ∧ K.strand q'.1 q'.2 = x} =
      (fun j : Fin k => K.strand (K.branch j true).1 (K.branch j true).2) '' univ := by
    ext x
    constructor
    · rintro ⟨q, q', hq, hq', hne, rfl, hx⟩
      rcases (K.strand_eq_iff q q' hq hq').mp hx.symm with h | ⟨j, b, rfl, -⟩
      · exact absurd h hne
      · refine ⟨j, mem_univ _, ?_⟩
        cases b
        · exact K.strand_branch j
        · rfl
    · rintro ⟨j, -, rfl⟩
      exact ⟨K.branch j true, K.branch j false, Ioo_subset_Icc_self (K.branch_mem j true),
        Ioo_subset_Icc_self (K.branch_mem j false), K.branch_true_ne_false j, rfl,
        (K.strand_branch j).symm⟩
  have hinj := K.doublePoint_injective
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- A singular string link whose strings are the arcs of a tangle has no double points. -/
theorem SingularStringLink.eq_zero_of_arc {n k : ℕ} {p : Fin n → ℝ} (K : SingularStringLink p k)
    (T : TangleB n 0) (hK : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, K.strand i t = T.arc i t) : k = 0 := by
  by_contra hk
  let j : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have h1 := Ioo_subset_Icc_self (K.branch_mem j true)
  have h2 := Ioo_subset_Icc_self (K.branch_mem j false)
  have heq := K.strand_branch j
  rw [hK _ _ h1, hK _ _ h2] at heq
  have := T.arc_injective _ _ _ h1 _ h2 heq
  exact K.branch_true_ne_false j (Prod.ext this.1 this.2)

/-- Two strands that touch tangentially are not the strings of a singular string link, however
many double points are allowed: a double point is a transversal crossing. Here the first strand
is the vertical segment over the point `1/2` and the second one is the parabola
`x = 1/2 + (2 t - 1) ^ 2 / 4` in the plane `y = 0`, which touches it at mid-height. -/
theorem not_singularStringLink_tangent (h : ℝ) (k : ℕ)
    (K : SingularStringLink ![1 / 2, 3 / 4] k) :
    ¬ ((∀ t, K.strand 0 t = (1 / 2 + 0 * (2 * t - 1) ^ 2, 0, h * (1 - t))) ∧
      ∀ t, K.strand 1 t = (1 / 2 + 1 / 4 * (2 * t - 1) ^ 2, 0, h * (1 - t))) := by
  rintro ⟨h0, h1⟩
  have h0 : K.strand 0 = bowStrand (1 / 2) 0 h := funext h0
  have h1 : K.strand 1 = bowStrand (1 / 2) (1 / 4) h := funext h1
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heq : K.strand 0 (1 / 2) = K.strand 1 (1 / 2) := by
    rw [h0, h1]
    simp [bowStrand]
  have hd : deriv (K.strand 0) (1 / 2) = deriv (K.strand 1) (1 / 2) := by
    rw [h0, h1, deriv_bowStrand, deriv_bowStrand]
    simp
  rcases (K.strand_eq_iff (0, 1 / 2) (1, 1 / 2) hmem hmem).mp heq with h' | ⟨j, b, hb, hb'⟩
  · simp at h'
  · have htr := K.transversal j
    have hd' : deriv (K.strand (K.branch j true).1) (K.branch j true).2 =
        deriv (K.strand (K.branch j false).1) (K.branch j false).2 := by
      cases b
      · rw [← hb, show K.branch j true = (1, 1 / 2) from hb'.symm]
        exact hd.symm
      · rw [← hb, show K.branch j false = (1, 1 / 2) from hb'.symm]
        exact hd
    rw [hd'] at htr
    exact absurd (htr.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

open scoped ContDiff in
/-- A strand that is only once continuously differentiable is not a string of a singular string
link: the strings are smooth. -/
theorem not_singularStringLink_class_C1 (k : ℕ) (K : SingularStringLink ![1 / 2] k) :
    K.strand 0 ≠ (fun t : ℝ =>
      ((1 / 2 + ((t - 1 / 2) * |t - 1 / 2| - (t - 1 / 2) / 2), 0, 1 - t) : ℝ × ℝ × ℝ)) := by
  intro e
  have h1 : ContDiff ℝ ∞ fun x : ℝ =>
      ((K.strand 0 (x + 1 / 2)).1 - 1 / 2) + x / 2 :=
    (((contDiff_fst.comp (K.strand_contDiff 0)).comp (contDiff_id.add contDiff_const)).sub
      contDiff_const).add (contDiff_id.div_const 2)
  refine Real.not_contDiff_two_mul_abs ?_
  have h2 : ContDiff ℝ 2 fun x : ℝ => ((K.strand 0 (x + 1 / 2)).1 - 1 / 2) + x / 2 :=
    h1.of_le (WithTop.coe_le_coe.2 le_top)
  convert h2 using 1
  funext x
  simp [e]

/-! ### Unfoldings and complete resolutions -/

/-- The family that pushes the branch of the strand with a kink through the parameter `1/4`
towards negative `y`, and the branch through `3/4` towards positive `y`, for positive values of
the family parameter, unfolds the strand with a kink: the crossing so created is positive. -/
theorem isUnfolding_kink (h : ℝ) (hh : 0 < h) (K : SingularStringLink ![3 / 4] 1)
    (hK : K.height = h)
    (hs : ∀ t, K.strand 0 t = (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12, 0,
      h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1))))
    (h1 : K.branch 0 true = (0, 1 / 4)) (h2 : K.branch 0 false = (0, 3 / 4)) :
    K.IsUnfolding fun u _ t => (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12,
      1 / 8 * (u 0 / (1 + u 0 ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)),
      h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1))) := by
  exact K.isUnfolding_kinkUnfold hh hK hs h1 h2

/-- The family that pushes the branch through the parameter `1/4` towards positive `y` instead
does not unfold the strand with a kink: for positive values of the family parameter it creates
the negative crossing. -/
theorem not_isUnfolding_kink_neg (h : ℝ) (hh : 0 < h) (K : SingularStringLink ![3 / 4] 1)
    (h1 : K.branch 0 true = (0, 1 / 4)) (h2 : K.branch 0 false = (0, 3 / 4)) :
    ¬ K.IsUnfolding fun u _ t => (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12,
      -(1 / 8) * (u 0 / (1 + u 0 ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)),
      h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1))) := by
  intro hF
  have hF' : K.IsUnfolding fun u _ t => kinkUnfold h (-(1 / 8)) (u 0) t := hF
  obtain ⟨-, -, -, -, -, -, hsign⟩ := hF'
  have := hsign 0 0 rfl
  simp only [h1, h2, Function.update_self, Pi.zero_apply] at this
  rw [tripleProduct, det_kinkUnfold h (-(1 / 8)) _ _ _ rfl rfl rfl] at this
  nlinarith

/-- The strand with a kink has a complete resolution: the two string links obtained by pushing
the branch through the parameter `1/4` to the side `y < 0` and the branch through `3/4` to the
side `y > 0`, for the index true, and the other way, for the index false. The plane diagram of
each of them has one crossing, over the point `(1/2, h/2)`, and this crossing is positive, in the
sense of `TangleB.IsPositiveCrossing`, exactly for the index true. -/
theorem exists_isResolution_kink (h : ℝ) (hh : 0 < h) :
    ∃ (K : SingularStringLink ![3 / 4] 1) (T : (Fin 1 → Bool) → TangleB 1 0),
      K.height = h ∧
      (∀ t, K.strand 0 t = (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12, 0,
        h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1)))) ∧
      K.branch 0 true = (0, 1 / 4) ∧ K.branch 0 false = (0, 3 / 4) ∧ K.IsResolution T ∧
      (∀ ε, (T ε).crossings = {(1 / 2, h / 2)} ∧
        ((T ε).IsPositiveCrossing (1 / 2, h / 2) ↔ ε 0 = true)) ∧
      ∀ ε t, (T ε).arc 0 t = (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12,
        (if ε 0 then 1 else -1) * (1 / 16) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)),
        h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1))) := by
  refine ⟨kinkSingular h hh, kinkResolutions h hh, rfl, fun _ => rfl,
    kinkBranch_true (0 : Fin 1), kinkBranch_false (0 : Fin 1), isResolution_kinkSingular h hh,
    fun ε => ⟨crossings_kinkResolutions h hh ε, isPositiveCrossing_kinkResolutions h hh ε⟩,
    fun ε t => ?_⟩
  rw [kinkResolutions_arc]
  simp only [kinkUnfold]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show 1 / 8 * ((if ε 0 = true then (1 : ℝ) else -1) /
      (1 + (if ε 0 = true then (1 : ℝ) else -1) ^ 2)) *
    ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)) = _
  cases ε 0 <;> norm_num

/-- Each member of a complete resolution is a string link over the points of the singular string
link, in a box of the same height. -/
theorem SingularStringLink.IsResolution.isStringLink {n k : ℕ} {p : Fin n → ℝ}
    {K : SingularStringLink p k} {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T)
    (ε : Fin k → Bool) : (T ε).IsStringLink p ∧ (T ε).height = K.height := by
  obtain ⟨F, -, hF⟩ := hT
  exact ⟨(hF ε).1, (hF ε).2.1⟩

/-- Without double points, a complete resolution is a string link with the same strings. -/
theorem SingularStringLink.isResolution_iff_of_zero {n : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p 0) (T : (Fin 0 → Bool) → TangleB n 0) :
    K.IsResolution T ↔ ∀ ε, (T ε).IsStringLink p ∧ (T ε).height = K.height ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T ε).arc i t = K.strand i t := by
  constructor
  · rintro ⟨F, ⟨-, hF0, -⟩, hF⟩ ε
    refine ⟨(hF ε).1, (hF ε).2.1, fun i t ht => ?_⟩
    rw [(hF ε).2.2 i t ht, Subsingleton.elim (fun j : Fin 0 => if ε j then (1 : ℝ) else -1) 0]
    exact hF0 i t ht
  · exact K.isResolution_of_zero T

/-! ### Every singular string link has a complete resolution -/

/-- Every singular string link, with any number of strings and of double points, has a complete
resolution. -/
theorem SingularStringLink.exists_complete_resolution {n k : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p k) : ∃ T : (Fin k → Bool) → TangleB n 0, K.IsResolution T :=
  K.exists_isResolution

/-- Every singular string link has an unfolding, and the members of any unfolding at the corners
`u j = ± 1` are the strings of a complete resolution. -/
theorem SingularStringLink.exists_unfolding_and_corners {n k : ℕ} {p : Fin n → ℝ}
    (K : SingularStringLink p k) :
    (∃ F, K.IsUnfolding F) ∧ ∀ F, K.IsUnfolding F → ∃ T : (Fin k → Bool) → TangleB n 0,
      K.IsResolution T ∧ ∀ ε i, (T ε).arc i = F (fun j => if ε j then 1 else -1) i :=
  ⟨K.exists_isUnfolding, fun _ hF => hF.exists_isResolution⟩

/-- The members of an unfolding at the parameters without vanishing coordinate are string links
over the points of the singular string link, in a box of the same height. -/
theorem SingularStringLink.IsUnfolding.exists_isStringLink {n k : ℕ} {p : Fin n → ℝ}
    {K : SingularStringLink p k} {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ}
    (hF : K.IsUnfolding F) {u : Fin k → ℝ} (hu : ∀ j, u j ≠ 0) :
    ∃ L : TangleB n 0, L.IsStringLink p ∧ L.height = K.height ∧ ∀ i, L.arc i = F u i :=
  hF.exists_stringLink hu

/-! ### The complete resolution is unique up to isotopy -/

/-- Any two complete resolutions of a singular string link consist of isotopic string links: up
to isotopy with fixed end points, the string link obtained by replacing every double point by a
crossing of the prescribed sign does not depend on the unfolding used. -/
theorem SingularStringLink.IsResolution.unique {n k : ℕ} {p : Fin n → ℝ}
    {K : SingularStringLink p k} {T T' : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T)
    (hT' : K.IsResolution T') (ε : Fin k → Bool) : (T ε).FixedEndIsotopic (T' ε) :=
  hT.fixedEndIsotopic hT' ε

/-- Every member of an unfolding of `K` at a parameter with the signs `ε` is isotopic to the
member `T ε` of any complete resolution of `K`: neither the unfolding nor the corner `u j = ± 1`
used for a complete resolution matters. -/
theorem SingularStringLink.IsResolution.fixedEndIsotopic_of_isUnfolding {n k : ℕ}
    {p : Fin n → ℝ} {K : SingularStringLink p k} {T : (Fin k → Bool) → TangleB n 0}
    (hT : K.IsResolution T) {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F)
    (ε : Fin k → Bool) {u : Fin k → ℝ} (hu : ∀ j, if ε j then 0 < u j else u j < 0)
    {L : TangleB n 0} (hL : L.IsStringLink p) (hh : L.height = K.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t = F u i t) : (T ε).FixedEndIsotopic L := by
  obtain ⟨T', hT', harc'⟩ := hF.exists_isResolution
  have hiso := hT.fixedEndIsotopic hT' ε
  obtain ⟨F', -, h'⟩ := hT'
  refine hiso.trans (hF.fixedEndIsotopic (fun j => ?_) (h' ε).1.1 (h' ε).2.1
    (fun i t _ => by rw [harc' ε i]) hL.1 hh harc)
  have h := hu j
  by_cases hε : ε j
  · simpa [hε] using h
  · simpa [hε] using h

/-! ### A double point between two strings, and the linking number -/

/-- A singular braid on two strings with one double point: the first string is vertical, the
second one winds once around the axis over `1/2` and passes through the first one at mid-height.
The double point joins the two strings, and pushing the winding string to either side of the
vertical one gives a complete resolution. -/
theorem exists_isResolution_pass (h : ℝ) (hh : 0 < h) :
    ∃ (K : SingularStringLink ![1 / 4, 3 / 4] 1) (T : (Fin 1 → Bool) → TangleB 2 0),
      K.height = h ∧ (∀ t, K.strand 0 t = (1 / 4, 0, h * (1 - t))) ∧
      (∀ t, K.strand 1 t = (1 / 2 + Real.cos (2 * Real.pi * t) / 4,
        Real.sin (2 * Real.pi * t) / 4, h * (1 - t))) ∧
      K.branch 0 true = (1, 1 / 2) ∧ K.branch 0 false = (0, 1 / 2) ∧ K.IsResolution T ∧
      ∀ ε t, (T ε).arc 0 t = (1 / 4, 0, h * (1 - t)) ∧
        (T ε).arc 1 t = (1 / 2 + Real.cos (2 * Real.pi * t) / 4 +
          (if ε 0 then 1 else -1) / 16 * Real.sin (Real.pi * t) ^ 2,
          Real.sin (2 * Real.pi * t) / 4, h * (1 - t)) := by
  refine ⟨passSingular h hh, passResolutions h hh, rfl, fun t => ?_, fun t => ?_, rfl, rfl,
    isResolution_passSingular h hh, fun ε t => ⟨?_, ?_⟩⟩
  · show bowStrand (1 / 4) 0 h t = _
    simp [bowStrand]
  · show passUnfold h 0 t = _
    simp [passUnfold]
  · show bowStrand (1 / 4) 0 h t = _
    simp [bowStrand]
  · show passUnfold h (if ε 0 then 1 else -1) t = _
    cases ε 0 <;> norm_num [passUnfold]

/-- **The skein relation of the linking number.** For two different strings `i` and `j` there is
a real-valued function on string links over `p`, invariant under isotopy with fixed end points
(the linking number of the two strings), such that in every complete resolution `T` of every
singular string link the value at a sequence whose `m`-th sign is positive exceeds the value at
the same sequence with the `m`-th sign negative by `1` if the `m`-th double point joins the
strings `i` and `j`, and equals it otherwise. -/
theorem SingularStringLink.exists_linking_skein {n : ℕ} (p : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    ∃ v : TangleB n 0 → ℝ,
      (∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.FixedEndIsotopic L' →
        v L = v L') ∧
      ∀ (k : ℕ) (K : SingularStringLink p k) (T : (Fin k → Bool) → TangleB n 0),
        K.IsResolution T → ∀ (m : Fin k) (ε : Fin k → Bool),
          v (T (Function.update ε m true)) - v (T (Function.update ε m false)) =
            if ((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
              ((K.branch m true).1 = j ∧ (K.branch m false).1 = i) then 1 else 0 := by
  have hpi : (8 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun T => T.strandLinking i j / (8 * Real.pi), fun L L' hL hL' h => ?_,
    fun k K T hT m ε => ?_⟩
  · show L.strandLinking i j / _ = L'.strandLinking i j / _
    rw [hL.strandLinking_eq_of_fixedEndIsotopic hL' h hij]
  · obtain ⟨F, hF, hTF⟩ := hT
    have hval : ∀ ε, (T ε).strandLinking i j =
        Curve.strandLinking (F (fun m' => if ε m' then 1 else -1) i)
          (F (fun m' => if ε m' then 1 else -1) j) :=
      fun ε => Curve.strandLinking_congr ((hTF ε).2.2 i) ((hTF ε).2.2 j)
    have hc : ∀ b : Bool, (fun m' => if Function.update ε m b m' then (1 : ℝ) else -1) =
        Function.update (fun m' => if ε m' then (1 : ℝ) else -1) m (if b then 1 else -1) := by
      intro b
      funext m'
      by_cases hm : m' = m
      · subst hm
        simp
      · simp [Function.update_of_ne hm]
    have key := hF.strandLinking_update_sub hij m (fun m' => if ε m' then (1 : ℝ) else -1)
      (fun m' _ => by split_ifs <;> norm_num)
    show (T _).strandLinking i j / _ - (T _).strandLinking i j / _ = _
    rw [hval, hval, hc true, hc false, ← sub_div]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [key]
    split_ifs
    · exact div_self hpi
    · exact zero_div _

/-! ### Resolving one double point -/

/-- Three vectors whose triple product is not zero: the first two are linearly independent. So
at a wall of an unfolding the two branches cross transversally. -/
theorem linearIndependent_of_tripleProduct_ne_zero {a b c : ℝ × ℝ × ℝ}
    (h : tripleProduct a b c ≠ 0) : LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 : s * a.1 + t * b.1 = 0 := by simpa using congrArg Prod.fst hst
  have e2 : s * a.2.1 + t * b.2.1 = 0 := by simpa using congrArg (fun x => x.2.1) hst
  have e3 : s * a.2.2 + t * b.2.2 = 0 := by simpa using congrArg (fun x => x.2.2) hst
  have hs : s * tripleProduct a b c = 0 := by
    rw [tripleProduct_apply]
    linear_combination (b.2.1 * c.2.2 - b.2.2 * c.2.1) * e1 - (b.1 * c.2.2 - b.2.2 * c.1) * e2 +
      (b.1 * c.2.1 - b.2.1 * c.1) * e3
  have ht : t * tripleProduct a b c = 0 := by
    rw [tripleProduct_apply]
    linear_combination -(a.2.1 * c.2.2 - a.2.2 * c.2.1) * e1 + (a.1 * c.2.2 - a.2.2 * c.1) * e2 -
      (a.1 * c.2.1 - a.2.1 * c.1) * e3
  exact ⟨(mul_eq_zero.mp hs).resolve_right h, (mul_eq_zero.mp ht).resolve_right h⟩

/-- Resolving the last double point. Let the family `F` unfold a singular string link `K` with
`k + 1` double points, and fix the last parameter of the family at a value `s ≠ 0`. Then the
curves `F (0, …, 0, s)` form a singular string link with `k` double points, namely the first `k`
double points of `K` at the same parameters, and the family `u ↦ F (u, s)` unfolds it. For
`s > 0` the last double point of `K` has become a positive crossing, for `s < 0` a negative
one. -/
theorem SingularStringLink.IsUnfolding.exists_face {n k : ℕ} {p : Fin n → ℝ}
    {K : SingularStringLink p (k + 1)} {F : (Fin (k + 1) → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ}
    (hF : K.IsUnfolding F) (s : ℝ) (hs : s ≠ 0) :
    ∃ K' : SingularStringLink p k, K'.height = K.height ∧
      (∀ i t, K'.strand i t = F (Fin.snoc (0 : Fin k → ℝ) s) i t) ∧
      (∀ j b, K'.branch j b = K.branch j.castSucc b) ∧
      K'.IsUnfolding fun u => F (Fin.snoc u s) := by
  obtain ⟨hsm, hF0, hder, hends, hbox, hcoin, hsign⟩ := hF
  have hsnoc : ContDiff ℝ (⊤ : ℕ∞) fun u : Fin k → ℝ => (Fin.snoc u s : Fin (k + 1) → ℝ) := by
    refine contDiff_pi.2 fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
      exact contDiff_const
    · simp only [Fin.snoc_castSucc]
      exact contDiff_apply ℝ ℝ j
  have hz : ∀ (u : Fin k → ℝ) (j : Fin (k + 1)),
      (Fin.snoc u s : Fin (k + 1) → ℝ) j = 0 ↔ ∃ j' : Fin k, j = j'.castSucc ∧ u j' = 0 := by
    intro u j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.snoc_last]
      refine ⟨fun h0 => absurd h0 hs, ?_⟩
      rintro ⟨j', hj', -⟩
      exact absurd hj' (Fin.castSucc_lt_last j').ne'
    · simp only [Fin.snoc_castSucc]
      refine ⟨fun h0 => ⟨j', rfl, h0⟩, ?_⟩
      rintro ⟨j'', hj'', h0⟩
      rwa [Fin.castSucc_injective _ hj'']
  have hcoin' : ∀ (u : Fin k → ℝ) (q q' : Fin n × ℝ), q.2 ∈ Icc (0 : ℝ) 1 →
      q'.2 ∈ Icc (0 : ℝ) 1 → (F (Fin.snoc u s) q.1 q.2 = F (Fin.snoc u s) q'.1 q'.2 ↔
        q = q' ∨ ∃ j b, u j = 0 ∧ q = K.branch j.castSucc b ∧ q' = K.branch j.castSucc !b) := by
    intro u q q' hq hq'
    rw [hcoin _ q q' hq hq']
    constructor
    · rintro (h | ⟨j, b, hu, e1, e2⟩)
      · exact Or.inl h
      · obtain ⟨j', rfl, hu'⟩ := (hz u j).1 hu
        exact Or.inr ⟨j', b, hu', e1, e2⟩
    · rintro (h | ⟨j, b, hu, e1, e2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j.castSucc, b, (hz u _).2 ⟨j, rfl, hu⟩, e1, e2⟩
  refine ⟨{ height := K.height
            strand := fun i t => F (Fin.snoc (0 : Fin k → ℝ) s) i t
            branch := fun j b => K.branch j.castSucc b
            height_pos := K.height_pos
            strand_zero := fun i => (hends _ i).1
            strand_one := fun i => (hends _ i).2
            point_mem := K.point_mem
            strand_contDiff := fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id)
            strand_deriv_ne_zero := fun i t ht => hder _ i t ht
            strand_mem_openBox := fun i t ht => hbox _ i t ht
            branch_mem := fun j b => K.branch_mem _ b
            strand_eq_iff := fun q q' hq hq' => by
              rw [hcoin' 0 q q' hq hq']
              simp
            branch_injective := fun j b j' b' h =>
              ⟨Fin.castSucc_injective _ (K.branch_injective _ _ _ _ h).1,
                (K.branch_injective _ _ _ _ h).2⟩
            transversal := fun j => linearIndependent_of_tripleProduct_ne_zero
              (hsign _ j.castSucc ((hz 0 _).2 ⟨j, rfl, rfl⟩)).ne' },
    rfl, fun i t => rfl, fun j b => rfl, ?_⟩
  refine ⟨fun i => ?_, fun i t _ => rfl, fun u i t ht => hder _ i t ht, fun u i => hends _ i,
    fun u i t ht => hbox _ i t ht, hcoin', fun u j hu => ?_⟩
  · exact (hsm i).comp ((hsnoc.comp contDiff_fst).prodMk contDiff_snd)
  · have := hsign (Fin.snoc u s) j.castSucc ((hz u _).2 ⟨j, rfl, hu⟩)
    simp only [Fin.snoc_update]
    exact this

/-- The two halves of a complete resolution. If `T` is a complete resolution of a singular
string link `K` with `k + 1` double points, then the string links `T (ε, true)` form a complete
resolution of a singular string link with `k` double points, and so do the string links
`T (ε, false)`; the double points of both are the first `k` double points of `K`, at the same
parameters. These are `K` with its last double point replaced by a positive and by a negative
crossing. -/
theorem SingularStringLink.IsResolution.exists_faces {n k : ℕ} {p : Fin n → ℝ}
    {K : SingularStringLink p (k + 1)} {T : (Fin (k + 1) → Bool) → TangleB n 0}
    (hT : K.IsResolution T) :
    ∃ K₁ K₂ : SingularStringLink p k, K₁.height = K.height ∧ K₂.height = K.height ∧
      (∀ j b, K₁.branch j b = K.branch j.castSucc b) ∧
      (∀ j b, K₂.branch j b = K.branch j.castSucc b) ∧
      K₁.IsResolution (fun ε => T (Fin.snoc ε true)) ∧
      K₂.IsResolution fun ε => T (Fin.snoc ε false) := by
  have hcorner : ∀ (ε : Fin k → Bool) (b : Bool),
      (fun j : Fin (k + 1) => if (Fin.snoc ε b : Fin (k + 1) → Bool) j then (1 : ℝ) else -1) =
        Fin.snoc (fun j => if ε j then (1 : ℝ) else -1) (if b then 1 else -1) := by
    intro ε b
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  obtain ⟨F, hF, hTF⟩ := hT
  obtain ⟨K₁, h1, -, hb1, hU1⟩ := hF.exists_face 1 one_ne_zero
  obtain ⟨K₂, h2, -, hb2, hU2⟩ := hF.exists_face (-1) (by norm_num)
  refine ⟨K₁, K₂, h1, h2, hb1, hb2, ⟨_, hU1, fun ε => ⟨(hTF _).1, (hTF _).2.1.trans h1.symm,
    fun i t ht => ?_⟩⟩, ⟨_, hU2, fun ε => ⟨(hTF _).1, (hTF _).2.1.trans h2.symm,
    fun i t ht => ?_⟩⟩⟩
  · rw [(hTF _).2.2 i t ht, hcorner]
    simp
  · rw [(hTF _).2.2 i t ht, hcorner]
    simp

end TangleB
