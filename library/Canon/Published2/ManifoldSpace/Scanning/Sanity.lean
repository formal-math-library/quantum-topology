import Canon.Lemmas.Links2.ManifoldSpace.Origin
import Canon.Published2.ManifoldSpace.Scanning

/-!
# Tests for the scanning map

The loop of a point of `ℝ^m` passes each point of `ℝ^m` exactly once, and in the positive direction.
At the centre of the cube the manifold is in its place. One can scan along some axes first and along
others after that. The line, which is not bounded, cannot be scanned.
-/

namespace Published2.ManifoldSpace.ScanningSanity

open CategoryTheory Opposite Set HigherBord
open scoped ContDiff unitInterval

universe u

variable {N k m : ℕ}

/-- Positions increase. -/
theorem strictMonoOn_position : StrictMonoOn position (Ioo 0 1) := by
  intro s hs t ht hst
  rw [position, position, div_lt_div_iff₀ (mul_pos hs.1 (sub_pos.2 hs.2))
    (mul_pos ht.1 (sub_pos.2 ht.2)), ← sub_pos]
  have h : (2 * t - 1) * (s * (1 - s)) - (2 * s - 1) * (t * (1 - t)) =
      (t - s) * ((1 - s) * (1 - t) + s * t) := by ring
  rw [h]
  exact mul_pos (sub_pos.2 hst) (add_pos (mul_pos (sub_pos.2 hs.2) (sub_pos.2 ht.2))
    (mul_pos hs.1 ht.1))

/-- Every point of the line is a position. -/
theorem exists_position_eq (x : ℝ) : ∃ s ∈ Ioo (0 : ℝ) 1, position s = x := by
  have hr : √(x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ √(x ^ 2 + 4) := Real.sqrt_nonneg _
  have hx : |x| < √(x ^ 2 + 4) + 2 := abs_lt_of_sq_lt_sq (by nlinarith) (by positivity)
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  set r := √(x ^ 2 + 4)
  have h2 : 0 < r + 2 := by positivity
  have hs : x / (r + 2) < 1 := (div_lt_one h2).2 hx2
  have hs' : -1 < x / (r + 2) := by
    rw [lt_div_iff₀ h2]
    linarith
  refine ⟨1 / 2 + x / (r + 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have h3 : (1 / 2 + x / (r + 2) / 2) * (1 - (1 / 2 + x / (r + 2) / 2)) = 1 / (r + 2) := by
    field_simp
    nlinarith
  rw [position, h3]
  field_simp
  ring

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ∞} {d : ℕ} {P : TopCat.{0}ᵒᵖ}

section Point

variable {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin m))}
  {W : (confined n 0 0 ξ).toFunctor.obj P} {p : P.unop} {y : Y}

theorem scanning_eq_iff (hW : W.1.member p = {(0, y)}) {t : Fin m → I}
    {x : EuclideanSpace ℝ (Fin m)} :
    ((scanning n 0 (Nat.zero_add m).le ξ).app P W).family.1.member (p, t) = {(x, y)} ↔
      ∀ i, (t i : ℝ) ∈ Ioo 0 1 ∧ position (t i) = x i := by
  have hx : displacement (Nat.zero_add m).le t = x ↔ ∀ i, position (t i) = x i := by
    rw [← (EuclideanSpace.equiv (Fin m) ℝ).injective.eq_iff, funext_iff]
    refine forall_congr' fun i => ?_
    have h := displacement_apply_axis (Nat.zero_add m).le t i
    rw [show Fin.castLE (Nat.zero_add m).le (Fin.natAdd 0 i) = i from Fin.ext (by simp)] at h
    exact Eq.congr_left h
  show scanned _ (W.1.member p) t = _ ↔ _
  rw [hW]
  constructor
  · intro h
    have h1 : (x, y) ∈ scanned (Nat.zero_add m).le {(0, y)} t := h ▸ rfl
    have h2 : x - displacement (Nat.zero_add m).le t = 0 := congrArg Prod.fst h1.2
    exact fun i => ⟨⟨lt_of_le_of_ne (t i).2.1 fun h => h1.1 ⟨i, .inl (Subtype.ext h.symm)⟩,
      lt_of_le_of_ne (t i).2.2 fun h => h1.1 ⟨i, .inr (Subtype.ext h)⟩⟩,
      hx.1 (sub_eq_zero.1 h2).symm i⟩
  · intro h
    have h1 : t ∉ Cube.boundary (Fin m) := by
      rintro ⟨i, hi | hi⟩ <;> simpa [hi] using (h i).1
    have h2 := hx.2 fun i => (h i).2
    ext ⟨x', y'⟩
    show t ∉ _ ∧ (x' - displacement _ t, y') ∈ ({(0, y)} : Set _) ↔ _
    simp [h1, h2, sub_eq_zero]

/-- The loop of the origin of `ℝ^m` passes each point of `ℝ^m` exactly once. -/
theorem existsUnique_scanning_eq (hW : W.1.member p = {(0, y)}) (x : EuclideanSpace ℝ (Fin m)) :
    ∃! t : Fin m → I,
      ((scanning n 0 (Nat.zero_add m).le ξ).app P W).family.1.member (p, t) = {(x, y)} := by
  simp_rw [scanning_eq_iff hW]
  choose s hs hsx using fun i => exists_position_eq (x i)
  exact ⟨fun i => ⟨s i, (hs i).1.le, (hs i).2.le⟩, fun i => ⟨hs i, hsx i⟩, fun t ht =>
    funext fun i => Subtype.ext
      (strictMonoOn_position.injOn (ht i).1 (hs i) ((ht i).2.trans (hsx i).symm))⟩

/-- On its loop the origin moves in the direction in which the cube is passed. -/
theorem lt_iff_of_scanning_eq (hW : W.1.member p = {(0, y)}) {t t' : Fin m → I}
    {x x' : EuclideanSpace ℝ (Fin m)}
    (h : ((scanning n 0 (Nat.zero_add m).le ξ).app P W).family.1.member (p, t) = {(x, y)})
    (h' : ((scanning n 0 (Nat.zero_add m).le ξ).app P W).family.1.member (p, t') = {(x', y)})
    (i : Fin m) : t i < t' i ↔ x i < x' i := by
  rw [scanning_eq_iff hW] at h h'
  rw [← (h i).2, ← (h' i).2, strictMonoOn_position.lt_iff_lt (h i).1 (h' i).1]
  rfl

end Point

/-- The origin is a compact manifold of dimension `0`, and so it has a loop. -/
theorem exists_origin (n : ℕ∞) (m : ℕ) (P : TopCat.{0}ᵒᵖ) :
    ∃ W : (confined n 0 0
      (fun _ : PUnit => (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin m))))).toFunctor.obj P,
      ∀ p, W.1.member p = {(0, PUnit.unit)} :=
  ⟨⟨⟨fun _ => {(0, PUnit.unit)}, isStructuredFamily_origin n m⟩, fun _ _ hz => by
    obtain rfl := hz
    simp⟩, fun _ => rfl⟩

/-- At the centre of the cube the manifold is in its place. -/
theorem scanning_centre (h : k + m ≤ N) {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (W : (confined n d k ξ).toFunctor.obj P) (p : P.unop) :
    ((scanning n d h ξ).app P W).family.1.member (p, fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) =
      W.1.member p := by
  have h0 : displacement h (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) = 0 := by
    simp [displacement, position]
  have h1 : (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) ∉ Cube.boundary (Fin m) := by
    rintro ⟨i, hi | hi⟩ <;> norm_num [Subtype.ext_iff] at hi
  ext z
  refine (and_iff_right h1).trans ?_
  rw [h0, sub_zero]

omit [TopologicalSpace Y] in
/-- One can scan along `m` axes and then along the next `m'`. -/
theorem scanned_scanned {m' : ℕ} (h : k + m ≤ N) (h' : k + m + m' ≤ N)
    (W : Set (EuclideanSpace ℝ (Fin N) × Y)) (t : Fin m → I) (t' : Fin m' → I) :
    scanned h' (scanned h W t) t' =
      scanned (k := k) ((Nat.add_assoc k m m').symm.trans_le h') W (Fin.append t t') := by
  have h0 : displacement (k := k) ((Nat.add_assoc k m m').symm.trans_le h') (Fin.append t t') =
      displacement h' t' + displacement h t := by
    rw [displacement, Fin.sum_univ_add, add_comm]
    simp only [Fin.append_left, Fin.append_right]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      congr 2
      exact Fin.ext (by simp [add_assoc])
  have h1 : Fin.append t t' ∉ Cube.boundary (Fin (m + m')) ↔
      t' ∉ Cube.boundary (Fin m') ∧ t ∉ Cube.boundary (Fin m) := by
    refine ⟨fun hn => ⟨fun ⟨i, hi⟩ => hn ⟨Fin.natAdd m i, by simpa using hi⟩,
      fun ⟨i, hi⟩ => hn ⟨Fin.castAdd m' i, by simpa using hi⟩⟩, ?_⟩
    rintro ⟨h1, h2⟩ ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact h2 ⟨i, by simpa using hi⟩
    | right i => exact h1 ⟨i, by simpa using hi⟩
  ext z
  show _ ∧ _ ∧ _ ↔ _ ∧ _
  rw [h0, h1, sub_sub, and_assoc]

/-- The line, which is not bounded, does not disappear when it is translated: its translates and the
empty manifold are no continuous family. -/
theorem not_isStructuredFamily_line (n : ℕ∞) :
    ¬ IsStructuredFamily n 1 univ
      (fun _ : PUnit => (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))))
      fun t : Fin 1 → I => scanned (k := 0) le_rfl univ t := by
  intro h
  let g : ℝ → (Fin 1 → I) × EuclideanSpace ℝ (Fin 1) :=
    fun r => (fun _ => projIcc 0 1 zero_le_one r, 0)
  have hg : Continuous g := by fun_prop
  have h0 : g 0 ∈ closure (g '' Ioo 0 1) :=
    image_closure_subset_closure_image hg ⟨0, by simp, rfl⟩
  have h1 := h.isContinuousFamily.mem_of_mem_closure (g 0) (closure_mono ?_ h0) trivial
  · obtain ⟨z, hz, -⟩ := h1
    exact hz.1 ⟨0, .inl (by simp [g])⟩
  · rintro _ ⟨r, hr, rfl⟩
    refine ⟨(0, PUnit.unit), ⟨?_, trivial⟩, rfl⟩
    have h2 := projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr)
    rintro ⟨i, hi | hi⟩
    · exact hr.1.ne' (congrArg Subtype.val (h2.symm.trans hi))
    · exact hr.2.ne (congrArg Subtype.val (h2.symm.trans hi))

end Published2.ManifoldSpace.ScanningSanity
