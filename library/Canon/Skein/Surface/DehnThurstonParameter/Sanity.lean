import Canon.Skein.Surface.DehnThurstonParameter
import Canon.Lemmas.Skein.PantsDiagramEnds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open Set Real DehnThurston

namespace SkeinSurfaceDehnThurstonParameter.Sanity

theorem markingAngle_of_lt {m : ℕ} (k : Fin m) :
    markingAngle m ((k : ℕ) : ℤ) = π / 8 * (2 * ((k : ℕ) : ℝ) + 1 - m) / m := by
  have h1 : ((k : ℕ) : ℤ) % (m : ℤ) = (k : ℕ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.2)
  have h2 : ((k : ℕ) : ℤ) / (m : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast k.2)
  rw [markingAngle, h1, h2]; push_cast; ring

theorem markingAngle_mem {m : ℕ} (k : Fin m) :
    markingAngle m ((k : ℕ) : ℤ) ∈ Icc (-(π / 8)) (π / 8) := by
  rw [markingAngle_of_lt]
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt k.2
  have hk : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast k.2
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hpi := pi_pos
  constructor
  · rw [le_div_iff₀ hm]; nlinarith
  · rw [div_le_iff₀ hm]; nlinarith

/-- The one-pants gluing: `∂_k T` glued to the side `0` of the annulus `k`. -/
abbrev onePantsGluing : PantsGluing where
  Pants := Unit
  Annuli := Fin 3
  glue p := (p.2, 0)
  glue_injective _ _ h := Prod.ext (Subsingleton.elim _ _) (congrArg Prod.fst h)

/-- The theta gluing: pants `i`, boundary circle `k` glued to side `i` of annulus `k`. -/
abbrev thetaGluing : PantsGluing where
  Pants := Fin 2
  Annuli := Fin 3
  glue := Prod.swap
  glue_injective := Prod.swap_injective

theorem pantsDiagram_of_eq_zero {n : Fin 3 → ℕ} (hn : ∀ k, n k = 0) : pantsDiagram n = ∅ := by
  obtain rfl : n = 0 := funext hn
  unfold pantsDiagram; dsimp only
  rw [if_neg, if_pos]
  · simp only [Pi.zero_apply, Nat.add_zero, Nat.sub_zero, Nat.reduceDiv, Fin.isValue, add_zero,
      tsub_self, Nat.zero_div, zero_tsub, CharP.cast_eq_zero, zero_add, div_one, iUnion_of_empty,
      neg_add_rev, union_self]
  all_goals decide

theorem mem_pantsArc_of_eq {n : Fin 3 → ℕ} {k : Fin 3} {m : ℕ} {l : List ℂ} {k₂ : Fin 3}
    {m₂ : ℕ} {z : ℂ} (hz : z = pantsCircle k (![4, 1, 1] k) (2 * π * ((m : ℝ) + 1 / 2) / n k)) :
    z ∈ pantsArc n k m l k₂ m₂ := by
  subst hz
  unfold pantsArc; dsimp only
  refine Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩)
  simp only [sub_zero, one_mul, zero_mul, add_zero]

theorem neg_four_mem_pantsDiagram : (-4 : ℂ) ∈ pantsDiagram ![2, 0, 0] := by
  have hc : pantsCircle 0 4 (π / 2) = -4 := by
    rw [pantsCircle, show ((![π / 2, 0, π] 0 + π / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I by
      simp only [Matrix.cons_val_zero]; push_cast; ring, Complex.exp_pi_mul_I]
    norm_num
  unfold pantsDiagram; dsimp only
  rw [if_neg, if_neg, if_pos]
  · refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨0, by decide⟩, mem_pantsArc_of_eq ?_⟩))
    rw [← hc]; norm_num; ring_nf
  all_goals decide

/-- The collar reparametrisation `g₂` sends PS's end angle `π/2` of `T(2)` to `φ(0) = -π/16`, the
first point of `W₂`.
Catalogue: qt-def-elementary-multicurve-c-m1-m2-m3-in-the-pair-of-pants. -/
theorem collarAngle_two : collarAngle 2 (π / 2) = -(π / 16) := by
  have h0 : ((2 : ℕ) : ℝ) * (π / 2) / (2 * π) - 1 / 2 = 0 := by
    field_simp; ring
  rw [collarAngle, if_neg two_ne_zero]; dsimp only
  rw [h0, Int.floor_zero]
  simp only [markingAngle, Nat.cast_ofNat, EuclideanDomain.zero_mod, Int.cast_zero, mul_zero,
    zero_add, EuclideanDomain.zero_div, add_zero, one_div, Int.one_emod_two, Int.cast_one, mul_one,
    add_sub_cancel_left, Int.reduceDiv]
  ring_nf

theorem norm_standardPantsBoundary_two (θ : Circle) : ‖standardPantsBoundary 2 θ‖ = 1 := by
  show ‖Complex.I * (θ : ℂ)‖ = 1
  rw [norm_mul, Complex.norm_I, Circle.norm_coe, one_mul]

/-- The collar push of the outer circle `∂₂T` moves the scaled PS end `-1 = ι₂(e^{iπ/2})` of
`T(2, 0, 0)` to `ι₂(e^{-iπ/16}) ∈ ι₂(W₂)`.
Catalogue: qt-def-elementary-multicurve-c-m1-m2-m3-in-the-pair-of-pants. -/
theorem collarPush_two :
    standardPantsCollarPush 2 2 (-1) = standardPantsBoundary 2 (Circle.exp (-(π / 16))) := by
  rw [standardPantsCollarPush]
  rw [if_pos]
  · show (0 : ℂ) + (-1 - 0) * (Circle.exp ((1 - -16 * (‖(-1 : ℂ) - 0‖ / 1 - 1)) *
      (collarAngle 2 (Complex.arg (-1 - 0) - π / 2) - (Complex.arg (-1 - 0) - π / 2))) : ℂ) =
      Complex.I * (Circle.exp (-(π / 16)) : ℂ)
    rw [sub_zero, Complex.arg_neg_one, show π - π / 2 = π / 2 by ring, collarAngle_two]
    simp only [norm_neg, norm_one, div_one, sub_self, mul_zero, sub_zero, one_mul, zero_add,
      Circle.coe_exp]
    rw [show ((-(π / 16) - π / 2 : ℝ) : ℂ) * Complex.I =
      ((-(π / 16) : ℝ) : ℂ) * Complex.I - π / 2 * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_div_two_mul_I, Complex.div_I]
    ring
  · show (-16 : ℝ) * (‖(-1 : ℂ) - 0‖ / 1 - 1) ∈ Icc 0 1
    norm_num

theorem collarPush_of_far {n : ℕ} {k : Fin 3} {z : ℂ}
    (h : 1 < (![4, 4, -16] : Fin 3 → ℝ) k *
      (‖z - (![1 / 2, -(1 / 2), 0] : Fin 3 → ℂ) k‖ / (![1 / 4, 1 / 4, 1] : Fin 3 → ℝ) k - 1)) :
    standardPantsCollarPush n k z = z := by
  rw [standardPantsCollarPush]
  rw [if_neg]
  exact fun hs ↦ absurd hs.2 (not_le.2 h)

/-- `W_m` has exactly `m` points.
Catalogue: qt-def-marking-set-wm-on-the-arc-w-s. -/
theorem ncard_markingSet (m : ℕ) : (markingSet m).ncard = m := by
  rw [markingSet, ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro a b h
  have hab := Circle.exp_injOn_Icc (by linarith [pi_pos]) (markingAngle_mem a)
    (markingAngle_mem b) h
  rw [markingAngle_of_lt, markingAngle_of_lt, mul_div_assoc, mul_div_assoc] at hab
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt a.2
  have h' := mul_left_cancel₀ (by positivity : π / 8 ≠ 0) hab
  rw [div_left_inj' hm.ne'] at h'
  exact Fin.ext (by exact_mod_cast (by linarith : ((a : ℕ) : ℝ) = (b : ℕ)))

/-- `W_m` is invariant under complex conjugation (`z ↦ z⁻¹` on `S¹`).
Catalogue: qt-def-marking-set-wm-on-the-arc-w-s. -/
theorem inv_mem_markingSet {m : ℕ} {z : Circle} (hz : z ∈ markingSet m) : z⁻¹ ∈ markingSet m := by
  obtain ⟨k, rfl⟩ := hz
  refine ⟨k.rev, ?_⟩
  simp only
  rw [← Circle.exp_neg, markingAngle_of_lt, markingAngle_of_lt, Fin.val_rev,
    Nat.cast_sub (Nat.succ_le_of_lt k.2)]
  congr 1
  push_cast; ring

/-- `W_m` lies in the arc `w` of angles in `[-π/8, π/8]`.
Catalogue: qt-def-marking-set-wm-on-the-arc-w-s. -/
theorem markingSet_subset_markingArc (m : ℕ) : markingSet m ⊆ markingArc := by
  rintro _ ⟨k, rfl⟩
  exact ⟨_, markingAngle_mem k, rfl⟩

/-- `W_0` is empty. -/
theorem markingSet_zero : markingSet 0 = ∅ := by
  rw [markingSet]
  exact range_eq_empty _

/-- `W_1` is the single point `1`, the only point of the arc `w` that complex conjugation
fixes. -/
theorem markingSet_one : markingSet 1 = {1} := by
  rw [markingSet, range_unique]
  have h : markingAngle 1 (((default : Fin 1) : ℕ) : ℤ) = 0 := by
    rw [markingAngle_of_lt]
    simp
  rw [h, Circle.exp_zero]

/-- `W_2` consists of the two points `e^{-iπ/16}` and `e^{iπ/16}`. -/
theorem markingSet_two : markingSet 2 = {Circle.exp (-(π / 16)), Circle.exp (π / 16)} := by
  have h0 : markingAngle 2 (((0 : Fin 2) : ℕ) : ℤ) = -(π / 16) := by
    rw [markingAngle_of_lt]
    norm_num
    ring
  have h1 : markingAngle 2 (((1 : Fin 2) : ℕ) : ℤ) = π / 16 := by
    rw [markingAngle_of_lt]
    norm_num
    ring
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl (congrArg Circle.exp h0)
    · exact Or.inr (congrArg Circle.exp h1)
  · rintro (rfl | rfl)
    · exact ⟨0, congrArg Circle.exp h0⟩
    · exact ⟨1, congrArg Circle.exp h1⟩

/-- Past `m`, the angle `φ` goes on by full turns: `φ(2) = φ(0) + 2π` for `m = 2`. -/
theorem markingAngle_two_two : markingAngle 2 2 = -(π / 16) + 2 * π := by
  norm_num [markingAngle]
  ring

/-- The end point `e^{-iπ/8}` of the arc `w` belongs to `w`. -/
theorem exp_neg_mem_markingArc : Circle.exp (-(π / 8)) ∈ markingArc :=
  ⟨-(π / 8), ⟨le_rfl, by linarith [pi_pos]⟩, rfl⟩

/-- The point `e^{iπ/4}` does not lie on the arc `w`. -/
theorem exp_not_mem_markingArc : Circle.exp (π / 4) ∉ markingArc := by
  rintro ⟨θ, hθ, h⟩
  have h1 := Circle.exp_injOn_Icc (a := -(π / 8)) (b := π / 4) (by linarith [pi_pos])
    ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩ ⟨by linarith [pi_pos], le_rfl⟩ h
  linarith [hθ.2, pi_pos]

/-- The arc `w` is mapped to itself by complex conjugation. -/
theorem inv_mem_markingArc {z : Circle} (hz : z ∈ markingArc) : z⁻¹ ∈ markingArc := by
  obtain ⟨θ, hθ, rfl⟩ := hz
  exact ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, Circle.exp_neg θ⟩

/-- `A(0, 1)` is the single core circle `S¹ × {1/2}`.
Catalogue: qt-def-elementary-multicurve-a-m-t-in-the-annulus. -/
theorem elementaryAnnulusMulticurve_zero_one :
    elementaryAnnulusMulticurve 0 1 = univ ×ˢ {s : unitInterval | (s : ℝ) = 1 / 2} := by
  have h1 : (1 : ℤ).toNat = 1 := rfl
  ext ⟨z, s⟩
  rw [elementaryAnnulusMulticurve, if_pos rfl, mem_iUnion]
  constructor
  · rintro ⟨k, -, hk⟩
    change (s : ℝ) = (((k : ℕ) : ℝ) + 1) / (((1 : ℤ).toNat : ℝ) + 1) at hk
    have hk0 : (k : ℕ) = 0 := by have : (k : ℕ) < 1 := k.2; omega
    refine ⟨trivial, ?_⟩
    change (s : ℝ) = 1 / 2
    rw [hk, hk0, h1]; norm_num
  · rintro ⟨-, hs⟩
    change (s : ℝ) = 1 / 2 at hs
    refine ⟨⟨0, by rw [h1]; exact Nat.one_pos⟩, trivial, ?_⟩
    show (s : ℝ) = (((0 : ℕ) : ℝ) + 1) / (((1 : ℤ).toNat : ℝ) + 1)
    rw [hs, h1]; norm_num

/-- `A(0, 0) = ∅`: no twist and no length is the empty multicurve.
Catalogue: qt-def-elementary-multicurve-a-m-t-in-the-annulus. -/
theorem elementaryAnnulusMulticurve_zero_zero : elementaryAnnulusMulticurve 0 0 = ∅ := by
  simp only [elementaryAnnulusMulticurve, ↓reduceIte, Int.toNat_zero, CharP.cast_eq_zero, zero_add,
    div_one, iUnion_of_empty]

/-- For `m > 0`, `A(m, t)` meets the boundary circle `S¹ × {0}` exactly in `W_m`.
Catalogue: qt-def-elementary-multicurve-a-m-t-in-the-annulus. -/
theorem elementaryAnnulusMulticurve_bottom {m : ℕ} (hm : m ≠ 0) (t : ℤ) :
    {z : Circle | (z, (0 : unitInterval)) ∈ elementaryAnnulusMulticurve m t} = markingSet m := by
  ext z
  simp only [elementaryAnnulusMulticurve, if_neg hm, mem_ofPred_eq, mem_iUnion, mem_range,
    Prod.mk.injEq, markingSet]
  constructor
  · rintro ⟨k, s, hz, rfl⟩
    exact ⟨k, by simpa only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero] using hz⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, 0, by simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero], rfl⟩

/-- The twist turns in the direction of increasing angle: `A(1, 1)` passes through `(i, 1/4)`.
Catalogue: qt-def-elementary-multicurve-a-m-t-in-the-annulus. -/
theorem mem_elementaryAnnulusMulticurve_one_one :
    (Circle.exp (π / 2), (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval)) ∈
      elementaryAnnulusMulticurve 1 1 := by
  have h0 : markingAngle 1 0 = 0 := by simp only [markingAngle, Nat.cast_one,
    EuclideanDomain.mod_one, Int.cast_zero, mul_zero, zero_add, sub_self, div_one,
    EuclideanDomain.div_one, add_zero]
  have h1 : markingAngle 1 1 = 2 * π := by simp only [markingAngle, Nat.cast_one,
    EuclideanDomain.mod_self, Int.cast_zero, mul_zero, zero_add, sub_self, div_one, ne_eq,
    one_ne_zero, not_false_eq_true, EuclideanDomain.div_self, Int.cast_one, mul_one]
  simp only [elementaryAnnulusMulticurve, one_ne_zero, if_false, mem_iUnion, mem_range,
    Prod.mk.injEq]
  refine ⟨0, ⟨1 / 4, by norm_num, by norm_num⟩, ?_, rfl⟩
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, h0, h1]
  congr 1
  norm_num; ring

/-- `C(0, 0, 0)` is the empty multicurve.
Catalogue: qt-def-elementary-multicurve-c-m1-m2-m3-in-the-pair-of-pants. -/
theorem elementaryPantsMulticurve_zero : elementaryPantsMulticurve 0 = ∅ := by
  rw [elementaryPantsMulticurve, pantsDiagram_of_eq_zero (fun k ↦ by fin_cases k <;> rfl),
    image_empty, image_empty]

/-- Odd total length gives the empty set: `C(1, 0, 0) = ∅`.
Catalogue: qt-def-elementary-multicurve-c-m1-m2-m3-in-the-pair-of-pants. -/
theorem elementaryPantsMulticurve_odd : elementaryPantsMulticurve ![1, 0, 0] = ∅ := by
  have h : pantsDiagram ![(![1, 0, 0] : Fin 3 → ℕ) 2, ![1, 0, 0] 1, ![1, 0, 0] 0] = ∅ := by
    unfold pantsDiagram; dsimp only
    rw [if_pos]
    decide
  rw [elementaryPantsMulticurve, h, image_empty, image_empty]

/-- The ends of `C(0, 0, 2)` on the outer circle are in `ι₂(W₂)`: `ι₂(e^{-iπ/16}) ∈ C(0, 0, 2)`.
Catalogue: qt-def-elementary-multicurve-c-m1-m2-m3-in-the-pair-of-pants. -/
theorem boundary_mem_elementaryPantsMulticurve :
    standardPantsBoundary 2 (Circle.exp (-(π / 16))) ∈ elementaryPantsMulticurve ![0, 0, 2] := by
  refine ⟨-1, ⟨-4, neg_four_mem_pantsDiagram, by norm_num⟩, ?_⟩
  have hw := norm_standardPantsBoundary_two (Circle.exp (-(π / 16)))
  set w := standardPantsBoundary 2 (Circle.exp (-(π / 16)))
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hh' : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by rw [norm_neg, hh]
  have e1 : standardPantsCollarPush 0 1 w = w := collarPush_of_far (by
    show 1 < (4 : ℝ) * (‖w - -(1 / 2)‖ / (1 / 4) - 1)
    have := norm_sub_norm_le w (-(1 / 2))
    rw [hw, hh'] at this
    rw [show ‖w - -(1 / 2)‖ / (1 / 4) = 4 * ‖w - -(1 / 2)‖ by ring]; linarith)
  have e0 : standardPantsCollarPush 0 0 w = w := collarPush_of_far (by
    show 1 < (4 : ℝ) * (‖w - 1 / 2‖ / (1 / 4) - 1)
    have := norm_sub_norm_le w (1 / 2)
    rw [hw, hh] at this
    rw [show ‖w - 1 / 2‖ / (1 / 4) = 4 * ‖w - 1 / 2‖ by ring]; linarith)
  show standardPantsCollarPush 0 0 (standardPantsCollarPush 0 1
    (standardPantsCollarPush 2 2 (-1))) = w
  rw [collarPush_two, e1, e0]

/-- `C(m₀, m₁, m₂)` ends on the boundary circle `k` exactly in the `m k` points of `ι_k(W_{m k})`.
Catalogue: qt-def-elementary-multicurve-c-m1-m2-m3-in-the-pair-of-pants. -/
theorem boundary_mem_elementaryPantsMulticurve_iff {m : Fin 3 → ℕ} (hm : Even (m 0 + m 1 + m 2))
    (k : Fin 3) (θ : Circle) :
    standardPantsBoundary k θ ∈ elementaryPantsMulticurve m ↔ θ ∈ markingSet (m k) :=
  standardPantsBoundary_mem_elementaryPantsMulticurve_iff hm k θ

/-- `(m, t) = (0, 0)` is a Dehn parameter (that of the empty multicurve).
Catalogue: qt-def-dehn-thurston-parameters-twist-and-length-coordinates-of-a-m. -/
theorem zero_mem_dehnParameters (G : PantsGluing) : (0, 0) ∈ G.dehnParameters :=
  ⟨fun _ ↦ by simp only [Pi.zero_apply, add_zero, Even.zero], fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

/-- A negative twist on a zero-length edge is not allowed.
Catalogue: qt-def-dehn-thurston-parameters-twist-and-length-coordinates-of-a-m. -/
theorem not_mem_dehnParameters_neg_twist : ((0, fun _ ↦ -1)) ∉ thetaGluing.dehnParameters :=
  fun h ↦ absurd (h.2.1 0 rfl) (by norm_num)

/-- Odd length around a pair of pants is not allowed: `m = (1, 0, 0)` on the theta graph.
Catalogue: qt-def-dehn-thurston-parameters-twist-and-length-coordinates-of-a-m. -/
theorem not_mem_dehnParameters_odd : ((![1, 0, 0], 0)) ∉ thetaGluing.dehnParameters := by
  intro h
  have := h.1 0
  revert this
  decide

/-- External edges carry length `0`: constant length `2` on the one-pants graph is excluded.
Catalogue: qt-def-dehn-thurston-parameters-twist-and-length-coordinates-of-a-m. -/
theorem not_mem_dehnParameters_external : ((fun _ ↦ 2, 0)) ∉ onePantsGluing.dehnParameters := by
  intro h
  have hne : ¬onePantsGluing.IsInternalEdge 0 := fun hi ↦ by
    obtain ⟨p, hp⟩ := hi 1
    exact absurd (congrArg Prod.snd hp) (by decide : (0 : Fin 2) ≠ 1)
  exact absurd (h.2.2 0 hne) (by decide)

/-- `C(0, 0)` is the empty multicurve.
Catalogue: qt-def-multicurve-c-m-t-associated-to-a-dehn-parameter. -/
theorem dehnMulticurve_zero (G : PantsGluing) : G.dehnMulticurve 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro _ ⟨x, hx, -⟩
  rcases x with ⟨i, z⟩ | ⟨j, a⟩
  · have hx' : (z : ℂ) ∈ elementaryPantsMulticurve 0 := hx
    rw [elementaryPantsMulticurve_zero] at hx'; exact hx'
  · have hx' : a ∈ elementaryAnnulusMulticurve 0 0 := hx
    rw [elementaryAnnulusMulticurve_zero_zero] at hx'; exact hx'

/-- One unit of twist on a zero-length collar gives its core circle: the point `(1, 1/2)` of
the annulus `0` lies on `C(0, (1, 0, 0))` of the one-pants gluing.
Catalogue: qt-def-multicurve-c-m-t-associated-to-a-dehn-parameter. -/
theorem mem_dehnMulticurve_onePants :
    (Quot.mk _ (.inr ⟨0, (1, ⟨1 / 2, by norm_num, by norm_num⟩)⟩) : onePantsGluing.Surface) ∈
      onePantsGluing.dehnMulticurve (0, ![1, 0, 0]) := by
  refine ⟨_, ?_, rfl⟩
  show ((1 : Circle), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∈
    elementaryAnnulusMulticurve 0 1
  rw [elementaryAnnulusMulticurve_zero_one]
  exact ⟨trivial, rfl⟩

/-- On a surface, `C(0, 0) = Φ⁻¹(∅) = ∅`.
Catalogue: qt-def-multicurve-c-m-t-associated-to-a-dehn-parameter. -/
theorem gluedDehnMulticurve_zero {X : Type*} [TopologicalSpace X] (D : GluedPantsDecomposition X) :
    D.dehnMulticurve 0 = ∅ := by
  rw [GluedPantsDecomposition.dehnMulticurve, dehnMulticurve_zero, preimage_empty]

/-- On the glued one-pants surface itself (`Φ = id`), `C(0, (1, 0, 0))` is nonempty.
Catalogue: qt-def-multicurve-c-m-t-associated-to-a-dehn-parameter. -/
theorem gluedDehnMulticurve_onePants_nonempty :
    (GluedPantsDecomposition.dehnMulticurve ⟨onePantsGluing, Homeomorph.refl _⟩
      (0, ![1, 0, 0])).Nonempty :=
  ⟨_, mem_dehnMulticurve_onePants⟩

/-- A map factoring through `S¹` is degenerate as soon as `S` contains a non-trivial
pair of pants.
Catalogue: qt-def-degenerate-map-relative-to-a-pair-of-pants. -/
theorem isPantsDegenerate_of_factors {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    (e : C(standardPants, S)) (he : Topology.IsEmbedding e)
    (hb : ∀ (k : Fin 3) (γ : C(Circle, S)), (∀ θ, ∃ x : standardPants,
      (x : ℂ) = standardPantsBoundary k θ ∧ e x = γ θ) → ¬γ.Nullhomotopic)
    (q : C(S, Circle)) (h : C(Circle, N)) : (h.comp q).IsPantsDegenerate :=
  ⟨e, he, hb, q.comp e, h, by
    simpa only [ContinuousMap.comp_assoc] using ContinuousMap.Homotopic.refl (h.comp (q.comp e))⟩

/-- No map out of the plane is degenerate: every pair of pants in `ℂ` is trivial.
Catalogue: qt-def-degenerate-map-relative-to-a-pair-of-pants. -/
theorem not_isPantsDegenerate_complex {N : Type*} [TopologicalSpace N] (f : C(ℂ, N)) :
    ¬f.IsPantsDegenerate := by
  rintro ⟨e, -, hb, -⟩
  have hmem : ∀ θ : Circle, standardPantsBoundary 2 θ ∈ standardPants := fun θ ↦ by
    have hθ := norm_standardPantsBoundary_two θ
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hh' : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by rw [norm_neg, hh]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hθ.le
    · rw [mem_union, not_or, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, not_lt,
        not_lt]
      constructor
      · have := norm_sub_norm_le (standardPantsBoundary 2 θ) (-(1 / 2))
        rw [hθ, hh'] at this; linarith
      · have := norm_sub_norm_le (standardPantsBoundary 2 θ) (1 / 2)
        rw [hθ, hh] at this; linarith
  have hc : Continuous (standardPantsBoundary 2) := by
    show Continuous fun θ : Circle ↦ Complex.I * (θ : ℂ)
    exact continuous_const.mul continuous_subtype_val
  let γ : C(Circle, ℂ) := ⟨fun θ ↦ e ⟨_, hmem θ⟩, e.continuous.comp (hc.subtype_mk _)⟩
  refine hb 2 γ (fun θ ↦ ⟨_, rfl, rfl⟩) ?_
  have := (id_nullhomotopic ℂ).comp_left γ
  rwa [ContinuousMap.id_comp] at this

/-- `φ(j + m) = φ(j) + 2π` for `m > 0`.
Catalogue: qt-def-marking-set-wm-on-the-arc-w-s. -/
theorem markingAngle_add_self {m : ℕ} (hm : m ≠ 0) (j : ℤ) :
    markingAngle m (j + m) = markingAngle m j + 2 * π := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have h1 : (j + m) % (m : ℤ) = j % m := Int.add_emod_right j m
  have h2 : (j + m) / (m : ℤ) = j / m + 1 := by
    rw [show j + (m : ℤ) = j + 1 * m by ring, Int.add_mul_ediv_right _ _ hm']
  rw [markingAngle, markingAngle, h1, h2]; push_cast; ring

/-- `φ(m - 1 - j) = -φ(j)` for `m > 0`: `W_m` is symmetric under conjugation, lifted to `ℤ`.
Catalogue: qt-def-marking-set-wm-on-the-arc-w-s. -/
theorem markingAngle_rev {m : ℕ} (hm : m ≠ 0) (j : ℤ) :
    markingAngle m (m - 1 - j) = -markingAngle m j := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hr0 := Int.emod_nonneg j hm'.ne'
  have hr1 := Int.emod_lt_of_pos j hm'
  have hj := Int.emod_add_mul_ediv j m
  have he : (m : ℤ) - 1 - j = ((m : ℤ) - 1 - j % m) + m * (-(j / m)) := by linarith
  have h1 : ((m : ℤ) - 1 - j) % m = (m : ℤ) - 1 - j % m := by
    rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have h2 : ((m : ℤ) - 1 - j) / m = -(j / m) := by
    rw [he, Int.add_mul_ediv_left _ _ hm'.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  rw [markingAngle, markingAngle, h1, h2]; push_cast; ring

/-- The strands of `A(m, t)` wind `t` turns in all, counted positively in the direction of
increasing angle: `∑_{k < m} (φ(k + t) - φ(k)) = 2πt`.
Catalogue: qt-def-elementary-multicurve-a-m-t-in-the-annulus. -/
theorem sum_markingAngle_add_sub {m : ℕ} (hm : m ≠ 0) (t : ℤ) :
    ∑ k ∈ Finset.range m, (markingAngle m ((k : ℤ) + t) - markingAngle m k) = 2 * π * t := by
  have step : ∀ t : ℤ, ∑ k ∈ Finset.range m, markingAngle m ((k : ℤ) + (t + 1)) =
      ∑ k ∈ Finset.range m, markingAngle m ((k : ℤ) + t) + 2 * π := fun t ↦ by
    have h := Finset.sum_range_succ' (fun k : ℕ ↦ markingAngle m ((k : ℤ) + t)) m
    rw [Finset.sum_range_succ] at h
    have e1 : ∀ k : ℕ,
        markingAngle m (((k + 1 : ℕ) : ℤ) + t) = markingAngle m ((k : ℤ) + (t + 1)) :=
      fun k ↦ by push_cast; ring_nf
    simp only [e1, Nat.cast_zero, zero_add] at h
    rw [show ((m : ℤ) + t) = t + m by ring, markingAngle_add_self hm] at h
    linarith
  rw [Finset.sum_sub_distrib]
  induction t using Int.induction_on with
  | zero => simp only [add_zero, sub_self, Int.cast_zero, mul_zero]
  | succ n ih => rw [step, Int.cast_add, Int.cast_one]; linarith
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at this
    rw [Int.cast_sub, Int.cast_one]; linarith

/-- For `m > 0` the strand of `A(m, t)` from `φ(k)` ends within `π/8` of `2π⌊(k + t)/m⌋`; so, for
k < m (not proved here), it crosses the angle `π` (the curve `{-1} × [0, 1]`) `⌊(k + t)/m⌋`
times, counted positively in the direction of increasing angle; the sum: sum_ediv_add.
Catalogue: qt-def-elementary-multicurve-a-m-t-in-the-annulus. -/
theorem markingAngle_add_sub_mem {m : ℕ} (hm : m ≠ 0) (k : ℕ) (t : ℤ) :
    markingAngle m ((k : ℤ) + t) - 2 * π * ((((k : ℤ) + t) / m : ℤ) : ℝ) ∈
      Icc (-(π / 8)) (π / 8) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hr0 := Int.emod_nonneg ((k : ℤ) + t) hm'.ne'
  have hr1 := Int.emod_lt_of_pos ((k : ℤ) + t) hm'
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ((k : ℤ) + t) % m = r := ⟨_, (Int.toNat_of_nonneg hr0).symm⟩
  have hrm : r < m := by omega
  have := markingAngle_mem (⟨r, hrm⟩ : Fin m)
  rw [markingAngle_of_lt] at this
  rw [markingAngle, hr]
  simpa only [add_sub_cancel_right, Int.cast_natCast] using this

/-- The crossing counts `⌊(k + t)/m⌋` of the strands of `A(m, t)`, `k < m`, add up to `t`.
Catalogue: qt-def-elementary-multicurve-a-m-t-in-the-annulus. -/
theorem sum_ediv_add {m : ℕ} (hm : m ≠ 0) (t : ℤ) :
    ∑ k ∈ Finset.range m, (((k : ℤ) + t) / m) = t := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have step : ∀ t : ℤ, ∑ k ∈ Finset.range m, (((k : ℤ) + (t + 1)) / m) =
      ∑ k ∈ Finset.range m, (((k : ℤ) + t) / m) + 1 := fun t ↦ by
    have h := Finset.sum_range_succ' (fun k : ℕ ↦ ((k : ℤ) + t) / m) m
    rw [Finset.sum_range_succ] at h
    have e1 : ∀ k : ℕ, (((k + 1 : ℕ) : ℤ) + t) / m = ((k : ℤ) + (t + 1)) / m :=
      fun k ↦ by push_cast; ring_nf
    simp only [e1, Nat.cast_zero, zero_add] at h
    rw [show ((m : ℤ) + t) = t + 1 * m by ring, Int.add_mul_ediv_right _ _ hm'] at h
    linarith
  induction t using Int.induction_on with
  | zero =>
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [add_zero]
    exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hk)
  | succ n ih => rw [step, ih]
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih] at this
    linarith

/-- The strand `m - 1 - k` of `A(m, t)` mirrors the strand `k` of `A(m, -t)`. -/
theorem markingAngle_rev_fin {m : ℕ} (k : Fin m) (t : ℤ) :
    markingAngle m (((k.rev : ℕ) : ℤ) + t) = -markingAngle m ((k : ℤ) - t) := by
  have hm : m ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt k.2)
  have h : ((k.rev : ℕ) : ℤ) + t = m - 1 - ((k : ℤ) - t) := by
    rw [Fin.val_rev]; have := k.2
    push_cast [Nat.sub_sub, Nat.cast_sub (by omega : (k : ℕ) + 1 ≤ m)]
    ring
  rw [h, markingAngle_rev hm]

/-- The dictionary of the handedness: for `m > 0` the reflection `(z, s) ↦ (z⁻¹, s)` of
`A = S¹ × [0, 1]` carries `A(m, t)` onto `A(m, -t)`.
Catalogue: qt-def-elementary-multicurve-a-m-t-in-the-annulus. -/
theorem image_inv_elementaryAnnulusMulticurve {m : ℕ} (hm : m ≠ 0) (t : ℤ) :
    (fun p : Circle × unitInterval ↦ (p.1⁻¹, p.2)) '' elementaryAnnulusMulticurve m t =
      elementaryAnnulusMulticurve m (-t) := by
  unfold elementaryAnnulusMulticurve
  rw [if_neg hm, if_neg hm]
  ext p
  simp only [mem_image, mem_iUnion, mem_range]
  have h0 : ∀ k : Fin m, markingAngle m ((k.rev : ℕ) : ℤ) = -markingAngle m (k : ℤ) := fun k ↦ by
    simpa only [add_zero, sub_zero] using markingAngle_rev_fin k 0
  have h1 : ∀ k : Fin m, markingAngle m (((k.rev : ℕ) : ℤ) + -t) = -markingAngle m ((k : ℤ) + t) :=
    fun k ↦ by rw [markingAngle_rev_fin, sub_neg_eq_add]
  constructor
  · rintro ⟨q, ⟨k, s, rfl⟩, rfl⟩
    refine ⟨k.rev, s, Prod.ext ?_ rfl⟩
    change Circle.exp _ = (Circle.exp _)⁻¹
    rw [h0, h1, ← Circle.exp_neg]
    congr 1; ring
  · rintro ⟨k, s, rfl⟩
    refine ⟨_, ⟨k.rev, s, rfl⟩, Prod.ext ?_ rfl⟩
    change (Circle.exp _)⁻¹ = Circle.exp _
    rw [h0, markingAngle_rev_fin, ← Circle.exp_neg, ← sub_eq_add_neg]
    congr 1; ring

/-- On a given pants, a map factoring through `S¹` is degenerate on every non-trivial
pair of pants.
Catalogue: qt-def-degenerate-map-relative-to-a-pair-of-pants. -/
theorem isPantsDegenerateOn_of_factors {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    (e : C(standardPants, S)) (he : Topology.IsEmbedding e)
    (hb : ∀ (k : Fin 3) (γ : C(Circle, S)), (∀ θ, ∃ x : standardPants,
      (x : ℂ) = standardPantsBoundary k θ ∧ e x = γ θ) → ¬γ.Nullhomotopic)
    (q : C(S, Circle)) (h : C(Circle, N)) : (h.comp q).IsPantsDegenerateOn e :=
  ⟨he, hb, q.comp e, h, by
    simpa only [ContinuousMap.comp_assoc] using ContinuousMap.Homotopic.refl (h.comp (q.comp e))⟩

/-- Degenerate is degenerate on some pair of pants.
Catalogue: qt-def-degenerate-map-relative-to-a-pair-of-pants. -/
theorem isPantsDegenerate_iff_exists_isPantsDegenerateOn {S N : Type*} [TopologicalSpace S]
    [TopologicalSpace N] (f : C(S, N)) :
    f.IsPantsDegenerate ↔ ∃ e : C(standardPants, S), f.IsPantsDegenerateOn e :=
  Iff.rfl

/-- The point `z / ‖z‖` of `S¹`, for `z ≠ 0`. -/
def unitOf (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

theorem coe_unitOf (z : ℂ) (hz : z ≠ 0) : (unitOf z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

theorem continuous_unitOf {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : Continuous fun x ↦ unitOf (f x) (h0 x) :=
  Continuous.subtype_mk (hf.div (Complex.continuous_ofReal.comp hf.norm) fun x ↦
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))) _

theorem sub_ne_zero_of_mem_standardPants {z : ℂ} (hz : z ∈ standardPants) : z - 1 / 2 ≠ 0 := by
  intro h
  refine hz.2 (Or.inr ?_)
  rw [Metric.mem_ball, dist_eq_norm, h, norm_zero]; norm_num

theorem add_ne_zero_of_mem_standardPants {z : ℂ} (hz : z ∈ standardPants) : z + 1 / 2 ≠ 0 := by
  intro h
  refine hz.2 (Or.inl ?_)
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, h, norm_zero]; norm_num

/-- The retraction of `T` onto the circle about `1/2`. -/
def retractRight : C(standardPants, Circle) :=
  ⟨fun z ↦ unitOf ((z : ℂ) - 1 / 2) (sub_ne_zero_of_mem_standardPants z.2),
    continuous_unitOf (continuous_subtype_val.sub continuous_const) _⟩

/-- The retraction of `T` onto the circle about `-1/2`. -/
def retractLeft : C(standardPants, Circle) :=
  ⟨fun z ↦ unitOf ((z : ℂ) + 1 / 2) (add_ne_zero_of_mem_standardPants z.2),
    continuous_unitOf (continuous_subtype_val.add continuous_const) _⟩

theorem zero_mem_standardPants : (0 : ℂ) ∈ standardPants := by
  refine ⟨by rw [Metric.mem_closedBall, dist_self]; norm_num, ?_⟩
  rw [mem_union, not_or, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm]
  norm_num

theorem one_mem_standardPants : (1 : ℂ) ∈ standardPants := by
  refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, norm_one], ?_⟩
  rw [mem_union, not_or, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm]
  norm_num

/-- A loop `g` of `S¹` with `g(e^{is}) = e^{i(a + s)}` (a rotation) is not nullhomotopic. -/
theorem not_nullhomotopic_of_rotation (g : C(Circle, Circle)) (a : ℝ)
    (hg : ∀ s : ℝ, g (Circle.exp s) = Circle.exp (a + s)) : ¬g.Nullhomotopic := by
  rintro ⟨c, ⟨H⟩⟩
  let F : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p ↦ H (p.1, Circle.exp (2 * π * p.2)), H.continuous.comp
      (continuous_fst.prodMk (Circle.exp.continuous.comp
        ((continuous_const.mul continuous_subtype_val).comp continuous_snd)))⟩
  let f0 : C(unitInterval, ℝ) := ⟨fun s ↦ a + 2 * π * s, by fun_prop⟩
  have hF0 : ∀ s, F (0, s) = Circle.exp (f0 s) := fun s ↦ by
    simp only [F, f0, ContinuousMap.coe_mk, ContinuousMap.Homotopy.apply_zero, hg]
  let L := Circle.isCoveringMap_exp.liftHomotopy F f0 hF0
  have hL : ∀ p, Circle.exp (L p) = F p := fun p ↦
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f0 hF0) p
  have hL0 : ∀ s, L (0, s) = f0 s := Circle.isCoveringMap_exp.liftHomotopy_zero F f0 hF0
  let g1 : unitInterval → ℝ := fun t ↦ L (t, 1) - L (t, 0)
  have hg1c : Continuous g1 := by fun_prop
  have hg1Z : ∀ t, ∃ n : ℤ, g1 t = n * (2 * π) := fun t ↦ by
    have h1 := hL (t, 1)
    have h0 := hL (t, 0)
    have hF : F (t, 1) = F (t, 0) := by
      simp only [F, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero,
        Circle.exp_two_pi, Circle.exp_zero]
    rw [hF, ← h0] at h1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨n, by simp only [g1]; linarith⟩
  have hg10 : g1 0 = 2 * π := by
    simp only [g1, hL0, f0, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]; ring
  have hg11 : g1 1 = 0 := by
    let Γ : C(unitInterval, ℝ) := ⟨fun s ↦ L (1, s), by fun_prop⟩
    have hΓ : Γ = Circle.isCoveringMap_exp.liftPath (.const unitInterval c) (L (1, 0))
        (by rw [hL]; exact (H.apply_one _).symm) := by
      rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
      refine ⟨funext fun s ↦ ?_, rfl⟩
      simp only [Function.comp_apply, Γ, ContinuousMap.coe_mk, hL, F,
        ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply]
    have hC : ContinuousMap.const unitInterval (L (1, 0)) = Circle.isCoveringMap_exp.liftPath
        (.const unitInterval c) (L (1, 0)) (by rw [hL]; exact (H.apply_one _).symm) := by
      rw [Circle.isCoveringMap_exp.eq_liftPath_iff']
      refine ⟨funext fun s ↦ ?_, rfl⟩
      simp only [Function.comp_apply, ContinuousMap.const_apply, hL, F, ContinuousMap.coe_mk,
        ContinuousMap.Homotopy.apply_one]
    have := congrArg (fun Γ : C(unitInterval, ℝ) ↦ Γ 1) (hΓ.trans hC.symm)
    simp only [Γ, ContinuousMap.coe_mk, ContinuousMap.const_apply] at this
    simp only [g1, this, sub_self]
  obtain ⟨t, ht⟩ : π ∈ range g1 :=
    intermediate_value_univ 1 0 hg1c
      ⟨by rw [hg11]; exact pi_pos.le, by rw [hg10]; linarith [pi_pos]⟩
  obtain ⟨n, hn⟩ := hg1Z t
  rw [ht] at hn
  have h1 : (1 : ℝ) = 2 * n := by nlinarith [pi_pos]
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

theorem coe_exp_add (a s : ℝ) :
    (Circle.exp (a + s) : ℂ) = Complex.exp (a * Complex.I) * (Circle.exp s : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp]

theorem norm_sub_half_ne_zero (t : unitInterval) (θ : Circle) :
    Complex.I * (θ : ℂ) - (t : ℝ) / 2 ≠ 0 := by
  intro h
  have h1 : ‖Complex.I * (θ : ℂ)‖ = ‖((t : ℝ) / 2 : ℂ)‖ := by rw [sub_eq_zero.1 h]
  rw [norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg t.2.1, Complex.norm_ofNat] at h1
  linarith [t.2.2]

/-- The loop `θ ↦ (iθ - t/2)/|iθ - t/2|` of `S¹`, `t ∈ [0, 1]`: from `θ ↦ iθ` to the retraction of
the outer circle of `T` onto the circle about `1/2`. -/
def outerHomotopy : C(unitInterval × Circle, Circle) :=
  ⟨fun p ↦ unitOf _ (norm_sub_half_ne_zero p.1 p.2), continuous_unitOf
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).div_const _))
    _⟩

theorem coe_retractRight (z : standardPants) :
    (retractRight z : ℂ) = ((z : ℂ) - 1 / 2) / (‖(z : ℂ) - 1 / 2‖ : ℂ) := rfl

theorem coe_retractLeft (z : standardPants) :
    (retractLeft z : ℂ) = ((z : ℂ) + 1 / 2) / (‖(z : ℂ) + 1 / 2‖ : ℂ) := rfl

theorem coe_outerHomotopy (p : unitInterval × Circle) :
    (outerHomotopy p : ℂ) = (Complex.I * (p.2 : ℂ) - (p.1 : ℝ) / 2) /
      (‖Complex.I * (p.2 : ℂ) - (p.1 : ℝ) / 2‖ : ℂ) := rfl

theorem not_nullhomotopic_boundary_zero (γ : C(Circle, standardPants))
    (hv : ∀ θ, (γ θ : ℂ) = standardPantsBoundary 0 θ) : ¬γ.Nullhomotopic := fun hnull ↦ by
  refine not_nullhomotopic_of_rotation (retractRight.comp γ) π (fun s ↦ ?_) (hnull.comp_right _)
  have e1 : standardPantsBoundary 0 (Circle.exp s) - 1 / 2 = -((Circle.exp s : ℂ) / 4) := by
    show 1 / 2 - (Circle.exp s : ℂ) / 4 - 1 / 2 = _; ring
  rw [← Circle.coe_inj, ContinuousMap.comp_apply, coe_retractRight, hv, e1, coe_exp_add,
    Complex.exp_pi_mul_I, norm_neg, norm_div, Circle.norm_coe, Complex.norm_ofNat]
  push_cast; field_simp

theorem not_nullhomotopic_boundary_one (γ : C(Circle, standardPants))
    (hv : ∀ θ, (γ θ : ℂ) = standardPantsBoundary 1 θ) : ¬γ.Nullhomotopic := fun hnull ↦ by
  refine not_nullhomotopic_of_rotation (retractLeft.comp γ) 0 (fun s ↦ ?_) (hnull.comp_right _)
  have e1 : standardPantsBoundary 1 (Circle.exp s) + 1 / 2 = (Circle.exp s : ℂ) / 4 := by
    show -(1 / 2) + (Circle.exp s : ℂ) / 4 + 1 / 2 = _; ring
  rw [← Circle.coe_inj, ContinuousMap.comp_apply, coe_retractLeft, hv, e1, zero_add, norm_div,
    Circle.norm_coe, Complex.norm_ofNat]
  push_cast; field_simp

theorem not_nullhomotopic_outerHomotopy_zero :
    ¬(outerHomotopy.comp
      ((ContinuousMap.const Circle (0 : unitInterval)).prodMk (.id _))).Nullhomotopic :=
  not_nullhomotopic_of_rotation _ (π / 2) fun s ↦ by
    rw [← Circle.coe_inj]
    change (outerHomotopy ((0 : unitInterval), Circle.exp s) : ℂ) = _
    rw [coe_outerHomotopy, coe_exp_add]
    simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_div, sub_zero, norm_mul, Complex.norm_I,
      Circle.norm_coe, one_mul, Complex.ofReal_one, div_one]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    push_cast; ring

theorem not_nullhomotopic_boundary_two (γ : C(Circle, standardPants))
    (hv : ∀ θ, (γ θ : ℂ) = standardPantsBoundary 2 θ) : ¬γ.Nullhomotopic := fun hnull ↦ by
  let H : ContinuousMap.Homotopy
      (outerHomotopy.comp ((ContinuousMap.const Circle (0 : unitInterval)).prodMk (.id _)))
      (retractRight.comp γ) :=
    { toContinuousMap := outerHomotopy
      map_zero_left := fun θ ↦ rfl
      map_one_left := fun θ ↦ by
        change outerHomotopy ((1 : unitInterval), θ) = (retractRight.comp γ) θ
        have h2 : standardPantsBoundary 2 θ = Complex.I * (θ : ℂ) := rfl
        rw [← Circle.coe_inj, ContinuousMap.comp_apply, coe_retractRight, coe_outerHomotopy, hv, h2]
        simp only [Set.Icc.coe_one, Complex.ofReal_one] }
  obtain ⟨c, hc⟩ := hnull.comp_right retractRight
  exact not_nullhomotopic_outerHomotopy_zero ⟨c, ContinuousMap.Homotopic.trans ⟨H⟩ hc⟩

/-- The pants is read: the retraction `f : T → S¹` onto the circle about `1/2` is degenerate on the
identity pants of `T` (its three boundary curves are essential) and not degenerate on a map of `T`
into `T` that is not an embedding.
Catalogue: qt-def-degenerate-map-relative-to-a-pair-of-pants. -/
theorem exists_isPantsDegenerateOn_not :
    ∃ (f : C(standardPants, Circle)) (e e' : C(standardPants, standardPants)),
      f.IsPantsDegenerateOn e ∧ ¬f.IsPantsDegenerateOn e' := by
  refine ⟨retractRight, .id _, .const _ ⟨0, zero_mem_standardPants⟩,
    ⟨Topology.IsEmbedding.id, fun k γ hγ ↦ ?_, retractRight, .id _, ?_⟩, ?_⟩
  · have hv : ∀ θ, ((γ θ : standardPants) : ℂ) = standardPantsBoundary k θ := fun θ ↦ by
      obtain ⟨x, hx, hxγ⟩ := hγ θ
      rw [← hxγ]; exact hx
    fin_cases k
    · exact not_nullhomotopic_boundary_zero γ hv
    · exact not_nullhomotopic_boundary_one γ hv
    · exact not_nullhomotopic_boundary_two γ hv
  · rw [ContinuousMap.comp_id, ContinuousMap.id_comp]
  · rintro ⟨he, -⟩
    have h := @he.injective ⟨0, zero_mem_standardPants⟩ ⟨1, one_mem_standardPants⟩ rfl
    exact zero_ne_one (congrArg Subtype.val h)

section Canonical

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {B : Finset F}

theorem annulusDiagram_spec {n : ℕ} {t : ℤ} {q : Circle × ℝ} (hq : q ∈ annulusDiagram n t) :
    q ∈ univ ×ˢ Icc (-1 : ℝ) 1 ∧ q ≠ (1, -1) := by
  unfold annulusDiagram at hq
  split_ifs at hq with hn
  · obtain ⟨k, -, hk⟩ := mem_iUnion.1 hq
    rw [mem_singleton_iff] at hk
    have hk1 : ((k : ℕ) : ℝ) + 1 ≤ t.toNat := by exact_mod_cast k.2
    have hpos : (0 : ℝ) < (t.toNat : ℝ) + 1 := by positivity
    have hf0 : 0 < 2 * (((k : ℕ) : ℝ) + 1) / ((t.toNat : ℝ) + 1) := by positivity
    have hf1 : 2 * (((k : ℕ) : ℝ) + 1) / ((t.toNat : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨⟨trivial, by rw [hk]; linarith, by rw [hk]; linarith⟩, fun hq1 ↦ ?_⟩
    have h2 := congrArg Prod.snd hq1
    simp only at h2
    rw [h2] at hk; linarith
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hq
    obtain ⟨h, hh, rfl⟩ := hk
    refine ⟨⟨trivial, hh⟩, fun hq1 ↦ ?_⟩
    simp only [Prod.mk.injEq] at hq1
    obtain ⟨h1, rfl⟩ := hq1
    rw [Circle.exp_eq_one] at h1
    obtain ⟨z, hz⟩ := h1
    simp only [neg_add_cancel, mul_zero, zero_div, add_zero] at hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [div_eq_iff hn'.ne'] at hz
    have h2 : (2 * π) * (((k : ℕ) : ℝ) + 1 / 2) = (2 * π) * (z * n) := by linarith
    have h3 := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) h2
    have h4 : 2 * ((k : ℕ) : ℤ) + 1 = 2 * (z * n) := by
      exact_mod_cast (by linarith : 2 * ((k : ℕ) : ℝ) + 1 = 2 * ((z : ℝ) * (n : ℝ)))
    generalize z * (n : ℤ) = w at h4
    omega

/-- The empty curve system, over any marked set `B'`, is in canonical position for every
parametrised pants decomposition.
Catalogue: qt-def-canonical-position-of-a-reduced-multi-curve. -/
theorem empty_isInCanonicalPosition (P : ParametrizedPantsDecomposition 𝓝 F B) (B' : Finset F) :
    P.IsInCanonicalPosition (SimpleCurveSystem.empty 𝓝 F B') := by
  have hY : (⋃ c, (SimpleCurveSystem.empty 𝓝 F B').path c '' CurveDiagram.dom c) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx ↦ by
      obtain ⟨c, -⟩ := mem_iUnion.1 hx
      exact c.elim Fin.elim0 Fin.elim0
  refine ⟨0, 0, fun i ↦ ⟨fun _ ↦ le_rfl, ?_⟩, fun p ↦ ?_⟩
  · have h : annulusDiagram ((0 : Fin (P.d + P.s) → ℕ) i) ((0 : Fin (P.d + P.s) → ℤ) i) = ∅ := by
      simp only [annulusDiagram, Pi.zero_apply, ↓reduceIte, Int.toNat_zero, CharP.cast_eq_zero,
        zero_add, div_one, iUnion_of_empty]
    rw [hY, empty_inter, h, image_empty]
  · rw [hY, empty_inter, pantsDiagram_of_eq_zero
      (n := fun k ↦ (0 : Fin (P.d + P.s) → ℕ) (P.leg p k).1) (fun _ ↦ rfl), image_empty]

/-- No curve system, over any marked set `B'`, whose support contains a whole decomposing annulus
is in canonical position.
Catalogue: qt-def-canonical-position-of-a-reduced-multi-curve. -/
theorem not_isInCanonicalPosition_of_annulus_subset (P : ParametrizedPantsDecomposition 𝓝 F B)
    {B' : Finset F} (D : SimpleCurveSystem 𝓝 F B') (i : Fin (P.d + P.s))
    (h : P.annulus i '' univ ×ˢ Icc (-1) 1 ⊆ ⋃ c, D.path c '' CurveDiagram.dom c) :
    ¬P.IsInCanonicalPosition D := by
  rintro ⟨n, t, hA, -⟩
  have hb : ((1 : Circle), (-1 : ℝ)) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)) :=
    ⟨trivial, le_rfl, by norm_num⟩
  have hmem : P.annulus i (1, -1) ∈
      (⋃ c, D.path c '' CurveDiagram.dom c) ∩ P.annulus i '' univ ×ˢ Icc (-1) 1 :=
    ⟨h ⟨_, hb, rfl⟩, ⟨_, hb, rfl⟩⟩
  rw [(hA i).2] at hmem
  obtain ⟨q, hq, hq'⟩ := hmem
  obtain ⟨hqd, hqne⟩ := annulusDiagram_spec hq
  have key : (⟨q, hqd⟩ : ↥(univ ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ))) = ⟨(1, -1), hb⟩ :=
    (P.isEmbedding_annulus i).injective hq'
  exact hqne (congrArg Subtype.val key)

end Canonical

end SkeinSurfaceDehnThurstonParameter.Sanity
