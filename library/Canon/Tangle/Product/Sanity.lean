/-
Tests of `TangleB.IsProduct` and `TangleB.IsTensor`: a strand on top of a strand, a half circle on
top of a half circle, a half twist on top of a half twist, strands side by side; existence of the
product of tangles that are straight near their ends, and up to isotopy of any tangles with
matching ends, or matching words; the parallel strands as a unit of the product on both sides up
to isotopy; the independence of the product of the representatives of two fixed-end isotopy
classes, and of two classes up to isotopy with free ends; pairs of tangles without a product;
uniqueness, associativity and the interchange of the two operations; their ends, which match
because the product is a tangle, words of signs and images; invariance under changes of parametrisation; the tensor product on isotopy classes;
the relations between the elementary tangles: the two crossings on top of each other, the zigzag
of a cap and a cup, the generators of the braid groups and the braid relation, the removal of a
curl, for the positive and for the negative crossing, and the slide of a cap past a crossing.
-/
import Canon.Tangle.Product
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.ProductEnds
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.Gluing
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.Zigzag
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.TensorIsotopy
import Canon.Lemmas.Tangle.ProductUnit
import Canon.Lemmas.Tangle.ProductCongruence
import Canon.Lemmas.Tangle.IdentityLaw
import Canon.Lemmas.Tangle.BraidRelation
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.CapSlide
import Canon.Lemmas.Tangle.Mirror

namespace TangleB

open Set

/-! ### Products: examples -/

/-- A vertical strand run downwards, on top of a vertical strand run downwards over the same
point, is the vertical strand of the total height run downwards. -/
theorem exists_isProduct_strand (w h₁ h₂ a : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (ha : 0 < a)
    (haw : a < w) :
    ∃ T₁ T₂ T : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (a, 0, h₂ * (1 - t))) ∧
      (T.width = w ∧ T.height = h₁ + h₂ ∧ ∀ t, T.arc 0 t = (a, 0, (h₁ + h₂) * (1 - t))) ∧
      IsProduct T₁ T₂ T := by
  refine ⟨segment w h₁ a true hh₁ ha haw, segment w h₂ a true hh₂ ha haw,
    segment w (h₁ + h₂) a true (add_pos hh₁ hh₂) ha haw, ⟨rfl, rfl, fun _ => rfl⟩,
    ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl, rfl, fun x v => ?_, ?_⟩
  · rw [orientedCarrier_segment, orientedCarrier_segment]
    simp [segment, hh₁.le, hh₂.le]
  · ext ⟨p, v⟩
    rw [mem_union, mem_image_add_iff, orientedCarrier_segment, orientedCarrier_segment,
      orientedCarrier_segment]
    simp only [segment, mem_ofPred_eq, mem_Icc, Prod.fst_sub, Prod.snd_sub, sub_zero]
    constructor
    · rintro ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩
      rcases le_total p.2.2 h₂ with h8 | h8
      · exact Or.inl ⟨h1, h2, ⟨h3, h8⟩, h5, h6, h7⟩
      · exact Or.inr ⟨h1, h2, ⟨by linarith, by linarith⟩, h5, h6, h7⟩
    · rintro (⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩ | ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩)
      · exact ⟨h1, h2, ⟨h3, by linarith⟩, h5, h6, h7⟩
      · exact ⟨h1, h2, ⟨by linarith, by linarith⟩, h5, h6, h7⟩

/-- The upper half circle run from right to left, on top of the lower half circle run from left
to right with the same centre line and radius, is the round circle about the point where the
two boxes meet, run in the direction of the two half circles. -/
theorem exists_isProduct_halfCircles (w h₁ h₂ x r : ℝ) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hrh₁ : r < h₁) (hrh₂ : r < h₂) :
    ∃ (T₁ T₂ : TangleB 1 0) (T : TangleB 0 1),
      (T₁.width = w ∧ T₁.height = h₁ ∧
        ∀ t, T₁.arc 0 t = (x + r * Real.cos (Real.pi * t), 0, r * Real.sin (Real.pi * t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧
        ∀ t, T₂.arc 0 t =
          (x - r * Real.cos (Real.pi * t), 0, h₂ - r * Real.sin (Real.pi * t))) ∧
      (T.width = w ∧ T.height = h₁ + h₂ ∧
        ∀ t, T.circle 0 t =
          (x + r * Real.cos (2 * Real.pi * t), 0, h₂ + r * Real.sin (2 * Real.pi * t))) ∧
      IsProduct T₁ T₂ T := by
  refine ⟨halfCircleCap w h₁ x r false hr hx hxw hrh₁, halfCircleCup w h₂ x r true hr hx hxw hrh₂,
    roundCircle w (h₁ + h₂) x h₂ r hr hx hxw hrh₂ (by linarith), ⟨rfl, rfl, fun t => ?_⟩,
    ⟨rfl, rfl, fun t => ?_⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl, rfl, fun x' v => ?_, ?_⟩
  · simp [halfCircleCap, Curve.arch, signedRadius]
  · simp [halfCircleCup, Curve.arch, signedRadius, sub_eq_add_neg]
  · rw [mem_orientedCarrier_face_iff_of_one_arc _ (Or.inl rfl),
      mem_orientedCarrier_face_iff_of_one_arc _ (Or.inr rfl)]
    simp only [halfCircleCap, halfCircleCup, signedRadius, Curve.arch_zero, Curve.arch_one,
      Curve.deriv_arch_zero, Curve.deriv_arch_one, Bool.false_eq_true, if_false, if_true,
      Prod.mk.injEq, and_true, sub_neg_eq_add, mul_neg, neg_neg]
    rw [or_comm]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by linarith, h2⟩
      · exact Or.inr ⟨by linarith, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by linarith, h2⟩
      · exact Or.inr ⟨by linarith, h2⟩
  · rw [orientedCarrier_roundCircle, orientedCarrier_halfCircleCap, orientedCarrier_halfCircleCup,
      curveRays_circle]
    rfl

/-- Two strands that exchange their places by a half turn about the vertical axis between
them, on top of the same half turn, are the two strands that make a full turn about that
axis. -/
theorem exists_isProduct_halfTwists (h : ℝ) (hh : 0 < h) :
    ∃ T₁ T : TangleB 2 0,
      (T₁.width = 1 ∧ T₁.height = h ∧ ∀ t,
        T₁.arc 0 t = (1 / 2 - 1 / 4 * Real.cos (Real.pi * t),
          -(1 / 4 * Real.sin (Real.pi * t)), h * (1 - t)) ∧
        T₁.arc 1 t = (1 / 2 + 1 / 4 * Real.cos (Real.pi * t),
          1 / 4 * Real.sin (Real.pi * t), h * (1 - t))) ∧
      (T.width = 1 ∧ T.height = h + h ∧ ∀ t,
        T.arc 0 t = (1 / 2 - 1 / 4 * Real.cos (2 * Real.pi * t),
          -(1 / 4 * Real.sin (2 * Real.pi * t)), (h + h) * (1 - t)) ∧
        T.arc 1 t = (1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
          1 / 4 * Real.sin (2 * Real.pi * t), (h + h) * (1 - t))) ∧
      IsProduct T₁ T₁ T := by
  have hr0 : twoHelixRadius 0 = -(1 / 4) := by simp [twoHelixRadius]
  have hr1 : twoHelixRadius 1 = 1 / 4 := by simp [twoHelixRadius]
  have hd : ∀ (i : Fin 2) (t : ℝ),
      deriv ((twoHelix h hh Real.pi Real.sin_pi).arc i) t =
        (-(twoHelixRadius i * Real.pi * Real.sin (Real.pi * t)),
          twoHelixRadius i * Real.pi * Real.cos (Real.pi * t), -h) :=
    fun i t => deriv_helixStrand _ _ _ _ _
  refine ⟨twoHelix h hh Real.pi Real.sin_pi,
    twoHelix (h + h) (add_pos hh hh) (2 * Real.pi) Real.sin_two_pi,
    ⟨rfl, rfl, fun t => ⟨?_, ?_⟩⟩, ⟨rfl, rfl, fun t => ⟨?_, ?_⟩⟩, rfl, rfl, rfl, fun x v => ?_, ?_⟩
  · simp [twoHelix_arc, hr0, sub_eq_add_neg]
  · simp [twoHelix_arc, hr1]
  · simp [twoHelix_arc, hr0, sub_eq_add_neg]
  · simp [twoHelix_arc, hr1]
  · rw [mem_orientedCarrier_face_iff _ (Or.inl rfl), mem_orientedCarrier_face_iff _ (Or.inr rfl)]
    simp only [twoHelix_arc, hd, Fin.exists_fin_two, hr0, hr1, twoHelix_height]
    constructor
    · rintro (⟨t, rfl | rfl, hp, k, hk, rfl⟩ | ⟨t, rfl | rfl, hp, k, hk, rfl⟩)
      · simp [hh.ne'] at hp
      · refine Or.inr ⟨0, Or.inl rfl, ?_, k, hk, ?_⟩
        · simp at hp ⊢
          linarith
        · simp
      · simp [hh.ne'] at hp
      · refine Or.inl ⟨0, Or.inl rfl, ?_, k, hk, ?_⟩
        · simp at hp ⊢
          linarith
        · simp
    · rintro (⟨t, rfl | rfl, hp, k, hk, rfl⟩ | ⟨t, rfl | rfl, hp, k, hk, rfl⟩)
      · refine Or.inr ⟨1, Or.inr rfl, ?_, k, hk, ?_⟩
        · simp at hp ⊢
          linarith
        · simp
      · simp [hh.ne] at hp
      · refine Or.inl ⟨1, Or.inr rfl, ?_, k, hk, ?_⟩
        · simp at hp ⊢
          linarith
        · simp
      · simp [hh.ne] at hp
  · have hr : ∀ i : Fin 2, twoHelixRadius (1 - i) = -twoHelixRadius i := by
      intro i
      fin_cases i <;> simp [twoHelixRadius]
    have key : ∀ i : Fin 2,
        curveRays ((twoHelix (h + h) (add_pos hh hh) (2 * Real.pi) Real.sin_two_pi).arc i)
          (Icc 0 1) =
        curveRays ((twoHelix h hh Real.pi Real.sin_pi).arc (1 - i)) (Icc 0 1) ∪
          (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, h), q.2)) ''
            curveRays ((twoHelix h hh Real.pi Real.sin_pi).arc i) (Icc 0 1) := by
      intro i
      refine curveRays_Icc_of_double (0, 0, h) (fun t => ?_) (fun t => ?_)
      · simp only [twoHelix_arc, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
        exact ⟨by ring_nf, by ring_nf, by ring⟩
      · simp only [twoHelix_arc, hr, Prod.mk.injEq]
        rw [show Real.pi * (2 * t - 1) = 2 * Real.pi * t - Real.pi by ring, Real.cos_sub_pi,
          Real.sin_sub_pi]
        exact ⟨by ring, by ring, by ring⟩
    have e10 : (1 - 0 : Fin 2) = 1 := rfl
    have e11 : (1 - 1 : Fin 2) = 0 := rfl
    ext q
    simp only [orientedCarrier_eq_iUnion, mem_union, mem_iUnion, mem_image, key,
      Fin.exists_fin_two, IsEmpty.exists_iff, or_false]
    rw [e10, e11]
    constructor
    · rintro ((h1 | ⟨x, hx, rfl⟩) | (h1 | ⟨x, hx, rfl⟩))
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨x, Or.inl hx, rfl⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨x, Or.inr hx, rfl⟩
    · rintro ((h1 | h1) | ⟨x, hx | hx, rfl⟩)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)

/-! ### Products: existence -/

/-- Gluing: let two tangles of the same width be such that the end points of the first on its
bottom line are the end points of the second on its top line, with the same directions, and that
every arc of either is, near each of its two end points, a straight segment run at constant
velocity, with the same speed at both end points.  Then they have a product, and the product can
be chosen with the same property. -/
theorem exists_isProduct_of_straight_ends {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁)
    (T₂ : TangleB a₂ c₂) (hw : T₁.width = T₂.width)
    (hends : ∀ x v, ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔
      ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier)
    (h₁ : ∀ i, (∃ ε > 0, ∀ t : ℝ, |t| < ε → T₁.arc i t = T₁.arc i 0 + t • deriv (T₁.arc i) 0 ∧
        T₁.arc i (1 + t) = T₁.arc i 1 + t • deriv (T₁.arc i) 1) ∧
      ‖deriv (T₁.arc i) 0‖ = ‖deriv (T₁.arc i) 1‖)
    (h₂ : ∀ i, (∃ ε > 0, ∀ t : ℝ, |t| < ε → T₂.arc i t = T₂.arc i 0 + t • deriv (T₂.arc i) 0 ∧
        T₂.arc i (1 + t) = T₂.arc i 1 + t • deriv (T₂.arc i) 1) ∧
      ‖deriv (T₂.arc i) 0‖ = ‖deriv (T₂.arc i) 1‖) :
    ∃ (m n : ℕ) (T : TangleB m n), IsProduct T₁ T₂ T ∧
      ∀ i, (∃ ε > 0, ∀ t : ℝ, |t| < ε → T.arc i t = T.arc i 0 + t • deriv (T.arc i) 0 ∧
        T.arc i (1 + t) = T.arc i 1 + t • deriv (T.arc i) 1) ∧
      ‖deriv (T.arc i) 0‖ = ‖deriv (T.arc i) 1‖ := by
  obtain ⟨m, n, T, hT, hP⟩ := exists_isProduct_of_hasStraightEnds hw hends h₁ h₂
  exact ⟨m, n, T, hP, hT⟩

/-- Products of three tangles: let `P` be the property of a tangle that every arc is, near each
of its two end points, a straight segment run at constant velocity, with the same speed at both
end points.  If `T₁`, `T₂`, `T₃` have this property and the same width, and the ends of `T₁` and
`T₂` and those of `T₂` and `T₃` match, then there are products `T₁₂` of `T₁` and `T₂`, `T₂₃` of
`T₂` and `T₃`, and a tangle that is both a product of `T₁₂` and `T₃` and a product of `T₁` and
`T₂₃`. -/
theorem exists_isProduct_isProduct {a₁ c₁ a₂ c₂ a₃ c₃ : ℕ} (T₁ : TangleB a₁ c₁)
    (T₂ : TangleB a₂ c₂) (T₃ : TangleB a₃ c₃) (P : ∀ {a c : ℕ}, TangleB a c → Prop)
    (hP : ∀ {a c : ℕ} (T : TangleB a c), P T ↔
      ∀ i, (∃ ε > 0, ∀ t : ℝ, |t| < ε → T.arc i t = T.arc i 0 + t • deriv (T.arc i) 0 ∧
        T.arc i (1 + t) = T.arc i 1 + t • deriv (T.arc i) 1) ∧
      ‖deriv (T.arc i) 0‖ = ‖deriv (T.arc i) 1‖)
    (h₁ : P T₁) (h₂ : P T₂) (h₃ : P T₃) (hw₁₂ : T₁.width = T₂.width)
    (hw₂₃ : T₂.width = T₃.width)
    (hends₁₂ : ∀ x v, ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔
      ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier)
    (hends₂₃ : ∀ x v, ((x, 0, 0), v) ∈ T₂.orientedCarrier ↔
      ((x, 0, T₃.height), v) ∈ T₃.orientedCarrier) :
    ∃ (m₁₂ n₁₂ m₂₃ n₂₃ m n : ℕ) (T₁₂ : TangleB m₁₂ n₁₂) (T₂₃ : TangleB m₂₃ n₂₃) (T : TangleB m n),
      IsProduct T₁ T₂ T₁₂ ∧ IsProduct T₂ T₃ T₂₃ ∧ IsProduct T₁₂ T₃ T ∧ IsProduct T₁ T₂₃ T := by
  obtain ⟨m₁₂, n₁₂, T₁₂, hc₁₂, h₁₂⟩ :=
    exists_isProduct_of_hasStraightEnds hw₁₂ hends₁₂ ((hP T₁).1 h₁) ((hP T₂).1 h₂)
  obtain ⟨m₂₃, n₂₃, T₂₃, -, h₂₃⟩ :=
    exists_isProduct_of_hasStraightEnds hw₂₃ hends₂₃ ((hP T₂).1 h₂) ((hP T₃).1 h₃)
  obtain ⟨m, n, T, -, hT⟩ := exists_isProduct_of_hasStraightEnds (h₁₂.width_right.trans hw₂₃)
    (fun x v => (h₁₂.bottom_iff x v).trans (hends₂₃ x v)) hc₁₂ ((hP T₃).1 h₃)
  exact ⟨m₁₂, n₁₂, m₂₃, n₂₃, m, n, T₁₂, T₂₃, T, h₁₂, h₂₃, hT, (h₁₂.assoc h₂₃).1 hT⟩

/-- The product of two classes exists when the ends match: let two tangles have the same width,
and let the arcs of the first that start, or end, on its bottom line do so exactly at the points
over which an arc of the second ends, or starts, on its top line.  Then they are fixed-end
isotopic to tangles that have a product. -/
theorem exists_fixedEndIsotopic_isProduct_of_ends {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁)
    (T₂ : TangleB a₂ c₂) (hw : T₁.width = T₂.width)
    (hup : ∀ x, (∃ i, T₁.arc i 0 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 1 = (x, 0, T₂.height))
    (hdown : ∀ x, (∃ i, T₁.arc i 1 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 0 = (x, 0, T₂.height)) :
    ∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.FixedEndIsotopic S₁ ∧ T₂.FixedEndIsotopic S₂ ∧ IsProduct S₁ S₂ T :=
  exists_fixedEndIsotopic_isProduct hw hup hdown

/-- The product of two classes is defined exactly when the words match: for any two tangles,
there are a tangle isotopic to the first and a tangle isotopic to the second that have a product
if and only if the word of signs on the bottom line of the first is the word of signs on the top
line of the second.  The widths and the positions of the end points need not agree. -/
theorem exists_isotopic_isProduct_iff {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁)
    (T₂ : TangleB a₂ c₂) :
    (∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.IsotopicB S₁ ∧ T₂.IsotopicB S₂ ∧ IsProduct S₁ S₂ T) ↔ T₁.botWord = T₂.topWord := by
  constructor
  · rintro ⟨S₁, S₂, m, n, T, h₁, h₂, hT⟩
    rw [h₁.botWord_eq, h₂.topWord_eq]
    exact hT.botWord_eq_topWord
  · exact exists_isotopic_isProduct

/-- The parallel strands are a unit of the product on the bottom, up to isotopy: every tangle
is isotopic to a tangle `S` that has a product with the parallel strands of its word of signs
on the bottom line, put under it, and this product is isotopic to the tangle. -/
theorem exists_isProduct_strands_botWord_isotopic {a c : ℕ} (T : TangleB a c) :
    ∃ S P : TangleB a c, T.IsotopicB S ∧ IsProduct S (strands T.botWord) P ∧ P.IsotopicB T :=
  exists_isotopic_isProduct_strands T

/-- The parallel strands are a unit of the product on the top, up to isotopy: every tangle is
isotopic to a tangle `S` that has a product with the parallel strands of its word of signs on
the top line, put on top of it, and this product is isotopic to the tangle. -/
theorem exists_strands_topWord_isProduct_isotopic {a c : ℕ} (T : TangleB a c) :
    ∃ S P : TangleB a c, T.IsotopicB S ∧ IsProduct (strands T.topWord) S P ∧ P.IsotopicB T :=
  exists_isotopic_strands_isProduct T

/-- The identity law: every product of a tangle with parallel strands under it, and every
product of parallel strands with a tangle under them, is isotopic to that tangle. -/
theorem isProduct_strands_isotopic {a c : ℕ} (T P : TangleB a c) (w : List Bool) :
    (IsProduct T (strands w) P → P.IsotopicB T) ∧ (IsProduct (strands w) T P → P.IsotopicB T) :=
  ⟨fun h => h.isotopic_of_strands_right, fun h => h.isotopic_of_strands_left⟩

/-- The product does not depend on the representatives of the two factors in their fixed-end
isotopy classes: if `S₁` is fixed-end isotopic to `S₁'` and `S₂` to `S₂'`, every product of `S₁`
and `S₂` is fixed-end isotopic to every product of `S₁'` and `S₂'` with the same numbers of
components. Nothing is assumed on the way the arcs of the four factors meet the faces of their
boxes: they may arrive there, and pass the level where the factors are joined, in any slanted
direction, or tangent to the faces. -/
theorem isProduct_fixedEndIsotopic {a₁ c₁ a₂ c₂ m n : ℕ} {S₁ S₁' : TangleB a₁ c₁}
    {S₂ S₂' : TangleB a₂ c₂} {T T' : TangleB m n}
    (i₁ : S₁.FixedEndIsotopic S₁') (i₂ : S₂.FixedEndIsotopic S₂')
    (hT : IsProduct S₁ S₂ T) (hT' : IsProduct S₁' S₂' T') : T.FixedEndIsotopic T' :=
  hT.fixedEndIsotopic_congr hT' i₁ i₂

/-- The product gives rise to a product of classes of tangles up to isotopy with free ends, the
relation in which the boxes may be rescaled and the end points may slide along the top and
bottom lines: if `S₁` is isotopic with free ends to `S₁'` and `S₂` to `S₂'`, every product of
`S₁` and `S₂` is isotopic with free ends to every product of `S₁'` and `S₂'` with the same
numbers of components. Nothing is assumed on the way the arcs of the four factors meet the
faces of their boxes. -/
theorem isProduct_freeEndIsotopic {a₁ c₁ a₂ c₂ m n : ℕ} {S₁ S₁' : TangleB a₁ c₁}
    {S₂ S₂' : TangleB a₂ c₂} {T T' : TangleB m n}
    (i₁ : S₁.FreeEndIsotopic S₁') (i₂ : S₂.FreeEndIsotopic S₂')
    (hT : IsProduct S₁ S₂ T) (hT' : IsProduct S₁' S₂' T') : T.FreeEndIsotopic T' :=
  hT.freeEndIsotopic_congr hT' i₁ i₂

/-! ### Products: pairs of tangles without a product -/

/-- Two vertical strands standing over different points have no product. -/
theorem exists_not_isProduct_strand_of_ne {w h₁ h₂ a b : ℝ} (hab : a ≠ b) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) (ha : 0 < a) (haw : a < w) (hb : 0 < b) (hbw : b < w) :
    ∃ T₁ T₂ : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (b, 0, h₂ * (1 - t))) ∧
      ∀ (m n : ℕ) (T : TangleB m n), ¬ IsProduct T₁ T₂ T := by
  refine ⟨segment w h₁ a true hh₁ ha haw, segment w h₂ b true hh₂ hb hbw,
    ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, fun m n T h => ?_⟩
  have h1 := h.ends_iff a (0, 0, -1)
  rw [orientedCarrier_segment, orientedCarrier_segment] at h1
  have h2 : ((a, (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) ∈
      {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | q.1.1 = a ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc 0 h₁ ∧
        q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ if true then q.2.2.2 < 0 else 0 < q.2.2.2} :=
    ⟨rfl, rfl, ⟨le_rfl, hh₁.le⟩, rfl, rfl, by simp⟩
  exact hab (h1.1 h2).1

/-- A vertical strand run downwards and a vertical strand run upwards over the same point have
no product: their directions at the common end point are opposite. -/
theorem exists_not_isProduct_strand_of_direction {w h₁ h₂ a : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ha : 0 < a) (haw : a < w) :
    ∃ T₁ T₂ : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (a, 0, h₂ * t)) ∧
      ∀ (m n : ℕ) (T : TangleB m n), ¬ IsProduct T₁ T₂ T := by
  refine ⟨segment w h₁ a true hh₁ ha haw, segment w h₂ a false hh₂ ha haw,
    ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, fun m n T h => ?_⟩
  have h1 := h.ends_iff a (0, 0, -1)
  rw [orientedCarrier_segment, orientedCarrier_segment] at h1
  have h2 : ((a, (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) ∈
      {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | q.1.1 = a ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc 0 h₁ ∧
        q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ if true then q.2.2.2 < 0 else 0 < q.2.2.2} :=
    ⟨rfl, rfl, ⟨le_rfl, hh₁.le⟩, rfl, rfl, by simp⟩
  have h3 := (h1.1 h2).2.2.2.2.2
  simp at h3
  linarith

/-- The vertical strand of the total height run upwards is not a product of two vertical
strands run downwards: a product carries the directions of its factors. -/
theorem exists_not_isProduct_strand_reversed (w h₁ h₂ a : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ha : 0 < a) (haw : a < w) :
    ∃ T₁ T₂ T : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (a, 0, h₂ * (1 - t))) ∧
      (T.width = w ∧ T.height = h₁ + h₂ ∧ ∀ t, T.arc 0 t = (a, 0, (h₁ + h₂) * t)) ∧
      ¬ IsProduct T₁ T₂ T := by
  refine ⟨segment w h₁ a true hh₁ ha haw, segment w h₂ a true hh₂ ha haw,
    segment w (h₁ + h₂) a false (add_pos hh₁ hh₂) ha haw, ⟨rfl, rfl, fun _ => rfl⟩,
    ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, fun h => ?_⟩
  have h1 : ((a, (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (1 : ℝ))) ∈
      (segment w (h₁ + h₂) a false (add_pos hh₁ hh₂) ha haw).orientedCarrier := by
    rw [orientedCarrier_segment]
    exact ⟨rfl, rfl, ⟨le_rfl, (add_pos hh₁ hh₂).le⟩, rfl, rfl, by simp⟩
  rw [h.mem_orientedCarrier_iff, orientedCarrier_segment, orientedCarrier_segment] at h1
  rcases h1 with h1 | h1
  · have h2 := h1.2.2.2.2.2
    simp at h2
    linarith
  · have h2 := h1.2.2.2.2.2
    simp at h2
    linarith

/-- The upper half circle and the lower half circle, both run from left to right, have no
product: their directions at the common end points are opposite. -/
theorem exists_not_isProduct_halfCircles_of_direction (w h₁ h₂ x r : ℝ) (hr : 0 < r)
    (hx : r < x) (hxw : x + r < w) (hrh₁ : r < h₁) (hrh₂ : r < h₂) :
    ∃ T₁ T₂ : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧
        ∀ t, T₁.arc 0 t = (x - r * Real.cos (Real.pi * t), 0, r * Real.sin (Real.pi * t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧
        ∀ t, T₂.arc 0 t =
          (x - r * Real.cos (Real.pi * t), 0, h₂ - r * Real.sin (Real.pi * t))) ∧
      ∀ (m n : ℕ) (T : TangleB m n), ¬ IsProduct T₁ T₂ T := by
  refine ⟨halfCircleCap w h₁ x r true hr hx hxw hrh₁, halfCircleCup w h₂ x r true hr hx hxw hrh₂,
    ⟨rfl, rfl, fun t => ?_⟩, ⟨rfl, rfl, fun t => ?_⟩, fun m n T h => ?_⟩
  · simp [halfCircleCap, Curve.arch, signedRadius]
  · simp [halfCircleCup, Curve.arch, signedRadius, sub_eq_add_neg]
  have h1 := h.ends_iff (x - r) (0, 0, Real.pi * r)
  rw [mem_orientedCarrier_face_iff_of_one_arc _ (Or.inl rfl),
    mem_orientedCarrier_face_iff_of_one_arc _ (Or.inr rfl)] at h1
  simp only [halfCircleCap, halfCircleCup, signedRadius, Curve.arch_zero, Curve.arch_one,
    Curve.deriv_arch_zero, Curve.deriv_arch_one, if_true, Prod.mk.injEq, and_true, true_and,
    mul_neg, neg_neg, Prod.smul_mk, smul_eq_mul, mul_zero] at h1
  have h2 := h1.1 (Or.inl ⟨1, one_pos, by simp⟩)
  have hpr : 0 < Real.pi * r := mul_pos Real.pi_pos hr
  rcases h2 with ⟨k, hk, h3⟩ | ⟨h3, -⟩
  · have := mul_pos hk hpr
    linarith
  · linarith

/-- The order of the factors matters: the round circle, which is the product of the upper half
circle on top of the lower half circle, is not a product of the lower half circle on top of the
upper one. -/
theorem exists_not_isProduct_halfCircles_swap (w h₁ h₂ x r : ℝ) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hrh₁ : r < h₁) (hrh₂ : r < h₂) :
    ∃ (T₁ T₂ : TangleB 1 0) (T : TangleB 0 1),
      (T₁.width = w ∧ T₁.height = h₁ ∧
        ∀ t, T₁.arc 0 t = (x + r * Real.cos (Real.pi * t), 0, r * Real.sin (Real.pi * t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧
        ∀ t, T₂.arc 0 t =
          (x - r * Real.cos (Real.pi * t), 0, h₂ - r * Real.sin (Real.pi * t))) ∧
      (T.width = w ∧ T.height = h₁ + h₂ ∧
        ∀ t, T.circle 0 t =
          (x + r * Real.cos (2 * Real.pi * t), 0, h₂ + r * Real.sin (2 * Real.pi * t))) ∧
      ¬ IsProduct T₂ T₁ T := by
  refine ⟨halfCircleCap w h₁ x r false hr hx hxw hrh₁, halfCircleCup w h₂ x r true hr hx hxw hrh₂,
    roundCircle w (h₁ + h₂) x h₂ r hr hx hxw hrh₂ (by linarith), ⟨rfl, rfl, fun t => ?_⟩,
    ⟨rfl, rfl, fun t => ?_⟩, ⟨rfl, rfl, fun _ => rfl⟩, fun h => ?_⟩
  · simp [halfCircleCap, Curve.arch, signedRadius]
  · simp [halfCircleCup, Curve.arch, signedRadius, sub_eq_add_neg]
  have h1 : ((halfCircleCap w h₁ x r false hr hx hxw hrh₁).arc 0 0,
      (1 : ℝ) • deriv ((halfCircleCap w h₁ x r false hr hx hxw hrh₁).arc 0) 0) ∈
      (roundCircle w (h₁ + h₂) x h₂ r hr hx hxw hrh₂ (by linarith)).orientedCarrier := by
    rw [h.orientedCarrier_eq_union]
    exact Or.inl (mem_orientedCarrier_arc _ 0 (by simp) one_pos)
  rcases h1 with ⟨i, -⟩ | ⟨j, t, k, -, e⟩
  · exact i.elim0
  · have h2 := ((roundCircle w (h₁ + h₂) x h₂ r hr hx hxw hrh₂
      (by linarith)).circle_snd_snd_mem_Ioo j t).1
    have h3 := congrArg (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2) e
    simp only [halfCircleCap, Curve.arch_zero] at h3
    linarith

/-! ### Products: properties -/

/-- Two products of the same two tangles have the same box and the same oriented image. -/
theorem isProduct_unique {a₁ c₁ a₂ c₂ m n m' n' : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} {T' : TangleB m' n'} (h : IsProduct T₁ T₂ T) (h' : IsProduct T₁ T₂ T') :
    T.width = T'.width ∧ T.height = T'.height ∧ T.orientedCarrier = T'.orientedCarrier :=
  h.unique h'

/-- Two products of the same two tangles with the same numbers of arcs and of closed curves are
reparametrisations of each other: as an oriented tangle, the product is unique. -/
theorem isProduct_isReparam {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T T' : TangleB m n} (h : IsProduct T₁ T₂ T) (h' : IsProduct T₁ T₂ T') : T.IsReparam T' :=
  isReparam_of_orientedCarrier_eq (h.unique h').1 (h.unique h').2.1 (h.unique h').2.2

/-- The condition on the ends follows from the other ones: a tangle has no end points inside its
box, so two tangles whose stacked oriented images make up a tangle have matching ends. -/
theorem isProduct_iff_orientedCarrier_eq {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁}
    {T₂ : TangleB a₂ c₂} {T : TangleB m n} :
    IsProduct T₁ T₂ T ↔
      T₁.width = T₂.width ∧ T.width = T₂.width ∧ T.height = T₁.height + T₂.height ∧
        T.orientedCarrier =
          T₂.orientedCarrier ∪ (fun q => (q.1 + (0, 0, T₂.height), q.2)) '' T₁.orientedCarrier :=
  Supplements.isProduct_iff_orientedCarrier_eq

/-- A product exists only if the word of signs on the bottom of the upper factor is the word on
the top of the lower factor; the product then has the top word of the upper factor and the
bottom word of the lower factor. -/
theorem isProduct_words {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : IsProduct T₁ T₂ T) :
    T₁.botWord = T₂.topWord ∧ T.topWord = T₁.topWord ∧ T.botWord = T₂.botWord :=
  ⟨h.botWord_eq_topWord, h.topWord_eq, h.botWord_eq⟩

/-- The product is associative. -/
theorem isProduct_assoc {a₁ c₁ a₂ c₂ a₃ c₃ a₁₂ c₁₂ a₂₃ c₂₃ m n : ℕ} {T₁ : TangleB a₁ c₁}
    {T₂ : TangleB a₂ c₂} {T₃ : TangleB a₃ c₃} {T₁₂ : TangleB a₁₂ c₁₂} {T₂₃ : TangleB a₂₃ c₂₃}
    {T : TangleB m n} (h₁₂ : IsProduct T₁ T₂ T₁₂) (h₂₃ : IsProduct T₂ T₃ T₂₃) :
    IsProduct T₁₂ T₃ T ↔ IsProduct T₁ T₂₃ T :=
  h₁₂.assoc h₂₃

/-- The end points of a product on its bottom line are those of its lower factor, with the same
directions. -/
theorem isProduct_bottom_iff {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : IsProduct T₁ T₂ T) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ T.orientedCarrier ↔ ((x, 0, 0), v) ∈ T₂.orientedCarrier :=
  h.bottom_iff x v

/-- The end points of a product on its top line are those of its upper factor, with the same
directions. -/
theorem isProduct_top_iff {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : IsProduct T₁ T₂ T) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, T.height), v) ∈ T.orientedCarrier ↔ ((x, 0, T₁.height), v) ∈ T₁.orientedCarrier :=
  h.top_iff x v

/-- The image of a product is the image of the lower factor together with the image of the
upper factor moved up by the height of the lower one. -/
theorem isProduct_carrier {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : IsProduct T₁ T₂ T) :
    T.carrier = T₂.carrier ∪ (fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height)) '' T₁.carrier :=
  h.carrier_eq

/-- Being a product is unchanged by orientation-preserving changes of parametrisation of the
factors and of the product. -/
theorem isProduct_congr_isReparam {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ T₁' : TangleB a₁ c₁}
    {T₂ T₂' : TangleB a₂ c₂} {T T' : TangleB m n} (h₁ : T₁.IsReparam T₁') (h₂ : T₂.IsReparam T₂')
    (h : T.IsReparam T') : IsProduct T₁ T₂ T ↔ IsProduct T₁' T₂' T' :=
  isProduct_congr h₁ h₂ h

/-- Being a product depends on the arcs of the three tangles only through their restrictions to
the parameter interval `[0, 1]`. -/
theorem isProduct_congr_of_eqOn {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ T₁' : TangleB a₁ c₁}
    {T₂ T₂' : TangleB a₂ c₂} {T T' : TangleB m n}
    (hw₁ : T₁.width = T₁'.width) (hh₁ : T₁.height = T₁'.height)
    (harc₁ : ∀ i, EqOn (T₁.arc i) (T₁'.arc i) (Icc 0 1)) (hcirc₁ : ∀ j, T₁.circle j = T₁'.circle j)
    (hw₂ : T₂.width = T₂'.width) (hh₂ : T₂.height = T₂'.height)
    (harc₂ : ∀ i, EqOn (T₂.arc i) (T₂'.arc i) (Icc 0 1)) (hcirc₂ : ∀ j, T₂.circle j = T₂'.circle j)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i, EqOn (T.arc i) (T'.arc i) (Icc 0 1)) (hcirc : ∀ j, T.circle j = T'.circle j) :
    IsProduct T₁ T₂ T ↔ IsProduct T₁' T₂' T' :=
  isProduct_congr (isReparam_of_eqOn hw₁ hh₁ (fun i _ ht => (harc₁ i ht).symm)
      fun j t => (congrFun (hcirc₁ j) t).symm)
    (isReparam_of_eqOn hw₂ hh₂ (fun i _ ht => (harc₂ i ht).symm)
      fun j t => (congrFun (hcirc₂ j) t).symm)
    (isReparam_of_eqOn hw hh (fun i _ ht => (harc i ht).symm)
      fun j t => (congrFun (hcirc j) t).symm)

/-- In a product the directions over each point form a single open ray: two directions over the
same point differ by a positive factor. -/
theorem isProduct_direction_unique {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : IsProduct T₁ T₂ T) {p v v' : ℝ × ℝ × ℝ}
    (hv : (p, v) ∈ T₂.orientedCarrier)
    (hv' : (p - (0, 0, T₂.height), v') ∈ T₁.orientedCarrier) : ∃ k : ℝ, 0 < k ∧ v' = k • v :=
  T.exists_pos_smul_eq_of_mem_orientedCarrier (h.mem_orientedCarrier_iff.2 (Or.inl hv))
    (h.mem_orientedCarrier_iff.2 (Or.inr hv'))

/-! ### Tensor products: examples -/

/-- Two tangles of the same height have a tensor product: the tangle whose components are those
of the first, followed by those of the second moved to the right by the width of the first. -/
theorem exists_isTensor_of_height_eq {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.height = T₂.height) :
    ∃ T : TangleB (a₁ + a₂) (c₁ + c₂),
      (∀ i t, T.arc (Fin.castAdd a₂ i) t = T₁.arc i t) ∧
      (∀ i t, T.arc (Fin.natAdd a₁ i) t = T₂.arc i t + (T₁.width, 0, 0)) ∧
      (∀ j t, T.circle (Fin.castAdd c₂ j) t = T₁.circle j t) ∧
      (∀ j t, T.circle (Fin.natAdd c₁ j) t = T₂.circle j t + (T₁.width, 0, 0)) ∧
      IsTensor T₁ T₂ T :=
  ⟨tensor T₁ T₂ h, by simp, by simp, by simp, by simp, isTensor_tensor T₁ T₂ h⟩

/-- A vertical strand over `a` in a box of width `w₁`, to the left of a vertical strand over
`b` in a box of width `w₂`, gives the two vertical strands over `a` and `w₁ + b` in the box of
width `w₁ + w₂`. -/
theorem exists_isTensor_strand (w₁ w₂ h a b : ℝ) (hh : 0 < h) (ha : 0 < a) (haw : a < w₁)
    (hb : 0 < b) (hbw : b < w₂) :
    ∃ (T₁ T₂ : TangleB 1 0) (T : TangleB 2 0),
      (T₁.width = w₁ ∧ T₁.height = h ∧ ∀ t, T₁.arc 0 t = (a, 0, h * (1 - t))) ∧
      (T₂.width = w₂ ∧ T₂.height = h ∧ ∀ t, T₂.arc 0 t = (b, 0, h * (1 - t))) ∧
      (T.width = w₁ + w₂ ∧ T.height = h ∧ ∀ t,
        T.arc 0 t = (a, 0, h * (1 - t)) ∧ T.arc 1 t = (w₁ + b, 0, h * (1 - t))) ∧
      IsTensor T₁ T₂ T := by
  refine ⟨segment w₁ h a true hh ha haw, segment w₂ h b true hh hb hbw,
    tensor (segment w₁ h a true hh ha haw) (segment w₂ h b true hh hb hbw) rfl,
    ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun t => ⟨rfl, ?_⟩⟩,
    isTensor_tensor (segment w₁ h a true hh ha haw) (segment w₂ h b true hh hb hbw) rfl⟩
  refine (congrFun (tensor_arc_natAdd (segment w₁ h a true hh ha haw)
    (segment w₂ h b true hh hb hbw) rfl (0 : Fin 1)) t).trans ?_
  simp [segment, Curve.strand, add_comm]

/-- The tensor product is defined for any two isotopy classes: of two tangles, the second is
isotopic to a tangle that has a tensor product with the first. -/
theorem exists_isotopic_isTensor {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) :
    ∃ (T₂' : TangleB a₂ c₂) (T : TangleB (a₁ + a₂) (c₁ + c₂)),
      T₂.IsotopicB T₂' ∧ IsTensor T₁ T₂' T := by
  have h1 : T₁.height ≠ 0 := T₁.height_pos.ne'
  have h2 : T₂.height ≠ 0 := T₂.height_pos.ne'
  have hk : 0 < T₁.height / T₂.height := div_pos T₁.height_pos T₂.height_pos
  have hg : IsIncrDiffeo fun z : ℝ => T₁.height / T₂.height * z := by
    refine ⟨by fun_prop, fun t => ?_, fun y => ⟨y / (T₁.height / T₂.height), ?_⟩⟩
    · rw [deriv_const_mul_field]
      simpa using hk
    · exact mul_div_cancel₀ y hk.ne'
  have hheight : T₁.height = (T₂.rescale (fun x => x) (fun z => T₁.height / T₂.height * z)
      isIncrDiffeo_id hg rfl (by simp)).height :=
    (div_mul_cancel₀ T₁.height h2).symm
  exact ⟨_, _, (IsRescaling.isotopic ⟨_, _, isRescalingVia_rescale T₂ isIncrDiffeo_id hg rfl
    (by simp)⟩), isTensor_tensor T₁ _ hheight⟩

/-- The tensor product is well defined on classes: if the factors of two tensor products are
isotopic, factor by factor, then so are the tensor products; the same holds for isotopy with
fixed end points, where no box is rescaled, and for isotopy with free ends. -/
theorem isTensor_isotopic {a₁ c₁ a₂ c₂ : ℕ} {T₁ T₁' : TangleB a₁ c₁} {T₂ T₂' : TangleB a₂ c₂}
    {T T' : TangleB (a₁ + a₂) (c₁ + c₂)} (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁' T₂' T') :
    (T₁.IsotopicB T₁' → T₂.IsotopicB T₂' → T.IsotopicB T') ∧
      (T₁.FixedEndIsotopic T₁' → T₂.FixedEndIsotopic T₂' → T.FixedEndIsotopic T') ∧
      (T₁.FreeEndIsotopic T₁' → T₂.FreeEndIsotopic T₂' → T.FreeEndIsotopic T') :=
  ⟨h.isotopic h', h.fixedEndIsotopic h', h.freeEndIsotopic h'⟩

/-! ### Tensor products: pairs and triples of tangles that are not tensor products -/

/-- The order of the factors of a tensor product matters: for two vertical strands over
different points `a` and `b` of boxes of the same width `w`, the strands over `b` and `w + a`,
which are the second strand with the first to its right, are not a tensor product of the first
and the second. -/
theorem exists_not_isTensor_strand_swap {w h a b : ℝ} (hab : a ≠ b) (hh : 0 < h) (ha : 0 < a)
    (haw : a < w) (hb : 0 < b) (hbw : b < w) :
    ∃ (T₁ T₂ : TangleB 1 0) (T : TangleB 2 0),
      (T₁.width = w ∧ T₁.height = h ∧ ∀ t, T₁.arc 0 t = (a, 0, h * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h ∧ ∀ t, T₂.arc 0 t = (b, 0, h * (1 - t))) ∧
      (T.width = w + w ∧ T.height = h ∧ ∀ t,
        T.arc 0 t = (b, 0, h * (1 - t)) ∧ T.arc 1 t = (w + a, 0, h * (1 - t))) ∧
      ¬ IsTensor T₁ T₂ T := by
  refine ⟨segment w h a true hh ha haw, segment w h b true hh hb hbw,
    tensor (segment w h b true hh hb hbw) (segment w h a true hh ha haw) rfl,
    ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun t => ⟨rfl, ?_⟩⟩,
    fun h1 => ?_⟩
  · refine (congrFun (tensor_arc_natAdd (segment w h b true hh hb hbw)
      (segment w h a true hh ha haw) rfl (0 : Fin 1)) t).trans ?_
    simp [segment, Curve.strand, add_comm]
  have h2 := (h1.unique
    (isTensor_tensor (segment w h a true hh ha haw) (segment w h b true hh hb hbw) rfl)).2.2
  rw [orientedCarrier_tensor (segment w h b true hh hb hbw) (segment w h a true hh ha haw) rfl,
    orientedCarrier_tensor (segment w h a true hh ha haw) (segment w h b true hh hb hbw) rfl] at h2
  have h3 : ((a, (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) ∈
      (segment w h a true hh ha haw).orientedCarrier := by
    rw [orientedCarrier_segment]
    exact ⟨rfl, rfl, ⟨le_rfl, hh.le⟩, rfl, rfl, by simp⟩
  have h4 : ((a, (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) ∈
      (segment w h b true hh hb hbw).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
          (q.1 + ((segment w h b true hh hb hbw).width, 0, 0), q.2)) ''
          (segment w h a true hh ha haw).orientedCarrier := by
    rw [h2]
    exact Or.inl h3
  rw [mem_union, mem_image_add_iff, orientedCarrier_segment, orientedCarrier_segment] at h4
  rcases h4 with h4 | h4
  · exact hab h4.1
  · have h5 : a - w = a := h4.1
    linarith

/-- Vertical strands in boxes of different heights have no tensor product. -/
theorem exists_not_isTensor_strand_of_height_ne {w₁ w₂ h₁ h₂ a b : ℝ} (hne : h₁ ≠ h₂)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (ha : 0 < a) (haw : a < w₁) (hb : 0 < b) (hbw : b < w₂) :
    ∃ T₁ T₂ : TangleB 1 0,
      (T₁.width = w₁ ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w₂ ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (b, 0, h₂ * (1 - t))) ∧
      ∀ (m n : ℕ) (T : TangleB m n), ¬ IsTensor T₁ T₂ T :=
  ⟨segment w₁ h₁ a true hh₁ ha haw, segment w₂ h₂ b true hh₂ hb hbw, ⟨rfl, rfl, fun _ => rfl⟩,
    ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ _ h => hne h.height_eq⟩

/-! ### Tensor products: properties -/

/-- Two tensor products of the same two tangles have the same box and the same oriented
image. -/
theorem isTensor_unique {a₁ c₁ a₂ c₂ m n m' n' : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} {T' : TangleB m' n'} (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁ T₂ T') :
    T.width = T'.width ∧ T.height = T'.height ∧ T.orientedCarrier = T'.orientedCarrier :=
  h.unique h'

/-- Two tensor products of the same two tangles with the same numbers of arcs and of closed
curves are reparametrisations of each other: as an oriented tangle, the tensor product is
unique. -/
theorem isTensor_isReparam {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T T' : TangleB m n} (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁ T₂ T') : T.IsReparam T' :=
  isReparam_of_orientedCarrier_eq (h.unique h').1 (h.unique h').2.1 (h.unique h').2.2

/-- The words of signs of a tensor product are the words of the left factor followed by the
words of the right factor. -/
theorem isTensor_words {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : IsTensor T₁ T₂ T) :
    T.topWord = T₁.topWord ++ T₂.topWord ∧ T.botWord = T₁.botWord ++ T₂.botWord :=
  ⟨h.topWord_eq, h.botWord_eq⟩

/-- The tensor product is associative. -/
theorem isTensor_assoc {a₁ c₁ a₂ c₂ a₃ c₃ a₁₂ c₁₂ a₂₃ c₂₃ m n : ℕ} {T₁ : TangleB a₁ c₁}
    {T₂ : TangleB a₂ c₂} {T₃ : TangleB a₃ c₃} {T₁₂ : TangleB a₁₂ c₁₂} {T₂₃ : TangleB a₂₃ c₂₃}
    {T : TangleB m n} (h₁₂ : IsTensor T₁ T₂ T₁₂) (h₂₃ : IsTensor T₂ T₃ T₂₃) :
    IsTensor T₁₂ T₃ T ↔ IsTensor T₁ T₂₃ T :=
  h₁₂.assoc h₂₃

/-- The image of a tensor product is the image of the left factor together with the image of
the right factor moved to the right by the width of the left one. -/
theorem isTensor_carrier {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : IsTensor T₁ T₂ T) :
    T.carrier = T₁.carrier ∪ (fun p : ℝ × ℝ × ℝ => p + (T₁.width, 0, 0)) '' T₂.carrier :=
  h.carrier_eq

/-- Being a tensor product is unchanged by orientation-preserving changes of parametrisation of
the factors and of the tensor product. -/
theorem isTensor_congr_isReparam {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ T₁' : TangleB a₁ c₁}
    {T₂ T₂' : TangleB a₂ c₂} {T T' : TangleB m n} (h₁ : T₁.IsReparam T₁') (h₂ : T₂.IsReparam T₂')
    (h : T.IsReparam T') : IsTensor T₁ T₂ T ↔ IsTensor T₁' T₂' T' :=
  isTensor_congr h₁ h₂ h

/-- Being a tensor product depends on the arcs of the three tangles only through their
restrictions to the parameter interval `[0, 1]`. -/
theorem isTensor_congr_of_eqOn {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ T₁' : TangleB a₁ c₁}
    {T₂ T₂' : TangleB a₂ c₂} {T T' : TangleB m n}
    (hw₁ : T₁.width = T₁'.width) (hh₁ : T₁.height = T₁'.height)
    (harc₁ : ∀ i, EqOn (T₁.arc i) (T₁'.arc i) (Icc 0 1)) (hcirc₁ : ∀ j, T₁.circle j = T₁'.circle j)
    (hw₂ : T₂.width = T₂'.width) (hh₂ : T₂.height = T₂'.height)
    (harc₂ : ∀ i, EqOn (T₂.arc i) (T₂'.arc i) (Icc 0 1)) (hcirc₂ : ∀ j, T₂.circle j = T₂'.circle j)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i, EqOn (T.arc i) (T'.arc i) (Icc 0 1)) (hcirc : ∀ j, T.circle j = T'.circle j) :
    IsTensor T₁ T₂ T ↔ IsTensor T₁' T₂' T' :=
  isTensor_congr (isReparam_of_eqOn hw₁ hh₁ (fun i _ ht => (harc₁ i ht).symm)
      fun j t => (congrFun (hcirc₁ j) t).symm)
    (isReparam_of_eqOn hw₂ hh₂ (fun i _ ht => (harc₂ i ht).symm)
      fun j t => (congrFun (hcirc₂ j) t).symm)
    (isReparam_of_eqOn hw hh (fun i _ ht => (harc i ht).symm)
      fun j t => (congrFun (hcirc j) t).symm)

/-- The interchange law: with `T₁`, `T₂` in an upper row and `T₃`, `T₄` in a lower row, the
products of the two rows are the tensor products of the two columns. -/
theorem isProduct_isTensor_interchange {a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ m n : ℕ}
    {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T₃ : TangleB a₃ c₃} {T₄ : TangleB a₄ c₄}
    {A : TangleB m₁ n₁} {B : TangleB m₂ n₂} {C : TangleB m₃ n₃} {D : TangleB m₄ n₄} {T : TangleB m n}
    (hA : IsTensor T₁ T₂ A) (hB : IsTensor T₃ T₄ B) (hC : IsProduct T₁ T₃ C)
    (hD : IsProduct T₂ T₄ D) : IsProduct A B T ↔ IsTensor C D T :=
  IsProduct.interchange hA hB hC hD

/-! ### The elementary tangles -/

/-- Turaev's move `X₊ · X₋ = id ⊗ id = X₋ · X₊`: a crossing of two strands directed upwards has a
product with the opposite crossing; every such product with two arcs and no closed curve is
isotopic to two vertical strands directed upwards; and these are a tensor product of one strand
with one strand. -/
theorem isProduct_crossing_crossing (pos : Bool) :
    (∃ T : TangleB 2 0, IsProduct (crossing pos true true) (crossing (!pos) true true) T) ∧
      (∀ T : TangleB 2 0, IsProduct (crossing pos true true) (crossing (!pos) true true) T →
        T.IsotopicB (strands [false, false])) ∧
      IsTensor (strands [false]) (strands [false]) (strands [false, false]) :=
  ⟨⟨_, isProduct_doubleCrossing pos⟩, fun _ hT =>
    (isProduct_isReparam hT (isProduct_doubleCrossing pos)).fixedEndIsotopic.isotopic.trans
      (isotopic_doubleCrossing pos),
    isTensor_strands [false] [false] (by simp) (by simp)⟩

/-- Turaev's move `(max ⊗ id) · (id ⊗ min) = id = (id ⊗ max) · (min ⊗ id)`: a cap with a vertical
strand to its right has a product with a vertical strand with a cup to its right, a vertical
strand with a cap to its right has a product with a cup with a vertical strand to its right, and
every such product with one arc and no closed curve is isotopic with free ends to one vertical
strand, for either direction of the arc. -/
theorem isProduct_cap_cup (up : Bool) :
    (∃ (A B : TangleB 2 0) (Z : TangleB 1 0), IsTensor (cap up) (strands [!up]) A ∧
      IsTensor (strands [!up]) (cup up) B ∧ IsProduct A B Z) ∧
    (∃ (A B : TangleB 2 0) (Z : TangleB 1 0), IsTensor (strands [!up]) (cap (!up)) A ∧
      IsTensor (cup (!up)) (strands [!up]) B ∧ IsProduct A B Z) ∧
    ∀ (A B : TangleB 2 0) (Z : TangleB 1 0), IsProduct A B Z →
      IsTensor (cap up) (strands [!up]) A ∧ IsTensor (strands [!up]) (cup up) B ∨
        IsTensor (strands [!up]) (cap (!up)) A ∧ IsTensor (cup (!up)) (strands [!up]) B →
      Z.FreeEndIsotopic (strands [!up]) :=
  ⟨exists_isProduct_cap_cup up, exists_isProduct_cup_cap up, fun _ _ _ hZ h =>
    h.elim (fun h => freeEndIsotopic_strands_of_isProduct_cap_cup up h.1 h.2 hZ)
      fun h => freeEndIsotopic_strands_of_isProduct_cup_cap up h.1 h.2 hZ⟩

/-- The generators of the braid groups and their inverses, `id ⊗ ⋯ ⊗ id ⊗ X± ⊗ id ⊗ ⋯ ⊗ id`: a
crossing of two strands directed upwards can be placed to the right of the strands of a word `u`
and the result to the left of the strands of a word `v`; the words of signs of the result on
both lines are `u`, two letters for the crossing, and `v`. -/
theorem exists_isTensor_strands_crossing (u v : List Bool) (pos : Bool) :
    ∃ (A : TangleB (u.length + 2) 0) (B : TangleB (u.length + 2 + v.length) 0),
      IsTensor (strands u) (crossing pos true true) A ∧ IsTensor A (strands v) B ∧
      B.topWord = u ++ [false, false] ++ v ∧ B.botWord = u ++ [false, false] ++ v := by
  obtain ⟨A, hA⟩ := exists_isTensor (strands u) (crossing pos true true) rfl
  obtain ⟨B, hB⟩ := exists_isTensor A (strands v) (hA.height_left.trans rfl)
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · rw [hB.topWord_eq, hA.topWord_eq, strands_topWord, strands_topWord, crossing_topWord]
    rfl
  · rw [hB.botWord_eq, hA.botWord_eq, strands_botWord, strands_botWord, crossing_botWord]
    rfl

/-- Turaev's move `(X ⊗ id) · (id ⊗ X) · (X ⊗ id) = (id ⊗ X) · (X ⊗ id) · (id ⊗ X)`, the braid
relation, for `X = X₊` and for `X = X₋` with all strands directed upwards: for a crossing with
a vertical strand to its right, `A`, and a vertical strand with a crossing to its right, `B`,
the two triple products exist, and every product of a product of `A` and `B` with `A` is
fixed-end isotopic to every product of a product of `B` and `A` with `B`. -/
theorem isProduct_braid_relation (pos : Bool) :
    (∃ (A B P Q P' Q' : TangleB 3 0), IsTensor (crossing pos true true) (strands [false]) A ∧
      IsTensor (strands [false]) (crossing pos true true) B ∧ IsProduct A B P ∧
      IsProduct P A Q ∧ IsProduct B A P' ∧ IsProduct P' B Q') ∧
    ∀ (A B P Q P' Q' : TangleB 3 0), IsTensor (crossing pos true true) (strands [false]) A →
      IsTensor (strands [false]) (crossing pos true true) B → IsProduct A B P →
      IsProduct P A Q → IsProduct B A P' → IsProduct P' B Q' → Q.FixedEndIsotopic Q' := by
  refine ⟨?_, fun _ _ _ _ _ _ hA hB hP hQ hP' hQ' =>
    fixedEndIsotopic_of_isProduct_braid pos hA hB hP hQ hP' hQ'⟩
  obtain ⟨A, hA⟩ := exists_isTensor (crossing pos true true) (strands [false]) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (strands [false]) (crossing pos true true) rfl
  obtain ⟨P, hP, hQ⟩ := exists_isProduct_braidLeft pos hA hB
  obtain ⟨P', hP', hQ'⟩ := exists_isProduct_braidRight pos hA hB
  exact ⟨A, B, P, braidLeft pos, P', braidRight pos, hA, hB, hP, hQ, hP', hQ'⟩

/-- Turaev's move `(id ⊗ max) · (X₊ ⊗ id) · (id ⊗ min) = id`, the removal of a curl: a downward
strand with a leftward cap to its right, `A`, on top of a positive crossing of two downward
strands with an upward strand to its right, `B`, on top of a downward strand with a rightward
cup to its right, `C`, make one arc; these products exist, and every product of `A` with a
product of `B` and `C` is isotopic with free ends to one vertical strand directed downwards. -/
theorem isProduct_curl :
    (∃ (A : TangleB 2 0) (B : TangleB 3 0) (C P : TangleB 2 0) (Q : TangleB 1 0),
      IsTensor (strands [true]) (cap false) A ∧
      IsTensor (crossing true false false) (strands [false]) B ∧
      IsTensor (strands [true]) (cup true) C ∧ IsProduct B C P ∧ IsProduct A P Q) ∧
    ∀ (A : TangleB 2 0) (B : TangleB 3 0) (C P : TangleB 2 0) (Q : TangleB 1 0),
      IsTensor (strands [true]) (cap false) A →
      IsTensor (crossing true false false) (strands [false]) B →
      IsTensor (strands [true]) (cup true) C → IsProduct B C P → IsProduct A P Q →
      Q.FreeEndIsotopic (strands [true]) := by
  refine ⟨?_, fun _ _ _ _ _ hA hB hC hP hQ =>
    freeEndIsotopic_strands_of_isProduct_curl hA hB hC hP hQ⟩
  obtain ⟨A, hA⟩ := exists_isTensor (strands [true]) (cap false) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (crossing true false false) (strands [false]) rfl
  obtain ⟨C, hC⟩ := exists_isTensor (strands [true]) (cup true) rfl
  exact ⟨A, B, C, posCurlBase, posCurl, hA, hB, hC, isProduct_posCurlBase hB hC,
    isProduct_posCurl hA⟩

/-- Turaev's move `(id ⊗ max) · (X₋ ⊗ id) · (id ⊗ min) = id`, the removal of a curl with the
negative crossing: with `A` and `C` as for the positive crossing and with `B` a negative crossing
of two downward strands with an upward strand to its right, the products exist, and every
product of `A` with a product of `B` and `C` is isotopic with free ends to one vertical strand
directed downwards. -/
theorem isProduct_curl_neg :
    (∃ (A : TangleB 2 0) (B : TangleB 3 0) (C P : TangleB 2 0) (Q : TangleB 1 0),
      IsTensor (strands [true]) (cap false) A ∧
      IsTensor (crossing false false false) (strands [false]) B ∧
      IsTensor (strands [true]) (cup true) C ∧ IsProduct B C P ∧ IsProduct A P Q) ∧
    ∀ (A : TangleB 2 0) (B : TangleB 3 0) (C P : TangleB 2 0) (Q : TangleB 1 0),
      IsTensor (strands [true]) (cap false) A →
      IsTensor (crossing false false false) (strands [false]) B →
      IsTensor (strands [true]) (cup true) C → IsProduct B C P → IsProduct A P Q →
      Q.FreeEndIsotopic (strands [true]) := by
  refine ⟨?_, fun _ _ _ _ _ hA hB hC hP hQ =>
    freeEndIsotopic_strands_of_isProduct_curl_neg hA hB hC hP hQ⟩
  obtain ⟨A, hA⟩ := exists_isTensor (strands [true]) (cap false) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (crossing false false false) (strands [false]) rfl
  obtain ⟨C, hC⟩ := exists_isTensor (strands [true]) (cup true) rfl
  exact ⟨A, B, C, posCurlBase.mirror, posCurl.mirror, hA, hB, hC,
    isProduct_mirror_posCurlBase hB hC, isProduct_mirror_posCurl hA⟩

/-- Turaev's moves `(id ⊗ max) · (X± ⊗ id) = (max ⊗ id) · (id ⊗ X∓)`, the slide of a cap past a
crossing: for an upward strand with a rightward cap to its right, `A`, a crossing with a
downward strand to its right, `B`, a rightward cap with an upward strand to its right, `A'`,
and an upward strand with the opposite crossing to its right, `B'`, the products of `A` on top
of `B` and of `A'` on top of `B'` exist, and every product of the first kind is isotopic with
free ends to every product of the second kind. -/
theorem isProduct_cap_slide (pos : Bool) :
    (∃ (A A' : TangleB 2 0) (B B' : TangleB 3 0) (Q Q' : TangleB 2 0),
      IsTensor (strands [false]) (cap true) A ∧
      IsTensor (crossing pos true true) (strands [true]) B ∧
      IsTensor (cap true) (strands [false]) A' ∧
      IsTensor (strands [false]) (crossing (!pos) true false) B' ∧
      IsProduct A B Q ∧ IsProduct A' B' Q') ∧
    ∀ (A A' : TangleB 2 0) (B B' : TangleB 3 0) (Q Q' : TangleB 2 0),
      IsTensor (strands [false]) (cap true) A →
      IsTensor (crossing pos true true) (strands [true]) B →
      IsTensor (cap true) (strands [false]) A' →
      IsTensor (strands [false]) (crossing (!pos) true false) B' →
      IsProduct A B Q → IsProduct A' B' Q' → Q.FreeEndIsotopic Q' := by
  refine ⟨?_, fun _ _ _ _ _ _ hA hB hA' hB' hQ hQ' =>
    freeEndIsotopic_of_isProduct_capSlide pos hA hB hA' hB' hQ hQ'⟩
  obtain ⟨A, hA⟩ := exists_isTensor (strands [false]) (cap true) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (crossing pos true true) (strands [true]) rfl
  obtain ⟨A', hA'⟩ := exists_isTensor (cap true) (strands [false]) rfl
  obtain ⟨B', hB'⟩ := exists_isTensor (strands [false]) (crossing (!pos) true false) rfl
  exact ⟨A, A', B, B', _, _, hA, hB, hA', hB', isProduct_capSlide_zero pos hA hB,
    isProduct_capSlide_one pos hA' hB'⟩

end TangleB
