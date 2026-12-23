/-
The passages of a plumbed link with circles of dots near the end of the squeeze.
-/
import Canon.Trisection.Proofs.Algebra.Absorption
import Canon.Trisection.Proofs.Evaluation.ExtendedReading
import Canon.Trisection.Proofs.Evaluation.PassageSystem
import Canon.Trisection.Proofs.Evaluation.SqueezeStage

/-!
# The passages near the end of the squeeze

At a stage near the end of the squeeze the crossings of a read link with the circles of its dots
are those of the link of the data with the strands over the bundles, and along every component
they come in the order of that link.

## Main definitions

* `HandleCalculus.crossingPass`: the passage of a crossing at a component and a parameter.
* `HandleCalculus.passageStart`: the windows of the parameters.

## Main results

* `HandleCalculus.IsExtendedReading.hasPassageSystem`: they are all the double points.
* `HandleCalculus.IsExtendedReading.lists_sorted`, `…mem_lists`: their order.
-/

noncomputable section

open Set
open Function (Injective)
open scoped Real

namespace HandleCalculus

open Canon.Link (planeCross)

variable {p q : ℕ} {P : PlumbingCharts (p + q)} {M : Canon.Link}
  {F : HandleForm p q M.numComponents} {place : F.Meet → Fin M.numComponents × ℝ}
  {E : F.ExtraStrands} {placeX : (Σ i, Fin (E.num i)) → Fin M.numComponents × ℝ}

variable (place placeX) in
/-- The passage at a crossing: its component among those of the link and the circles of the dots,
and its parameter, taken from the branches `tp` of the pairs and `td` of the circles. -/
def crossingPass
    (tp : (Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i)) →
      (Σ i, Fin (F.m i)) ⊕ (Σ i, Fin (E.num i)) → ℝ × ℝ)
    (td : (Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i)) → Bool → ℝ × ℝ) :
    E.Crossing × Bool → Fin (M.numComponents + q) × ℝ
  | (.inl (.inl ⟨i, t, l⟩), true) =>
    (Fin.castAdd q (place (.inl (.inr ⟨i, l⟩))).1, (tp (.inl ⟨i, t⟩) (.inl ⟨i, l⟩)).2)
  | (.inl (.inl ⟨i, t, l⟩), false) =>
    (Fin.castAdd q (place (.inl (.inl ⟨i, t⟩))).1, (tp (.inl ⟨i, t⟩) (.inl ⟨i, l⟩)).1)
  | (.inr ⟨i, t, x⟩, true) =>
    (Fin.castAdd q (placeX ⟨i, x⟩).1, (tp (.inr ⟨i, t⟩) (.inr ⟨i, x⟩)).2)
  | (.inr ⟨i, t, x⟩, false) =>
    (Fin.castAdd q (place (.inr ⟨i, t⟩)).1, (tp (.inr ⟨i, t⟩) (.inr ⟨i, x⟩)).1)
  | (.inl (.inr (w, b)), o) =>
    if b = o then (Fin.castAdd q (place (.inr w)).1, (td (.inr w) b).1)
    else (Fin.natAdd M.numComponents w.1, (td (.inr w) b).2)

variable (M) in
/-- The windows of the parameters start a little below zero on the strands and at a quarter on
the circles. -/
def passageStart (q : ℕ) (η : ℝ) : Fin (M.numComponents + q) → ℝ :=
  Fin.append (fun _ => -η) fun _ => 1 / 4

namespace IsExtendedReading

variable (hX : IsExtendedReading P M F place E placeX) (hR : IsPlumbedReading P M F place)
  {θ : (Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i)) → Bool → ℝ}
  {tp : (Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i)) →
    (Σ i, Fin (F.m i)) ⊕ (Σ i, Fin (E.num i)) → ℝ × ℝ}
  {td : (Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i)) → Bool → ℝ × ℝ} {e η : ℝ}
  (hS : hX.isArcPoints.IsSqueezeStage θ tp td e η)

omit hX hR in
/-- The component of a passage. -/
theorem fst_crossingPass (x : E.Crossing × Bool) : (crossingPass place placeX tp td x).1 =
    Sum.elim (fun y => Fin.castAdd q (Sum.elim place placeX y).1) (Fin.natAdd M.numComponents)
      (E.placeOf x) := by
  obtain ⟨(⟨i, t, l⟩ | ⟨w, b⟩) | ⟨i, t, l⟩, o⟩ := x <;> cases o <;>
    first
    | rfl
    | (cases b <;> rfl)

include hS in
/-- The parameter of a passage is near the place of its meeting. -/
theorem near_crossingPass (x : E.Crossing × Bool) {y : F.Meet ⊕ Σ i, Fin (E.num i)}
    (hy : E.placeOf x = .inl y) :
    |(crossingPass place placeX tp td x).2 - (Sum.elim place placeX y).2| < η := by
  obtain ⟨(⟨i, t, l⟩ | ⟨w, b⟩) | ⟨i, t, l⟩, o⟩ := x
  · cases o <;> (obtain rfl := Sum.inl_injective hy)
    exacts [(hS.near_pair (.inl ⟨i, t⟩) (.inl ⟨i, l⟩) rfl).1,
      (hS.near_pair (.inl ⟨i, t⟩) (.inl ⟨i, l⟩) rfl).2]
  · cases o <;> cases b
    all_goals first
      | exact absurd hy Sum.inr_ne_inl
      | (obtain rfl := Sum.inl_injective hy
         exact (hS.near_dot (.inr w) _).1)
  · cases o <;> (obtain rfl := Sum.inl_injective hy)
    exacts [(hS.near_pair (.inr ⟨i, t⟩) (.inr ⟨i, l⟩) rfl).1,
      (hS.near_pair (.inr ⟨i, t⟩) (.inr ⟨i, l⟩) rfl).2]

include hS in
/-- The parameters on the circles are in their window. -/
theorem mem_window_circle (x : E.Crossing × Bool) {i : Fin q} (hi : E.placeOf x = .inr i) :
    (crossingPass place placeX tp td x).2 ∈ Ioo (1 / 4 : ℝ) (5 / 4) := by
  obtain ⟨(⟨i', t, l⟩ | ⟨w, b⟩) | ⟨i', t, l⟩, o⟩ := x
  · cases o <;> simp [HandleForm.ExtraStrands.placeOf, HandleForm.passageOf] at hi
  · have key : ∀ b', (td (.inr w) b').2 ∈ Ioo (1 / 4 : ℝ) (5 / 4) := fun b' => by
      have h1 := abs_lt.1 (hS.near_dot (.inr w) b').2
      have h2 := hS.margin_dot (.inr w) b'
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    cases o <;> cases b
    all_goals first
      | exact absurd hi Sum.inl_ne_inr
      | exact key _
  · cases o <;> simp [HandleForm.ExtraStrands.placeOf] at hi

omit hR in
include hX in
/-- A component lists exactly the passages on it. -/
theorem mem_lists (i : Fin (M.numComponents + q)) (x : E.Crossing × Bool) :
    x ∈ Fin.append E.strand E.circle i ↔ (crossingPass place placeX tp td x).1 = i := by
  rw [fst_crossingPass]
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left, HandleForm.ExtraStrands.strand, List.mem_flatMap]
    constructor
    · rintro ⟨y, hy, hx⟩
      rw [(E.mem_places x (.inl y)).1 hx, Sum.elim_inl, (hX.mem_meets j y).1 hy]
    · intro hx
      rcases hp : E.placeOf x with y | i
      · rw [hp] at hx
        exact ⟨y, (hX.mem_meets j y).2 (Fin.castAdd_injective _ _ hx),
          (E.mem_places x (.inl y)).2 hp⟩
      · rw [hp, Sum.elim_inr] at hx
        exact absurd (congrArg Fin.val hx) (by simp; omega)
  | right i =>
    rw [Fin.append_right]
    constructor
    · intro hx
      rw [(E.mem_places x (.inr i)).1 hx, Sum.elim_inr]
    · intro hx
      rcases hp : E.placeOf x with y | i'
      · rw [hp, Sum.elim_inl] at hx
        exact absurd (congrArg Fin.val hx) (by simp; omega)
      · rw [hp, Sum.elim_inr] at hx
        obtain rfl := Fin.natAdd_injective _ _ hx
        exact (E.mem_places x (.inr i')).2 hp

include hS hR in
/-- The passages at one meeting come in the order of their parameters. -/
theorem linkMeet_sorted (y : F.Meet ⊕ Σ i, Fin (E.num i)) :
    (E.linkMeet y).Pairwise fun x x' =>
      (crossingPass place placeX tp td x).2 < (crossingPass place placeX tp td x').2 := by
  rcases y with ((⟨i, t⟩ | ⟨i, l⟩) | ⟨i, t⟩) | ⟨i, l⟩
  · simp only [HandleForm.ExtraStrands.linkMeet, HandleForm.linkMeet, HandleForm.signOrder,
      List.pairwise_map]
    have hne := hX.isArcPoints.transverse_below (.inl ⟨i, t⟩)
    split_ifs with hs
    · exact List.pairwise_ofFn.2 fun j j' hj => hS.lt_below (.inl ⟨i, t⟩) (.inl ⟨i, j⟩)
        (.inl ⟨i, j'⟩) rfl rfl (mul_lt_mul_of_pos_left (hR.beta_lt i hj)
          ((hR.signA_eq_one ⟨i, t⟩).1 hs))
    · refine List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun j j' hj => ?_)
      exact hS.lt_below (.inl ⟨i, t⟩) (.inl ⟨i, j'⟩) (.inl ⟨i, j⟩) rfl rfl
        (mul_lt_mul_of_neg_left (hR.beta_lt i hj)
          (lt_of_le_of_ne (not_lt.1 fun h => hs ((hR.signA_eq_one ⟨i, t⟩).2 h)) hne))
  · simp only [HandleForm.ExtraStrands.linkMeet, HandleForm.linkMeet, HandleForm.signOrder,
      List.pairwise_map]
    have hne := hX.isArcPoints.transverse_above (.inl ⟨i, l⟩)
    split_ifs with hs
    · exact List.pairwise_ofFn.2 fun j j' hj => hS.lt_above (.inl ⟨i, l⟩) (.inl ⟨i, j⟩)
        (.inl ⟨i, j'⟩) rfl rfl (mul_lt_mul_of_neg_left (hR.alpha_lt i hj)
          ((hR.signB_eq_one ⟨i, l⟩).1 hs))
    · refine List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun j j' hj => ?_)
      exact hS.lt_above (.inl ⟨i, l⟩) (.inl ⟨i, j'⟩) (.inl ⟨i, j⟩) rfl rfl
        (mul_lt_mul_of_pos_left (hR.alpha_lt i hj)
          (lt_of_le_of_ne' (not_lt.1 fun h => hs ((hR.signB_eq_one ⟨i, l⟩).2 h)) hne))
  · have hne : IsArcPoints.belowSlope P M (F.belowPlace place) F.belowHandle (.inr ⟨i, t⟩) ≠ 0 :=
      hX.isArcPoints.transverse_below _
    simp only [HandleForm.ExtraStrands.linkMeet, HandleForm.linkMeet, HandleForm.alphaBefore,
      hR.alphaFirst_eq, beq_true, decide_eq_true_eq]
    split_ifs with hs
    · have hpos : 0 < IsArcPoints.belowSlope P M (F.belowPlace place) F.belowHandle (.inr ⟨i, t⟩) :=
        (hR.signW_eq_one ⟨i, t⟩).1 hs
      refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun x x' hx =>
        hS.lt_below (.inr ⟨i, t⟩) (.inr ⟨i, x⟩) (.inr ⟨i, x'⟩) rfl rfl
          (mul_lt_mul_of_pos_left (hX.extra_lt i hx) hpos), ?_, ?_⟩
      · refine List.pairwise_pair.2 ?_
        exact (hS.dot_lt_dot (.inr ⟨i, t⟩)).1 hpos
      · intro a ha b hb
        obtain ⟨x, rfl⟩ := List.mem_ofFn.1 ha
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        exacts [(hS.pair_lt_dot (.inr ⟨i, t⟩) (.inr ⟨i, x⟩) false rfl).1 hpos,
          (hS.pair_lt_dot (.inr ⟨i, t⟩) (.inr ⟨i, x⟩) true rfl).1 hpos]
    · have hneg : IsArcPoints.belowSlope P M (F.belowPlace place) F.belowHandle (.inr ⟨i, t⟩) < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h => hs ((hR.signW_eq_one ⟨i, t⟩).2 h)) hne
      refine List.pairwise_append.2 ⟨?_, List.pairwise_reverse.2 (List.pairwise_ofFn.2
        fun x x' hx => hS.lt_below (.inr ⟨i, t⟩) (.inr ⟨i, x'⟩) (.inr ⟨i, x⟩) rfl rfl
          (mul_lt_mul_of_neg_left (hX.extra_lt i hx) hneg)), ?_⟩
      · refine List.pairwise_pair.2 ?_
        exact (hS.dot_lt_dot (.inr ⟨i, t⟩)).2 hneg
      · intro a ha b hb
        obtain ⟨x, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hb)
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        exacts [(hS.pair_lt_dot (.inr ⟨i, t⟩) (.inr ⟨i, x⟩) true rfl).2 hneg,
          (hS.pair_lt_dot (.inr ⟨i, t⟩) (.inr ⟨i, x⟩) false rfl).2 hneg]
  · simp only [HandleForm.ExtraStrands.linkMeet, HandleForm.signOrder]
    have hne := hX.isArcPoints.transverse_above (.inr ⟨i, l⟩)
    split_ifs with hs
    · exact List.pairwise_ofFn.2 fun j j' hj => hS.lt_above (.inr ⟨i, l⟩) (.inr ⟨i, j⟩)
        (.inr ⟨i, j'⟩) rfl rfl (mul_lt_mul_of_neg_left (hR.dotted_lt i hj)
          ((hX.sign_eq_one ⟨i, l⟩).1 hs))
    · refine List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun j j' hj => ?_)
      exact hS.lt_above (.inr ⟨i, l⟩) (.inr ⟨i, j'⟩) (.inr ⟨i, j⟩) rfl rfl
        (mul_lt_mul_of_pos_left (hR.dotted_lt i hj)
          (lt_of_le_of_ne' (not_lt.1 fun h => hs ((hX.sign_eq_one ⟨i, l⟩).2 h)) hne))

include hS hR in
/-- The passages on a circle come in the order of their parameters. -/
theorem circle_sorted (i : Fin q) :
    (E.circle i).Pairwise fun x x' =>
      (crossingPass place placeX tp td x).2 < (crossingPass place placeX tp td x').2 := by
  have hoff : ∀ w o, |dotOffset (2 * π * θ (.inr w) o)| < 1 := fun w o => by
    rw [hS.offset_eq]
    exact (hX.isArcPoints.below_spec _).2.2.2
  have hf : ∀ w, θ (.inr w) false ∈ dotHalf (1 / 2) := fun w =>
    ⟨⟨by linarith [(hS.mem_false (.inr w)).1], by linarith [(hS.mem_false (.inr w)).2]⟩,
      hoff w false⟩
  have ht : ∀ w, θ (.inr w) true ∈ dotHalf 1 := fun w =>
    ⟨⟨by linarith [(hS.mem_true (.inr w)).1], by linarith [(hS.mem_true (.inr w)).2]⟩, hoff w true⟩
  have hlt : ∀ w w' o o', θ (.inr w) o < θ (.inr w') o' →
      (td (.inr w) o).2 < (td (.inr w') o').2 := fun w w' o o' h => by
    linarith [abs_lt.1 (hS.near_dot (.inr w) o).2, abs_lt.1 (hS.near_dot (.inr w') o').2,
      hS.apart_dot (.inr w) o (.inr w') o' h]
  simp only [HandleForm.ExtraStrands.circle, HandleForm.circle, List.map_append, List.map_reverse,
    List.map_ofFn]
  refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun t t' h => hlt ⟨i, t⟩ ⟨i, t'⟩ false false
    ((strictAntiOn_dotOffset.lt_iff_gt (hf ⟨i, t'⟩) (hf ⟨i, t⟩)).1 ?_), List.pairwise_reverse.2
    (List.pairwise_ofFn.2 fun t t' h => hlt ⟨i, t'⟩ ⟨i, t⟩ true true
      ((strictMonoOn_dotOffset.lt_iff_lt (ht ⟨i, t'⟩) (ht ⟨i, t⟩)).1 ?_)), ?_⟩
  · show dotOffset _ < dotOffset _
    rw [hS.offset_eq, hS.offset_eq]
    exact hR.dotted_lt i h
  · show dotOffset _ < dotOffset _
    rw [hS.offset_eq, hS.offset_eq]
    exact hR.dotted_lt i h
  · intro a ha b hb
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨t', rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hb)
    exact hlt ⟨i, t⟩ ⟨i, t'⟩ false true
      ((hS.mem_false (.inr ⟨i, t⟩)).2.trans (hS.mem_true (.inr ⟨i, t'⟩)).1)

include hS hR in
/-- The passages of a component come in the order of their parameters. -/
theorem lists_sorted (i : Fin (M.numComponents + q)) :
    (Fin.append E.strand E.circle i).Pairwise fun x x' =>
      (crossingPass place placeX tp td x).2 < (crossingPass place placeX tp td x').2 := by
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left, HandleForm.ExtraStrands.strand, List.pairwise_flatMap]
    refine ⟨fun y _ => hX.linkMeet_sorted hR hS y,
      (hX.meets_sorted j).imp_of_mem fun {y y'} hy hy' hlt x hx x' hx' => ?_⟩
    have h1 := abs_lt.1 (hX.near_crossingPass hS x ((E.mem_places x (.inl y)).1 hx))
    have h2 := abs_lt.1 (hX.near_crossingPass hS x' ((E.mem_places x' (.inl y')).1 hx'))
    have hj := ((hX.mem_meets j y).1 hy).trans ((hX.mem_meets j y').1 hy').symm
    have h3 : (Sum.elim place placeX y).2 + 2 * η < (Sum.elim place placeX y').2 := by
      let g : F.Meet ⊕ (Σ i, Fin (E.num i)) → ((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i))) ⊕
          ((Σ i, Fin (F.m i)) ⊕ (Σ i, Fin (E.num i))) :=
        Sum.elim (Sum.elim (Sum.elim (.inl ∘ .inl) (.inr ∘ .inl)) (.inl ∘ .inr)) (.inr ∘ .inr)
      have hg : ∀ z, Sum.elim (F.belowPlace place) (F.abovePlace place placeX) (g z) =
          Sum.elim place placeX z := by
        rintro (((_ | _) | _) | _) <;> rfl
      have h := hS.apart (g y) (g y')
      rw [hg, hg] at h
      exact h hj hlt
    linarith [h1.2, h2.1]
  | right i =>
    rw [Fin.append_right]
    exact hX.circle_sorted hR hS i

include hX hR hS in
/-- The crossings near the end of the squeeze are all the double points of the link with the
circles of the dots. -/
theorem hasPassageSystem (hu : 1 - e ∈ Ico (0 : ℝ) 1) :
    HasPassageSystem
      (hR.isPlumbed.squeezedLink dottedHandle (Fin.natAdd_injective q p) (1 - e) hu)
      (crossingPass place placeX tp td) (passageStart M q η) E.positive := by
  set pass := crossingPass place placeX tp td with hpass
  have hl : ∀ j,
      (hR.isPlumbed.squeezedLink dottedHandle (Fin.natAdd_injective q p) (1 - e) hu).shadow
        (Fin.castAdd q j) =
      fun t => shadowPoint (P.squeeze (1 - e) (M.curve j t)) := fun j => by
    funext t
    show shadowPoint (IsPlumbed.squeezedCurve P M dottedHandle (1 - e) (Fin.castAdd q j) t) = _
    simp [IsPlumbed.squeezedCurve]
  have hr : ∀ i,
      (hR.isPlumbed.squeezedLink dottedHandle (Fin.natAdd_injective q p) (1 - e) hu).shadow
      (Fin.natAdd M.numComponents i) =
      fun t => shadowPoint (P.dot (1 - e) (dottedHandle i) t) := fun i => by
    funext t
    show shadowPoint (IsPlumbed.squeezedCurve P M dottedHandle (1 - e) (Fin.natAdd _ i) t) = _
    simp [IsPlumbed.squeezedCurve]
  have hzl : ∀ j t,
      (hR.isPlumbed.squeezedLink dottedHandle (Fin.natAdd_injective q p) (1 - e) hu).curve
        (Fin.castAdd q j) t 2 = M.curve j t 2 := fun j t => by
    show IsPlumbed.squeezedCurve P M dottedHandle (1 - e) (Fin.castAdd q j) t 2 = _
    simp [IsPlumbed.squeezedCurve, P.squeeze_height]
  have hzr : ∀ i t,
      (hR.isPlumbed.squeezedLink dottedHandle (Fin.natAdd_injective q p) (1 - e) hu).curve
        (Fin.natAdd M.numComponents i) t 2 = P.dot (1 - e) (dottedHandle i) t 2 := fun i t => by
    show IsPlumbed.squeezedCurve P M dottedHandle (1 - e) (Fin.natAdd _ i) t 2 = _
    simp [IsPlumbed.squeezedCurve]
  have hneg : ∀ u v, planeCross u v = -planeCross v u := fun u v => by
    simp only [planeCross]
    ring
  have hunits : ∀ s : ℤˣ, s ≠ 1 ↔ s = -1 := fun s => by
    rcases Int.units_eq_one_or s with h | h <;> simp [h, show (-1 : ℤˣ) ≠ 1 by decide,
      show (1 : ℤˣ) ≠ -1 by decide]
  have hpair : ∀ (a b : ℝ), a ≠ 0 → b ≠ 0 → ∀ (sA sB : ℤˣ), (sA = 1 ↔ 0 < a) → (sB = 1 ↔ b < 0) →
      (sB ≠ sA ↔ 0 < a * b) := fun a b ha hb sA sB h1 h2 => by
    rw [mul_pos_iff, ← h1]
    have h3 : 0 < b ↔ sB ≠ 1 := by
      rw [Ne, h2, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hb)⟩
    have h4 : a < 0 ↔ sA ≠ 1 := by
      rw [Ne, h1, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h ha⟩
    rw [h3, h4, ← h2]
    rcases Int.units_eq_one_or sA with h | h <;> rcases Int.units_eq_one_or sB with h' | h' <;>
      simp [h, h', show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide]
  refine ⟨fun x x' he => ?_, fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := (hX.mem_lists (tp := tp) (td := td) (pass x).1 x).2 rfl
    have hm' := (hX.mem_lists (tp := tp) (td := td) (pass x).1 x').2 (congrArg Prod.fst he).symm
    have hnd : ((Fin.append E.strand E.circle (pass x).1).map fun x => (pass x).2).Nodup :=
      (List.pairwise_map.2 ((hX.lists_sorted hR hS _).imp fun h => h.ne))
    exact List.inj_on_of_nodup_map hnd hm hm' (congrArg Prod.snd he)
  · have hc := fst_crossingPass (place := place) (placeX := placeX) (tp := tp) (td := td) x
    show (pass x).2 ∈ _
    rw [hpass, hc]
    rcases hp : E.placeOf x with y | i
    · have h1 := abs_lt.1 (hX.near_crossingPass hS x hp)
      obtain ⟨h2, h3⟩ : (0 : ℝ) ≤ (Sum.elim place placeX y).2 ∧
          (Sum.elim place placeX y).2 < 1 - 2 * η := by
        rcases y with ((a | b) | w) | z
        exacts [⟨(hR.place_mem _).1, hS.margin (.inl (.inl a))⟩,
          ⟨(hR.place_mem _).1, hS.margin (.inr (.inl b))⟩,
          ⟨(hR.place_mem _).1, hS.margin (.inl (.inr w))⟩,
          ⟨(hX.isArcPoints.mem_Ico (.inr (.inr z))).1, hS.margin (.inr (.inr z))⟩]
      simp only [Sum.elim_inl, passageStart, Fin.append_left]
      constructor <;> linarith [h1.1, h1.2]
    · have h1 := hX.mem_window_circle hS x hp
      simp only [Sum.elim_inr, passageStart, Fin.append_right]
      exact ⟨h1.1, by linarith [h1.2]⟩
  · rintro ((⟨i, t, l⟩ | ⟨w, b⟩) | ⟨i, t, l⟩)
    · simp only [hpass, crossingPass, hl]
      exact (hS.pair (.inl ⟨i, t⟩) (.inl ⟨i, l⟩) rfl).1
    · cases b <;> simp only [hpass, crossingPass, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false,
        hl, hr]
      exacts [(hS.dot (.inr w) false).1, (hS.dot (.inr w) true).1.symm]
    · simp only [hpass, crossingPass, hl]
      exact (hS.pair (.inr ⟨i, t⟩) (.inr ⟨i, l⟩) rfl).1
  · rintro ((⟨i, t, l⟩ | ⟨w, b⟩) | ⟨i, t, l⟩)
    · simp only [hpass, crossingPass, hzl]
      exact (hS.pair (.inl ⟨i, t⟩) (.inl ⟨i, l⟩) rfl).2.1
    · have h := (hS.dot (.inr w) b).2.1
      cases b <;> simp only [hpass, crossingPass, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false,
        hzl, hzr] at h ⊢ <;> exact h
    · simp only [hpass, crossingPass, hzl]
      exact (hS.pair (.inr ⟨i, t⟩) (.inr ⟨i, l⟩) rfl).2.1
  · rintro ((⟨i, t, l⟩ | ⟨w, b⟩) | ⟨i, t, l⟩)
    · simp only [hpass, crossingPass, hl]
      exact (hS.pair (.inl ⟨i, t⟩) (.inl ⟨i, l⟩) rfl).2.2.1
    · have h := (hS.dot (.inr w) b).2.2.1
      cases b <;> simp only [hpass, crossingPass, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false,
        hl, hr] at h ⊢
      · exact h
      · rw [hneg]
        exact neg_ne_zero.2 h
    · simp only [hpass, crossingPass, hl]
      exact (hS.pair (.inr ⟨i, t⟩) (.inr ⟨i, l⟩) rfl).2.2.1
  · rintro ((⟨i, t, l⟩ | ⟨w, b⟩) | ⟨i, t, l⟩)
    · simp only [hpass, crossingPass, hl, HandleForm.ExtraStrands.positive, HandleForm.positive,
        decide_eq_decide]
      exact (hpair _ _ (hX.isArcPoints.transverse_below (.inl ⟨i, t⟩))
        (hX.isArcPoints.transverse_above (.inl ⟨i, l⟩)) _ _ (hR.signA_eq_one ⟨i, t⟩)
        (hR.signB_eq_one ⟨i, l⟩)).trans (hS.pair (.inl ⟨i, t⟩) (.inl ⟨i, l⟩) rfl).2.2.2.symm
    · obtain ⟨-, -, h0, h⟩ := hS.dot (.inr w) b
      have hw : F.signW w = -1 ↔
          IsArcPoints.belowSlope P M (F.belowPlace place) F.belowHandle (.inr w) < 0 := by
        rw [← hunits, Ne, hR.signW_eq_one, not_lt]
        exact ⟨fun h1 => lt_of_le_of_ne h1 (hX.isArcPoints.transverse_below (.inr w)), le_of_lt⟩
      cases b <;> simp only [hpass, crossingPass, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false,
        hl, hr, HandleForm.ExtraStrands.positive, HandleForm.positive, decide_eq_decide]
      · rw [hw]
        exact (h.trans ⟨fun h1 => h1.1 rfl, fun h1 => iff_of_true rfl h1⟩).symm
      · rw [hneg, neg_pos, hw]
        simp only [Bool.true_eq_false, false_iff, not_lt] at h
        constructor
        · intro h1
          by_contra h2
          exact absurd (h.1 (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h0))) (not_le.2 h1)
        · intro h1
          by_contra h2
          exact absurd (h.2 (not_lt.1 h2)) h1.le.not_gt
    · simp only [hpass, crossingPass, hl, HandleForm.ExtraStrands.positive, decide_eq_decide]
      exact (hpair _ _ (hX.isArcPoints.transverse_below (.inr ⟨i, t⟩))
        (hX.isArcPoints.transverse_above (.inr ⟨i, l⟩)) _ _ (hR.signW_eq_one ⟨i, t⟩)
        (hX.sign_eq_one ⟨i, l⟩)).trans (hS.pair (.inr ⟨i, t⟩) (.inr ⟨i, l⟩) rfl).2.2.2.symm
  · have hu' : 1 - e ∈ Ioo (3 / 4 : ℝ) 1 :=
      ⟨by linarith [hS.mem.2], by linarith [hS.mem.1]⟩
    have hdual : ∀ {i : Fin p} {i' : Fin q}, dualHandle i ≠ dottedHandle i' := fun {i i'} h => by
      have := congrArg Fin.val h
      simp at this
      omega
    -- a strand below and one above
    have hstrands : ∀ i₀ j j' t s, M.curve j t ∈ P.over i₀ 2 → M.curve j' s ∈ P.over i₀ 2 →
        M.curve j t 2 < P.level i₀ → P.level i₀ < M.curve j' s 2 →
        shadowPoint (P.squeeze (1 - e) (M.curve j t)) =
          shadowPoint (P.squeeze (1 - e) (M.curve j' s)) →
        ∃ c, (pass (c, false)).1 = Fin.castAdd q j ∧ (pass (c, true)).1 = Fin.castAdd q j' ∧
          (∃ z : ℤ, t = (pass (c, false)).2 + z) ∧ ∃ z : ℤ, s = (pass (c, true)).2 + z := by
      intro i₀ j j' t s h1 h2 h3 h4 h5
      obtain ⟨a, b, rfl, hb, rfl, rfl, z, z', rfl, rfl⟩ :=
        hS.complete_pair i₀ j j' t s h1 h2 h3 h4 h5
      rcases a with ⟨i, t⟩ | ⟨i, t⟩ <;> rcases b with ⟨i', l⟩ | ⟨i', l⟩
      · obtain rfl : i' = i := Fin.castAdd_injective _ _ hb
        exact ⟨.inl (.inl ⟨i', t, l⟩), rfl, rfl, ⟨z, rfl⟩, z', rfl⟩
      · exact absurd hb.symm hdual
      · exact absurd hb hdual
      · obtain rfl : i' = i := Fin.natAdd_injective _ _ hb
        exact ⟨.inr ⟨i', t, l⟩, rfl, rfl, ⟨z, rfl⟩, z', rfl⟩
    have hdot : ∀ j i t s, shadowPoint (P.squeeze (1 - e) (M.curve j t)) =
          shadowPoint (P.dot (1 - e) (dottedHandle i) s) →
        ∃ c o, (pass (c, o)).1 = Fin.castAdd q j ∧
          (pass (c, !o)).1 = Fin.natAdd M.numComponents i ∧
          (∃ z : ℤ, t = (pass (c, o)).2 + z) ∧ ∃ z : ℤ, s = (pass (c, !o)).2 + z := by
      intro j i t s he
      have hov : M.curve j t ∈ P.over (dottedHandle i) 2 := P.over_of_squeeze_mem_over hu (by
        obtain ⟨z, hz, hzx⟩ := P.dot_mem_over hu (dottedHandle i) s
        exact ⟨z, hz, hzx.trans he.symm⟩)
      rcases (hR.isPlumbed.level_ne _ j t hov).lt_or_gt with hlev | hlev
      swap
      · exact absurd he (hR.isPlumbed.shadow_squeeze_ne_dot hu' hov hlev)
      obtain ⟨a, o, ha, rfl, z, z', rfl, rfl⟩ := hS.complete_dot _ j t s hov hlev he
      rcases a with ⟨i', t⟩ | ⟨i', t⟩
      · exact absurd ha hdual
      · obtain rfl : i' = i := Fin.natAdd_injective _ _ ha
        refine ⟨.inl (.inr (⟨i', t⟩, o)), o, ?_, ?_, ⟨z, ?_⟩, z', ?_⟩ <;>
          cases o <;> rfl
    intro i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        intro s t he
        simp only [hl] at he
        by_cases hc : i = j ∧ ∃ z : ℤ, t = s + z
        · exact .inl ⟨congrArg _ hc.1, hc.2⟩
        obtain ⟨i₀, h1, h2, h3⟩ := hR.isPlumbed.double_squeeze hu he hc
        rcases (hR.isPlumbed.level_ne i₀ i s h1).lt_or_gt with hlev | hlev
        · obtain ⟨c, g1, g2, g3, g4⟩ := hstrands i₀ i j s t h1 h2 hlev (h3.1 hlev) he
          exact .inr ⟨c, false, g1, g2, g3, g4⟩
        · have hlev' : M.curve j t 2 < P.level i₀ := by
            rcases (hR.isPlumbed.level_ne i₀ j t h2).lt_or_gt with h | h
            · exact h
            · exact absurd (h3.2 h) hlev.asymm
          obtain ⟨c, g1, g2, g3, g4⟩ := hstrands i₀ j i t s h2 h1 hlev' hlev he.symm
          exact .inr ⟨c, true, g2, g1, g4, g3⟩
      | right j =>
        intro s t he
        simp only [hl, hr] at he
        exact .inr (hdot i j s t he)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        intro s t he
        simp only [hl, hr] at he
        obtain ⟨c, o, g1, g2, g3, g4⟩ := hdot j i t s he.symm
        exact .inr ⟨c, !o, g2, by rwa [Bool.not_not], g4, by rwa [Bool.not_not]⟩
      | right j =>
        intro s t he
        simp only [hr] at he
        obtain ⟨hij, hk⟩ := P.shadow_dot_eq_imp hu he
        exact .inl ⟨congrArg _ (Fin.natAdd_injective _ _ hij), hk⟩

end IsExtendedReading

end HandleCalculus

end
