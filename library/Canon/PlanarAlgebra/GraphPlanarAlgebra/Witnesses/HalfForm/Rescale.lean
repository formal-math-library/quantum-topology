/-
The graph planar algebra does not depend on where the points of the discs are drawn.
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Witnesses.HalfForm.Paths

/-!
# The graph planar algebra with half of the points below

Jones and Penneys compute the operation of a tangle on a bipartite graph from a standard form in
which every disc has half of its points on its top edge and half on its bottom edge.  The discs of
`BipartiteMultigraph.planarAlgebra` have all points on the top edge.  The two rules agree once every
function on loops is multiplied at every loop by the square root of the weight of its base over that
of its middle vertex.

## Main results

* `BipartiteMultigraph.halfAct_rescale`: the rules agree for every standard form with half of the
  points below.
* `BipartiteMultigraph.halfAct_ofPicture`: they agree for every tangle with all points above.
* `BipartiteMultigraph.star_rescale`: the factors are compatible with the adjoint.

## See more

* V. F. R. Jones, D. Penneys, *The embedding theorem for finite depth subfactor planar algebras*.
-/

open ShadedPlanar
open scoped ComplexConjugate

noncomputable section

namespace BipartiteMultigraph

universe u

variable {V : Type u} {G : BipartiteMultigraph V} {lam : V → ℝ} {ι : Type} {X : ι → Colour}

namespace HalfForm

/-- The factor of a loop is the factor of the path back from its middle. -/
theorem extend_rescale (hlam : IsSpinVector lam) {c : Colour} (f : G.Loop c → ℂ) {v : V}
    {l : List G.Dart} (hl : l.length = c.2) (m : List G.Dart) :
    extend (rescale lam f) (v, l ++ m) = bend lam m * extend f (v, l ++ m) := by
  unfold extend
  split_ifs with h
  · obtain ⟨u, h₁, h₂⟩ := isPath_append_iff.1 h.2.2
    rw [bend_of_isPath hlam h₂, ← vertexAt_append h₁ m, hl]
    rfl
  · rw [mul_zero]

/-- Going along a path and back has no weight. -/
theorem bend_mul_bend_back (hlam : IsSpinVector lam) {v w : V} {l : List G.Dart}
    (h : IsPath v l w) : bend lam l * bend lam (back l) = 1 := by
  rw [bend_of_isPath hlam h, bend_of_isPath hlam (l := back l) h.reverse, sqrt_mul_sqrt hlam,
    div_self (hlam v).ne']
  simp

/-- A loop and the reversed loop have the same middle vertex. -/
theorem vertexAt_reverse {c : Colour} (l : G.Loop c) :
    vertexAt l.reverse.1 c.2 = vertexAt l.1 c.2 := by
  obtain ⟨⟨v, l⟩, hs, hl, hp⟩ := l
  obtain ⟨t, r, rfl, ht, hr⟩ : ∃ t r, t ++ r = l ∧ t.length = c.2 ∧ r.length = c.2 :=
    ⟨l.take c.2, l.drop c.2, List.take_append_drop _ l, by simp at hl ⊢; omega,
      by simp at hl ⊢; omega⟩
  obtain ⟨u, h₁, h₂⟩ := isPath_append_iff.1 hp
  have h₃ := vertexAt_append (l := back r) h₂.reverse (back t)
  rw [length_back, hr] at h₃
  have h₄ := vertexAt_append h₁ r
  rw [ht] at h₄
  show vertexAt (v, (t ++ r).reverse.map Dart.rev) c.2 = vertexAt (v, t ++ r) c.2
  rw [h₄, List.reverse_append, List.map_append]
  exact h₃

/-- A loop consists of two paths of the same length. -/
theorem exists_halves {c : Colour} (l : G.Loop c) : ∃ t r u, l.1.2 = t ++ r ∧ t.length = c.2 ∧
    r.length = c.2 ∧ IsPath l.1.1 t u ∧ IsPath u r l.1.1 := by
  have h := l.2.2.1
  have hl := l.2.2.2
  rw [← List.take_append_drop c.2 l.1.2] at hl
  obtain ⟨u, h₁, h₂⟩ := isPath_append_iff.1 hl
  exact ⟨_, _, u, (List.take_append_drop c.2 l.1.2).symm, by simp; omega, by simp; omega, h₁, h₂⟩

/-- The factor of a loop in terms of its second half. -/
theorem rescale_eq (hlam : IsSpinVector lam) {c : Colour} {f : G.Loop c → ℂ} {l : G.Loop c}
    {t r : List G.Dart} {u : V} (hl : l.1.2 = t ++ r) (ht : t.length = c.2)
    (h₁ : IsPath l.1.1 t u) (h₂ : IsPath u r l.1.1) : rescale lam f l = bend lam r * f l := by
  rw [rescale, bend_of_isPath hlam h₂, ← vertexAt_append h₁ r, ← hl, ht]

variable [Fintype V] {x : ∀ i, G.Loop (X i) → ℂ}

open Classical in
/-- The action in terms of the two halves of a loop. -/
theorem halfAct_eq {Y : Colour} {T : HalfPicture X Y} {l : G.Loop Y} {t r : List G.Dart}
    (hl : l.1.2 = t ++ r) (ht : t.length = Y.2) :
    halfAct lam x T l = T.word.foldl (fun Ψ g => halfStep lam x g Ψ)
      (fun r' => if r' = (l.1.1, back r) then 1 else 0) (l.1.1, t) := by
  rw [halfAct, hl, ← ht, List.drop_left, List.take_left, back]

/-- The edges on the bottom edge of a disc may be read from right to left. -/
theorem halfStep_disc {r : G.Row} {p : ℕ} {i : ι} {Ψ : G.Row → ℂ}
    (hr : p + (X i).2 ≤ r.2.length) :
    halfStep lam x (Slice.disc p i) Ψ r = G.pathSum (X i).2 (vertexAt r (p + (X i).2)) fun m =>
      extend (x i) (vertexAt r p, (r.2.drop p).take (X i).2 ++ m) *
        Ψ (r.1, r.2.take p ++ back m ++ r.2.drop (p + (X i).2)) := by
  obtain ⟨v, l⟩ := r
  set t := (l.drop p).take (X i).2 with ht
  have hl : t.length = (X i).2 := by
    have : p + (X i).2 ≤ l.length := hr
    rw [ht, List.length_take, List.length_drop]
    omega
  -- the edges on the two edges of the disc meet on its right
  have key : ∀ m, extend (x i) (vertexAt (v, l) p, t ++ m) ≠ 0 →
      IsPath (vertexAt (v, l) (p + (X i).2)) m (vertexAt (v, l) p) := by
    intro m hm
    have hp : IsPath (vertexAt (v, l) p) (t ++ m) (vertexAt (v, l) p) := by
      by_contra hp
      exact hm (dif_neg fun h => hp h.2.2)
    obtain ⟨u, h₁, h₂⟩ := isPath_append_iff.1 hp
    rwa [vertexAt_add, ← List.take_append_drop (X i).2 (l.drop p), ← ht, ← hl, vertexAt_append h₁]
  refine (pathSum_back (w := vertexAt (v, l) (p + (X i).2)) (fun m u hm h0 => ?_)
    fun m u hm h0 => ?_).trans (pathSum_congr fun m w _ _ => ?_)
  · have h := (key (back m) (left_ne_zero_of_mul h0)).reverse
    exact isPath_end hm (back_back m ▸ h)
  · have h := key (back (back m)) (left_ne_zero_of_mul h0)
    exact isPath_end hm (back_back m ▸ h)
  · show extend (x i) (vertexAt (v, l) p, t ++ back (back m)) * _ = _
    rw [back_back]

section Up

variable (hlam : IsSpinVector lam)

include hlam

/-- A disc with half of its points below is the disc with all points above whose last strands are
led down on its right. -/
theorem disc_up {a : ℂ} {v : V} {r : List G.Dart} {c p : ℕ} {i : ι} {Φ Φ' : G.Row → ℂ}
    (h : ∀ l, l.length = c → Φ (v, l ++ r) = a * Φ' (v, l)) (hp : p + (X i).2 ≤ c)
    {l : List G.Dart} (hl : l.length = c) :
    (Slice.disc p i :: maxes (p + (X i).2) (X i).2).foldl (fun Ψ g => sliceStep lam x g Ψ) Φ
      (v, l ++ r) = a * halfStep lam (fun i => rescale lam (x i)) (Slice.disc p i) Φ' (v, l) := by
  obtain ⟨l₁, t, l₂, rfl, rfl, ht⟩ :
      ∃ l₁ t l₂, l₁ ++ t ++ l₂ = l ∧ l₁.length = p ∧ t.length = (X i).2 :=
    ⟨l.take p, (l.drop p).take (X i).2, l.drop (p + (X i).2), by
      rw [← List.take_add, List.take_append_drop], by simp; omega, by simp; omega⟩
  have hlen : l₁.length + (X i).2 = (l₁ ++ t).length := by simp [ht]
  have hv := vertexAt_append_of_le v (l := l₁ ++ t ++ l₂) (p := l₁.length + (X i).2)
    (by simp; omega) r
  have hv' := vertexAt_append_of_le v (l := l₁) le_rfl
  rw [List.foldl_cons, hlen, List.append_assoc _ l₂, foldl_maxes (x := x) fun _ _ => rfl]
  rw [List.append_assoc _ l₂, hlen] at hv
  rw [halfStep_disc (by simp; omega)]
  simp only [hlen, mul_pathSum, hv]
  refine pathSum_congr fun m w hm _ => ?_
  have e₁ : (l₁ ++ t ++ l₂).take l₁.length = l₁ := by simp
  have e₂ : ((l₁ ++ t ++ l₂).drop l₁.length).take (X i).2 = t := by simp [← ht]
  have e₃ : (l₁ ++ t ++ l₂).drop (l₁ ++ t).length = l₂ := List.drop_left
  have e₄ : vertexAt (v, l₁ ++ t ++ l₂) l₁.length = vertexAt (v, l₁) l₁.length := by
    rw [List.append_assoc, hv']
  have hs : sliceStep lam x (Slice.disc l₁.length i) Φ (v, l₁ ++ t ++ m ++ (back m ++ (l₂ ++ r))) =
      extend (x i) (vertexAt (v, l₁) l₁.length, t ++ m) * Φ (v, l₁ ++ back m ++ l₂ ++ r) := by
    have hk : 2 * (X i).2 = (t ++ m).length := by simp [ht, hm]; omega
    have e₅ : l₁ ++ t ++ m ++ (back m ++ (l₂ ++ r)) = l₁ ++ (t ++ m ++ (back m ++ (l₂ ++ r))) := by
      simp
    rw [e₅]
    simp only [sliceStep, hk, hv', List.take_left, List.drop_left, ← List.drop_drop,
      List.append_assoc l₁, List.append_assoc (back m)]
  rw [e₁, e₂, e₃, e₄, extend_rescale hlam (x i) ht, hs,
    h _ (by simp [length_back, hm, ht, ← hl])]
  ring

/-- The state sums of a list of slices agree for discs with half of their points below and for discs
with all points above. -/
theorem foldl_turnUp {s : Bool} {a : ℂ} {v : V} {r : List G.Dart} {c d : ℕ} {w : List (Slice ι)}
    (hw : HalfValid X s c w d) {Φ Φ' : G.Row → ℂ}
    (h : ∀ l, l.length = c → Φ (v, l ++ r) = a * Φ' (v, l)) {l : List G.Dart} (hl : l.length = d) :
    (turnUp X w).foldl (fun Ψ g => sliceStep lam x g Ψ) Φ (v, l ++ r) =
      a * w.foldl (fun Ψ g => halfStep lam (fun i => rescale lam (x i)) g Ψ) Φ' (v, l) := by
  let y := fun i => rescale lam (x i)
  induction w generalizing c Φ Φ' with
  | nil => exact h l (hl.trans (show c = d from hw).symm)
  | cons g w ih =>
    rw [turnUp, List.flatMap_cons, List.foldl_append]
    cases g with
    | min p => exact ih hw.2 fun m hm => sliceStep_min_append (x := x) (x' := y) h hw.1 hm
    | max p =>
      have hp : p + 2 ≤ c := hw.1
      exact ih hw.2 fun m hm => sliceStep_max_append (x := x) (x' := y) h (by omega) (by omega)
    | disc p i => exact ih hw.2 fun m hm => disc_up hlam h hw.1.1 hm

end Up

section Down

variable (hlam : IsSpinVector lam)

include hlam

/-- A disc with all points above is the disc with half of its points below whose lower strands are
led up on its right. -/
theorem disc_down {a : ℂ} {v : V} {r : List G.Dart} {c p : ℕ} {i : ι} {Φ Φ' : G.Row → ℂ}
    (h : ∀ l, l.length = c → Φ (v, l ++ r) = a * Φ' (v, l)) (hp : p ≤ c)
    {l : List G.Dart} (hl : l.length = c + 2 * (X i).2) :
    (mins p (X i).2 ++ [Slice.disc p i]).foldl
        (fun Ψ g => halfStep lam (fun i => rescale lam (x i)) g Ψ) Φ (v, l ++ r) =
      a * sliceStep lam x (Slice.disc p i) Φ' (v, l) := by
  classical
  obtain ⟨l₁, t, s, l₂, rfl, rfl, ht, hs⟩ : ∃ l₁ t s l₂, l₁ ++ (t ++ s ++ l₂) = l ∧ l₁.length = p ∧
      t.length = (X i).2 ∧ s.length = (X i).2 :=
    ⟨l.take p, (l.drop p).take (X i).2, ((l.drop p).drop (X i).2).take (X i).2,
      ((l.drop p).drop (X i).2).drop (X i).2, by
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop, List.take_append_drop],
      by simp; omega, by simp; omega, by simp; omega⟩
  have hv : ∀ m, vertexAt (v, l₁ ++ m) l₁.length = vertexAt (v, l₁) l₁.length :=
    vertexAt_append_of_le v le_rfl
  have hts : 2 * (X i).2 = (t ++ s).length := by simp [ht, hs]; omega
  have h' := h (l₁ ++ l₂) (by simp [ht, hs] at hl ⊢; omega)
  rw [List.foldl_concat]
  set F := fun Ψ g => halfStep lam (fun i => rescale lam (x i)) g Ψ
  have hm : ∀ m : List G.Dart, m.length = (X i).2 →
      (mins l₁.length (X i).2).foldl F Φ (v, l₁ ++ back m ++ (s ++ (l₂ ++ r))) =
      if m = s then bend lam (back m) * (a * Φ' (v, l₁ ++ l₂)) else 0 := by
    intro m hm
    have := foldl_mins (F := F) (x := x) (fun _ _ => rfl) v l₁ (l₂ ++ r) (m := back m) (m' := s)
      (by rw [length_back, hs, hm]) Φ
    rw [length_back, hm, back_back] at this
    rw [this, ← h', List.append_assoc]
    simp only [eq_comm]
  have hR : sliceStep lam x (Slice.disc l₁.length i) Φ' (v, l₁ ++ (t ++ s ++ l₂)) =
      extend (x i) (vertexAt (v, l₁) l₁.length, t ++ s) * Φ' (v, l₁ ++ l₂) := by
    simp only [sliceStep, hts, hv, List.take_left, List.drop_left, ← List.drop_drop]
  set u := vertexAt (v, l₁ ++ (t ++ s ++ l₂) ++ r) (l₁.length + (X i).2) with hu
  have hL : F ((mins l₁.length (X i).2).foldl F Φ) (Slice.disc l₁.length i)
      (v, l₁ ++ (t ++ s ++ l₂) ++ r) = G.pathSum s.length u fun m => if m = s then
      bend lam m * extend (x i) (vertexAt (v, l₁) l₁.length, t ++ m) *
        (bend lam (back m) * (a * Φ' (v, l₁ ++ l₂))) else 0 := by
    refine (halfStep_disc (by simp [hs, ht])).trans ?_
    rw [hs]
    refine pathSum_congr fun m w hm' _ => ?_
    have e₁ : l₁ ++ (t ++ s ++ l₂) ++ r = l₁ ++ (t ++ (s ++ (l₂ ++ r))) := by simp
    have e₂ : (t ++ (s ++ (l₂ ++ r))).take (X i).2 = t := by rw [← ht, List.take_left]
    have e₃ : (t ++ (s ++ (l₂ ++ r))).drop (X i).2 = s ++ (l₂ ++ r) := by rw [← ht, List.drop_left]
    simp only [e₁, hv, List.take_left, List.drop_left, ← List.drop_drop, e₂, e₃]
    rw [extend_rescale hlam (x i) ht, hm m hm', mul_ite, mul_zero]
  rw [hR]
  refine hL.trans ?_
  by_cases hp : ∃ w, IsPath u s w
  · obtain ⟨w, hw⟩ := hp
    rw [pathSum_eq_single hw fun m hm => if_neg hm, if_pos rfl]
    linear_combination (extend (x i) (vertexAt (v, l₁) l₁.length, t ++ s) *
      (a * Φ' (v, l₁ ++ l₂))) * bend_mul_bend_back hlam hw
  · have h₁ : extend (x i) (vertexAt (v, l₁) l₁.length, t ++ s) = 0 := by
      refine dif_neg fun hl => hp ?_
      obtain ⟨w, h₁, h₂⟩ := isPath_append_iff.1 hl.2.2
      have hw : u = w := by
        rw [hu, vertexAt_add, List.append_assoc, hv, List.drop_left, List.append_assoc,
          List.append_assoc, ← ht, vertexAt_append h₁]
      exact ⟨_, hw ▸ h₂⟩
    rw [h₁, zero_mul, mul_zero]
    exact (pathSum_congr fun m w _ hm => if_neg fun e : m = s => hp ⟨w, e ▸ hm⟩).trans
      (pathSum_zero _ _)

/-- The state sums of a list of slices agree for discs with all points above and for discs with half
of their points below. -/
theorem foldl_turnDown {a : ℂ} {v : V} {r : List G.Dart} {s : Bool} {c d : ℕ} {w : List (Slice ι)}
    (hw : Valid X s c w d) {Φ Φ' : G.Row → ℂ}
    (h : ∀ l, l.length = c → Φ (v, l ++ r) = a * Φ' (v, l)) {l : List G.Dart} (hl : l.length = d) :
    (turnDown X w).foldl (fun Ψ g => halfStep lam (fun i => rescale lam (x i)) g Ψ) Φ (v, l ++ r) =
      a * w.foldl (fun Ψ g => sliceStep lam x g Ψ) Φ' (v, l) := by
  let y := fun i => rescale lam (x i)
  induction w generalizing c Φ Φ' with
  | nil =>
    cases hw
    exact h l hl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [turnDown, List.flatMap_cons, List.foldl_append]
    refine ih hw fun m hm => ?_
    cases g with
    | min p => exact sliceStep_min_append (x := y) (x' := x) h hg hm
    | max p =>
      have hg' : p + 2 ≤ c := hg
      have hm' : m.length = c - 2 + 0 := hm
      exact sliceStep_max_append (x := y) (x' := x) h (by omega) (by omega)
    | disc p i => exact disc_down hlam h hg.1 hm

end Down

end HalfForm

open HalfForm

variable [Fintype V] (hlam : IsSpinVector lam) (x : ∀ i, G.Loop (X i) → ℂ) {Y : Colour}

include hlam

/-- **The two rules agree.** The sum over the states of a tangle with half of the points of every
disc below is the sum over the states of the same tangle with all points above, the functions on the
loops of all discs being rescaled. -/
theorem halfAct_rescale (T : HalfPicture X Y) :
    halfAct lam (fun i => rescale lam (x i)) T =
      rescale lam ((G.planarAlgebra lam hlam).act T.turnUp x) := by
  classical
  funext l
  obtain ⟨t, r, u, hl, ht, hr, h₁, h₂⟩ := exists_halves l
  rw [halfAct_eq hl ht, rescale_eq hlam hl ht h₁ h₂]
  show _ = bend lam r * stateSum lam x (mins 0 Y.2 ++ turnUp X T.word) l.1
  rw [stateSum, List.foldl_append, ← Prod.mk.eta (p := l.1), hl,
    foldl_turnUp hlam (a := bend lam (back r)) T.valid
      (Φ' := fun r' => if r' = (l.1.1, back r) then 1 else 0) (fun m hm => ?_) ht,
    ← mul_assoc, bend_mul_bend_back hlam h₂, one_mul]
  have := foldl_mins (lam := lam) (x := x) (F := fun Ψ g => sliceStep lam x g Ψ)
    (fun _ _ => rfl) l.1.1 [] [] (m := m) (m' := r) (hr.trans hm.symm)
    (fun r => if r.2.isEmpty then 1 else 0)
  simp only [List.nil_append, List.append_nil, List.length_nil, hm, eq_comm (a := r),
    back_eq_iff] at this
  rw [this]
  by_cases h : m = back r <;> simp [h]

/-- **Every tangle** with all points above acts as it does when it is redrawn with half of the
points of every disc below, the functions on the loops of all discs being rescaled. -/
theorem halfAct_ofPicture (T : Picture X Y) :
    halfAct lam (fun i => rescale lam (x i)) (HalfPicture.ofPicture T) =
      rescale lam ((G.planarAlgebra lam hlam).act T x) := by
  classical
  funext l
  obtain ⟨t, r, u, hl, ht, hr, h₁, h₂⟩ := exists_halves l
  rw [halfAct_eq hl ht, rescale_eq hlam hl ht h₁ h₂]
  have hm := foldl_maxes (F := fun Ψ g => halfStep lam (fun i => rescale lam (x i)) g Ψ)
    (x := x) (fun _ _ => rfl) l.1.1 Y.2 t []
  have hu : vertexAt (l.1.1, t ++ []) t.length = u := vertexAt_append h₁ []
  rw [hu, ht] at hm
  have key : ∀ m : List G.Dart, m.length = Y.2 →
      (turnDown X T.word).foldl (fun Ψ g => halfStep lam (fun i => rescale lam (x i)) g Ψ)
        (fun r' => if r' = (l.1.1, back r) then 1 else 0) (l.1.1, t ++ m ++ (back m ++ [])) =
      if m = r then stateSum lam x T.word (l.1.1, t ++ m) else 0 := by
    intro m hm
    rw [List.append_nil, foldl_turnDown hlam (r := back m) (a := if m = r then 1 else 0)
      T.valid (Φ' := fun r => if r.2.isEmpty then 1 else 0) (fun n hn => ?_)
      (by simp [ht, hm]; omega), ite_mul, one_mul, zero_mul]
    · rfl
    · obtain rfl := List.length_eq_zero_iff.1 hn
      simp [back_eq_iff, back_back]
  show (turnDown X T.word ++ maxes Y.2 Y.2).foldl (fun Ψ g => halfStep lam _ g Ψ) _ _ =
    bend lam r * stateSum lam x T.word (l.1.1, l.1.2)
  rw [List.foldl_append, ← List.append_nil t, hm, ← hr, hl]
  refine (pathSum_congr fun m w hm _ => congrArg (bend lam m * ·) (key m (hm.trans hr))).trans ?_
  rw [pathSum_eq_single h₂ fun m hm => by rw [if_neg hm, mul_zero], if_pos rfl]

omit x in
/-- The adjoint of a rescaled function on loops is the rescaled adjoint. -/
theorem star_rescale (f : G.Loop Y → ℂ) :
    (G.halfPlanarAlgebra lam).star (rescale lam f) =
      rescale lam ((G.planarAlgebra lam hlam).star f) := by
  funext l
  show conj (_ * _) = _ * conj _
  rw [vertexAt_reverse, map_mul, Complex.conj_ofReal]
  rfl

end BipartiteMultigraph

end
