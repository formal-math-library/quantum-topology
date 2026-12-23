import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.ExchangeRules
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.FlipMutation
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.SinkExistence

/-!
# Removing ears of a triangle gluing

An ear is a face with two sides on the boundary. In a connected gluing with an ear and a face
without boundary side some exchange either lowers the number of ears or keeps it and lowers the
least number of steps from an ear to a face without boundary side: one exchanges the last edge of
a shortest such chain of faces.

## Main definitions

* `Canon.TriangleGluing.boundaryCount`: the number of boundary sides of a face.
* `Canon.TriangleGluing.earMeasure`: the number of ears and the distance to the inside.

## Main results

* `Canon.TriangleGluing.exists_flip_earMeasure_lt`: some exchange lowers the measure.
-/

noncomputable section

namespace Canon.TriangleGluing

universe v

variable {E : Type*} {F : Type v} {F' : Type*} (G : TriangleGluing E F)

open scoped Classical in
/-- The number of sides of a face on the boundary. -/
def boundaryCount (f : F) : ℕ := ∑ n, if G.IsBoundaryEdge (G.side f n) then 1 else 0

/-- Two different faces have an edge in common. -/
def FacesMeet (f g : F) : Prop := f ≠ g ∧ ∃ m n, G.side f m = G.side g n

/-- A chain of `n` steps between neighbouring faces leads from a face to the set `s`. -/
inductive ReachesIn (s : Set F) : ℕ → F → Prop
  /-- No step is needed inside the set. -/
  | done {f : F} : f ∈ s → ReachesIn s 0 f
  /-- One step to a neighbour. -/
  | step {n : ℕ} {f g : F} : G.FacesMeet f g → ReachesIn s n g → ReachesIn s (n + 1) f

/-- The faces without a side on the boundary. -/
def innerFaces : Set F := {f | G.boundaryCount f = 0}

/-- The number of ears, and the least number of steps from an ear to an inner face. -/
def earMeasure : ℕ ×ₗ ℕ :=
  toLex ({f | 2 ≤ G.boundaryCount f}.ncard,
    sInf {n | ∃ f, 2 ≤ G.boundaryCount f ∧ G.ReachesIn G.innerFaces n f})

variable {G}

/-- The count at a face with given sides, up to rotation. -/
theorem boundaryCount_of_rotation {f : F} {x y z : E} (h : IsRotation (G.side f) ![x, y, z]) :
    open scoped Classical in
    G.boundaryCount f = (if G.IsBoundaryEdge x then 1 else 0) +
      (if G.IsBoundaryEdge y then 1 else 0) + (if G.IsBoundaryEdge z then 1 else 0) := by
  classical
  rw [boundaryCount, h.sum_eq fun _ b => if G.IsBoundaryEdge b then 1 else 0, Fin.sum_univ_three]
  rfl

/-- A gluing has no ear exactly when no face has two sides on the boundary. -/
theorem hasNoEar_iff : G.HasNoEar ↔ ∀ f, G.boundaryCount f ≤ 1 := by
  classical
  refine ⟨fun h f => ?_, fun h x hx hx' => ?_⟩
  · have h0 := h (f, 0)
    have h1 := h (f, 1)
    have h2 := h (f, 2)
    simp only [IsBoundarySide, nextSide, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
    rw [boundaryCount, Fin.sum_univ_three]
    split_ifs <;> simp_all
  · obtain ⟨f, n⟩ := x
    have := h f
    rw [boundaryCount, Fin.sum_univ_three] at this
    simp only [IsBoundarySide, nextSide] at hx hx'
    fin_cases n <;> simp_all
    all_goals omega

/-- Faces with an edge in common meet in either order. -/
theorem FacesMeet.symm {f g : F} (h : G.FacesMeet f g) : G.FacesMeet g f :=
  ⟨h.1.symm, h.2.choose_spec.choose, h.2.choose, h.2.choose_spec.choose_spec.symm⟩

/-- Glued sides lie in one face or in two that meet. -/
theorem Glued.eq_or_facesMeet {M : Set E} {a b : F × Fin 3} (h : G.Glued M a b) :
    a.1 = b.1 ∨ G.FacesMeet a.1 b.1 :=
  (em (a.1 = b.1)).imp_right fun hne => ⟨hne, a.2, b.2, h.2.1⟩

/-- In a connected gluing every face reaches a nonempty set. -/
theorem exists_reachesIn (hconn : ∀ f g, G.Linked Set.univ f g) {s : Set F} {g : F} (hg : g ∈ s)
    (f : F) : ∃ n, G.ReachesIn s n f := by
  refine ((hconn g f).mem_of_closed (P := fun f => ∃ n, G.ReachesIn s n f) ?_).1 ⟨0, .done hg⟩
  rintro a b hab ⟨n, hn⟩
  rcases hab.eq_or_facesMeet with e | hm
  exacts [⟨n, e ▸ hn⟩, ⟨n + 1, .step hm.symm hn⟩]

/-- A positive number of steps ends with a step into the set. -/
theorem ReachesIn.exists_last {s : Set F} {n : ℕ} {f : F} (h : G.ReachesIn s (n + 1) f) :
    ∃ a g, g ∈ s ∧ G.FacesMeet a g ∧ G.ReachesIn {a} n f := by
  induction n generalizing f with
  | zero =>
    cases h with | step hm hg => cases hg with | done hg => exact ⟨f, _, hg, hm, .done rfl⟩
  | succ n ih =>
    cases h with
    | step hm hg =>
      obtain ⟨a, g', hg', hag, hr⟩ := ih hg
      exact ⟨a, g', hg', hag, .step hm hr⟩

/-- Steps that lead into a subset of the places from which a set is reached lead on to it. -/
theorem ReachesIn.trans {s : Set F} {m n : ℕ} {f a : F} (h : G.ReachesIn {a} n f)
    (ha : G.ReachesIn s m a) : G.ReachesIn s (n + m) f := by
  induction n generalizing f with
  | zero => cases h with | done h => obtain rfl := h; rwa [zero_add]
  | succ n ih =>
    cases h with | step hm hg => rw [Nat.succ_add]; exact .step hm (ih hg)

section Flip

variable {G' : TriangleGluing E F'} {i j k l m : E} {T₁ T₂ : F} {π : F ≃ F'}

/-- An exchange keeps the boundary edges. -/
theorem IsFlip.isBoundaryEdge_iff [Finite F] (h : G.IsFlip G' i) (e : E) :
    G'.IsBoundaryEdge e ↔ G.IsBoundaryEdge e := by
  rw [IsBoundaryEdge, IsBoundaryEdge, h.ncard_incidences_eq]

/-- Rotated faces have the same edges. -/
theorem exists_side_eq_of_rotation {f : F} {f' : F'} (h : IsRotation (G'.side f') (G.side f))
    (n : Fin 3) : ∃ n', G'.side f' n' = G.side f n := by
  obtain ⟨d, hd⟩ := h
  exact ⟨n - d, by rw [hd, sub_add_cancel]⟩

/-- Steps that avoid the square of an exchange stay steps. -/
theorem ReachesIn.map_of_isFlip
    (hr : ∀ f, f ≠ T₁ → f ≠ T₂ → IsRotation (G'.side (π f)) (G.side f)) {s : Set F} {n : ℕ}
    {f : F} (h : G.ReachesIn s n f) (hfar : ∀ q ≤ n, ¬G.ReachesIn {T₁, T₂} q f) :
    G'.ReachesIn (π '' s) n (π f) := by
  induction n generalizing f with
  | zero => cases h with | done h => exact .done ⟨f, h, rfl⟩
  | succ n ih =>
    cases h with
    | @step _ _ g hm hg =>
      have hf : f ∉ ({T₁, T₂} : Set F) := fun hf => hfar 0 (Nat.zero_le _) (.done hf)
      have hg' : g ∉ ({T₁, T₂} : Set F) := fun hg' =>
        hfar 1 (by omega) (.step hm (.done hg'))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hf hg'
      refine .step ⟨π.injective.ne hm.1, ?_⟩
        (ih hg fun q hq h => hfar (q + 1) (by omega) (.step hm h))
      obtain ⟨-, a, b, hab⟩ := hm
      obtain ⟨a', ha'⟩ := exists_side_eq_of_rotation (hr f hf.1 hf.2) a
      obtain ⟨b', hb'⟩ := exists_side_eq_of_rotation (hr g hg'.1 hg'.2) b
      exact ⟨a', b', ha'.trans (hab.trans hb'.symm)⟩

/-- Only two faces have an interior edge. -/
theorem eq_or_eq_of_side_eq [Finite F] {a b c : F × Fin 3} (hne : a ≠ b)
    (hb : G.side b.1 b.2 = G.side a.1 a.2) (hc : G.side c.1 c.2 = G.side a.1 a.2) :
    c = a ∨ c = b := by
  by_contra h
  rw [not_or] at h
  have h2 := (G.ncard_incidences (G.side a.1 a.2)).elim (fun e => e.trans_le one_le_two) le_of_eq
  have hsub : ({a, b, c} : Set (F × Fin 3)) ⊆ G.incidences (G.side a.1 a.2) := by
    rintro x (rfl | rfl | rfl)
    exacts [rfl, hb, hc]
  have h3 : ({a, b, c} : Set (F × Fin 3)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, c, hne, Ne.symm h.1, Ne.symm h.2, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  simp only [incidences] at this
  omega

/-- The edge between two faces that meet is flippable and is no boundary edge. -/
theorem FacesMeet.exists_square [Finite F] {f g : F} (h : G.FacesMeet f g) :
    ∃ i j k l m, IsRotation (G.side f) ![l, k, i] ∧ IsRotation (G.side g) ![j, m, i] ∧
      ¬G.IsBoundaryEdge i ∧ G.IsFlippable i := by
  obtain ⟨hne, a, b, hab⟩ := h
  refine ⟨G.side f a, G.side g (b + 1), G.side f (a + 2), G.side f (a + 1), G.side g (b + 2),
    ⟨2 - a, fun n => ?_⟩, ⟨2 - b, fun n => ?_⟩,
    fun hb => not_isBoundarySide_of_side_eq (a := (f, a)) (b := (g, b)) hab
      (fun e => hne (congrArg Prod.fst e)) hb,
    f, g, hne, ⟨a, rfl⟩, b, hab.symm⟩
  · have key : ∀ a n : Fin 3, n = a ∧ n + (2 - a) = 2 ∨ n = a + 1 ∧ n + (2 - a) = 0 ∨
        n = a + 2 ∧ n + (2 - a) = 1 := by decide
    rcases key a n with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e', e] <;> rfl
  · have key : ∀ a n : Fin 3, n = a ∧ n + (2 - a) = 2 ∨ n = a + 1 ∧ n + (2 - a) = 0 ∨
        n = a + 2 ∧ n + (2 - a) = 1 := by decide
    rcases key b n with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e', e]
    exacts [hab.symm, rfl, rfl]

variable [Finite F]

open scoped Classical in
/-- The counts of the two new faces. -/
theorem IsFlip.boundaryCount_square (hf : G.IsFlip G' i) (hi : ¬G.IsBoundaryEdge i)
    (hB : IsRotation (G.side T₂) ![j, m, i]) (hB0 : G.boundaryCount T₂ = 0)
    (r₁ : IsRotation (G'.side (π T₁)) ![m, l, i]) (r₂ : IsRotation (G'.side (π T₂)) ![k, j, i]) :
    G'.boundaryCount (π T₁) = (if G.IsBoundaryEdge l then 1 else 0) ∧
      G'.boundaryCount (π T₂) = (if G.IsBoundaryEdge k then 1 else 0) := by
  rw [boundaryCount_of_rotation hB] at hB0
  simp only [if_neg hi, add_zero, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero,
    imp_false] at hB0
  rw [boundaryCount_of_rotation r₁, boundaryCount_of_rotation r₂]
  simp [hf.isBoundaryEdge_iff, hi, hB0.1, hB0.2]

omit [Finite F] in
/-- Faces off the square keep their counts. -/
theorem boundaryCount_eq_of_rotation (hb : ∀ e, G'.IsBoundaryEdge e ↔ G.IsBoundaryEdge e)
    {f : F} {f' : F'} (h : IsRotation (G'.side f') (G.side f)) :
    G'.boundaryCount f' = G.boundaryCount f := by
  classical
  simp only [boundaryCount, hb]
  exact h.sum_eq fun _ b => if G.IsBoundaryEdge b then 1 else 0

/-- **Some exchange lowers the measure**, when there are an ear and an inner face. -/
theorem exists_flip_earMeasure_lt (hconn : ∀ f g, G.Linked Set.univ f g)
    (hin : G.innerFaces.Nonempty) (hear : ¬G.HasNoEar) :
    ∃ i, G.IsFlippable i ∧
      ∀ {H : Type v} (G' : TriangleGluing E H), G.IsFlip G' i → G'.earMeasure < G.earMeasure := by
  classical
  simp only [hasNoEar_iff, not_forall, not_le] at hear
  obtain ⟨f₀, hf₀⟩ := hear
  obtain ⟨g₀, hg₀⟩ := hin
  set D := {n | ∃ f, 2 ≤ G.boundaryCount f ∧ G.ReachesIn G.innerFaces n f}
  have hD : D.Nonempty := (exists_reachesIn hconn hg₀ f₀).imp fun n hn => ⟨f₀, hf₀, hn⟩
  obtain ⟨f, hf, hr⟩ := Nat.sInf_mem hD
  have hmin : ∀ n, (∃ f, 2 ≤ G.boundaryCount f ∧ G.ReachesIn G.innerFaces n f) → sInf D ≤ n :=
    fun n hn => Nat.sInf_le hn
  obtain ⟨d, hd⟩ : ∃ d, sInf D = d + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0] at hr
    cases hr with | done h => exact absurd (show G.boundaryCount f = 0 from h) (by omega)
  rw [hd] at hr
  obtain ⟨A, B, hB, hAB, hA⟩ := hr.exists_last
  obtain ⟨i, j, k, l, m, hrA, hrB, hi, hfl⟩ := hAB.exists_square
  refine ⟨i, hfl, fun {H} G' hflip => ?_⟩
  obtain ⟨π, r₁, r₂, hrest⟩ := hflip.exists_faces hAB.1 hrA hrB
  obtain ⟨c₁, c₂⟩ := hflip.boundaryCount_square hi hrB hB r₁ r₂
  have cA : G.boundaryCount A =
      (if G.IsBoundaryEdge l then 1 else 0) + (if G.IsBoundaryEdge k then 1 else 0) := by
    rw [boundaryCount_of_rotation hrA, if_neg hi, add_zero]
  have csame : ∀ h, h ≠ A → h ≠ B → G'.boundaryCount (π h) = G.boundaryCount h := fun h hA hB =>
    boundaryCount_eq_of_rotation hflip.isBoundaryEdge_iff (hrest h hA hB)
  have hsub : {f' | 2 ≤ G'.boundaryCount f'} ⊆ π '' {f | 2 ≤ G.boundaryCount f ∧ f ≠ A} := by
    intro f' hf'
    obtain ⟨h, rfl⟩ := π.surjective f'
    refine ⟨h, ?_, rfl⟩
    have hA' : h ≠ A := by
      rintro rfl
      simp only [Set.mem_ofPred_eq, c₁] at hf'
      split at hf' <;> omega
    have hB' : h ≠ B := by
      rintro rfl
      simp only [Set.mem_ofPred_eq, c₂] at hf'
      split at hf' <;> omega
    exact ⟨(csame h hA' hB') ▸ hf', hA'⟩
  have hle : {f' | 2 ≤ G'.boundaryCount f'}.ncard ≤
      {f | 2 ≤ G.boundaryCount f ∧ f ≠ A}.ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  rw [earMeasure, earMeasure, Prod.Lex.toLex_lt_toLex]
  by_cases hA2 : 2 ≤ G.boundaryCount A
  · refine .inl (lt_of_le_of_lt hle (Set.ncard_lt_ncard ⟨fun h hh => hh.1, fun hh => ?_⟩
      (Set.toFinite _)))
    exact (hh (show A ∈ {f | 2 ≤ G.boundaryCount f} from hA2)).2 rfl
  have hle' : {f' | 2 ≤ G'.boundaryCount f'}.ncard ≤ {f | 2 ≤ G.boundaryCount f}.ncard :=
    hle.trans (Set.ncard_le_ncard (fun h hh => hh.1) (Set.toFinite _))
  refine (lt_or_eq_of_le hle').imp id fun heq => ⟨heq, ?_⟩
  -- the ear keeps its distance but the inner face has moved towards it
  have hA1 : G.boundaryCount A = 1 := by
    rcases Nat.eq_zero_or_pos (G.boundaryCount A) with h0 | h0
    · exact absurd (hmin d ⟨f, hf, add_zero d ▸ hA.trans (.done h0)⟩) (by omega)
    · omega
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    subst h0
    cases hA with | done h => exact hA2 (Set.mem_singleton_iff.1 h ▸ hf)
  obtain ⟨X, A', hA', hXA, hX⟩ := hA.exists_last
  obtain rfl : A' = A := hA'
  have hfar : ∀ q ≤ d', ¬G.ReachesIn {A', B} q f := by
    intro q hq h
    have hor : G.ReachesIn {A'} q f ∨ G.ReachesIn {B} q f := by
      clear hmin hle hle' heq hr hA hX hf hd
      induction q generalizing f with
      | zero =>
        cases h with | done h => exact h.imp (fun e => .done e) fun e => .done e
      | succ q ih =>
        cases h with | step hm hg => exact (ih _ (by omega) hg).imp (.step hm) (.step hm)
    rcases hor with h | h
    · exact absurd (hmin (q + 1) ⟨f, hf, h.trans (.step hAB (.done hB))⟩) (by omega)
    · exact absurd (hmin q ⟨f, hf, h.trans (.done hB)⟩) (by omega)
  have hfA : f ≠ A' := fun e => hfar 0 (Nat.zero_le _) (.done (.inl e))
  have hfB : f ≠ B := fun e => hfar 0 (Nat.zero_le _) (.done (.inr e))
  have hXB : X ≠ B := fun e =>
    absurd (hmin d' ⟨f, hf, add_zero d' ▸ hX.trans (.done (e ▸ hB))⟩) (by omega)
  -- the edge towards the ear moves into the new inner face
  obtain ⟨x, n, hxn⟩ := hXA.2
  obtain ⟨a, ha⟩ : ∃ a, G.side A' a = i := by
    obtain ⟨d, hd⟩ := hrA
    exact ⟨2 - d, by simp [hd]⟩
  obtain ⟨b, hb⟩ : ∃ b, G.side B b = i := by
    obtain ⟨d, hd⟩ := hrB
    exact ⟨2 - d, by simp [hd]⟩
  have hne : G.side A' n ≠ i := fun e => by
    rcases eq_or_eq_of_side_eq (G := G) (a := (A', a)) (b := (B, b)) (c := (X, x))
      (fun e' => hAB.1 (congrArg Prod.fst e')) (hb.trans ha.symm)
      ((hxn.trans e).trans ha.symm) with e' | e'
    exacts [hXA.1 (congrArg Prod.fst e'), hXB (congrArg Prod.fst e')]
  have hint : ¬G.IsBoundaryEdge (G.side A' n) :=
    not_isBoundarySide_of_side_eq (a := (A', n)) (b := (X, x)) hxn.symm
      fun e => hXA.1 (congrArg Prod.fst e).symm
  obtain ⟨x', hx'⟩ := exists_side_eq_of_rotation (hrest X hXA.1 hXB) x
  have hl : G.side A' n = l ∨ G.side A' n = k := by
    obtain ⟨d, hd⟩ := hrA
    have := hd n
    revert this
    generalize n + d = p
    fin_cases p <;> intro this
    exacts [.inl this, .inr this, absurd this hne]
  rw [cA] at hA1
  obtain ⟨Y, y, hY, hy⟩ : ∃ Y y, G'.boundaryCount Y = 0 ∧ G'.side Y y = G.side A' n := by
    rcases hl with e | e
    · rw [e] at hint
      obtain ⟨d, hd⟩ := r₁
      exact ⟨π A', 1 - d, by rw [c₁, if_neg hint], by simp [hd, e]⟩
    · rw [e] at hint
      obtain ⟨d, hd⟩ := r₂
      exact ⟨π B, 0 - d, by rw [c₂, if_neg hint], by simp [hd, e]⟩
  have hYX : π X ≠ Y := by
    intro e
    have hA0 : Y ∈ G'.innerFaces := hY
    rw [← e, innerFaces, Set.mem_ofPred_eq, csame X hXA.1 hXB] at hA0
    exact absurd (hmin d' ⟨f, hf, add_zero d' ▸ hX.trans (.done hA0)⟩) (by omega)
  have hfG : G'.boundaryCount (π f) = G.boundaryCount f := csame f hfA hfB
  rw [hd]
  refine lt_of_le_of_lt (Nat.sInf_le ⟨π f, hfG ▸ hf, (Set.image_singleton ▸
    hX.map_of_isFlip hrest hfar : G'.ReachesIn {π X} d' (π f)).trans
      (.step ⟨hYX, x', y, hx'.trans (hxn.trans hy.symm)⟩ (.done hY))⟩) (by omega)

end Flip

end Canon.TriangleGluing
