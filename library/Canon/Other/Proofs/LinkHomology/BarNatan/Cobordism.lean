import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.LinkHomology.BarNatan.Smoothing
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of abstract cobordisms between smoothings

A cobordism between two smoothings with the same ends is a compact surface whose boundary is the
source, the target and the vertical segments over the ends, taken up to homeomorphism fixing the
boundary. It is recorded by the multiset of its components: what boundary each one carries, its
degree (Euler characteristic less half the number of vertical segments) and its dots. Stacking
two cobordisms amalgamates their components along the middle smoothing, and the degree is
additive. That the result is again a surface is the inequality of
`Canon.Lemmas.LinkHomology.MatchingOrbits`.
-/

namespace Canon.BarNatan

open ComponentData Sum

/-- The labels of the boundary of a cobordism from `S` to `T`: the circles of `S`, those of `T`,
and the vertical segments over the ends. -/
abbrev Atom {n : ℕ} (S T : Smoothing n) : Type :=
  S.Circle ⊕ (T.Circle ⊕ Fin n)

variable {n : ℕ} {S T U V : Smoothing n}

namespace ComponentData

/-- The vertical segments on a component. -/
def walls (p : ComponentData (Atom S T)) : Finset (Fin n) :=
  p.boundary.toRight.toRight

/-- The number of boundary circles of a component: its circles of the source and of the target,
and the closed curves that the arcs of both form with the vertical segments. -/
def boundaryCircles (p : ComponentData (Atom S T)) : ℕ :=
  p.boundary.toLeft.card + p.boundary.toRight.toLeft.card +
    ((walls p).image (closureUnder S.arc T.arc)).card

/-- A component is a connected orientable surface of some genus `g`: it contains whole boundary
curves, and its Euler characteristic, the degree plus half the number of vertical segments, is
`2 - 2 g` less the number of boundary circles. -/
def IsSurface (p : ComponentData (Atom S T)) : Prop :=
  (∀ i ∈ walls p, S.arc i ∈ walls p ∧ T.arc i ∈ walls p) ∧
    ∃ g : ℕ, 2 * p.degree + (walls p).card = 2 * (2 - 2 * (g : ℤ) - boundaryCircles p)

end ComponentData

/-- An abstract dotted cobordism between smoothings with the same ends: components that share out
every boundary circle and vertical segment, each a connected orientable surface with some dots.
Closed components are allowed.



-/
@[ext]
structure Cobordism (S T : Smoothing n) where
  /-- The connected components. -/
  components : Multiset (ComponentData (Atom S T))
  countP_eq_one : ∀ a, components.countP (fun p => a ∈ p.boundary) = 1
  isSurface : ∀ p ∈ components, p.IsSurface

namespace Cobordism

/-- The degree of a cobordism, `χ - n / 2` less twice the number of dots.



-/
def degree (f : Cobordism S T) : ℤ :=
  (f.components.map ComponentData.degree).sum - 2 * (f.components.map ComponentData.dots).sum

lemma isSeparated (f : Cobordism S T) : IsSeparated f.components :=
  fun a => (f.countP_eq_one a).le

section aux

lemma toLeft_image_map {α β α' β' : Type*} [DecidableEq α'] [DecidableEq β'] (f : α → α')
    (g : β → β') (s : Finset (α ⊕ β)) : (s.image (Sum.map f g)).toLeft = s.toLeft.image f := by
  ext; simp

lemma card_image_sumMap {α β α' β' : Type*} [DecidableEq α'] [DecidableEq β'] (f : α → α')
    (g : β → β') (s : Finset (α ⊕ β)) :
    (s.image (Sum.map f g)).card = (s.toLeft.image f).card + (s.toRight.image g).card := by
  rw [← Finset.card_toLeft_add_card_toRight (u := s.image (Sum.map f g)), toLeft_image_map]
  congr 2
  ext; simp

lemma card_image_le_of_factors {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (W : Finset α)
    {f : α → β} {g : α → γ} (h : ∀ a b, f a = f b → g a = g b) :
    (W.image g).card ≤ (W.image f).card := by
  refine le_of_le_of_eq (b := (W.image fun a => (f a, g a)).card) ?_ ?_
  · refine le_of_eq_of_le ?_ (Finset.card_image_le (f := Prod.snd))
    rw [Finset.image_image]; rfl
  · rw [← Finset.card_image_of_injOn (f := Prod.fst), Finset.image_image]
    · rfl
    · rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' rfl
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Prod.mk.injEq] at hx hx'
      obtain ⟨a, -, ha, rfl⟩ := hx
      obtain ⟨b, -, hb, rfl⟩ := hx'
      exact Prod.ext rfl (h a b (ha.trans hb.symm))

lemma generatedSetoid_iff_step (s t : Equiv.Perm (Fin n)) (a b : Fin n) :
    generatedSetoid s t a b ↔ Relation.EqvGen (Step [s, t]) a b := by
  have : Step [s, t] = fun a b => s a = b ∨ t a = b := by
    ext a b; simp [Step]
  rw [this]
  rfl

lemma orbitSet_pair (s t : Equiv.Perm (Fin n)) :
    orbitSet [s, t] = closureUnder (s : Fin n → Fin n) t := by
  ext i j
  rw [mem_closureUnder_iff s.injective t.injective, mem_orbitSet, generatedSetoid_iff_step]

lemma orbitCount_pair (s t : Equiv.Perm (Fin n)) (W : Finset (Fin n)) :
    orbitCount [s, t] W = (W.image (closureUnder s t)).card := by
  rw [orbitCount, orbitSet_pair]

lemma exists_le_of_le_map {α β : Type*} (f : α → β) {s : Multiset α} {t : Multiset β}
    (h : t ≤ s.map f) : ∃ u ≤ s, t = u.map f := by
  classical
  induction s using Multiset.induction generalizing t with
  | empty => exact ⟨0, le_rfl, Multiset.le_zero.1 h⟩
  | cons a s ih =>
    rw [Multiset.map_cons] at h
    by_cases ha : f a ∈ t
    · obtain ⟨u, hu, hut⟩ := ih (t := t.erase (f a)) (Multiset.erase_le_iff_le_cons.2 h)
      exact ⟨a ::ₘ u, Multiset.cons_le_cons a hu,
        by rw [Multiset.map_cons, ← hut, Multiset.cons_erase ha]⟩
    · obtain ⟨u, hu, hut⟩ := ih ((Multiset.le_cons_of_notMem ha).1 h)
      exact ⟨u, hu.trans (Multiset.le_cons_self _ _), hut⟩

lemma degree_sum {A : Type*} [DecidableEq A] (F : Multiset (ComponentData A)) :
    F.sum.degree = (F.map ComponentData.degree).sum := by
  induction F using Multiset.induction <;> simp [*]

lemma dots_sum {A : Type*} [DecidableEq A] (F : Multiset (ComponentData A)) :
    F.sum.dots = (F.map ComponentData.dots).sum := by
  induction F using Multiset.induction <;> simp [*]

end aux

section id

/-- The vertical cylinder on a circle. -/
def cylinder (c : S.Circle) : ComponentData (Atom S S) :=
  ⟨{inl c, inr (inl c)}, 0, 0⟩

/-- The vertical curtain on an arc. -/
def curtain (i : Fin n) : ComponentData (Atom S S) :=
  ⟨{inr (inr i), inr (inr (S.arc i))}, 0, 0⟩

/-- The components of the product cobordism. -/
def idComponents (S : Smoothing n) : Multiset (ComponentData (Atom S S)) :=
  (Finset.univ : Finset S.Circle).val.map cylinder +
    ({i | i < S.arc i} : Finset (Fin n)).val.map curtain

lemma countP_idComponents (a : Atom S S) :
    (idComponents S).countP (fun p => a ∈ p.boundary) = 1 := by
  rw [idComponents, Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
    ← Finset.filter_val, ← Finset.filter_val, ← Finset.card_def, ← Finset.card_def,
    Finset.filter_filter]
  rcases a with c | c | i
  · simp [cylinder, curtain, Finset.filter_eq]
  · simp [cylinder, curtain, Finset.filter_eq]
  · simp only [cylinder, curtain, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
      Finset.filter_false, Finset.card_empty, zero_add, inr.injEq]
    rw [Finset.card_eq_one]
    refine ⟨min i (S.arc i), Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, rfl | rfl⟩
      · exact (min_eq_left hj.le).symm
      · rw [S.arc_arc, min_eq_right hj.le]
    · rintro rfl
      rcases lt_or_gt_of_ne (S.arc_ne i) with h | h
      · simp [min_eq_right h.le, S.arc_arc, h]
      · simp [min_eq_left h.le, h]

lemma isSurface_idComponents {p : ComponentData (Atom S S)} (hp : p ∈ idComponents S) :
    p.IsSurface := by
  simp only [idComponents, Multiset.mem_add, Multiset.mem_map] at hp
  rcases hp with ⟨c, -, rfl⟩ | ⟨i, -, rfl⟩
  · have hw : walls (cylinder c) = ∅ := by ext; simp [walls, cylinder]
    refine ⟨by simp [hw], 0, ?_⟩
    have h₁ : (cylinder c).boundary.toLeft = {c} := by ext; simp [cylinder]
    have h₂ : (cylinder c).boundary.toRight.toLeft = {c} := by ext; simp [cylinder]
    simp [boundaryCircles, hw, h₁, h₂, show (cylinder c).degree = 0 from rfl]
  · have hw : walls (curtain (S := S) i) = {i, S.arc i} := by ext; simp [walls, curtain]
    refine ⟨by simp [hw, S.arc_arc], 0, ?_⟩
    have h₁ : (curtain (S := S) i).boundary.toLeft = ∅ := by ext; simp [curtain]
    have h₂ : (curtain (S := S) i).boundary.toRight.toLeft = ∅ := by ext; simp [curtain]
    have h₃ : closureUnder S.arc S.arc (S.arc i) = closureUnder S.arc S.arc i := by
      ext j
      rw [mem_closureUnder_iff S.arc.injective S.arc.injective,
        mem_closureUnder_iff S.arc.injective S.arc.injective]
      exact ⟨fun h => .trans _ _ _ (.rel _ _ (.inl rfl)) h,
        fun h => .trans _ _ _ (.symm _ _ (.rel _ _ (.inl rfl))) h⟩
    simp [boundaryCircles, hw, h₁, h₂, h₃, Finset.card_pair (S.arc_ne i).symm,
      show (curtain (S := S) i).degree = 0 from rfl]

/-- The product cobordism `S × [0, 1]`.

-/
protected def id (S : Smoothing n) : Cobordism S S where
  components := idComponents S
  countP_eq_one := countP_idComponents
  isSurface _ := isSurface_idComponents

@[simp] lemma id_components : (Cobordism.id S).components = idComponents S := rfl

end id

section comp

/-- The labels of a cobordism from `S` to `T` among those of two stacked cobordisms. -/
def lowerIncl : Atom S T → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)) :=
  Sum.map id (Sum.map id inr)

/-- The labels of a cobordism from `T` to `U` among those of two stacked cobordisms. -/
def upperIncl : Atom T U → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)) :=
  inr

/-- The labels that survive stacking. -/
def outerIncl : Atom S U → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)) :=
  Sum.map id inr

/-- The components of two stacked cobordisms: amalgamate along the middle, then forget it. -/
def compComponents (f : Multiset (ComponentData (Atom S T))) (g : Multiset (ComponentData (Atom T U))) :
    Multiset (ComponentData (Atom S U)) :=
  (amalgamate (f.map (ComponentData.map lowerIncl) + g.map (ComponentData.map upperIncl))).map
    (ComponentData.comap (outerIncl (T := T)))

lemma lowerIncl_injective :
    Function.Injective (lowerIncl : Atom S T → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n))) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap Sum.inr_injective)

lemma upperIncl_injective :
    Function.Injective (upperIncl : Atom T U → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n))) :=
  Sum.inr_injective

variable (f : Cobordism S T) (g : Cobordism T U)

lemma countP_stack (a : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n))) :
    (f.components.map (ComponentData.map (lowerIncl (U := U))) +
      g.components.map (ComponentData.map (upperIncl (S := S)))).countP (fun p => a ∈ p.boundary) =
      match a with
      | inl _ => 1
      | inr (inl _) => 2
      | inr (inr (inl _)) => 1
      | inr (inr (inr _)) => 2 := by
  rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
  rcases a with c | c | c | i
  · simpa [lowerIncl, upperIncl] using f.countP_eq_one (inl c)
  · simp [lowerIncl, upperIncl, f.countP_eq_one (inr (inl c)), g.countP_eq_one (inl c)]
  · simpa [lowerIncl, upperIncl] using g.countP_eq_one (inr (inl c))
  · simp [lowerIncl, upperIncl, f.countP_eq_one (inr (inr i)), g.countP_eq_one (inr (inr i))]

lemma countP_compComponents (a : Atom S U) :
    (compComponents f.components g.components).countP (fun p => a ∈ p.boundary) = 1 := by
  rw [compComponents, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  simp only [mem_comap_boundary]
  refine countP_amalgamate (Multiset.countP_pos.1 ?_)
  rw [countP_stack]
  rcases a with c | c | i <;> simp [outerIncl]

lemma isSurface_compComponents {q : ComponentData (Atom S U)}
    (hq : q ∈ compComponents f.components g.components) : q.IsSurface := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hq
  obtain ⟨P, hPle, hPsum, hPcount, hconn⟩ := exists_pieces_of_mem_amalgamate hQ
  -- split the pieces by the cobordism that they come from
  obtain ⟨f₀, g₀, hf₀, hg₀, rfl⟩ : ∃ f₀ g₀, f₀ ≤ f.components ∧ g₀ ≤ g.components ∧
      P = f₀.map (ComponentData.map lowerIncl) + g₀.map (ComponentData.map upperIncl) := by
    obtain ⟨f₀, hf₀, e₁⟩ := exists_le_of_le_map _
      (Multiset.inter_le_right (s := P) (t := f.components.map (ComponentData.map lowerIncl)))
    obtain ⟨g₀, hg₀, e₂⟩ := exists_le_of_le_map _
      (show P - f.components.map (ComponentData.map lowerIncl) ≤
        g.components.map (ComponentData.map upperIncl) from tsub_le_iff_left.2 hPle)
    refine ⟨f₀, g₀, hf₀, hg₀, ?_⟩
    rw [← e₁, ← e₂, Multiset.ext]
    intro x
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  have hfQ : ∀ p ∈ f₀, ∀ a ∈ p.boundary, lowerIncl a ∈ Q.boundary := fun p hp a ha => by
    rw [← hPsum]
    exact mem_boundary_sum.2 ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)),
      Finset.mem_image_of_mem _ ha⟩
  have hgQ : ∀ p ∈ g₀, ∀ a ∈ p.boundary, upperIncl a ∈ Q.boundary := fun p hp a ha => by
    rw [← hPsum]
    exact mem_boundary_sum.2 ⟨_, Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)),
      Finset.mem_image_of_mem _ ha⟩
  have hfle : ∀ a, f₀.countP (fun p => a ∈ p.boundary) ≤ 1 := fun a =>
    (Multiset.countP_le_of_le _ hf₀).trans (f.countP_eq_one a).le
  have hgle : ∀ a, g₀.countP (fun p => a ∈ p.boundary) ≤ 1 := fun a =>
    (Multiset.countP_le_of_le _ hg₀).trans (g.countP_eq_one a).le
  -- each label of `Q` lies on exactly one piece from each side that carries it
  have cS : ∀ c, inl c ∈ Q.boundary → f₀.countP (fun p => inl c ∈ p.boundary) = 1 := by
    intro c hc
    have h := hPcount _ hc
    rw [countP_stack, Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter] at h
    simpa [lowerIncl, upperIncl] using h
  have cU : ∀ c, inr (inr (inl c)) ∈ Q.boundary →
      g₀.countP (fun p => inr (inl c) ∈ p.boundary) = 1 := by
    intro c hc
    have h := hPcount _ hc
    rw [countP_stack, Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter] at h
    simpa [lowerIncl, upperIncl] using h
  have cT : ∀ c, inr (inl c) ∈ Q.boundary →
      f₀.countP (fun p => inr (inl c) ∈ p.boundary) = 1 ∧
        g₀.countP (fun p => inl c ∈ p.boundary) = 1 := by
    intro c hc
    have h := hPcount _ hc
    rw [countP_stack, Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter] at h
    simp [lowerIncl, upperIncl] at h
    have h₁ := hfle (inr (inl c))
    have h₂ := hgle (inl c)
    omega
  have cW : ∀ i, inr (inr (inr i)) ∈ Q.boundary →
      f₀.countP (fun p => inr (inr i) ∈ p.boundary) = 1 ∧
        g₀.countP (fun p => inr (inr i) ∈ p.boundary) = 1 := by
    intro i hi
    have h := hPcount _ hi
    rw [countP_stack, Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter] at h
    simp [lowerIncl, upperIncl] at h
    have h₁ := hfle (inr (inr i))
    have h₂ := hgle (inr (inr i))
    omega
  set W : Finset (Fin n) := Q.boundary.toRight.toRight.toRight with hW
  have hwalls : walls (Q.comap (outerIncl (S := S) (T := T) (U := U))) = W := by
    ext; simp [walls, hW, outerIncl]
  have memW : ∀ i, i ∈ W ↔ inr (inr (inr i)) ∈ Q.boundary := by simp [hW]
  have hWf : ∀ p ∈ f₀, walls p ⊆ W := fun p hp i hi =>
    (memW i).2 (hfQ p hp (inr (inr i)) (by simpa [walls] using hi))
  have hWg : ∀ p ∈ g₀, walls p ⊆ W := fun p hp i hi =>
    (memW i).2 (hgQ p hp (inr (inr i)) (by simpa [walls] using hi))
  have closedS : ∀ i ∈ W, S.arc i ∈ W ∧ T.arc i ∈ W := by
    intro i hi
    obtain ⟨p, hp, hip⟩ := Multiset.countP_pos.1
      (by rw [(cW i ((memW i).1 hi)).1]; exact Nat.one_pos)
    obtain ⟨h₁, -⟩ := f.isSurface p (Multiset.mem_of_le hf₀ hp)
    have := h₁ i (by simpa [walls] using hip)
    exact ⟨hWf p hp this.1, hWf p hp this.2⟩
  have closedU : ∀ i ∈ W, U.arc i ∈ W := by
    intro i hi
    obtain ⟨p, hp, hip⟩ := Multiset.countP_pos.1
      (by rw [(cW i ((memW i).1 hi)).2]; exact Nat.one_pos)
    obtain ⟨h₁, -⟩ := g.isSurface p (Multiset.mem_of_le hg₀ hp)
    exact hWg p hp (h₁ i (by simpa [walls] using hip)).2
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hwalls] at hi ⊢
    exact ⟨(closedS i hi).1, closedU i hi⟩
  -- the orientable surface of the three matchings
  obtain ⟨g₃, hg₃⟩ := exists_genus_matchings_on (col := fun i : Fin n => decide ((i : ℕ) % 2 = 0))
    (s := S.arc) (t := T.arc) (u := U.arc) (W := W) S.arc_arc T.arc_arc U.arc_arc
    S.parity_arc T.parity_arc U.parity_arc
    (fun i hi => (closedS i hi).1) (fun i hi => (closedS i hi).2) closedU
  rw [orbitCount_pair, orbitCount_pair, orbitCount_pair] at hg₃
  -- sums over the pieces
  have sumC : (f₀.map fun p => p.boundary.toLeft.card).sum = Q.boundary.toLeft.card :=
    sum_card_eq_card _ (fun p : ComponentData (Atom S T) => p.boundary.toLeft) _
      (fun p hp c hc => by simpa [lowerIncl] using hfQ p hp (inl c) (by simpa using hc))
      (fun c hc => by simpa using cS c (by simpa using hc))
  have sumT₁ : (f₀.map fun p => p.boundary.toRight.toLeft.card).sum =
      Q.boundary.toRight.toLeft.card :=
    sum_card_eq_card _ (fun p : ComponentData (Atom S T) => p.boundary.toRight.toLeft) _
      (fun p hp c hc => by simpa [lowerIncl] using hfQ p hp (inr (inl c)) (by simpa using hc))
      (fun c hc => by simpa using (cT c (by simpa using hc)).1)
  have sumT₂ : (g₀.map fun p => p.boundary.toLeft.card).sum = Q.boundary.toRight.toLeft.card :=
    sum_card_eq_card _ (fun p : ComponentData (Atom T U) => p.boundary.toLeft) _
      (fun p hp c hc => by simpa [upperIncl] using hgQ p hp (inl c) (by simpa using hc))
      (fun c hc => by simpa using (cT c (by simpa using hc)).2)
  have sumU : (g₀.map fun p => p.boundary.toRight.toLeft.card).sum =
      Q.boundary.toRight.toRight.toLeft.card :=
    sum_card_eq_card _ (fun p : ComponentData (Atom T U) => p.boundary.toRight.toLeft) _
      (fun p hp c hc => by simpa [upperIncl] using hgQ p hp (inr (inl c)) (by simpa using hc))
      (fun c hc => by simpa using cU c (by simpa using hc))
  have sumWf : (f₀.map fun p => (walls p).card).sum = W.card :=
    sum_card_eq_card _ (fun p => walls p) _ hWf
      (fun i hi => by simpa [walls] using (cW i ((memW i).1 hi)).1)
  have sumWg : (g₀.map fun p => (walls p).card).sum = W.card :=
    sum_card_eq_card _ (fun p => walls p) _ hWg
      (fun i hi => by simpa [walls] using (cW i ((memW i).1 hi)).2)
  have sumL : (f₀.map fun p => ((walls p).image (closureUnder S.arc T.arc)).card).sum =
      (W.image (closureUnder S.arc T.arc)).card := by
    refine sum_card_eq_card _ (fun p => (walls p).image (closureUnder S.arc T.arc)) _
      (fun p hp => Finset.image_subset_image (hWf p hp)) fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    refine Eq.trans (Multiset.countP_congr rfl fun p hp => ?_) (cW i ((memW i).1 hi)).1
    simp only [Finset.mem_image, eq_iff_iff]
    constructor
    · rintro ⟨j, hj, hij⟩
      have hsub : orbitSet [S.arc, T.arc] j ⊆ walls p := by
        refine orbitSet_subset (fun σ hσ a => ?_) hj
        obtain ⟨h₁, -⟩ := f.isSurface p (Multiset.mem_of_le hf₀ hp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with rfl | rfl
        · exact ⟨fun h => by simpa [S.arc_arc] using (h₁ _ h).1, fun h => (h₁ _ h).1⟩
        · exact ⟨fun h => by simpa [T.arc_arc] using (h₁ _ h).2, fun h => (h₁ _ h).2⟩
      have hmem : i ∈ closureUnder S.arc T.arc j :=
        hij ▸ (mem_closureUnder_iff S.arc.injective T.arc.injective).2 (.refl i)
      have : i ∈ orbitSet [S.arc, T.arc] j := by
        rw [mem_closureUnder_iff S.arc.injective T.arc.injective] at hmem
        refine mem_orbitSet.2 (hmem.mono fun a b h => ?_)
        rcases h with h | h
        exacts [⟨S.arc, by simp, h⟩, ⟨T.arc, by simp, h⟩]
      simpa [walls] using hsub this
    · exact fun h => ⟨i, by simpa [walls] using h, rfl⟩
  have sumR : (g₀.map fun p => ((walls p).image (closureUnder T.arc U.arc)).card).sum =
      (W.image (closureUnder T.arc U.arc)).card := by
    refine sum_card_eq_card _ (fun p => (walls p).image (closureUnder T.arc U.arc)) _
      (fun p hp => Finset.image_subset_image (hWg p hp)) fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    refine Eq.trans (Multiset.countP_congr rfl fun p hp => ?_) (cW i ((memW i).1 hi)).2
    simp only [Finset.mem_image, eq_iff_iff]
    constructor
    · rintro ⟨j, hj, hij⟩
      have hsub : orbitSet [T.arc, U.arc] j ⊆ walls p := by
        refine orbitSet_subset (fun σ hσ a => ?_) hj
        obtain ⟨h₁, -⟩ := g.isSurface p (Multiset.mem_of_le hg₀ hp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with rfl | rfl
        · exact ⟨fun h => by simpa [T.arc_arc] using (h₁ _ h).1, fun h => (h₁ _ h).1⟩
        · exact ⟨fun h => by simpa [U.arc_arc] using (h₁ _ h).2, fun h => (h₁ _ h).2⟩
      have hmem : i ∈ closureUnder T.arc U.arc j :=
        hij ▸ (mem_closureUnder_iff T.arc.injective U.arc.injective).2 (.refl i)
      have : i ∈ orbitSet [T.arc, U.arc] j := by
        rw [mem_closureUnder_iff T.arc.injective U.arc.injective] at hmem
        refine mem_orbitSet.2 (hmem.mono fun a b h => ?_)
        rcases h with h | h
        exacts [⟨T.arc, by simp, h⟩, ⟨U.arc, by simp, h⟩]
      simpa [walls] using hsub this
    · exact fun h => ⟨i, by simpa [walls] using h, rfl⟩
  -- connectedness, seen through the classes of the three matchings
  set orb := orbitSet [S.arc, T.arc, U.arc]
  have hν := hconn (N := S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Finset (Fin n))))
    (Sum.map id (Sum.map id (Sum.map id orb)))
  have νQ : (Q.boundary.image (Sum.map id (Sum.map id (Sum.map id orb)))).card =
      Q.boundary.toLeft.card + (Q.boundary.toRight.toLeft.card +
        (Q.boundary.toRight.toRight.toLeft.card + orbitCount [S.arc, T.arc, U.arc] W)) := by
    rw [card_image_sumMap, card_image_sumMap, card_image_sumMap]
    simp [hW, orb, orbitCount]
  have νf : ∀ p : ComponentData (Atom S T),
      ((p.map (lowerIncl (U := U))).boundary.image
        (Sum.map id (Sum.map id (Sum.map id orb)))).card ≤ boundaryCircles p := by
    intro p
    simp only [map_boundary, Finset.image_image, lowerIncl, Sum.map_comp_map]
    rw [card_image_sumMap, card_image_sumMap]
    have : (p.boundary.toRight.toRight.image (Sum.map (id : U.Circle → _) orb ∘ inr)).card ≤
        (p.boundary.toRight.toRight.image (closureUnder S.arc T.arc)).card :=
      card_image_le_of_factors _ fun a b h => congr_arg inr <|
        orbitSet_eq_of_subset (l := [S.arc, T.arc]) (by simp) <| orbitSet_eq_iff.2 <| by
          have := (mem_closureUnder_iff S.arc.injective T.arc.injective).1
            (h ▸ (mem_closureUnder_iff S.arc.injective T.arc.injective).2 (.refl b))
          refine this.mono fun a b h => ?_
          rcases h with h | h
          exacts [⟨S.arc, by simp, h⟩, ⟨T.arc, by simp, h⟩]
    simp only [boundaryCircles, walls, Function.id_comp, Finset.image_id]
    omega
  have νg : ∀ p : ComponentData (Atom T U),
      ((p.map (upperIncl (S := S))).boundary.image
        (Sum.map id (Sum.map id (Sum.map id orb)))).card ≤ boundaryCircles p := by
    intro p
    rw [map_boundary, Finset.image_image,
      show Sum.map id (Sum.map id (Sum.map id orb)) ∘ (upperIncl (S := S)) =
        inr ∘ Sum.map id (Sum.map id orb) from rfl,
      ← Finset.image_image, Finset.card_image_of_injective _ Sum.inr_injective,
      card_image_sumMap, card_image_sumMap]
    have : (p.boundary.toRight.toRight.image orb).card ≤
        (p.boundary.toRight.toRight.image (closureUnder T.arc U.arc)).card :=
      card_image_le_of_factors _ fun a b h =>
        orbitSet_eq_of_subset (l := [T.arc, U.arc]) (by simp) <| orbitSet_eq_iff.2 <| by
          have := (mem_closureUnder_iff T.arc.injective U.arc.injective).1
            (h ▸ (mem_closureUnder_iff T.arc.injective U.arc.injective).2 (.refl b))
          refine this.mono fun a b h => ?_
          rcases h with h | h
          exacts [⟨T.arc, by simp, h⟩, ⟨U.arc, by simp, h⟩]
    simp only [boundaryCircles, walls, Finset.image_id]
    omega
  have hsumν : ((f₀.map (ComponentData.map (lowerIncl (U := U))) +
      g₀.map (ComponentData.map (upperIncl (S := S)))).map fun p =>
        (p.boundary.image (Sum.map id (Sum.map id (Sum.map id orb)))).card).sum ≤
      (f₀.map boundaryCircles).sum + (g₀.map boundaryCircles).sum := by
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    exact Nat.add_le_add (Multiset.sum_map_le_sum_map _ _ fun p _ => νf p)
      (Multiset.sum_map_le_sum_map _ _ fun p _ => νg p)
  have hbf : (f₀.map boundaryCircles).sum = Q.boundary.toLeft.card +
      Q.boundary.toRight.toLeft.card + (W.image (closureUnder S.arc T.arc)).card := by
    rw [← sumC, ← sumT₁, ← sumL, ← Multiset.sum_map_add, ← Multiset.sum_map_add]
    rfl
  have hbg : (g₀.map boundaryCircles).sum = Q.boundary.toRight.toLeft.card +
      Q.boundary.toRight.toRight.toLeft.card + (W.image (closureUnder T.arc U.arc)).card := by
    rw [← sumT₂, ← sumU, ← sumR, ← Multiset.sum_map_add, ← Multiset.sum_map_add]
    rfl
  -- total degree of the pieces
  have genus : ∀ {A B : Smoothing n} (F : Multiset (ComponentData (Atom A B))),
      (∀ p ∈ F, p.IsSurface) → ∃ G : ℕ,
        2 * (F.map ComponentData.degree).sum + ((F.map fun p => (walls p).card).sum : ℕ) =
          4 * (Multiset.card F : ℤ) - 4 * G - 2 * ((F.map boundaryCircles).sum : ℕ) := by
    intro A B F hF
    induction F using Multiset.induction with
    | empty => exact ⟨0, by simp⟩
    | cons p F ih =>
      obtain ⟨G, hG⟩ := ih fun q hq => hF q (Multiset.mem_cons_of_mem hq)
      obtain ⟨-, g, hg⟩ := hF p (Multiset.mem_cons_self _ _)
      refine ⟨g + G, ?_⟩
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      linarith
  obtain ⟨Gf, hGf⟩ := genus f₀ fun p hp => f.isSurface p (Multiset.mem_of_le hf₀ hp)
  obtain ⟨Gg, hGg⟩ := genus g₀ fun p hp => g.isSurface p (Multiset.mem_of_le hg₀ hp)
  rw [hbf, sumWf] at hGf
  rw [hbg, sumWg] at hGg
  rw [hbf, hbg] at hsumν
  rw [νQ, Multiset.card_add, Multiset.card_map, Multiset.card_map] at hν
  have hdeg : Q.degree = (f₀.map ComponentData.degree).sum + (g₀.map ComponentData.degree).sum := by
    rw [← hPsum, Multiset.sum_add, add_degree, degree_sum, degree_sum, Multiset.map_map,
      Multiset.map_map]
    rfl
  have hbQ : boundaryCircles (Q.comap (outerIncl (S := S) (T := T) (U := U))) =
      Q.boundary.toLeft.card + Q.boundary.toRight.toRight.toLeft.card +
        (W.image (closureUnder S.arc U.arc)).card := by
    rw [boundaryCircles, hwalls]
    congr 3 <;> ext <;> simp [outerIncl]
  refine ⟨(Gf + Gg + g₃ + Q.boundary.toRight.toLeft.card +
    (W.image (closureUnder S.arc T.arc)).card + (W.image (closureUnder T.arc U.arc)).card + 1) -
      (Multiset.card f₀ + Multiset.card g₀ + orbitCount [S.arc, T.arc, U.arc] W), ?_⟩
  rw [hbQ, hwalls, comap_degree, hdeg]
  omega

/-- Stacking of cobordisms, `g` on top of `f`.

-/
protected def comp : Cobordism S U where
  components := compComponents f.components g.components
  countP_eq_one := countP_compComponents f g
  isSurface _ := isSurface_compComponents f g

@[simp] lemma comp_components :
    (f.comp g).components = compComponents f.components g.components := rfl

end comp

section category

/-- Stacking three cobordisms amalgamates all their components at once. -/
lemma compComponents_nested (f : Multiset (ComponentData (Atom S T)))
    (g : Multiset (ComponentData (Atom T U))) (h : Multiset (ComponentData (Atom U V))) :
    compComponents (compComponents f g) h =
      (amalgamate
        (f.map (ComponentData.map (Sum.map id (Sum.map id (inr ∘ inr)))) +
          g.map (ComponentData.map (inr ∘ Sum.map id (Sum.map id inr))) +
          h.map (ComponentData.map (inr ∘ inr)))).map
        (ComponentData.comap (Sum.map (id : S.Circle → S.Circle)
          (inr ∘ inr : V.Circle ⊕ Fin n → T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))))) := by
  let low : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)) →
      S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))) :=
    Sum.map id (Sum.map id (Sum.map id inr))
  let o₁ : S.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)) →
      S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))) := Sum.map id inr
  have hlow : Function.Injective low := Function.injective_id.sumMap
    (Function.injective_id.sumMap (Function.injective_id.sumMap Sum.inr_injective))
  have ho₁ : Function.Injective o₁ := Function.injective_id.sumMap Sum.inr_injective
  have e₁ : (Sum.map id (Sum.map id (inr ∘ inr)) :
      Atom S T → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)))) = low ∘ lowerIncl := by
    funext x; rcases x with x | x | x <;> rfl
  have e₂ : (inr ∘ Sum.map id (Sum.map id inr) :
      Atom T U → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)))) = low ∘ upperIncl := by
    funext x; rcases x with x | x | x <;> rfl
  have e₃ : (inr ∘ inr : Atom U V → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)))) =
      o₁ ∘ upperIncl := by
    funext x; rcases x with x | x | x <;> rfl
  have e₄ : Sum.map (id : S.Circle → S.Circle)
      (inr ∘ inr : V.Circle ⊕ Fin n → T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))) =
        o₁ ∘ outerIncl (T := U) := by
    funext x; rcases x with x | x <;> rfl
  rw [e₁, e₂, e₃, e₄]
  let X := f.map (ComponentData.map (low ∘ lowerIncl)) + g.map (ComponentData.map (low ∘ upperIncl))
  let Z := h.map (ComponentData.map (o₁ ∘ upperIncl))
  show _ = (amalgamate (X + Z)).map _
  have step : (compComponents f g).map (ComponentData.map (lowerIncl (U := V))) =
      (amalgamate X).map (ComponentData.comap o₁) := by
    rw [compComponents, Multiset.map_map]
    have hX : X = (f.map (ComponentData.map lowerIncl) + g.map (ComponentData.map upperIncl)).map
        (ComponentData.map low) := by
      simp [X, Multiset.map_add, Multiset.map_map, Function.comp_def, ComponentData.map_map]
    rw [hX, amalgamate_map hlow, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    refine map_comap_of_pullback _ (fun x => ?_) (fun c b e => ?_) p
    · rcases x with x | x | x <;> rfl
    · rcases c with c | c | c | c <;> rcases b with b | b | b | b <;>
        simp [low, o₁] at e <;> subst e
      exacts [⟨inl c, rfl, rfl⟩, ⟨inr (inl c), rfl, rfl⟩, ⟨inr (inr c), rfl, rfl⟩]
  have step' : h.map (ComponentData.map (upperIncl (S := S))) = Z.map (ComponentData.comap o₁) := by
    simp only [Z, Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun p _ => by
      rw [← ComponentData.comap_map o₁ ho₁ (p := p.map upperIncl), ComponentData.map_map]; rfl
  rw [compComponents, step, step', amalgamate_map_comap_add, Multiset.map_map]
  · exact Multiset.map_congr rfl fun p _ => ComponentData.comap_comap _ _ _
  · simp only [Z, Multiset.mem_map]
    rintro _ ⟨p, -, rfl⟩ a ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨_, rfl⟩

lemma compComponents_assoc (f : Multiset (ComponentData (Atom S T)))
    (g : Multiset (ComponentData (Atom T U))) (h : Multiset (ComponentData (Atom U V))) :
    compComponents (compComponents f g) h = compComponents f (compComponents g h) := by
  let low : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)) →
      S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))) :=
    Sum.map id (Sum.map id (Sum.map id inr))
  let o₁ : S.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)) →
      S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))) := Sum.map id inr
  let o₂ : S.Circle ⊕ (T.Circle ⊕ (V.Circle ⊕ Fin n)) →
      S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))) := Sum.map id (Sum.map id inr)
  have hlow : Function.Injective low := Function.injective_id.sumMap
    (Function.injective_id.sumMap (Function.injective_id.sumMap Sum.inr_injective))
  have ho₁ : Function.Injective o₁ := Function.injective_id.sumMap Sum.inr_injective
  have ho₂ : Function.Injective o₂ :=
    Function.injective_id.sumMap (Function.injective_id.sumMap Sum.inr_injective)
  -- all three families in the labels of the triple stack
  let X := f.map (ComponentData.map (low ∘ lowerIncl)) + g.map (ComponentData.map (low ∘ upperIncl))
  let Z := h.map (ComponentData.map (o₁ ∘ upperIncl))
  let Y : Multiset (ComponentData (S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))))) :=
    g.map (ComponentData.map (inr ∘ lowerIncl)) + h.map (ComponentData.map (inr ∘ upperIncl))
  let W := f.map (ComponentData.map (o₂ ∘ lowerIncl))
  have eXY : X + Z = Y + W := by
    have e₁ : low ∘ lowerIncl = o₂ ∘ (lowerIncl : Atom S T → _) := by
      funext x; rcases x with x | x | x <;> rfl
    have e₂ : low ∘ upperIncl = (inr ∘ lowerIncl : Atom T U →
        S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)))) := by
      funext x; rcases x with x | x | x <;> rfl
    have e₃ : o₁ ∘ upperIncl = (inr ∘ upperIncl : Atom U V →
        S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)))) := by
      funext x; rcases x with x | x | x <;> rfl
    simp only [X, Y, Z, W, e₁, e₂, e₃]
    abel
  have left : compComponents (compComponents f g) h =
      (amalgamate (X + Z)).map (ComponentData.comap (o₁ ∘ outerIncl (T := U))) := by
    have d₁ : low ∘ lowerIncl = (Sum.map id (Sum.map id (inr ∘ inr)) :
        Atom S T → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)))) := by
      funext x; rcases x with x | x | x <;> rfl
    have d₂ : low ∘ upperIncl = (inr ∘ Sum.map id (Sum.map id inr) :
        Atom T U → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)))) := by
      funext x; rcases x with x | x | x <;> rfl
    have d₃ : o₁ ∘ upperIncl = (inr ∘ inr :
        Atom U V → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n)))) := by
      funext x; rcases x with x | x | x <;> rfl
    have d₄ : o₁ ∘ outerIncl (T := U) = Sum.map (id : S.Circle → S.Circle)
        (inr ∘ inr : V.Circle ⊕ Fin n → T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))) := by
      funext x; rcases x with x | x <;> rfl
    simp only [X, Z, d₁, d₂, d₃, d₄]
    exact compComponents_nested f g h
  have right : compComponents f (compComponents g h) =
      (amalgamate (Y + W)).map (ComponentData.comap (o₂ ∘ outerIncl (T := T))) := by
    have step : (compComponents g h).map (ComponentData.map (upperIncl (S := S))) =
        (amalgamate Y).map (ComponentData.comap o₂) := by
      rw [compComponents, Multiset.map_map]
      have hY : Y = (g.map (ComponentData.map lowerIncl) + h.map (ComponentData.map upperIncl)).map
          (ComponentData.map (inr : _ → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ Fin n))))) := by
        simp [Y, Multiset.map_add, Multiset.map_map, Function.comp_def, ComponentData.map_map]
      rw [hY, amalgamate_map Sum.inr_injective, Multiset.map_map]
      refine Multiset.map_congr rfl fun p _ => ?_
      refine map_comap_of_pullback _ (fun x => ?_) (fun c b e => ?_) p
      · rcases x with x | x | x <;> rfl
      · rcases c with c | c | c | c <;> rcases b with b | b | b | b <;>
          simp [o₂] at e <;> subst e
        exacts [⟨inl c, rfl, rfl⟩, ⟨inr (inl c), rfl, rfl⟩, ⟨inr (inr c), rfl, rfl⟩]
    have step' : f.map (ComponentData.map (lowerIncl (U := V))) = W.map (ComponentData.comap o₂) := by
      simp only [W, Multiset.map_map, Function.comp_def]
      exact Multiset.map_congr rfl fun p _ => by
        rw [← ComponentData.comap_map o₂ ho₂ (p := p.map lowerIncl), ComponentData.map_map]; rfl
    rw [compComponents, step, step', add_comm, amalgamate_map_comap_add, Multiset.map_map]
    · exact Multiset.map_congr rfl fun p _ => ComponentData.comap_comap _ _ _
    · simp only [W, Multiset.mem_map]
      rintro _ ⟨p, -, rfl⟩ a ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨_, rfl⟩
  rw [left, right, eXY]
  congr 1
  funext p
  congr 1
  funext x
  rcases x with x | x | x <;> rfl

lemma id_comp (f : Cobordism S T) : (Cobordism.id S).comp f = f := by
  apply Cobordism.ext
  rw [comp_components, id_components, compComponents, add_comm, amalgamate_add]
  set F := f.components.map (ComponentData.map (upperIncl (S := S))) with hF
  have hFsep : IsSeparated F := fun a => by
    rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    rcases a with c | a
    · simp [upperIncl]
    · simpa [upperIncl] using (f.countP_eq_one a).le
  rw [hFsep.amalgamate_eq]
  have hmeet : ∀ q ∈ f.components, ∀ i : Fin n,
      (inr (inr (S.arc i)) ∈ q.boundary ↔ inr (inr i) ∈ q.boundary) := by
    intro q hq i
    obtain ⟨h, -⟩ := f.isSurface q hq
    simp only [walls, Finset.mem_toRight] at h
    exact ⟨fun hi => by simpa [S.arc_arc] using (h _ hi).1, fun hi => (h _ hi).1⟩
  rw [foldr_insertComponent_eq_map]
  · rw [hF, Multiset.map_map, Multiset.map_map]
    refine (Multiset.map_congr rfl fun r hr => ?_).trans (Multiset.map_id' _)
    simp only [Function.comp_apply]
    set E := (idComponents S).map (ComponentData.map (lowerIncl (U := T))) with hE
    have hzero : ∀ p ∈ E, p.degree = 0 ∧ p.dots = 0 := by
      simp only [hE, idComponents, Multiset.mem_map, Multiset.mem_add]
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩ <;> exact ⟨rfl, rfl⟩
    apply ComponentData.ext
    · ext a
      simp only [mem_comap_boundary, add_boundary, Finset.mem_union, mem_boundary_sum,
        Multiset.mem_filter]
      constructor
      · rintro (h | ⟨p, ⟨hp, hm⟩, ha⟩)
        · rcases a with a | a | a <;> simp [outerIncl, upperIncl] at h ⊢ <;> assumption
        · simp only [hE, idComponents, Multiset.mem_map, Multiset.mem_add] at hp
          obtain ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩ := hp
          · rcases a with a | a | a <;>
              simp [cylinder, lowerIncl, outerIncl] at ha
            subst ha
            simpa [meets_iff, cylinder, lowerIncl, upperIncl] using hm
          · rcases a with a | a | a <;> simp [curtain, lowerIncl, outerIncl] at ha
            have hm' : inr (inr i) ∈ r.boundary ∨ inr (inr (S.arc i)) ∈ r.boundary := by
              simpa [meets_iff, curtain, lowerIncl, upperIncl] using hm
            rcases ha with rfl | rfl <;> rcases hm' with hm' | hm'
            exacts [hm', (hmeet r hr _).1 hm', (hmeet r hr _).2 hm', hm']
      · intro ha
        rcases a with c | a
        · right
          refine ⟨(cylinder c).map lowerIncl, ⟨?_, ?_⟩, by simp [cylinder, lowerIncl, outerIncl]⟩
          · exact Multiset.mem_map_of_mem _
              (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ c))))
          · simp [meets_iff, cylinder, lowerIncl, upperIncl, ha]
        · left
          simpa [outerIncl, upperIncl] using ha
    · have : ∀ G : Multiset (ComponentData _), G ≤ E → G.sum.degree = 0 := fun G hG => by
        rw [degree_sum]
        exact Multiset.sum_eq_zero (by
          simpa using fun q hq => (hzero q (Multiset.mem_of_le hG hq)).1)
      simp [this _ (Multiset.filter_le _ _)]
    · have : ∀ G : Multiset (ComponentData _), G ≤ E → G.sum.dots = 0 := fun G hG => by
        rw [dots_sum]
        exact Multiset.sum_eq_zero (by
          simpa using fun q hq => (hzero q (Multiset.mem_of_le hG hq)).2)
      simp [this _ (Multiset.filter_le _ _)]
  · intro a
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    rcases a with c | c | c | i
    · simpa [lowerIncl] using ((Cobordism.id S).countP_eq_one (inl c)).le
    · simpa [lowerIncl] using ((Cobordism.id S).countP_eq_one (inr (inl c))).le
    · simp [lowerIncl]
    · simpa [lowerIncl] using ((Cobordism.id S).countP_eq_one (inr (inr i))).le
  · simp only [idComponents, Multiset.mem_map, Multiset.mem_add]
    rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩
    · rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      refine Eq.trans (Multiset.countP_congr rfl fun q _ => ?_) (f.countP_eq_one (inl c))
      simp [meets_iff, cylinder, lowerIncl, upperIncl]
    · rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      refine Eq.trans (Multiset.countP_congr rfl fun q hq => ?_) (f.countP_eq_one (inr (inr i)))
      simp [meets_iff, curtain, lowerIncl, upperIncl, hmeet q hq i]

lemma comp_id (f : Cobordism S T) : f.comp (Cobordism.id T) = f := by
  apply Cobordism.ext
  rw [comp_components, id_components, compComponents, amalgamate_add]
  set F := f.components.map (ComponentData.map (lowerIncl (U := T))) with hF
  have hFsep : IsSeparated F := fun a => by
    rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    rcases a with c | c | c | i
    · simpa [lowerIncl] using (f.countP_eq_one (inl c)).le
    · simpa [lowerIncl] using (f.countP_eq_one (inr (inl c))).le
    · simp [lowerIncl]
    · simpa [lowerIncl] using (f.countP_eq_one (inr (inr i))).le
  rw [hFsep.amalgamate_eq]
  have hmeet : ∀ q ∈ f.components, ∀ i : Fin n,
      (inr (inr (T.arc i)) ∈ q.boundary ↔ inr (inr i) ∈ q.boundary) := by
    intro q hq i
    obtain ⟨h, -⟩ := f.isSurface q hq
    simp only [walls, Finset.mem_toRight] at h
    exact ⟨fun hi => by simpa [T.arc_arc] using (h _ hi).2, fun hi => (h _ hi).2⟩
  rw [foldr_insertComponent_eq_map]
  · rw [hF, Multiset.map_map, Multiset.map_map]
    refine (Multiset.map_congr rfl fun r hr => ?_).trans (Multiset.map_id' _)
    simp only [Function.comp_apply]
    set E := (idComponents T).map (ComponentData.map (upperIncl (S := S))) with hE
    have hzero : ∀ p ∈ E, p.degree = 0 ∧ p.dots = 0 := by
      simp only [hE, idComponents, Multiset.mem_map, Multiset.mem_add]
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩ <;> exact ⟨rfl, rfl⟩
    apply ComponentData.ext
    · ext a
      simp only [mem_comap_boundary, add_boundary, Finset.mem_union, mem_boundary_sum,
        Multiset.mem_filter]
      constructor
      · rintro (h | ⟨p, ⟨hp, hm⟩, ha⟩)
        · rcases a with a | a | a <;> simp [outerIncl, lowerIncl] at h ⊢ <;> assumption
        · simp only [hE, idComponents, Multiset.mem_map, Multiset.mem_add] at hp
          obtain ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩ := hp
          · rcases a with a | a | a <;>
              simp [cylinder, upperIncl, outerIncl] at ha
            subst ha
            simpa [meets_iff, cylinder, lowerIncl, upperIncl] using hm
          · rcases a with a | a | a <;> simp [curtain, upperIncl, outerIncl] at ha
            have hm' : inr (inr i) ∈ r.boundary ∨ inr (inr (T.arc i)) ∈ r.boundary := by
              simpa [meets_iff, curtain, lowerIncl, upperIncl] using hm
            rcases ha with rfl | rfl <;> rcases hm' with hm' | hm'
            exacts [hm', (hmeet r hr _).1 hm', (hmeet r hr _).2 hm', hm']
      · intro ha
        rcases a with a | c | a
        · left
          simpa [outerIncl, lowerIncl] using ha
        · right
          refine ⟨(cylinder c).map upperIncl, ⟨?_, ?_⟩, by simp [cylinder, upperIncl, outerIncl]⟩
          · exact Multiset.mem_map_of_mem _
              (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ c))))
          · simp [meets_iff, cylinder, lowerIncl, upperIncl, ha]
        · left
          simpa [outerIncl, lowerIncl] using ha
    · have : ∀ G : Multiset (ComponentData _), G ≤ E → G.sum.degree = 0 := fun G hG => by
        rw [degree_sum]
        exact Multiset.sum_eq_zero (by
          simpa using fun q hq => (hzero q (Multiset.mem_of_le hG hq)).1)
      simp [this _ (Multiset.filter_le _ _)]
    · have : ∀ G : Multiset (ComponentData _), G ≤ E → G.sum.dots = 0 := fun G hG => by
        rw [dots_sum]
        exact Multiset.sum_eq_zero (by
          simpa using fun q hq => (hzero q (Multiset.mem_of_le hG hq)).2)
      simp [this _ (Multiset.filter_le _ _)]
  · intro a
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    rcases a with c | a
    · simp [upperIncl]
    · simpa [upperIncl] using ((Cobordism.id T).countP_eq_one a).le
  · simp only [idComponents, Multiset.mem_map, Multiset.mem_add]
    rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, -, rfl⟩), rfl⟩
    · rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      refine Eq.trans (Multiset.countP_congr rfl fun q _ => ?_) (f.countP_eq_one (inr (inl c)))
      simp [meets_iff, cylinder, lowerIncl, upperIncl]
    · rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      refine Eq.trans (Multiset.countP_congr rfl fun q hq => ?_) (f.countP_eq_one (inr (inr i)))
      simp [meets_iff, curtain, lowerIncl, upperIncl, hmeet q hq i]

lemma assoc (f : Cobordism S T) (g : Cobordism T U) (h : Cobordism U V) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Cobordism.ext (compComponents_assoc _ _ _)

end category

end Cobordism

open CategoryTheory in
/-- The category of abstract dotted cobordisms between smoothings with `n` ends, composed by
stacking. -/
instance (n : ℕ) : Category.{0} (Smoothing n) where
  Hom := Cobordism
  id := Cobordism.id
  comp f g := f.comp g
  id_comp := Cobordism.id_comp
  comp_id := Cobordism.comp_id
  assoc := Cobordism.assoc

end Canon.BarNatan
