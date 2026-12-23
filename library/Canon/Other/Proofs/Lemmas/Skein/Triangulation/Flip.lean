import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Dart
import Mathlib.Logic.Equiv.Basic

/-!
# Exchanging a diagonal of a triangle gluing

The exchange of the edge on two sides `a`, `b` of different faces is written as a permutation of
the sides. Labellings, heights, linked faces and sides on walls are transported along it.

## Main definitions

* `Canon.TriangleGluing.flipAt`: the gluing after the exchange.
* `Canon.TriangleGluing.FlipStep`, `FlipPath`: exchanges of edges of a given set.
-/

namespace Canon.TriangleGluing

variable {E F : Type*} [DecidableEq F]

/-- The side of the old square that becomes a given side after the exchange at `a`, `b`. -/
def flipPerm (a b : F × Fin 3) : Equiv.Perm (F × Fin 3) :=
  ((Equiv.swap (nextSide a) (nextSide (nextSide b))).trans
    (Equiv.swap (nextSide a) (nextSide b))).trans
      (Equiv.swap (nextSide a) (nextSide (nextSide a)))

/-- An old side with the same tail as a given side after the exchange at `a`, `b`. -/
def flipTail (a b d : F × Fin 3) : F × Fin 3 :=
  if d = a then nextSide (nextSide a)
  else if d = b then nextSide (nextSide b) else flipPerm a b d

variable (G : TriangleGluing E F) (M : Set E)

/-- The gluing after exchanging the edge on the sides `a` and `b`, with the sides renamed by
`flipPerm`. -/
def flipAt (a b : F × Fin 3) : TriangleGluing E F where
  side f n := G.side (flipPerm a b (f, n)).1 (flipPerm a b (f, n)).2
  ncard_incidences e := by
    have h : {p : F × Fin 3 | G.side (flipPerm a b (p.1, p.2)).1 (flipPerm a b (p.1, p.2)).2 = e} =
        flipPerm a b ⁻¹' {p | G.side p.1 p.2 = e} := rfl
    rw [h, Set.ncard_preimage_of_injective_subset_range (Equiv.injective _) (by simp)]
    exact G.ncard_incidences e

omit [DecidableEq F] in
/-- One exchange of an edge of `M`. -/
def FlipStep (G G' : TriangleGluing E F) : Prop :=
  ∃ i ∈ M, G.IsFlip G' i

omit [DecidableEq F] in
/-- A sequence of exchanges of edges of `M`. -/
def FlipPath : TriangleGluing E F → TriangleGluing E F → Prop :=
  Relation.ReflTransGen (FlipStep M)

/-- The sides after an exchange. -/
@[simp] theorem flipAt_side (a b d : F × Fin 3) :
    (G.flipAt a b).side d.1 d.2 = G.side (flipPerm a b d).1 (flipPerm a b d).2 := rfl

variable {a b : F × Fin 3}

/-- A side is in the square of `a`, `b` or in another face. -/
theorem square_cases (a b d : F × Fin 3) :
    d = a ∨ d = nextSide a ∨ d = nextSide (nextSide a) ∨ d = b ∨ d = nextSide b ∨
      d = nextSide (nextSide b) ∨ d.1 ≠ a.1 ∧ d.1 ≠ b.1 := by
  have key : ∀ m n : Fin 3, n = m ∨ n = m + 1 ∨ n = m + 1 + 1 := by decide
  obtain ⟨h, n⟩ := d
  by_cases ha : h = a.1
  · subst ha
    rcases key a.2 n with e | e | e <;> simp [e, nextSide]
  by_cases hb : h = b.1
  · subst hb
    rcases key b.2 n with e | e | e <;> simp [e, nextSide]
  · simp [ha, hb]

/-- Values of the permutation of an exchange. -/
theorem flipPerm_values (h : a.1 ≠ b.1) :
    flipPerm a b a = a ∧ flipPerm a b b = b ∧
    flipPerm a b (nextSide a) = nextSide (nextSide b) ∧
    flipPerm a b (nextSide (nextSide a)) = nextSide a ∧
    flipPerm a b (nextSide b) = nextSide (nextSide a) ∧
    flipPerm a b (nextSide (nextSide b)) = nextSide b := by
  obtain ⟨f, m⟩ := a
  obtain ⟨g, n⟩ := b
  simp only at h
  simp [flipPerm, nextSide, Equiv.swap_apply_def, h, Ne.symm h, add_assoc]

/-- The permutation of an exchange fixes sides outside the square. -/
theorem flipPerm_of_ne {d : F × Fin 3} (ha : d.1 ≠ a.1) (hb : d.1 ≠ b.1) :
    flipPerm a b d = d := by
  have hne : ∀ e : F × Fin 3, d.1 ≠ e.1 → d ≠ e := fun e h he => h (congrArg Prod.fst he)
  rw [flipPerm, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne (hne _ (by simpa using ha)) (hne _ (by simpa using hb)),
    Equiv.swap_apply_of_ne_of_ne (hne _ (by simpa using ha)) (hne _ (by simpa using hb)),
    Equiv.swap_apply_of_ne_of_ne (hne _ (by simpa using ha)) (hne _ (by simpa using ha))]

/-- The tail of the next side after an exchange, in terms of the old square. -/
theorem flipTail_nextSide (h : a.1 ≠ b.1) {x : F × Fin 3} (hxa : x ≠ a) (hxb : x ≠ b) :
    flipTail a b (nextSide x) = nextSide (flipPerm a b x) ∨
      flipTail a b (nextSide x) = nextSide a ∧ nextSide (flipPerm a b x) = b ∨
      flipTail a b (nextSide x) = nextSide b ∧ nextSide (flipPerm a b x) = a := by
  obtain ⟨va, vb, v1, v2, w1, w2⟩ := flipPerm_values h
  have n0 : ∀ c d : F × Fin 3, c.1 = a.1 → d.1 = b.1 → c ≠ d :=
    fun c d hc hd e => h (hc.symm.trans ((congrArg Prod.fst e).trans hd))
  have nn : ∀ c : F × Fin 3, nextSide (nextSide c) ≠ c := fun c e =>
    nextSide_ne c (by simpa using (congrArg nextSide e).symm)
  rcases square_cases a b x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨ha, hb⟩
  · exact absurd rfl hxa
  · exact .inr (.inl
        ⟨by rw [flipTail, if_neg (nn a), if_neg (n0 (nextSide (nextSide a)) b rfl rfl), v2],
      by rw [v1, nextSide_nextSide_nextSide]⟩)
  · exact .inl (by rw [nextSide_nextSide_nextSide, flipTail, if_pos rfl, v2])
  · exact absurd rfl hxb
  · exact .inr (.inr
        ⟨by rw [flipTail, if_neg (n0 a (nextSide (nextSide b)) rfl rfl).symm, if_neg (nn b), w2],
      by rw [w1, nextSide_nextSide_nextSide]⟩)
  · exact .inl (by
      rw [nextSide_nextSide_nextSide, flipTail, if_neg (n0 a b rfl rfl).symm, if_pos rfl, w2])
  · refine .inl ?_
    have ha' : nextSide x ≠ a := fun e => ha (congrArg Prod.fst e :)
    have hb' : nextSide x ≠ b := fun e => hb (congrArg Prod.fst e :)
    rw [flipPerm_of_ne ha hb, flipTail, if_neg ha', if_neg hb',
      flipPerm_of_ne (d := nextSide x) ha hb]

variable {G M}

/-- The sides glued after an exchange come from glued sides. -/
theorem glued_flipAt_iff {x y : F × Fin 3} :
    (G.flipAt a b).Glued M x y ↔ G.Glued M (flipPerm a b x) (flipPerm a b y) := by
  simp [Glued]

variable (hab : G.Glued M a b) (hne : a.1 ≠ b.1)
include hab hne

/-- The exchanged edge is glued along `a` and `b` afterwards too. -/
theorem glued_flipAt_self : (G.flipAt a b).Glued M a b := by
  rw [glued_flipAt_iff, (flipPerm_values hne).1, (flipPerm_values hne).2.1]
  exact hab

/-- The exchange is a flip. -/
theorem isFlip_flipAt : G.IsFlip (G.flipAt a b) (G.side a.1 a.2) := by
  obtain ⟨va, vb, v1, v2, w1, w2⟩ := flipPerm_values hne
  have key : ∀ (H : TriangleGluing E F) (c : F × Fin 3),
      IsRotation (H.side c.1) ![H.side (nextSide c).1 (nextSide c).2,
        H.side (nextSide (nextSide c)).1 (nextSide (nextSide c)).2, H.side c.1 c.2] := by
    rintro H ⟨f, m⟩
    refine ⟨2 - m, fun p => ?_⟩
    have hp : p = m + 1 ∨ p = m + 1 + 1 ∨ p = m := by revert p m; decide
    have hk : ∀ m : Fin 3, m + 1 + (2 - m) = 0 ∧ m + 1 + 1 + (2 - m) = 1 ∧ m + (2 - m) = 2 := by
      decide
    rcases hp with rfl | rfl | rfl
    · rw [(hk m).1]; rfl
    · rw [(hk m).2.1]; rfl
    · rw [(hk _).2.2]; rfl
  have ka := key (G.flipAt a b) a
  have kb := key (G.flipAt a b) b
  simp only [flipAt_side, va, vb, v1, v2, w1, w2, ← hab.2.1] at ka kb
  refine ⟨_, _, _, _, a.1, b.1, Equiv.refl F, hne, key G a, hab.2.1 ▸ key G b, ka, kb,
    fun f hfa hfb => ⟨0, fun n => ?_⟩⟩
  change G.side (flipPerm a b (f, n)).1 (flipPerm a b (f, n)).2 = _
  rw [flipPerm_of_ne (d := (f, n)) hfa hfb, add_zero]

/-- The exchange is a step. -/
theorem flipStep_flipAt : FlipStep M G (G.flipAt a b) :=
  ⟨_, hab.2.2, isFlip_flipAt hab hne⟩

omit hab hne in
/-- Interior edges stay interior. -/
theorem subset_interior_flipAt (hM : M ⊆ {e | G.IsInteriorEdge e}) :
    M ⊆ {e | (G.flipAt a b).IsInteriorEdge e} := fun e he => by
  change (flipPerm a b ⁻¹' {p | G.side p.1 p.2 = e}).ncard = 2
  rw [Set.ncard_preimage_of_injective_subset_range (Equiv.injective _) (by simp)]
  exact hM he

/-- The tail of an old side moves along the exchanged edge at most. -/
theorem flipTail_nextSide_of_glued {x y : F × Fin 3} (hxy : (G.flipAt a b).Glued Set.univ x y)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    flipTail a b y = flipPerm a b y ∧
      (flipTail a b (nextSide x) = nextSide (flipPerm a b x) ∨
        ∃ c d, G.Glued M c d ∧ flipTail a b (nextSide x) = nextSide c ∧
          nextSide (flipPerm a b x) = d) := by
  have hy : y ≠ a ∧ y ≠ b := by
    constructor <;> rintro rfl
    · exact hxb (hxy.symm.unique ((glued_flipAt_self hab hne).mono (Set.subset_univ M)))
    · exact hxa (hxy.symm.unique ((glued_flipAt_self hab hne).symm.mono (Set.subset_univ M)))
  refine ⟨by rw [flipTail, if_neg hy.1, if_neg hy.2], ?_⟩
  rcases flipTail_nextSide hne hxa hxb with e | ⟨e, e'⟩ | ⟨e, e'⟩
  exacts [.inl e, .inr ⟨a, b, hab, e, e'⟩, .inr ⟨b, a, hab.symm, e, e'⟩]

/-- A labelling gives one of the exchanged gluing. -/
theorem IsLabelling.flipAt {V : Type*} {v : F × Fin 3 → V} (hv : G.IsLabelling M v) :
    (G.flipAt a b).IsLabelling M (v ∘ flipTail a b) := by
  intro x y hxy
  obtain ⟨va, vb, v1, v2, w1, w2⟩ := flipPerm_values hne
  have n0 : ∀ c d : F × Fin 3, c.1 = a.1 → d.1 = b.1 → c ≠ d :=
    fun c d hc hd e => hne (hc.symm.trans ((congrArg Prod.fst e).trans hd))
  by_cases hxa : x = a
  · subst hxa
    obtain rfl := hxy.unique (glued_flipAt_self hab hne)
    simp [flipTail, v1, nextSide_ne, n0 (nextSide x) y rfl rfl, (n0 x y rfl rfl).symm]
  by_cases hxb : x = b
  · subst hxb
    obtain rfl := hxy.unique (glued_flipAt_self hab hne).symm
    simp [flipTail, w1, nextSide_ne, (n0 y (nextSide x) rfl rfl).symm]
  obtain ⟨ey, ex⟩ :=
    flipTail_nextSide_of_glued hab hne (hxy.mono (Set.subset_univ M)) hxa hxb
  have h₀ := hv _ _ (glued_flipAt_iff.1 hxy)
  simp only [Function.comp_apply, ey, ← h₀]
  rcases ex with e | ⟨c, d, hcd, e, e'⟩
  · rw [e]
  · rw [e, e', hv c d hcd]

/-- A height gives one of the exchanged gluing. -/
theorem IsHeight.flipAt {r : F × Fin 3 → ℤ} (hr : G.IsHeight r) :
    (G.flipAt a b).IsHeight fun d =>
      2 * r (flipTail a b d) + if d = a ∨ d = b then 1 else 0 := by
  intro x y hxy
  obtain ⟨va, vb, v1, v2, w1, w2⟩ := flipPerm_values hne
  have n0 : ∀ c d : F × Fin 3, c.1 = a.1 → d.1 = b.1 → c ≠ d :=
    fun c d hc hd e => hne (hc.symm.trans ((congrArg Prod.fst e).trans hd))
  have hself := (glued_flipAt_self hab hne).mono (Set.subset_univ M)
  by_cases hxa : x = a
  · subst hxa
    obtain rfl := hxy.unique hself
    simp [flipTail, v1, nextSide_ne, n0 (nextSide x) y rfl rfl, (n0 x y rfl rfl).symm]
  by_cases hxb : x = b
  · subst hxb
    obtain rfl := hxy.unique hself.symm
    simp [flipTail, w1, nextSide_ne, (n0 y (nextSide x) rfl rfl).symm]
  obtain ⟨ey, ex⟩ := flipTail_nextSide_of_glued hab hne hxy hxa hxb
  have hy : y ≠ a ∧ y ≠ b := ⟨fun e => hxb ((e ▸ hxy).symm.unique hself),
    fun e => hxa ((e ▸ hxy).symm.unique hself.symm)⟩
  have h₁ := hr _ _ (glued_flipAt_iff.1 hxy)
  have h₂ : r (flipTail a b (nextSide x)) ≤ r (nextSide (flipPerm a b x)) := by
    rcases ex with e | ⟨c, d, hcd, e, e'⟩
    · rw [e]
    · rw [e, e']
      exact (hr c d (hcd.mono (Set.subset_univ M))).le
  simp only [ey, hy.1, hy.2, or_self, if_false]
  split_ifs <;> omega

/-- The permutation of an exchange keeps a side in a linked face. -/
theorem linked_flipPerm (x : F × Fin 3) : G.Linked M x.1 (flipPerm a b x).1 := by
  obtain ⟨va, vb, v1, v2, w1, w2⟩ := flipPerm_values hne
  rcases square_cases a b x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨ha, hb⟩
  · rw [va]; exact .refl _
  · rw [v1]; exact hab.linked
  · rw [v2]; exact .refl _
  · rw [vb]; exact .refl _
  · rw [w1]; exact hab.symm.linked
  · rw [w2]; exact .refl _
  · rw [flipPerm_of_ne ha hb]; exact .refl _

/-- An exchange in `M` keeps the parts of the cut surface. -/
theorem linked_flipAt_iff {f g : F} : (G.flipAt a b).Linked M f g ↔ G.Linked M f g := by
  obtain ⟨va, vb, v1, v2, w1, w2⟩ := flipPerm_values hne
  have hs := (glued_flipAt_self hab hne).linked
  have back : ∀ x : F × Fin 3, (G.flipAt a b).Linked M x.1 ((flipPerm a b).symm x).1 := by
    intro x
    obtain ⟨x, rfl⟩ := (flipPerm a b).surjective x
    rw [Equiv.symm_apply_apply]
    rcases square_cases a b x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨ha, hb⟩
    · rw [va]; exact .refl _
    · rw [v1]; exact hs.symm
    · rw [v2]; exact .refl _
    · rw [vb]; exact .refl _
    · rw [w1]; exact hs
    · rw [w2]; exact .refl _
    · rw [flipPerm_of_ne ha hb]; exact .refl _
  constructor
  · intro h
    induction h with
    | rel p q h =>
      obtain ⟨x, y, hxy, rfl, rfl⟩ := h
      exact (linked_flipPerm hab hne x).trans
        ((glued_flipAt_iff.1 hxy).linked.trans (linked_flipPerm hab hne y).symm)
    | refl x => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro h
    induction h with
    | rel p q h =>
      obtain ⟨x, y, hxy, rfl, rfl⟩ := h
      have : (G.flipAt a b).Glued M ((flipPerm a b).symm x) ((flipPerm a b).symm y) :=
        glued_flipAt_iff.2 (by simpa using hxy)
      exact (back x).trans (this.linked.trans (back y).symm)
    | refl x => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- An exchange in `M` keeps two walls in each part. -/
theorem HasTwoWalls.flipAt (h : G.HasTwoWalls M) : (G.flipAt a b).HasTwoWalls M := by
  intro f
  obtain ⟨x, y, hxy, hfx, hfy, hx, hy⟩ := h f
  have key : ∀ z : F × Fin 3, G.Linked M f z.1 →
      (G.flipAt a b).Linked M f ((flipPerm a b).symm z).1 := fun z hz => by
    have := linked_flipPerm hab hne ((flipPerm a b).symm z)
    rw [Equiv.apply_symm_apply] at this
    exact (linked_flipAt_iff hab hne).2 (hz.trans this.symm)
  exact ⟨(flipPerm a b).symm x, (flipPerm a b).symm y, fun e => hxy (by simpa using e),
    key x hfx, key y hfy, by simpa using hx, by simpa using hy⟩

end Canon.TriangleGluing
