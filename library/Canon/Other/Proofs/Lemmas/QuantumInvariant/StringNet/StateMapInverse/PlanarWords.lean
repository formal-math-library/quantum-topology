import Canon.Other.Proofs.Knot.Tangle.Sliced
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate

/-!
# Planar collections of cyclic words of half-edges

A collection of cyclic words, one for each vertex, in which each half-edge and its opposite occur
once, is planar when every set of edges that is even at every vertex bounds: the corners can be
coloured by two colours, constantly along the walks around the faces and changing exactly at the
chosen edges. Then the collection stays planar when two vertices are joined along an edge and when
an edge between neighbours is closed, and a nonempty word closed under reversal has such
neighbours.

## Main definitions

* `Canon.StringNet.PlanarWords.Follows`: the colours of the corners along a word.
* `Canon.StringNet.PlanarWords.IsPlanar`: every even set of edges bounds.
-/

namespace Canon.StringNet.PlanarWords

universe w

variable {κ : Type w}

/-- The opposite half-edge is a different one. -/
theorem flip_ne (a : TangleEnd κ) : a.flip ≠ a := fun h => by
  simpa [TangleEnd.flip] using congrArg Prod.snd h

/-- The parity of the number of half-edges of a word on chosen edges. -/
def parity (E : κ → Bool) (w : List (TangleEnd κ)) : Bool :=
  (w.map fun a => E a.1).foldr xor false

/-- With `c a` the colour of the corner after `a`, the colours along the word change exactly at
the chosen edges and lead from `x` to `y`. -/
def Follows (E : κ → Bool) (c : TangleEnd κ → Bool) :
    Bool → List (TangleEnd κ) → Bool → Prop
  | x, [], y => x = y
  | x, a :: w, y => c a = xor x (E a.1) ∧ Follows E c (c a) w y

variable {E E' : κ → Bool} {c : TangleEnd κ → Bool}

theorem parity_append (l r : List (TangleEnd κ)) :
    parity E (l ++ r) = xor (parity E l) (parity E r) := by
  induction l with
  | nil => simp [parity]
  | cons a l ih =>
    simp only [parity, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]; simp

theorem parity_congr {w : List (TangleEnd κ)} (h : ∀ a ∈ w, E a.1 = E' a.1) :
    parity E w = parity E' w := by
  unfold parity; rw [List.map_congr_left h]

theorem follows_congr (x y : Bool) {w : List (TangleEnd κ)} (h : ∀ a ∈ w, E a.1 = E' a.1) :
    Follows E c x w y ↔ Follows E' c x w y := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [Follows, h a List.mem_cons_self, ih (c a) fun b hb =>
        h b (List.mem_cons_of_mem _ hb)]

theorem follows_append (x z : Bool) (l r : List (TangleEnd κ)) :
    Follows E c x (l ++ r) z ↔ ∃ y, Follows E c x l y ∧ Follows E c y r z := by
  induction l generalizing x with
  | nil => simp [Follows]
  | cons a l ih => simp [Follows, ih, and_assoc]

/-- Along edges that are not chosen the colour does not change. -/
theorem Follows.of_forall_false {x y : Bool} {w : List (TangleEnd κ)} (hf : Follows E c x w y)
    (h : ∀ a ∈ w, E a.1 = false) : y = x ∧ ∀ a ∈ w, c a = x := by
  induction w generalizing x with
  | nil => exact ⟨hf.symm, fun a ha => absurd ha List.not_mem_nil⟩
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := hf
    rw [h a List.mem_cons_self, Bool.xor_false] at ha
    obtain ⟨h1, h2⟩ := ih hw fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨h1.trans ha, fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ ha)
      fun hb => (h2 b hb).trans ha⟩

/-- Each half-edge occurs once, with its opposite, and every set of edges that is even at every
vertex is the border of one of two colours of the faces. -/
structure IsPlanar (W : List (List (TangleEnd κ))) : Prop where
  /-- No half-edge occurs twice. -/
  nodup : W.flatten.Nodup
  /-- The opposite of a half-edge occurs. -/
  flip_mem : ∀ a ∈ W.flatten, a.flip ∈ W.flatten
  /-- An even set of edges has a colouring: the colour after `a` is the one before its opposite,
  and it changes exactly at the chosen edges. -/
  exists_colour : ∀ E : κ → Bool, (∀ w ∈ W, parity E w = false) →
    ∃ c : TangleEnd κ → Bool, (∀ a ∈ W.flatten, c a.flip = xor (c a) (E a.1)) ∧
      ∀ w ∈ W, ∃ x, Follows E c x w x

namespace IsPlanar

variable {W W' : List (List (TangleEnd κ))}

theorem perm (h : IsPlanar W) (hW : W.Perm W') : IsPlanar W' where
  nodup := hW.flatten.nodup_iff.1 h.nodup
  flip_mem a ha := hW.flatten.mem_iff.1 (h.flip_mem a (hW.flatten.mem_iff.2 ha))
  exists_colour E hE := by
    obtain ⟨c, h1, h2⟩ := h.exists_colour E fun w hw => hE w (hW.mem_iff.1 hw)
    exact ⟨c, fun a ha => h1 a (hW.flatten.mem_iff.2 ha), fun w hw => h2 w (hW.mem_iff.2 hw)⟩

theorem rotate {l m : List (TangleEnd κ)} {R : List (List (TangleEnd κ))}
    (h : IsPlanar ((l ++ m) :: R)) : IsPlanar ((m ++ l) :: R) := by
  have hp : ((l ++ m) :: R).flatten.Perm ((m ++ l) :: R).flatten :=
    List.perm_append_comm.append_right _
  refine ⟨hp.nodup_iff.1 h.nodup, fun a ha => hp.mem_iff.1 (h.flip_mem a (hp.mem_iff.2 ha)),
    fun E hE => ?_⟩
  obtain ⟨c, h1, h2⟩ := h.exists_colour E fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · rw [parity_append, Bool.xor_comm, ← parity_append]; exact hE _ List.mem_cons_self
    · exact hE w (List.mem_cons_of_mem _ hw)
  refine ⟨c, fun a ha => h1 a (hp.mem_iff.2 ha), fun w hw => ?_⟩
  rcases List.mem_cons.1 hw with rfl | hw
  · obtain ⟨x, hx⟩ := h2 _ List.mem_cons_self
    obtain ⟨y, hl, hm⟩ := (follows_append x x l m).1 hx
    exact ⟨y, (follows_append y y m l).2 ⟨x, hm, hl⟩⟩
  · exact h2 w (List.mem_cons_of_mem _ hw)

theorem of_isRotated {w w' : List (TangleEnd κ)} {R : List (List (TangleEnd κ))}
    (h : IsPlanar (w :: R)) (hw : w ~r w') : IsPlanar (w' :: R) := by
  obtain ⟨n, rfl⟩ := hw
  rw [List.rotate_eq_drop_append_take_mod]
  rw [← List.take_append_drop (n % w.length) w] at h
  exact h.rotate

open scoped Classical in
/-- Two vertices joined along an edge leave a planar collection. -/
theorem join {u : List (TangleEnd κ)} {a : TangleEnd κ} {w : List (TangleEnd κ)}
    {R : List (List (TangleEnd κ))} (h : IsPlanar ((u ++ [a]) :: (a.flip :: w) :: R)) :
    IsPlanar ((u ++ w) :: R) := by
  have hp : ((u ++ [a]) :: (a.flip :: w) :: R).flatten.Perm
      (a :: a.flip :: ((u ++ w) :: R).flatten) := by
    simpa using (List.perm_middle (a := a) (l₁ := u) (l₂ := a.flip :: (w ++ R.flatten))).trans
      ((List.perm_middle (a := a.flip) (l₁ := u) (l₂ := w ++ R.flatten)).cons a)
  have hn := hp.nodup_iff.1 h.nodup
  obtain ⟨hna, hn'⟩ := List.nodup_cons.1 hn
  obtain ⟨hna', hn''⟩ := List.nodup_cons.1 hn'
  have hedge : ∀ b ∈ ((u ++ w) :: R).flatten, b.1 ≠ a.1 := fun b hb e => by
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    subst e
    by_cases h2 : b2 = a2
    · subst h2; exact hna (List.mem_cons_of_mem _ hb)
    · obtain rfl : b2 = !a2 := by cases b2 <;> cases a2 <;> simp_all
      exact hna' hb
  refine ⟨hn'', fun b hb => ?_, fun E hE => ?_⟩
  · have := hp.mem_iff.1 (h.flip_mem b (hp.mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))))
    rcases List.mem_cons.1 this with e | this
    · exact absurd (congrArg Prod.fst e) (hedge b hb)
    rcases List.mem_cons.1 this with e | this
    · exact absurd (congrArg Prod.fst e) (hedge b hb)
    exact this
  let E' : κ → Bool := fun e => if e = a.1 then parity E u else E e
  have hE' : ∀ b ∈ ((u ++ w) :: R).flatten, E' b.1 = E b.1 := fun b hb => if_neg (hedge b hb)
  have hu : ∀ b ∈ u, E' b.1 = E b.1 := fun b hb => hE' b (by simp [hb])
  have hw : ∀ b ∈ w, E' b.1 = E b.1 := fun b hb => hE' b (by simp [hb])
  have hR : ∀ r ∈ R, ∀ b ∈ r, E' b.1 = E b.1 := fun r hr b hb =>
    hE' b (List.mem_flatten.2 ⟨r, List.mem_cons_of_mem _ hr, hb⟩)
  have hpar : xor (parity E u) (parity E w) = false := by
    rw [← parity_append]; exact hE _ List.mem_cons_self
  obtain ⟨c, h1, h2⟩ := h.exists_colour E' fun r hr => by
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · rw [parity_append, parity_congr hu]
      simp [parity, E']
    · rw [← List.singleton_append, parity_append, parity_congr hw]
      revert hpar
      simp [parity, E', TangleEnd.flip]
    · rw [parity_congr (hR r hr)]; exact hE r (List.mem_cons_of_mem _ hr)
  refine ⟨c, fun b hb => ?_, fun r hr => ?_⟩
  · rw [h1 b (hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))), hE' b hb]
  rcases List.mem_cons.1 hr with rfl | hr
  · obtain ⟨x, hx⟩ := h2 _ List.mem_cons_self
    obtain ⟨z, hz⟩ := h2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨y, hy, ha, rfl⟩ := (follows_append x x u [a]).1 hx
    obtain ⟨ha', hw'⟩ := hz
    have hfl : c a.flip = xor (c a) (E' a.1) := h1 a (hp.mem_iff.2 List.mem_cons_self)
    have e1 : c a.flip = y := by rw [hfl, ha, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have e2 : z = c a := by
      rw [show a.flip.1 = a.1 from rfl, e1] at ha'
      rw [ha, ha', Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    refine ⟨c a, (follows_append _ _ u w).2 ⟨y, (follows_congr _ _ hu).1 hy, ?_⟩⟩
    rw [e1, e2] at hw'
    exact (follows_congr _ _ hw).1 hw'
  · obtain ⟨x, hx⟩ := h2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    exact ⟨x, (follows_congr _ _ (hR r hr)).1 hx⟩

open scoped Classical in
/-- An edge between neighbours closed leaves a planar collection. -/
theorem close {u : List (TangleEnd κ)} {a : TangleEnd κ} {R : List (List (TangleEnd κ))}
    (h : IsPlanar ((u ++ [a, a.flip]) :: R)) : IsPlanar (u :: R) := by
  have hp : ((u ++ [a, a.flip]) :: R).flatten.Perm (a :: a.flip :: (u :: R).flatten) := by
    simpa using (List.perm_middle (a := a) (l₁ := u) (l₂ := a.flip :: R.flatten)).trans
      ((List.perm_middle (a := a.flip) (l₁ := u) (l₂ := R.flatten)).cons a)
  have hn := hp.nodup_iff.1 h.nodup
  obtain ⟨hna, hn'⟩ := List.nodup_cons.1 hn
  obtain ⟨hna', hn''⟩ := List.nodup_cons.1 hn'
  have hedge : ∀ b ∈ (u :: R).flatten, b.1 ≠ a.1 := fun b hb e => by
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    subst e
    by_cases h2 : b2 = a2
    · subst h2; exact hna (List.mem_cons_of_mem _ hb)
    · obtain rfl : b2 = !a2 := by cases b2 <;> cases a2 <;> simp_all
      exact hna' hb
  refine ⟨hn'', fun b hb => ?_, fun E hE => ?_⟩
  · rcases List.mem_cons.1 (hp.mem_iff.1 (h.flip_mem b (hp.mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))))) with e | this
    · exact absurd (congrArg Prod.fst e) (hedge b hb)
    rcases List.mem_cons.1 this with e | this
    · exact absurd (congrArg Prod.fst e) (hedge b hb)
    exact this
  let E' : κ → Bool := fun e => if e = a.1 then false else E e
  have hE' : ∀ b ∈ (u :: R).flatten, E' b.1 = E b.1 := fun b hb => if_neg (hedge b hb)
  have hu : ∀ b ∈ u, E' b.1 = E b.1 := fun b hb => hE' b (by simp [hb])
  have hR : ∀ r ∈ R, ∀ b ∈ r, E' b.1 = E b.1 := fun r hr b hb =>
    hE' b (List.mem_flatten.2 ⟨r, List.mem_cons_of_mem _ hr, hb⟩)
  obtain ⟨c, h1, h2⟩ := h.exists_colour E' fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · rw [parity_append, parity_congr hu, hE _ List.mem_cons_self]
      simp [parity, E', TangleEnd.flip]
    · rw [parity_congr (hR r hr)]; exact hE r (List.mem_cons_of_mem _ hr)
  refine ⟨c, fun b hb => ?_, fun r hr => ?_⟩
  · rw [h1 b (hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))), hE' b hb]
  rcases List.mem_cons.1 hr with rfl | hr
  · obtain ⟨x, hx⟩ := h2 _ List.mem_cons_self
    obtain ⟨y, hy, ha, ha', rfl⟩ := (follows_append x x r [a, a.flip]).1 hx
    have hx' : c a.flip = y := by
      rw [ha', ha, show a.flip.1 = a.1 from rfl, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    exact ⟨y, (follows_congr _ _ hu).1 (hx' ▸ hy)⟩
  · obtain ⟨x, hx⟩ := h2 r (List.mem_cons_of_mem _ hr)
    exact ⟨x, (follows_congr _ _ (hR r hr)).1 hx⟩

/-- An edge with both ends at one vertex separates the half-edges on its two sides. -/
theorem flip_mem_of_between {a : TangleEnd κ} {m r : List (TangleEnd κ)}
    {R : List (List (TangleEnd κ))} (h : IsPlanar ((a :: (m ++ a.flip :: r)) :: R))
    {b : TangleEnd κ} (hb : b ∈ m) (hbw : b.flip ∈ a :: (m ++ a.flip :: r)) : b.flip ∈ m := by
  classical
  have hn := (List.nodup_append.1 h.nodup).1
  obtain ⟨hna, hn'⟩ := List.nodup_cons.1 hn
  obtain ⟨-, hn'', hdis⟩ := List.nodup_append.1 hn'
  have hnr : a.flip ∉ r := (List.nodup_cons.1 hn'').1
  by_contra hbm
  have hba : b ≠ a := fun e => hna (e ▸ List.mem_append_left _ hb)
  have hba' : b ≠ a.flip := fun e => hdis _ hb _ List.mem_cons_self e
  have hbr : b.flip ∈ r := by
    rcases List.mem_cons.1 hbw with e | hbw
    · exact absurd (by rw [← e, TangleEnd.flip_flip]) hba'
    rcases List.mem_append.1 hbw with e | hbw
    · exact absurd e hbm
    rcases List.mem_cons.1 hbw with e | hbw
    · exact absurd (by simpa using congrArg TangleEnd.flip e) hba
    exact hbw
  let E : κ → Bool := fun e => decide (e = a.1)
  have hne : ∀ x ∈ ((a :: (m ++ a.flip :: r)) :: R).flatten, x ≠ a → x ≠ a.flip →
      E x.1 = false := fun x _ h1 h2 => decide_eq_false fun e => by
    obtain ⟨x1, x2⟩ := x
    obtain ⟨a1, a2⟩ := a
    subst e
    cases x2 <;> cases a2 <;> simp_all [TangleEnd.flip]
  have hw : ∀ x ∈ a :: (m ++ a.flip :: r), x ∈ ((a :: (m ++ a.flip :: r)) :: R).flatten :=
    fun x hx => List.mem_append_left _ hx
  have hm : ∀ x ∈ m, E x.1 = false := fun x hx =>
    hne x (hw x (by simp [hx])) (fun e => hna (e ▸ List.mem_append_left _ hx))
      (fun e => hdis _ hx _ List.mem_cons_self e)
  have hr : ∀ x ∈ r, E x.1 = false := fun x hx =>
    hne x (hw x (by simp [hx])) (fun e => hna (e ▸ List.mem_append_right _
        (List.mem_cons_of_mem _ hx)))
      (fun e => hnr (e ▸ hx))
  have hR : ∀ w ∈ R, ∀ x ∈ w, E x.1 = false := fun w hw' x hx =>
    have hxR : x ∈ R.flatten := List.mem_flatten.2 ⟨w, hw', hx⟩
    have hd := (List.nodup_append.1 h.nodup).2.2
    hne x (List.mem_append_right _ hxR) (fun e => hd a List.mem_cons_self x hxR e.symm)
      (fun e => hd a.flip (by simp) x hxR e.symm)
  have hpar : ∀ w : List (TangleEnd κ), (∀ x ∈ w, E x.1 = false) → parity E w = false := by
    intro w hw
    rw [parity_congr (E' := fun _ => false) hw]
    induction w with
    | nil => rfl
    | cons x w ih =>
      simpa [parity] using ih fun y hy => hw y (List.mem_cons_of_mem _ hy)
  obtain ⟨c, h1, h2⟩ := h.exists_colour E fun w hw' => by
    rcases List.mem_cons.1 hw' with rfl | hw'
    · rw [← List.singleton_append, parity_append, parity_append,
        ← List.singleton_append (l := r), parity_append, hpar m hm, hpar r hr]
      simp [parity, E, TangleEnd.flip]
    · exact hpar w (hR w hw')
  obtain ⟨x, ha, hx⟩ := h2 _ List.mem_cons_self
  obtain ⟨y, hym, ha', hyr⟩ := (follows_append (c a) x m (a.flip :: r)).1 hx
  obtain ⟨rfl, hcm⟩ := hym.of_forall_false hm
  obtain ⟨rfl, hcr⟩ := hyr.of_forall_false hr
  have e1 : c b.flip = c b := by
    rw [h1 b (hw b (by simp [hb])), hm b hb, Bool.xor_false]
  rw [hcr _ hbr, hcm _ hb] at e1
  rw [show E a.1 = true from decide_eq_true rfl, e1] at ha
  cases hca : c a <;> simp [hca] at ha

/-- A vertex with an edge to itself on one side of which all half-edges come back to the vertex has
two neighbours that are the ends of one edge. -/
theorem exists_neighbours {R : List (List (TangleEnd κ))} :
    ∀ (n : ℕ) {a : TangleEnd κ} {m r : List (TangleEnd κ)}, m.length = n →
      IsPlanar ((a :: (m ++ a.flip :: r)) :: R) →
      (∀ b ∈ m, b.flip ∈ a :: (m ++ a.flip :: r)) →
      ∃ (d : TangleEnd κ) (u : List (TangleEnd κ)),
        a :: (m ++ a.flip :: r) ~r u ++ [d, d.flip] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a m r hn h hcl
    cases m with
    | nil => exact ⟨a, r, List.isRotated_append (l := [a, a.flip]) (l' := r)⟩
    | cons b m' =>
      have hb : b.flip ∈ b :: m' :=
        h.flip_mem_of_between List.mem_cons_self (hcl b List.mem_cons_self)
      obtain ⟨m₁, m₂, hsplit⟩ : ∃ m₁ m₂, m' = m₁ ++ b.flip :: m₂ :=
        List.append_of_mem ((List.mem_cons.1 hb).resolve_left (flip_ne b))
      subst hsplit
      have e : a :: (b :: (m₁ ++ b.flip :: m₂) ++ a.flip :: r) =
          [a] ++ (b :: (m₁ ++ b.flip :: (m₂ ++ a.flip :: r))) := by simp
      have e' : (b :: (m₁ ++ b.flip :: (m₂ ++ a.flip :: r))) ++ [a] =
          b :: (m₁ ++ b.flip :: (m₂ ++ a.flip :: r ++ [a])) := by simp
      rw [e] at h hcl
      have h' := h.rotate
      rw [e'] at h'
      have hp : [a] ++ (b :: (m₁ ++ b.flip :: (m₂ ++ a.flip :: r))) ~r
          b :: (m₁ ++ b.flip :: (m₂ ++ a.flip :: r ++ [a])) :=
        e' ▸ List.isRotated_append
      obtain ⟨d, u, hu⟩ := ih m₁.length (by simp at hn; omega) rfl h' fun x hx =>
        hp.perm.mem_iff.1 (hcl x (by simp [hx]))
      exact ⟨d, u, e ▸ hp.trans hu⟩

end IsPlanar

end Canon.StringNet.PlanarWords
