import Canon.Lemmas.Links3.PolyhedralGluing.Passes

/-!
# Cutting a gluing of polyhedra along a surface

A surface that meets every polyhedron of a gluing in discs cuts the polyhedra into smaller
ones.  Their faces are the pieces of the old faces, which are glued as before, and two copies of
every disc, which lie in the boundary.  They make up the manifold cut along the surface.

## Main definitions

* `Published3.PolyhedralGluing.Surface.CutSide`: the sides of the new faces.
* `Published3.PolyhedralGluing.cut`: the gluing of the new polyhedra.
-/

universe u

namespace Published3.PolyhedralGluing

variable {D : Type u} [Finite D] {G : PolyhedralGluing D}

namespace Surface

/-- The **sides of the faces after cutting** the polyhedra along the surface `S`.  The crossings
divide every old side into pieces.  An arc of `S` in an old face lies between two pieces of this
face, and each piece has a new edge along it, at which it meets a copy of the disc on whose boundary
the arc lies.  So the arc gives four new sides, two for each of its two crossings. -/
abbrev CutSide (S : G.Surface) : Type u :=
  Place S.count ⊕ Crossing S.count ⊕ Crossing S.count

namespace CutSide

variable {S : G.Surface}

/-- The piece of an old side that starts at the place `x`. -/
@[match_pattern]
abbrev segment (x : Place S.count) : S.CutSide :=
  .inl x

/-- The arc at the crossing `p`, from `p` to its other end, as a side of the piece of the old face
on its left. -/
@[match_pattern]
abbrev arc (p : Crossing S.count) : S.CutSide :=
  .inr (.inl p)

/-- The same edge, which ends at `p`, as a side of the copy of a disc at this piece. -/
@[match_pattern]
abbrev disc (p : Crossing S.count) : S.CutSide :=
  .inr (.inr p)

/-- The next side of the same face after cutting. -/
def next : S.CutSide → S.CutSide
  | segment x => if h : x.2.1 < S.count x.1 then arc ⟨x.1, x.2.1, h⟩ else segment ⟨G.next x.1, 0⟩
  | arc p => segment (S.arc p).place
  | disc p => disc (S.arc (p.reverse G.flip S.count_flip))

/-- The same edge as a side of the other face of the new polyhedron. -/
def flip : S.CutSide → S.CutSide
  | segment x => segment ⟨G.flip x.1, x.2.rev.cast (congrArg (· + 1) (S.count_flip x.1).symm)⟩
  | arc p => disc p
  | disc p => arc p

open scoped Classical in
/-- The side to which a side is glued after cutting. -/
noncomputable def glue : S.CutSide → S.CutSide
  | segment x => if G.glue x.1 = x.1 then segment x else
      segment ⟨G.glue x.1, x.2.rev.cast (congrArg (· + 1) (S.count_glue x.1).symm)⟩
  | arc p => if G.glue p.1 = p.1 then arc p else arc ((S.arc p).reverse G.glue S.count_glue)
  | disc p => disc p

/-! ### Laws of the new sides -/

private theorem reverse_reverse {f : D → D} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, S.count (f d) = S.count d) (p : Crossing S.count) :
    (p.reverse f hc).reverse f hc = p := by
  refine Crossing.ext_val (hf _) ?_
  have := p.2.2
  simp only [Crossing.reverse, Fin.val_cast, Fin.val_rev, hc]
  omega

private theorem arc_injective : Function.Injective S.arc := fun p q h => by
  rw [← S.arc_arc p, h, S.arc_arc]

private theorem next_segment (x : Place S.count) :
    (∃ q : Crossing S.count, q.place = G.nextPlace S.count x ∧ next (segment x) = arc q) ∨
      ∃ d, ⟨d, 0⟩ = G.nextPlace S.count x ∧ next (segment x) = segment ⟨d, 0⟩ := by
  by_cases h : x.2.1 < S.count x.1
  · exact Or.inl ⟨⟨x.1, x.2.1, h⟩, (nextPlace_of_lt G h).symm, dif_pos h⟩
  · exact Or.inr ⟨G.next x.1, (nextPlace_of_eq G (by have := x.2.2; omega)).symm, dif_neg h⟩

private theorem next_injective : Function.Injective (next (S := S)) := by
  have hsa : ∀ x p, next (segment x) ≠ next (arc (S := S) p) := fun x p h => by
    obtain ⟨q, -, hq⟩ | ⟨d, -, hd⟩ := next_segment x
    · exact absurd (hq.symm.trans h) (by simp [next])
    · exact Crossing.place_ne _ d (Sum.inl.inj (hd.symm.trans h)).symm
  have hsd : ∀ x p, next (segment x) ≠ next (disc (S := S) p) := fun x p h => by
    obtain ⟨q, -, hq⟩ | ⟨d, -, hd⟩ := next_segment x
    · exact absurd (hq.symm.trans h) (by simp [next])
    · exact absurd (hd.symm.trans h) (by simp [next])
  rintro (x | p | p) (y | q | q) h
  · obtain ⟨a, ha, ha'⟩ | ⟨a, ha, ha'⟩ := next_segment x <;>
      obtain ⟨b, hb, hb'⟩ | ⟨b, hb, hb'⟩ := next_segment y <;>
      have h := ha'.symm.trans (h.trans hb') <;> simp at h
    · subst h
      exact congrArg _ (nextPlace_injective G (ha.symm.trans hb))
    · obtain ⟨rfl, -⟩ := h
      exact congrArg _ (nextPlace_injective G (ha.symm.trans hb))
  · exact absurd h (hsa x q)
  · exact absurd h (hsd x q)
  · exact absurd h.symm (hsa y p)
  · exact congrArg arc (arc_injective (Crossing.place_injective (Sum.inl.inj h)))
  · cases h
  · exact absurd h.symm (hsd y p)
  · cases h
  · have := arc_injective (Sum.inr.inj (Sum.inr.inj h))
    rw [← reverse_reverse G.flip_flip S.count_flip p, this, reverse_reverse G.flip_flip]

private theorem flip_flip : ∀ u : S.CutSide, flip (flip u) = u
  | segment x => by
    refine congrArg segment (Place.ext_val (G.flip_flip _) ?_)
    have := x.2.2
    simp only [Fin.val_cast, Fin.val_rev, S.count_flip]
    omega
  | arc _ => rfl
  | disc _ => rfl

private theorem flip_ne : ∀ u : S.CutSide, flip u ≠ u
  | segment x => fun h => G.flip_ne x.1 (congrArg Sigma.fst (Sum.inl.inj h))
  | arc _ => by simp [flip]
  | disc _ => by simp [flip]

private theorem glue_glue : ∀ u : S.CutSide, glue (glue u) = u
  | segment x => by
    by_cases h : G.glue x.1 = x.1
    · simp [glue, h]
    · simp only [glue, h, ↓reduceIte, G.glue_glue, Ne.symm h]
      refine congrArg segment (Place.ext_val (G.glue_glue _) ?_)
      have := x.2.2
      simp only [Fin.val_cast, Fin.val_rev, S.count_glue]
      omega
  | arc p => by
    by_cases h : G.glue p.1 = p.1
    · simp [glue, h]
    · have h' := glue_ne_of_sameCycle G (S.sameCycle_arc p) h
      simp only [glue, h, ↓reduceIte, Crossing.reverse, G.glue_glue, Ne.symm h']
      refine congrArg arc ?_
      have := S.arc_glue (S.arc p) h'
      rw [S.arc_arc] at this
      exact (congrArg (fun q => q.reverse G.glue S.count_glue) this).trans
        (reverse_reverse G.glue_glue S.count_glue p)
  | disc _ => rfl

private theorem next_glue_next : ∀ u : S.CutSide, glue u ≠ u → next (glue (next u)) = glue u
  | segment x => fun hu => by
    have h : G.glue x.1 ≠ x.1 := fun h => hu (if_pos h)
    have hu' : glue (segment x) = _ := if_neg h
    by_cases hx : x.2.1 < S.count x.1
    · let q : Crossing S.count := ⟨x.1, x.2.1, hx⟩
      have h₁ : next (segment x) = arc q := dif_pos hx
      have h₂ : glue (arc q) = arc ((S.arc q).reverse G.glue S.count_glue) := if_neg h
      rw [h₁, h₂, hu', ← S.arc_glue q h]
      refine congrArg segment ((congrArg Crossing.place (S.arc_arc _)).trans
        (Place.ext_val rfl ?_))
      simp only [Crossing.place, Crossing.reverse, Fin.val_succ, Fin.val_cast, Fin.val_rev, q]
      omega
    · have hx' : x.2.1 = S.count x.1 := by have := x.2.2; omega
      have h₁ : next (segment x) = segment ⟨G.next x.1, 0⟩ := dif_neg hx
      have h₂ : glue (segment (S := S) ⟨G.next x.1, 0⟩) = _ := if_neg (glue_next_ne G h)
      rw [h₁, h₂, hu']
      refine (dif_neg (by simp [S.count_glue])).trans
        (congrArg segment (Place.ext_val (G.next_glue_next _ h) ?_))
      simp [hx']
  | arc p => fun hu => by
    have h : G.glue p.1 ≠ p.1 := fun h => hu (if_pos h)
    have h₁ : glue (segment (S.arc p).place) = _ :=
      if_neg (glue_ne_of_sameCycle G (S.sameCycle_arc p) h)
    have h₂ : glue (arc p) = _ := if_neg h
    have := (S.arc p).2.2
    show next (glue (segment (S.arc p).place)) = _
    rw [h₁, h₂]
    refine (dif_pos ?_).trans (congrArg arc (Crossing.ext_val rfl ?_))
    · show S.count (S.arc p).1 + 1 - ((S.arc p).2.1 + 1 + 1) < S.count (G.glue (S.arc p).1)
      rw [S.count_glue]
      omega
    · show S.count (S.arc p).1 + 1 - ((S.arc p).2.1 + 1 + 1) =
        S.count (S.arc p).1 - ((S.arc p).2.1 + 1)
      omega
  | disc _ => fun hu => absurd rfl hu

private theorem not_sameCycle_glue {σ : Equiv.Perm S.CutSide} (hσ : ∀ u, σ u = next u) :
    ∀ u : S.CutSide, glue u ≠ u → ¬ σ.SameCycle u (glue u) := by
  let P : D → S.CutSide → Prop := fun d u => match u with
    | segment x => G.next.SameCycle d x.1
    | arc p => G.next.SameCycle d p.1
    | disc _ => False
  have hstep : ∀ d u, P d u → P d (next u)
    | d, segment x, hu => by
      by_cases h : x.2.1 < S.count x.1
      · rw [show next (segment x) = _ from dif_pos h]
        exact hu
      · rw [show next (segment x) = _ from dif_neg h]
        exact Equiv.Perm.sameCycle_apply_right.2 hu
    | d, arc p, hu => hu.trans (S.sameCycle_arc p)
  have hP : ∀ d u v, σ.SameCycle u v → P d u → P d v := fun d u v h hu => by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact hu
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hσ]
      exact hstep _ _ ih
  rintro (x | p | p) hu h
  · have hx : G.glue x.1 ≠ x.1 := fun h => hu (if_pos h)
    have := hP x.1 _ _ h (.refl _ _)
    rw [show glue (segment x) = _ from if_neg hx] at this
    exact G.not_sameCycle_glue _ hx this
  · have hp : G.glue p.1 ≠ p.1 := fun h => hu (if_pos h)
    have := hP (S.arc p).1 _ _ h (S.sameCycle_arc p).symm
    rw [show glue (arc p) = _ from if_neg hp] at this
    exact G.not_sameCycle_glue _ (glue_ne_of_sameCycle G (S.sameCycle_arc p) hp) this
  · exact hu rfl

end CutSide

end Surface

open Surface in
/-- The gluing of polyhedra **cut along a surface** `S`.  The discs of `S` cut the polyhedra into
smaller ones.  The pieces of two glued faces are glued as before.  Every disc leaves two copies, one
on each of its sides; they are not glued to any face, so they lie in the boundary.

See more: standard notion (W. Haken, Theorie der Normalflächen, 1961) -/
noncomputable def cut (G : PolyhedralGluing D) (S : G.Surface) : PolyhedralGluing S.CutSide where
  next := .ofBijective CutSide.next (Finite.injective_iff_bijective.1 CutSide.next_injective)
  flip := Function.Involutive.toPerm CutSide.flip CutSide.flip_flip
  glue := Function.Involutive.toPerm CutSide.glue CutSide.glue_glue
  flip_flip := CutSide.flip_flip
  flip_ne := CutSide.flip_ne
  glue_glue := CutSide.glue_glue
  next_glue_next := CutSide.next_glue_next
  not_sameCycle_glue := CutSide.not_sameCycle_glue fun _ => rfl

end Published3.PolyhedralGluing
