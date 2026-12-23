/-
Composition of the operations of the little discs operad, with or without frames.
-/
import Canon.Lemmas.Links2.LittleDiscs
import Canon.Published2.LittleDiscs.Operation

/-!
# Composition of the operations of the little discs operad

The operations of the little discs operad with several discs at the target are composed by putting
the discs of the first into the discs of the second.  A bijection of discs is such an operation.  An
operation gives an embedding of open unit discs.

## Main definitions

* `Published2.LittleDiscs.Operation.comp`: the composite of two operations.
* `Published2.LittleDiscs.Operation.ofEquiv`: the operation of a bijection, made of full unit discs.
* `Published2.LittleDiscs.Operation.relabel`: the action of the bijections of the index sets.
* `Published2.LittleDiscs.Operation.rotate`: the action of the isometries of `E`.
* `Published2.LittleDiscs.Operation.embedding`: the embedding of discs given by an operation.
-/

noncomputable section

namespace Published2.LittleDiscs

open Operad Metric

namespace Operation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G S S' T T' U : Type*}

/-- The composite of two operations: the discs of the first are put into the discs of the second.  A
disc that goes to the base point under one of them goes to the base point.

See more: lurie-ha p.932
See more: loday-vallette-algebraic-operads p.136 -/
def comp [Group G] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (c' : Operation E G T U) (c : Operation E G S T) :
    Operation E G S U :=
  ⟨fun s => (c.slot s).bind fun x => (c'.slot x.1).map fun y => (y.1, compDisc ρ y.2 x.2), by
    intro s s' u d d' hs h h'
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h h'
    obtain ⟨⟨t, x⟩, hx, ⟨_, y⟩, hy, rfl, rfl⟩ := h
    obtain ⟨⟨t', x'⟩, hx', ⟨_, y'⟩, hy', rfl, rfl⟩ := h'
    by_cases ht : t = t'
    · subst ht
      cases hy.symm.trans hy'
      exact apart_compDisc ρ y (c.apart s s' t x x' hs hx hx')
    · exact apart_compDisc_compDisc ρ (c'.apart t t' _ y y' ht hy hy') x x'⟩

/-- The operation of a bijection `e` of the index sets: the disc `s` fills the disc `e s`, by the
identity map of the unit disc.  For the identity of `S` this is the unit of the operad, in general a
permutation of the unit discs.

See more: loday-vallette-algebraic-operads p.136 -/
def ofEquiv [One G] (e : S ≃ T) : Operation E G S T :=
  ⟨fun s => some (e s, ⟨1, 0, one_pos, by simp, fun _ => rfl⟩, 1), fun s s' t d d' hs h h' =>
    (hs (e.injective ((congrArg Prod.fst (Option.some.inj h)).trans
      (congrArg Prod.fst (Option.some.inj h')).symm))).elim⟩

/-- The action of bijections of the index sets on the operations: the discs of the source are
renamed by `e` and those of the target by `f`.

See more: loday-vallette-algebraic-operads p.136 -/
def relabel (e : S ≃ S') (f : T ≃ T') (c : Operation E G S T) : Operation E G S' T' :=
  ⟨fun s => (c.slot (e.symm s)).map fun x => (f x.1, x.2), by
    intro s s' t d d' hs h h'
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h h'
    obtain ⟨⟨t, x⟩, hx, rfl, rfl⟩ := h
    obtain ⟨⟨t', x'⟩, hx', ht, rfl⟩ := h'
    obtain rfl : t' = t := f.injective ht
    exact c.apart _ _ _ x x' (fun h => hs (e.symm.injective h)) hx hx'⟩

/-- The action of the linear isometries `φ` of `E` on the little discs operad: the centres of the
discs are moved by `φ`, their radii are kept.

See more: ben-zvi-sakellaridis-venkatesh-relative p.424 -/
def rotate (φ : E ≃ₗᵢ[ℝ] E) (c : Operation E Unit S T) : Operation E Unit S T :=
  ⟨fun s => (c.slot s).map fun x => (x.1, moveCentre φ x.2.1, x.2.2), by
    intro s s' t d d' hs h h'
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h h'
    obtain ⟨⟨t, x⟩, hx, rfl, rfl⟩ := h
    obtain ⟨⟨t', x'⟩, hx', rfl, rfl⟩ := h'
    exact apart_moveCentre φ (c.apart s s' _ x x' hs hx hx')⟩

/-- The embedding of open unit discs given by an operation: the point `v` of a disc `s` that is not
forgotten goes to the point `a (g v) + b` of the disc of the target in which `s` is embedded.

See more: lurie-ha p.932 -/
def embedding [Group G] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (c : Operation E G S T)
    (x : {s : S // (c.slot s).isSome} × ball (0 : E) 1) : T × ball (0 : E) 1 :=
  let y := (c.slot x.1).get x.1.2
  (y.1, ⟨y.2.1.radius • ρ y.2.2 x.2 + y.2.1.centre, discMap_mem_ball (ρ y.2.2) y.2.1 x.2.2⟩)

end Operation

end Published2.LittleDiscs

end
