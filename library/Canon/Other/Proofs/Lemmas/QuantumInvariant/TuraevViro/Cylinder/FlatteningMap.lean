import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PrismGluing

/-!
# Relabelled and mirrored flattenings

A flattening may be carried along maps of the edges and of the polygons that respect the words of
sides. If they respect them up to reversal, its mirror image is a flattening of the new polygons:
each run of free sides is read backwards, and the glued pairs are the old ones with the sides of
each polygon counted from the other end.

## Main definitions

* `Canon.TuraevViro.SphereFlattening.map`: the relabelled flattening.
* `Canon.TuraevViro.SphereFlattening.mirror`: the mirror image.
-/

noncomputable section

namespace Canon.TuraevViro

universe t s t' s'

variable {κ : Type t} {κ' : Type t'}

/-- An end carried along a map of edges, with the same direction. -/
abbrev mapEnd (g : κ → κ') (a : TangleEnd κ) : TangleEnd κ' :=
  (g a.1, a.2)

/-- Reversed words are carried along maps of edges. -/
theorem reverseEnds_map_mapEnd (g : κ → κ') : ∀ L : List (TangleEnd κ),
    reverseEnds (L.map (mapEnd g)) = (reverseEnds L).map (mapEnd g)
  | [] => rfl
  | a :: L => by simp [reverseEnds, reverseEnds_map_mapEnd g L, TangleEnd.flip]

/-- A reversed word is the list of opposite ends read backwards. -/
theorem reverseEnds_eq : ∀ L : List (TangleEnd κ), reverseEnds L = (L.map TangleEnd.flip).reverse
  | [] => rfl
  | a :: L => by simp [reverseEnds, reverseEnds_eq L]

/-- Reversing twice gives the word back. -/
@[simp]
theorem reverseEnds_reverseEnds (L : List (TangleEnd κ)) : reverseEnds (reverseEnds L) = L := by
  simp [reverseEnds_eq, Function.comp_def, TangleEnd.flip]

namespace SphereFlattening

variable {O : Type s} {O' : Type s'} {word : O → List (TangleEnd κ)}
  {word' : O' → List (TangleEnd κ')} (g : κ → κ') (f : O → O')

/-- There are as many free sides as free ends. -/
theorem length_freeSides : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L),
    N.freeSides.length = L.length
  | _, .empty => rfl
  | _, .polygon l r N o n => by
    have := length_freeSides N
    simp only [List.length_append] at this
    simp [freeSides, this, List.length_rotate]
  | _, .glue l r a N => by
    have := length_freeSides N
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    simp [freeSides, this]
    omega

/-- Free sides lie on the polygons put in, among their sides. -/
theorem freeSides_bound : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L),
    ∀ x ∈ N.freeSides, ∃ o, N.polygons.reverse[x.1]? = some o ∧ x.2 < (word o).length
  | _, .empty => by simp [freeSides]
  | _, .polygon l r N o n => by
    intro x hx
    simp only [freeSides, List.mem_append, List.mem_map, List.mem_range] at hx
    simp only [polygons, List.reverse_cons]
    rcases hx with (h | ⟨j, hj, rfl⟩) | h
    · obtain ⟨o', ho, hlt⟩ := freeSides_bound N x (List.mem_of_mem_take h)
      exact ⟨o', by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ho).1]; exact ho, hlt⟩
    · exact ⟨o, by simp, Nat.mod_lt _ (by omega)⟩
    · obtain ⟨o', ho, hlt⟩ := freeSides_bound N x (List.mem_of_mem_drop h)
      exact ⟨o', by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ho).1]; exact ho, hlt⟩
  | _, .glue l r a N => by
    intro x hx
    simp only [freeSides, List.mem_append] at hx
    rcases hx with h | h
    · exact freeSides_bound N x (List.mem_of_mem_take h)
    · exact freeSides_bound N x (List.mem_of_mem_drop h)

/-- Glued sides lie on the polygons put in, among their sides. -/
theorem gluedSides_bound : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L),
    ∀ x ∈ N.gluedSides, (∃ o, N.polygons.reverse[x.1.1]? = some o ∧ x.1.2 < (word o).length) ∧
      ∃ o, N.polygons.reverse[x.2.1]? = some o ∧ x.2.2 < (word o).length
  | _, .empty => by simp [gluedSides]
  | _, .polygon l r N o n => by
    intro x hx
    simp only [polygons, List.reverse_cons]
    obtain ⟨⟨o₁, h₁, h₁'⟩, o₂, h₂, h₂'⟩ := gluedSides_bound N x hx
    exact ⟨⟨o₁, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₁).1]; exact h₁,
      h₁'⟩, o₂, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₂).1]; exact h₂, h₂'⟩
  | _, .glue l r a N => by
    intro x hx
    simp only [gluedSides, List.mem_append] at hx
    rcases hx with h | h
    · exact gluedSides_bound N x h
    · obtain ⟨h₁, h₂⟩ := List.of_mem_zip h
      exact ⟨freeSides_bound N x.1 (List.mem_of_mem_drop (List.mem_of_mem_take h₁)),
        freeSides_bound N x.2 (List.mem_of_mem_drop h₂)⟩

/-- A flattening with its polygons and edges relabelled along maps that respect the words. -/
def map (h : ∀ o, word' (f o) = (word o).map (mapEnd g)) : ∀ {L : List (TangleEnd κ)},
    SphereFlattening word L → SphereFlattening word' (L.map (mapEnd g))
  | _, .empty => .empty
  | _, .polygon l r N o n =>
    reindex (by simp [h, List.map_rotate])
      (.polygon (l.map (mapEnd g)) (r.map (mapEnd g)) (reindex (by simp) (N.map h)) (f o) n)
  | _, .glue l r a N =>
    reindex (by simp)
      (.glue (l.map (mapEnd g)) (r.map (mapEnd g)) (mapEnd g a)
        (reindex (by simp [TangleEnd.flip]) (N.map h)))

variable (h : ∀ o, word' (f o) = (word o).map (mapEnd g))

/-- The polygons of a relabelled flattening. -/
@[simp]
theorem polygons_map : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L),
    (N.map g f h).polygons = N.polygons.map f
  | _, .empty => rfl
  | _, .polygon l r N o n => by
    simp only [map, polygons_reindex, polygons]
    rw [polygons_map N]
    rfl
  | _, .glue l r a N => by
    simp only [map, polygons_reindex, polygons]
    erw [polygons_reindex, polygons_map N]

/-- The free sides of a relabelled flattening are the old ones. -/
@[simp]
theorem freeSides_map : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L),
    (N.map g f h).freeSides = N.freeSides
  | _, .empty => rfl
  | _, .polygon l r N o n => by
    simp only [map, freeSides_reindex, freeSides]
    erw [polygons_reindex, freeSides_map N, polygons_map g f h N]
    simp [h]
  | _, .glue l r a N => by
    simp only [map, freeSides_reindex, freeSides]
    erw [freeSides_reindex, freeSides_map N]
    simp

/-- The glued pairs of a relabelled flattening are the old ones. -/
@[simp]
theorem gluedSides_map : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L),
    (N.map g f h).gluedSides = N.gluedSides
  | _, .empty => rfl
  | _, .polygon l r N o n => by
    simp only [map, gluedSides_reindex, gluedSides]
    rw [gluedSides_map N]
  | _, .glue l r a N => by
    simp only [map, gluedSides_reindex, gluedSides]
    erw [gluedSides_reindex, gluedSides_map N, freeSides_reindex, freeSides_map g f h N]
    simp

/-- A word turned by `n` steps and reversed is the reversed word turned by the complementary
number of steps. -/
theorem reverseEnds_rotate (L : List (TangleEnd κ)) (n : ℕ) :
    reverseEnds (L.rotate n) = (reverseEnds L).rotate (L.length - n % L.length) := by
  rw [reverseEnds_eq, reverseEnds_eq, List.map_rotate, List.reverse_rotate, List.length_map]

/-- Reversing an appended word swaps the parts. -/
theorem reverseEnds_append (L M : List (TangleEnd κ)) :
    reverseEnds (L ++ M) = reverseEnds M ++ reverseEnds L := by
  simp [reverseEnds_eq]

variable (hm : ∀ o, word' (f o) = reverseEnds ((word o).map (mapEnd g)))

/-- The mirror image of a flattening. -/
def mirror : ∀ {L : List (TangleEnd κ)},
    SphereFlattening word L → SphereFlattening word' (reverseEnds (L.map (mapEnd g)))
  | _, .empty => .empty
  | _, .polygon l r N o n =>
    reindex (by simp [hm, List.map_rotate, reverseEnds_rotate, reverseEnds_append])
      (.polygon (reverseEnds (r.map (mapEnd g))) (reverseEnds (l.map (mapEnd g)))
        (reindex (by simp [reverseEnds_append]) (N.mirror)) (f o)
        ((word o).length - n % (word o).length))
  | _, .glue l r a N =>
    reindex (by simp [reverseEnds_append])
      (.glue (reverseEnds (r.map (mapEnd g))) (reverseEnds (l.map (mapEnd g))) (mapEnd g a)
        (reindex (by simp [reverseEnds_append, reverseEnds, TangleEnd.flip]) (N.mirror)))

/-- The polygons of a mirror image. -/
@[simp]
theorem polygons_mirror : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L),
    (N.mirror g f hm).polygons = N.polygons.map f
  | _, .empty => rfl
  | _, .polygon l r N o n => by
    simp only [mirror, polygons_reindex, polygons]
    rw [polygons_mirror N]
    rfl
  | _, .glue l r a N => by
    simp only [mirror, polygons_reindex, polygons]
    erw [polygons_reindex, polygons_mirror N]

/-- A side counted from the other end of its polygon, of which `ν` gives the numbers of sides. -/
def mirrorSide (ν : ℕ → ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1, ν x.1 - 1 - x.2)

/-- The free sides of a mirror image are the old ones backwards, each counted from the other
end. -/
theorem freeSides_mirror : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L) {ν : ℕ → ℕ},
    (∀ i o, N.polygons.reverse[i]? = some o → ν i = (word o).length) →
    (N.mirror g f hm).freeSides = (N.freeSides.map (mirrorSide ν)).reverse
  | _, .empty, _, _ => rfl
  | _, .polygon l r N o n, ν, hν => by
    have hν' : ∀ i o, N.polygons.reverse[i]? = some o → ν i = (word o).length := fun i o' hi =>
      hν i o' (by
        simp only [polygons, List.reverse_cons]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
        exact hi)
    have hlast : ν N.polygons.length = (word o).length := hν _ o (by simp [polygons])
    have hlen : N.freeSides.length = l.length + r.length := by simp [length_freeSides]
    simp only [mirror, freeSides_reindex, freeSides]
    erw [polygons_reindex, polygons_mirror g f hm N, freeSides_mirror N hν']
    simp only [List.map_append, List.reverse_append, List.map_map, length_reverseEnds,
      List.length_map, List.take_reverse, List.drop_reverse, hm, ← List.map_take, ← List.map_drop,
      hlen, Nat.add_sub_cancel, List.append_assoc]
    congr 1
    congr 1
    refine List.ext_getElem (by simp) fun j h₁ _ => ?_
    simp only [List.length_map, List.length_range] at h₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
      List.length_range, Function.comp_apply, mirrorSide, hlast, Prod.mk.injEq, true_and]
    have hlt : n % (word o).length < (word o).length := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod ((word o).length - 1 - j) n, Nat.mod_eq_of_lt (a := (word o).length - 1 - j)
      (by omega)]
    generalize n % (word o).length = q at hlt
    rcases le_or_gt q j with hq | hq
    · rw [Nat.mod_eq_of_lt (a := (word o).length - 1 - j + q) (by omega),
        show j + ((word o).length - q) = j - q + (word o).length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (a := (word o).length - 1 - j + q) (by omega),
        Nat.mod_eq_of_lt (a := (word o).length - 1 - j + q - (word o).length) (by omega),
        Nat.mod_eq_of_lt (a := j + ((word o).length - q)) (by omega)]
      omega
  | _, .glue l r a N, ν, hν => by
    have hlen : N.freeSides.length = l.length + 2 + r.length := by
      simp [length_freeSides]
      omega
    simp only [mirror, freeSides_reindex, freeSides]
    erw [freeSides_reindex, freeSides_mirror N (ν := ν) hν]
    simp only [List.map_append, List.reverse_append, length_reverseEnds, List.length_map,
      List.take_reverse, List.drop_reverse, ← List.map_take, ← List.map_drop, hlen]
    rw [show l.length + 2 + r.length - r.length = l.length + 2 by omega,
      show l.length + 2 + r.length - (r.length + 2) = l.length by omega]

/-- The pairs glued in a mirror image are the old ones turned round and counted from the other
ends. -/
theorem gluedSides_mirror : ∀ {L : List (TangleEnd κ)} (N : SphereFlattening word L) {ν : ℕ → ℕ},
    (∀ i o, N.polygons.reverse[i]? = some o → ν i = (word o).length) →
    (N.mirror g f hm).gluedSides =
      N.gluedSides.map fun x => (mirrorSide ν x.2, mirrorSide ν x.1)
  | _, .empty, _, _ => rfl
  | _, .polygon l r N o n, ν, hν => by
    have hν' : ∀ i o, N.polygons.reverse[i]? = some o → ν i = (word o).length := fun i o' hi =>
      hν i o' (by
        simp only [polygons, List.reverse_cons]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
        exact hi)
    simp only [mirror, gluedSides_reindex, gluedSides]
    erw [gluedSides_mirror N hν']
  | _, .glue l r a N, ν, hν => by
    have hlen : N.freeSides.length = l.length + 2 + r.length := by
      simp [length_freeSides]
      omega
    simp only [mirror, gluedSides_reindex, gluedSides]
    erw [gluedSides_reindex, gluedSides_mirror N (ν := ν) hν, freeSides_reindex,
      freeSides_mirror g f hm N (ν := ν) hν]
    simp only [List.map_append, length_reverseEnds, List.length_map, List.drop_reverse, hlen]
    congr 1
    obtain ⟨A, x, y, D, h, hA, hD⟩ : ∃ A x y D, N.freeSides = A ++ x :: y :: D ∧
        A.length = l.length ∧ D.length = r.length := by
      refine ⟨N.freeSides.take l.length, N.freeSides[l.length], N.freeSides[l.length + 1],
        N.freeSides.drop (l.length + 2), ?_, by simp; omega, by simp; omega⟩
      rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
    rw [h, show l.length + 2 + r.length - r.length = A.length + 2 by omega,
      show l.length + 2 + r.length - (r.length + 1) = A.length + 1 by omega, ← hA]
    simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_eq_nil_of_le]

end SphereFlattening

end Canon.TuraevViro
