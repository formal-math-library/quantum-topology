import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Perm.CycleTransfer

/-!
# Derived maps of voltage assignments

A voltage assignment on a graph that is drawn on a closed oriented surface describes a covering of
the graph.  The covering graph inherits the cyclic order of the edge ends at every vertex, so it is
drawn on a closed oriented surface too, which covers the given one with branch points in the faces.

## Main definitions

* `Published2.Voltage.IsVoltageAssignment M σ`: the permutations `σ` are voltages for the
  combinatorial map `M`.
* `Published2.Voltage.derivedMap M σ`: the derived map.
-/

namespace Published2.Voltage

variable {D V E F X : Type*} [Finite D]

/-- A *permutation voltage assignment* on a combinatorial map: each dart, that is each edge with a
direction, has a permutation of the set `X` of sheets, and the reversed edge has the inverse
permutation.

See more: Dalfó, Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of graphs,
arXiv:1903.10776, §2.1 (after Gross and Tucker, 1977) -/
def IsVoltageAssignment (M : CombinatorialMapB D V E F) (σ : D → Equiv.Perm X) : Prop :=
  ∀ d, σ (M.flip d) = (σ d)⁻¹

/-- The rotation of the copies of the darts, one for every sheet: every copy of a dart goes to the
copy in the same sheet of the next dart at the same vertex. -/
def derivedRot (M : CombinatorialMapB D V E F) (X : Type*) : Equiv.Perm (D × X) :=
  M.rot.prodCongr (.refl X)

/-- The permutation of the copies of the darts that sends the copy `i` of a dart `d` to the copy
`σ d i` of the other end of its edge. -/
def derivedFlip (M : CombinatorialMapB D V E F) (σ : D → Equiv.Perm X) : Equiv.Perm (D × X) :=
  M.flip.prodShear σ

private theorem derivedFlip_derivedFlip {M : CombinatorialMapB D V E F} {σ : D → Equiv.Perm X}
    (hσ : IsVoltageAssignment M σ) (p : D × X) : derivedFlip M σ (derivedFlip M σ p) = p :=
  Prod.ext (M.flip_flip p.1) <|
    (congrArg (· (σ p.1 p.2)) (hσ p.1)).trans (Equiv.symm_apply_apply _ _)

private theorem sameCycle_iff {α : Type*} {f : Equiv.Perm α} (hf : ∀ x, f (f x) = x) (x y : α) :
    f.SameCycle x y ↔ y = x ∨ y = f x := by
  have h2 : f ^ (2 : ℤ) = 1 := Equiv.ext hf
  refine ⟨fun ⟨k, hk⟩ => ?_, ?_⟩
  · obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact Or.inl (by rw [← hk, zpow_mul, h2, one_zpow, Equiv.Perm.one_apply])
    · exact Or.inr (by rw [← hk, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
  · rintro (rfl | rfl)
    exacts [.refl f y, ⟨1, rfl⟩]

/-- The *derived map* of a permutation voltage assignment `σ` on a combinatorial map `M`.  It has
one copy of each vertex and of each dart for every sheet.  The darts at the copy `i` of a vertex are
the copies `i` of the darts at the vertex, in the same cyclic order, and the copy `i` of a dart `d`
from the vertex `u` to the vertex `w` runs from the copy `i` of `u` to the copy `σ d i` of `w`.  The
edges and the faces are the cycles of darts that belong to them.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Dalfó, Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of graphs,
arXiv:1903.10776
Convention: there are finitely many sheets, as the darts of a combinatorial map are finite in number; the derived map need not be connected. -/
def derivedMap [Finite X] (M : CombinatorialMapB D V E F) (σ : D → Equiv.Perm X)
    (hσ : IsVoltageAssignment M σ) :
    CombinatorialMapB (D × X) (V × X)
      (Quotient (Equiv.Perm.SameCycle.setoid (derivedFlip M σ)))
      (Quotient (Equiv.Perm.SameCycle.setoid ((derivedRot M X)⁻¹ * derivedFlip M σ))) where
  rot := derivedRot M X
  flip := derivedFlip M σ
  vert p := (M.vert p.1, p.2)
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip := derivedFlip_derivedFlip hσ
  flip_ne p h := M.flip_ne p.1 (congrArg Prod.fst h)
  vert_surjective := M.vert_surjective.prodMap Function.surjective_id
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff p q := by
    rw [derivedRot, Equiv.Perm.sameCycle_prodCongr_refl, ← M.vert_eq_iff, Prod.mk_inj]
  edge_eq_iff p q := Quotient.eq.trans (sameCycle_iff (derivedFlip_derivedFlip hσ) p q)
  face_eq_iff _ _ := Quotient.eq

end Published2.Voltage
