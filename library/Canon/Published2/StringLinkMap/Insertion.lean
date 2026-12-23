/-
The class of a string link map up to link homotopy after adding a strand.
-/
import Canon.Lemmas.Links2.StringLinkMap.Insertion

/-!
# Adding a strand to a string link map

Deleting the `k`-th strand maps the link-homotopy classes of string link maps over `n + 1` points to
those over `n` points.  The classes over the class of `γ` come from the paths in the complement of
`γ`: each of them can be added as the `k`-th strand.

## Main definition

* `Published2.StringLinkMap.insertClass k γ l`: the class after the path `l` is added.
-/

open DiscStringLink (LinkHomotopic)

noncomputable section

namespace Published2.StringLinkMap

variable {n : ℕ} {q : Fin (n + 1) → ℂ} (k : Fin (n + 1))
  (γ : StringLinkMap fun j => q (k.succAbove j)) (l : Path ((q k, 0) : ℂ × ℝ) (q k, 1))
  (hl : ∀ t, l t ∈ γ.complement)

/-- The link-homotopy class of the string link map that arises from `γ` when the path `l` in its
complement is **added** as the `k`-th strand.

The path runs from `(q k, 0)` to `(q k, 1)` in the closed cylinder.  If it touches the two ends of
the cylinder in between, it is pushed off them first; this does not affect the class.

See more: standard notion (Habegger and Lin, The classification of links up to link-homotopy, the fibres of the map that deletes a strand)
Convention: the new strand may take any place `k` in the numbering. -/
def insertClass : Quotient (linkHomotopy q) :=
  Quotient.mk _ (exists_linkHomotopic_insertNth k γ l hl).choose

/-- A string link map is in the class `insertClass k γ l hl` exactly when it is link-homotopic to
the family of paths that consists of `l` and the strands of `γ`. -/
theorem mk_eq_insertClass_iff {δ : StringLinkMap q} :
    Quotient.mk _ δ = insertClass k γ l hl ↔ LinkHomotopic q (fun i => (δ.strand i).extend) fun i =>
      (k.insertNth (α := fun i => Path ((q i, 0) : ℂ × ℝ) (q i, 1)) l γ.strand i).extend := by
  have h := (exists_linkHomotopic_insertNth k γ l hl).choose_spec.2
  exact (Quotient.eq (r := linkHomotopy q)).trans ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

end Published2.StringLinkMap
