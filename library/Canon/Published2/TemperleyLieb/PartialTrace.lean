import Canon.Published2.TemperleyLieb.HomBasis
import Canon.TemperleyLieb.Encircle

/-!
# Partial traces of the Temperley–Lieb category

* `Published2.TemperleyLieb.partialTrace`: the last `j` strands of a morphism from `m + j` to
  `n + j` are closed around the right side.
* `Published2.TemperleyLieb.expectation`: the same, divided by the loop value for each closed
  strand.
-/

namespace Published2.TemperleyLieb

open CategoryTheory TemperleyLiebB

universe u

variable {k : Type u} [CommRing k]

/-- The closure of the last strand of a morphism from `m + 1` to `n + 1`: one more vertical strand
is put on the right, and is joined to the last strand by an arc below and by an arc above. -/
private noncomputable def closeStrand (δ : k) (m n : ℕ) :
    (TLCat.obj k δ (m + 1) ⟶ TLCat.obj k δ (n + 1)) →ₗ[k] (TLCat.obj k δ m ⟶ TLCat.obj k δ n) :=
  Linear.leftComp k (TLCat.obj k δ n)
      (homBasis k δ m (m + 1 + 1) ((Diagram.id m).tensor Diagram.arcUp)) ∘ₗ
    Linear.rightComp k (TLCat.obj k δ (m + 1 + 1))
      (homBasis k δ (n + 1 + 1) n ((Diagram.id n).tensor Diagram.arcDown)) ∘ₗ
    tensorLin.flip (homBasis k δ 1 1 (Diagram.id 1))

/-- The **partial trace** of a morphism of the Temperley–Lieb category from `m + j` to `n + j`: the
morphism from `m` to `n` in which each of the last `j` bottom points is joined to the top point of
the same place, by `j` arcs that pass on the right and do not cross.

See more: geer-patureau-virelizier-traces-ideals p.5
Convention: this is the right partial trace of the source for the Temperley–Lieb category, with the object `j` closed; the strands are closed one after the other, beginning with the last one. -/
noncomputable def partialTrace (δ : k) (m n : ℕ) : ∀ j : ℕ,
    (TLCat.obj k δ (m + j) ⟶ TLCat.obj k δ (n + j)) →ₗ[k] (TLCat.obj k δ m ⟶ TLCat.obj k δ n)
  | 0 => LinearMap.id
  | j + 1 => partialTrace δ m n j ∘ₗ closeStrand δ (m + j) (n + j)

/-- The **conditional expectation** of the Temperley–Lieb category: the partial trace over the last
`j` strands, divided by the loop value for each of them.

See more: chen-standard-lambda-lattices p.11
Convention: the loop value is any invertible element of the ring of coefficients, and the morphism may have different source and target. -/
noncomputable def expectation (δ : kˣ) (m n j : ℕ) :
    (TLCat.obj k δ (m + j) ⟶ TLCat.obj k δ (n + j)) →ₗ[k] (TLCat.obj k δ m ⟶ TLCat.obj k δ n) :=
  (((δ⁻¹ : kˣ) : k) ^ j) • partialTrace (δ : k) m n j

end Published2.TemperleyLieb
