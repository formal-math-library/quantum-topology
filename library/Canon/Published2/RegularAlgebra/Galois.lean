/-
Maps between the regular algebra of a group and its tensor square.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization

/-!
# The tensor square of the regular algebra

Let `A` be the algebra of functions on a finite group `G`, in the category of representations of `G`
(left translations).  The functions on `G × G` are its tensor square.  A right translation by `g`
has as its graph the set of pairs `(x, x g)`.  A function on `G × G` can be restricted to this
graph, and a function on `G` can be moved there and extended by zero.  Both are maps of
representations between `A ⊗ A` and `A`.

## Main definitions

* `Published2.RegularAlgebra.restrict k G g`: the restriction `A ⊗ A ⟶ A` to the graph of `g`.
* `Published2.RegularAlgebra.extend k G g`: the extension by zero `A ⟶ A ⊗ A` from the graph of `g`.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace Published2.RegularAlgebra

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The restriction of functions on `G × G` to the graph of the right translation by `g`, as a map
`A ⊗ A ⟶ A` of representations, where `A` is the regular algebra of `G`.  It translates the second
factor and multiplies: `a ⊗ b` goes to the function `x ↦ a x * b (x * g)`.

See more: standard textbooks -/
noncomputable def restrict (g : G) :
    (Rep.regularAlgebra k G).X ⊗ (Rep.regularAlgebra k G).X ⟶ (Rep.regularAlgebra k G).X :=
  (Rep.regularAlgebra k G).X ◁ Rep.funAlgebraRightTranslation k G g ≫
    MonObj.mul (X := (Rep.regularAlgebra k G).X)

/-- The indicator function of a point is translated to the indicator function of the translated
point. -/
private theorem leftRegular_single [DecidableEq G] (h x : G) :
    TannakaDuality.FiniteGroup.leftRegular (k := k) (G := G) h (Pi.single x 1) =
      Pi.single (h * x) 1 := by
  ext y
  simp [Pi.single_apply, inv_mul_eq_iff_eq_mul]

open Classical in
/-- The extension by zero from the graph of the right translation by `g` to `G × G`, as a map
`A ⟶ A ⊗ A` of representations, where `A` is the regular algebra of the finite group `G`.  The
indicator function of `x` goes to that of the pair `(x, x g)`, so a function `a` goes to the sum of
`a x • (δ x ⊗ δ (x * g))` over all `x`.

See more: standard textbooks -/
noncomputable def extend [Fintype G] (g : G) :
    (Rep.regularAlgebra k G).X ⟶ (Rep.regularAlgebra k G).X ⊗ (Rep.regularAlgebra k G).X :=
  Rep.ofHom ⟨∑ x : G, (LinearMap.proj x).smulRight
      (Pi.single x (1 : k) ⊗ₜ[k] Pi.single (x * g) (1 : k)), fun h =>
    LinearMap.pi_ext' fun y => LinearMap.ext_ring (by simp [leftRegular_single, mul_assoc])⟩

end Published2.RegularAlgebra
