/-
The HOMFLY skein spaces of the boxes, after Jones, Planar algebras I.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Lemmas.Homfly.Rectangle
import Canon.Skein.Planar.Tangle

/-!
# The HOMFLY skein spaces of the boxes

The spaces `P_k^H` of the HOMFLY planar algebra of Jones: formal combinations of oriented tangles
in the thickened `k`-box, taken up to isotopy, modulo the skein relation
`t L₊ - t⁻¹ L₋ = x L₀` and the trivial-loop relation `x (L ⊔ O) = (t - t⁻¹) L`.

The space is the framed Homfly skein of the standard box at `x = v = t⁻¹` and `z = x`: there a
full twist of the parallel changes nothing and a trivial circle beside any tangle, the empty one
included, is removed at the cost of `(t - t⁻¹) / x`.

## Main definitions

* `PlanarAlgebra.BoxTangle k`: the tangles in the thickened `k`-box.
* `PlanarAlgebra.HomflySkeinSpace`: the space `P_k^H`.
* `PlanarAlgebra.homflySkeinClass`: the class in `P_k^H` of a tangle.
-/

noncomputable section

namespace PlanarAlgebra

open Set

/-- The marked points at which the strings of the tangles of `P_k^H` start: the second, the
fourth, … -/
abbrev boxIns (k : ℕ) : Set ℂ :=
  standardBoxMark k '' {i | Odd (i : ℕ)}

/-- The marked points at which the strings of the tangles of `P_k^H` end: the first, the
third, … -/
abbrev boxOuts (k : ℕ) : Set ℂ :=
  standardBoxMark k '' {i | Even (i : ℕ)}

/-- The oriented tangles in the thickened `k`-box, with a parallel: their strings start over the
second, the fourth, … marked point and end over the first, the third, … -/
abbrev BoxTangle (k : ℕ) : Type :=
  {L // Homfly.IsSurfaceTangle (standardBox k) (boxIns k) (boxOuts k) L}

/-- The HOMFLY skein space `P_k^H` of the `k`-box, for scalars `t ≠ 0` and `x` of a field `K`:
the `K`-vector space spanned by the oriented tangles in the thickened `k`-box, which leave the
box at the first marked point, enter it at the second, and so on round the box, taken up to
isotopy, modulo the skein relation `t L₊ - t⁻¹ L₋ = x L₀` and the trivial-loop relation
`x (L ⊔ O) = (t - t⁻¹) L` for every tangle `L`, the empty one included, and every unknotted
circle `O` in a ball away from `L`.

See more: jones-planar-algebras-i p.33
See more: jones-planar-algebras-i p.34
See more: jones-planar-algebras-i p.33
Convention: a tangle has a parallel whose full twists count for nothing: the framed skein of the standard k-box at x = v = t⁻¹, z = x; B_k × I is the box times ℝ, ends drawn at height 0; strings end over the first, third, … mark and start over the others. -/
def HomflySkeinSpace (K : Type*) [Field K] (t : Kˣ) (x : K) (k : ℕ) : Type _ :=
  Homfly.SurfaceSkein (standardBox k) (boxIns k) (boxOuts k)
    (Or.inl (isPlanarSurface_standardBox k)) (standardBoxMark_parity_subset k)
    (standardBoxMark_parity_disjoint k) t⁻¹ t⁻¹ x
deriving AddCommGroup, Module K

/-- The class `⟨T⟩` in `P_k^H` of a tangle `T` in the thickened `k`-box. -/
def homflySkeinClass (K : Type*) [Field K] (t : Kˣ) (x : K) {k : ℕ} (T : BoxTangle k) :
    HomflySkeinSpace K t x k :=
  Homfly.SurfaceSkein.mk _ _ _ t⁻¹ t⁻¹ x T

end PlanarAlgebra
