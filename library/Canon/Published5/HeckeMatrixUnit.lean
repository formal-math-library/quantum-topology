/-
The matrix units and the path idempotents of the Hecke algebra of type A.
-/
import Canon.Hecke.BraidHom
import Canon.Hecke.Tower
import Canon.Homfly.AistonMorton
import Canon.Lemmas.Hecke.Seminormal.Count
import Canon.Lemmas.Published5.TableauFilling
import Mathlib.GroupTheory.Perm.Fin

/-!
# Matrix units of the Hecke algebra

Let `t` be a unit of a commutative ring. A standard tableau `T` of a Young diagram `μ` with `m`
cells prescribes a way to build up `μ` cell by cell. Along this way two elements of the Hecke
algebra `H_m(t)` are formed, one that leads from `m` points to the points of `μ` and one that leads
back, and their products are the matrix units.

## Main definition

* `Published5.matrixUnit ht hμ S T`: the matrix unit of two standard tableaux `S`, `T` of shape
  `μ`. The idempotent `matrixUnit ht hμ T T` is the path idempotent of `T`.
-/

namespace Published5

variable {R : Type*} [CommRing R] {m : ℕ} {μ : YoungDiagram}

/-- A linear combination of braids on `m` strands as an element of the Hecke algebra `H_m(t)`, in
which the braid generator `σ i` is `T i`. -/
noncomputable def ofBraids (t : R) [Invertible t] (m : ℕ) :
    MonoidAlgebra R (Braid.BraidGroup m) →ₐ[R] HeckeAlgebraB R (t - 1) t m :=
  MonoidAlgebra.lift R _ _ (HeckeAlgebraB.braidHom (t - 1) t m)

/-- The Young idempotent `y_μ = [hl(μ)]⁻¹ F_μ G_μ` of a Young diagram with `m` cells in the Hecke
algebra `H_m(t)`. The cells are numbered row by row. The element `F_μ` is the sum of the positive
permutation braids `w_π` over the permutations `π` that preserve the rows, and `G_μ` is the sum of
the `(-t)^(-l(π)) w_π` over those that preserve the columns, the points being first brought into
column reading order by a positive permutation braid and then taken back. The scalar is `t` to the
sum of the row indices of the cells, divided by the product of the quantum hook lengths. -/
noncomputable def youngIdempotent (t : R) [Invertible t] (hμ : μ.card = m) :
    HeckeAlgebraB R (t - 1) t m :=
  (t ^ (∑ c ∈ μ.cells, c.1) *
      Ring.inverse (∏ c ∈ μ.cells, ∑ i ∈ Finset.range (μ.hookLength c), t ^ i)) •
    ofBraids t m (Homfly.rowSum 1 μ hμ *
      (MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading hμ)⁻¹) 1 *
        Homfly.rowSum (-⅟t) μ.transpose ((YoungDiagram.card_cells_transpose μ).trans hμ) *
        MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading hμ)⁻¹)⁻¹ 1))

/-- The positive braid that moves the point of the last cell of a standard tableau from its place
among the cells, read row by row, to the last place. -/
noncomputable def moveLast (T : YoungDiagram.Std (m + 1)) : Braid.BraidGroup (m + 1) :=
  Hecke.positivePermBraid (Fin.cycleIcc ((T.shape.readingEquiv T.card_shape).symm
    ⟨toLex (T.box (Fin.last m)), by simp [YoungDiagram.Std.mem_shape]⟩) (Fin.last m))

/-- The element `α_T` that leads from `m` points to the points of the shape of `T`: for the tableau
`T'` without the last cell, `α_T' ⊗ 1`, then the last point is moved to its place, then the Young
idempotent of the shape. -/
noncomputable def toShape (t : R) [Invertible t] :
    ∀ {m : ℕ}, YoungDiagram.Std m → HeckeAlgebraB R (t - 1) t m
  | 0, _ => 1
  | m + 1, T => HeckeAlgebraB.incl _ _ m.le_succ (toShape t T.trunc) *
      HeckeAlgebraB.braidHom (t - 1) t (m + 1) (moveLast T)⁻¹ * youngIdempotent t T.card_shape

/-- The element `β_T` that leads from the points of the shape of `T` to `m` points: the Young
idempotent of the shape, then the point of the last cell is moved to the end, then `β_T' ⊗ 1` for
the tableau `T'` without the last cell. -/
noncomputable def ofShape (t : R) [Invertible t] :
    ∀ {m : ℕ}, YoungDiagram.Std m → HeckeAlgebraB R (t - 1) t m
  | 0, _ => 1
  | m + 1, T => youngIdempotent t T.card_shape *
      HeckeAlgebraB.braidHom (t - 1) t (m + 1) (moveLast T) *
      HeckeAlgebraB.incl _ _ m.le_succ (ofShape t T.trunc)

/-- The sequence of the cells of a standard tableau, in the order of their numbers. -/
noncomputable def Tableau.cellSeq (hμ : μ.card = m) (T : StandardYoungTableau μ) :
    YoungDiagram.Std m where
  box := Tableau.cell T hμ
  isStdSeq := (Tableau.isStd_cell T hμ).isStdSeq

/-- The **matrix unit** `α_S β_T` of the Hecke algebra `H_m(t)` at two standard tableaux `S`, `T` of
one shape with `m` cells. For a tableau `T` of shape `μ`, with `T'` the tableau without the last
cell, `α_T = (α_T' ⊗ 1) ρ_T y_μ` and `β_T = y_μ ρ_T⁻¹ (β_T' ⊗ 1)`: the braid `ρ_T` moves the added
point to its place, and `y_μ` is the Young idempotent. The idempotents `matrixUnit T T` are the path
idempotents.

See more: blanchet-hecke-algebras-modular p.8
Convention: `T i` (from `i = 0`) is the source's `σ_(i+1)` for the framing parameter `a = s`, with `t = s²`; the points of `□_μ` stand on a line, the cells being read row by row; any unit `t` of a commutative ring, a sound generalisation: off the source's domain the inverse of a hook product that is not a unit is `0`. -/
noncomputable def matrixUnit {t : R} (ht : IsUnit t) (hμ : μ.card = m)
    (S T : StandardYoungTableau μ) : HeckeAlgebraB R (t - 1) t m :=
  letI := ht.invertible
  toShape t (Tableau.cellSeq hμ S) * ofShape t (Tableau.cellSeq hμ T)

end Published5
