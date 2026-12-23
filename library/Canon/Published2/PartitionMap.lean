/-
Partitions of boundary points and the maps between tensor powers that they define.
-/
import Canon.TemperleyLieb.Diagram
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Setoid.Basic

/-!
# Maps between tensor powers defined by partitions

A partition of `k + l` points, `k` of them on one edge of a strip and `l` on the other one, defines
a linear map from the `k`-th to the `l`-th tensor power of a free module: its matrix entry at two
words in the basis is `1` when the letters at the points of each block are equal, and `0` otherwise.
A Temperley–Lieb diagram is read as the partition whose blocks are the pairs of ends of its arcs.

## Main definitions

* `Published2.PartitionMap.Fits π c`: the labels `c` of the points are constant on the blocks of
  `π`, the condition under which the Kronecker symbol of `π` is `1`.
* `Published2.PartitionMap.matrix R π`: the matrix of the linear map of `π`.
* `Published2.PartitionMap.arcs D`: the partition of the boundary points of a Temperley–Lieb
  diagram into the ends of its arcs.
-/

namespace Published2.PartitionMap

/-- The labels `c x` of the points **fit** the partition `π`: points in one block have equal labels.

See more: banica-principles-operator-algebras p.195
Convention: the source says that the indices fit, for points on the two edges of a strip labelled by `1, …, N`; here the points and the labels form any sets. -/
def Fits {X ι : Type*} (π : Setoid X) (c : X → ι) : Prop :=
  ∀ x y, π x y → c x = c y

open Classical in
/-- **The map of a partition between tensor powers**, in coordinates. For a partition `π` of `k`
points on one edge and `l` points on the other edge of a strip and a free module with basis
`(e_s)`, the linear map `T_π` from the `k`-th to the `l`-th tensor power sends the tensor
`e_{a 0} ⊗ ⋯ ⊗ e_{a (k-1)}` to the sum of the tensors `e_{b 0} ⊗ ⋯ ⊗ e_{b (l-1)}` for which `a` and
`b` together fit `π`. So the coefficient at `a`, `b`, the Kronecker symbol of `π`, is `1` if they
fit and `0` if not.

See more: banica-principles-operator-algebras p.195
Convention: row `a` of the matrix lists the coordinates of the image of the basis tensor of `a`; the complex numbers may be any ring, and the basis any set. -/
noncomputable def matrix {ι : Type*} (R : Type*) [Zero R] [One R] {k l : ℕ}
    (π : Setoid (Fin k ⊕ Fin l)) : Matrix (Fin k → ι) (Fin l → ι) R :=
  fun a b => if Fits π (Sum.elim a b) then 1 else 0

/-- A Temperley–Lieb diagram as a **pairing** of its boundary points: the partition in which each
block consists of the two ends of an arc.

See more: banica-principles-operator-algebras p.306
Convention: the source takes the crossingless pairings themselves as diagrams, with equally many points on the two edges. -/
def arcs {m n : ℕ} (D : TemperleyLiebB.Diagram m n) : Setoid (Fin m ⊕ Fin n) where
  r x y := x = y ∨ D.1 x = y
  iseqv := by
    obtain ⟨h, -⟩ := D.2
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (h x)
    · rintro x y z (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (h x).symm

end Published2.PartitionMap
