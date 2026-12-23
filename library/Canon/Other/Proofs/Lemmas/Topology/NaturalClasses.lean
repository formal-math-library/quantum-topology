import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Natural path classes between two maps

Two maps of a path connected space that agree at a point and on the loops there are joined by path
classes from the values of the one to those of the other, natural along the paths of the space.
Where they agree on a class from the point, the joining class is trivial.

## Main results

* `Canon.exists_natural_classes`
-/

noncomputable section

open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Maps that agree at a point and on its loops are joined by natural classes, trivial at the
points to which they carry a class from the point alike. -/
theorem exists_natural_classes [PathConnectedSpace X] {f g : C(X, Y)} {a : X} (ha : f a = g a)
    (h : ∀ α : Quotient a a, (α.map g).cast ha ha = α.map f) :
    ∃ κ : ∀ y, Quotient (f y) (g y),
      (∀ y z (α : Quotient y z), (α.map f).trans (κ z) = (κ y).trans (α.map g)) ∧
      ∀ y (hy : f y = g y) (σ : Quotient a y), (σ.map g).cast ha hy = σ.map f →
        κ y = (Quotient.refl (f y)).cast rfl hy.symm := by
  let K : ∀ {y}, Quotient a y → Quotient (f y) (g y) := fun σ =>
    (σ.map f).symm.trans ((σ.map g).cast ha rfl)
  have hsplit : ∀ {y z} (σ : Quotient a y) (α : Quotient y z),
      K (σ.trans α) = (α.map f).symm.trans ((K σ).trans (α.map g)) := fun {y z} σ α => by
    simp only [K, quotient_map_trans]
    rw [quotient_cast_trans (σ.map g) (α.map g) ha rfl rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
    induction σ using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction α using Path.Homotopic.Quotient.ind with | mk q => ?_
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, trans_assoc]
  have hind : ∀ {y} (σ σ' : Quotient a y), K σ = K σ' := fun {y} σ σ' => by
    obtain ⟨α, rfl⟩ : ∃ α : Quotient a a, σ = α.trans σ' :=
      ⟨σ.trans σ'.symm, by rw [trans_assoc, symm_trans, trans_refl]⟩
    simp only [K, quotient_map_trans]
    rw [quotient_cast_trans (α.map g) (σ'.map g) ha ha rfl, h]
    induction α using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction σ' using Path.Homotopic.Quotient.ind with | mk q => ?_
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, trans_assoc]
    rw [← trans_assoc (Path.Homotopic.Quotient.mk (p.map f.continuous)).symm, symm_trans,
      refl_trans]
  let σ : ∀ y, Quotient a y := fun y => .mk (PathConnectedSpace.somePath a y)
  refine ⟨fun y => K (σ y), fun y z α => ?_, fun y hy τ hτ => ?_⟩
  · show (α.map f).trans (K (σ z)) = (K (σ y)).trans _
    rw [show K (σ z) = K ((σ y).trans α) from hind _ _, hsplit, ← trans_assoc, trans_symm,
      refl_trans]
  · show K (σ y) = _
    rw [hind (σ y) τ]
    show (τ.map f).symm.trans ((τ.map g).cast ha rfl) = _
    have hc : (τ.map g).cast ha rfl = ((τ.map g).cast ha hy).cast rfl hy.symm :=
      (Path.Homotopic.Quotient.cast_cast ..).symm
    rw [hc, hτ, ← quotient_trans_cast_right, symm_trans]

end Canon

end
