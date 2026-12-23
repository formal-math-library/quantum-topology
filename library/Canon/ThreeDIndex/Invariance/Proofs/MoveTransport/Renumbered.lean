/-
Developments with other base lifts and other numberings of the vertices.
-/
import Canon.Lemmas.ThreeDIndex.Relabelling
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Linked

/-!
# Renumbered developments

A development of a triangulation gives one of the renumbered triangulation, after a change of the
base lifts as well; if the renumbering is even, the two are linked.  This is used to bring two
triangulations that differ by a move to equal numberings of their common tetrahedra.

## Main definitions

* `SpineCalculus.Development.renumber`

## Main results

* `SpineCalculus.Development.renumber_spec`: the properties that a move asks for.
* `SpineCalculus.Development.isIndexLinked_renumber`
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold

namespace SpineCalculus.MoveTransport

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (σ : T.Tet → Perm (Fin 4))

/-- The neighbours after a renumbering of the vertices. -/
theorem neighbourSide_relabel (t : T.Tet) (a : Fin 4) :
    (T.relabel 1 σ).neighbourSide t (σ t a) =
      ((T.neighbourSide t a).1, σ (T.neighbourSide t a).1 (T.neighbourSide t a).2) := by
  obtain ⟨f, β, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, β)).1 = t ∧ (T.side (f, β)).2 = a := by simp [hf]
  cases β
  · rw [T.neighbourSide_side_false]
    exact (T.relabel 1 σ).neighbourSide_side_false f
  · rw [T.neighbourSide_side_true]
    exact (T.relabel 1 σ).neighbourSide_side_true f

/-- The gluing maps after a renumbering of the vertices. -/
theorem gluingPerm_relabel (t : T.Tet) (a : Fin 4) :
    (T.relabel 1 σ).gluingPerm t (σ t a) =
      σ (T.neighbourSide t a).1 * T.gluingPerm t a * (σ t)⁻¹ := by
  obtain ⟨f, β, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, β)).1 = t ∧ (T.side (f, β)).2 = a := by simp [hf]
  cases β
  · rw [T.neighbourSide_side_false, T.gluingPerm_side_false]
    exact (T.relabel 1 σ).gluingPerm_side_false f
  · rw [T.neighbourSide_side_true, T.gluingPerm_side_true]
    refine ((T.relabel 1 σ).gluingPerm_side_true f).trans ?_
    show (σ (T.side (f, true)).1 * T.perm f * (σ (T.side (f, false)).1)⁻¹)⁻¹ = _
    simp [Perm.inv_def, mul_inv_rev, mul_assoc]

end SpineCalculus.MoveTransport

namespace SpineCalculus.Development

open MoveTransport

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G P : Type*} [Group G]
  [MulAction G P] (D : Development T G P) (σ : T.Tet → Perm (Fin 4)) (k : T.Tet → G)

/-- The development of the renumbered triangulation at the base lifts moved by `k`. -/
def renumber : Development (T.relabel 1 σ) G P where
  vertex t a := k t • D.vertex t ((σ t).symm a)
  deck t b := k t * D.deck t ((σ t).symm b) * (k (T.neighbourSide t ((σ t).symm b)).1)⁻¹
  deck_neighbour t b := by
    obtain ⟨b, rfl⟩ := (σ t).surjective b
    simp only [neighbourSide_relabel, Equiv.symm_apply_apply, D.deck_neighbour,
      T.neighbourSide_neighbourSide, mul_inv_rev, inv_inv, mul_assoc]
  vertex_neighbour t b a ha := by
    obtain ⟨b, rfl⟩ := (σ t).surjective b
    obtain ⟨a, rfl⟩ := (σ t).surjective a
    simp only [neighbourSide_relabel, gluingPerm_relabel, Perm.mul_apply, Perm.inv_def,
      Equiv.symm_apply_apply, smul_smul, inv_mul_cancel_right]
    rw [mul_smul, D.vertex_neighbour t b a fun e => ha (by rw [e])]

/-- The renumbered vertices, neighbours and deck elements. -/
theorem renumber_spec (t : T.Tet) (a : Fin 4) :
    (D.renumber σ k).vertex t (σ t a) = k t • D.vertex t a ∧
      (T.relabel 1 σ).neighbourSide t (σ t a) =
        ((T.neighbourSide t a).1, σ (T.neighbourSide t a).1 (T.neighbourSide t a).2) ∧
      (D.renumber σ k).deck t (σ t a) = k t * D.deck t a * (k (T.neighbourSide t a).1)⁻¹ :=
  ⟨by simp [renumber], neighbourSide_relabel T σ t a, by simp [renumber]⟩

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {A : Type*}
  [AddCommGroup A] [IsAddTorsionFree A] {ξ : Shift G P A}

/-- **An even renumbering with other base lifts links.** -/
theorem isIndexLinked_renumber (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
    (hT : T.IsTorusCusped) (hE : T.IsOneEfficient) (hinj : ∀ t, Injective (D.vertex t))
    (hD : D.IsFaithful ξ) (hσ : ∀ t, Perm.sign (σ t) = 1) :
    IsIndexLinked ξ D (D.renumber σ k) :=
  isIndexLinked_relabelling (R :=
      { tet := Equiv.refl _
        num := σ
        sign := hσ
        neighbour := fun t a => neighbourSide_relabel T σ t a
        gluing := fun t a => gluingPerm_relabel T σ t a })
    (k := k) hM hfree hT (hT.relabel hσ) hE (hT.isOneEfficient_relabel hE hσ)
    (fun t _ _ e => (σ t).symm.injective (hinj t (smul_left_cancel _ e)))
    ⟨fun t a => (D.renumber_spec σ k t a).1, fun t b => (D.renumber_spec σ k t b).2.2⟩ hD

end SpineCalculus.Development

end
