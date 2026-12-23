import Canon.TangleGeneral.Higher.Proofs.Birth.MovedStage

/-!
# Where deformations by isotopies start

An isotopy which moves nothing pulls a family with labels back into its own boxes as itself.  So
deformations by isotopies start at the identity.

## Main results

* `TangleGeneral.Generation.AmbientMove.moveLabelled_eq_self`: it is pulled back as itself.
-/

open Set HigherBord HigherTangle
open TangleGeneral.Generation (AmbientMove)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

variable {k n l : ℕ} (φ : AmbientMove 0 (k + n) l) {V X : Type} [TopologicalSpace V]
  [TopologicalSpace X] {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ}

/-- **An isotopy which moves nothing pulls a family back into its own boxes as itself.** -/
theorem moveLabelled_eq_self (h : ∀ s t v, φ.toFun s t v = v)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (J : ∀ i, IntSimplex (K i) l) (hI : J = ρ.I)
    (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
    (hcut : φ.IsCutInto ρ.toPBordSimplex J) (α : Higher.TwistAction k n V) :
    φ.moveLabelled ρ J hJ hcut (φ.followValue α) = ρ := by
  subst hI
  have hpull : ∀ x : Total 0 (k + n) l, φ.pullback x = x := fun x ↦ by simp [pullback, h]
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) fun q hq _ ↦ ?_
  · show φ.pullback x ∈ ρ.M ∧ x.2 ∈ boxFamily ρ.I ↔ x ∈ ρ.M
    rw [hpull]
    exact ⟨And.left, fun hx ↦ ⟨hx, ρ.subset_box x hx⟩⟩
  · exact (φ.label_moveLabelled_of_forall_eq h ρ ρ.I hJ hcut α ⟨q, hq⟩).trans
      (ρ.label_congr (Prod.ext (h _ _ _) rfl))

end TangleGeneral.Generation.AmbientMove
