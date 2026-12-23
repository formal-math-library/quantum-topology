/-
Tests of another parametrisation of the outgoing boundary.
-/
import Canon.Published2.UnorientedBordism.Reparametrise
import Canon.Bordism.Unoriented.Ends
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.Unoriented.Category
import Canon.Lemmas.Bordism.Unoriented.Relabel
import Canon.Published2.Bordism.Reparametrise

/-!
# Tests of another parametrisation of the outgoing boundary

* The manifold and the incoming boundary stay, and the point labelled by `y` becomes the one
  labelled by `g y`.
* The identity changes nothing, two parametrisations in turn are that by the composite, and the
  inverse undoes a parametrisation; equivalent bordisms stay equivalent.
* For the cylinder this is the bordism attached to the diffeomorphism, and in general the composite
  with that bordism.  It commutes with gluing another bordism in front.
* For oriented bordisms it is the change of parametrisation there, with the orientations forgotten.
* The exchange of two copies of a nonempty manifold at one end of the cylinder over them gives a
  bordism that is not equivalent to the cylinder.
-/

namespace Published2.UnorientedBordism

open scoped Manifold ContDiff
open Unoriented Unoriented.BordismB

variable {m : ℕ} {M N N' N'' P : ClosedManifold m}

/-- The point of the outgoing boundary that is labelled by `y` becomes the one labelled by `g y`,
and the incoming boundary keeps its labels. -/
theorem reparamOut_ends (W : Unoriented.BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (x : M.carrier) (y : N.carrier) :
    (reparamOut W g).outEnd (g y) = W.outEnd y ∧ (reparamOut W g).inEnd x = W.inEnd x :=
  ⟨congrArg (fun z => W.outCollar (Manifold.halfLineMk 0, z)) (g.symm_apply_apply y), rfl⟩

/-- The identity changes nothing. -/
theorem reparamOut_refl (W : Unoriented.BordismB M N) :
    reparamOut W (Diffeomorph.refl (𝓡 m) N.carrier ∞) = W :=
  rfl

/-- Two parametrisations in turn are that by the composite. -/
theorem reparamOut_reparamOut (W : Unoriented.BordismB M N)
    (f : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) (g : N'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N''.carrier) :
    reparamOut (reparamOut W f) g = reparamOut W (f.trans g) :=
  rfl

/-- The inverse undoes a parametrisation. -/
theorem reparamOut_symm (W : Unoriented.BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    reparamOut (reparamOut W g) g.symm = W :=
  W.relabelOut_relabelOut_symm g

/-- Equivalent bordisms stay equivalent. -/
theorem reparamOut_congr {W W' : Unoriented.BordismB M N} (h : W.Equiv W')
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) : (reparamOut W g).Equiv (reparamOut W' g) :=
  h.relabelOut g

/-- **Another parametrisation is the composite with the bordism of the diffeomorphism.** -/
theorem mk_reparamOut (W : Unoriented.BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    Hom.mk (reparamOut W g) = (Hom.mk W).comp (Hom.mk (ofDiffeo g)) :=
  (Hom.mk_comp_mk_ofDiffeo g W).symm

/-- The cylinder becomes the bordism attached to the diffeomorphism. -/
theorem reparamOut_cylinder (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    reparamOut (cylinder M) g = ofDiffeo g :=
  rfl

/-- A gluing keeps being one when the outgoing boundaries of the second piece and of the whole are
parametrised anew. -/
theorem isGluing_reparamOut {W₁ : Unoriented.BordismB M N} {W₂ : Unoriented.BordismB N P}
    {X : Unoriented.BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : W₁.IsGluing W₂ X j₁ j₂) {P' : ClosedManifold m}
    (g : P.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P'.carrier) :
    W₁.IsGluing (reparamOut W₂ g) (reparamOut X g) j₁ j₂ :=
  h.relabelOut g

/-- Forgetting the orientations of an oriented bordism commutes with the parametrisations. -/
theorem forget_reparamOut {S T T' : _root_.BordismB.ClosedOrientedManifold m}
    (W : _root_.BordismB S T) (g : T.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T'.carrier)
    (hg : T.orientation.Preserves T'.orientation g) :
    (Bordism.reparamOut W g hg).forget = reparamOut (N := T.forget) (N' := T'.forget) W.forget g :=
  rfl

/-- **The parametrisation matters**: when the cylinder over two copies of a nonempty manifold has
these two copies exchanged at its outgoing end, it is not equivalent to the cylinder. -/
theorem not_equiv_reparamOut_sumComm (M : ClosedManifold m) (x : M.carrier) :
    ¬ (cylinder (M.sum M)).Equiv (reparamOut (N' := M.sum M) (cylinder (M.sum M))
      (Diffeomorph.sumComm (𝓡 m) M.carrier ∞ M.carrier)) := by
  intro h
  have h' : (Sum.inl x : M.carrier ⊕ M.carrier) ∈ connectedComponent (Sum.inr x) :=
    apply_mem_connectedComponent_of_ofDiffeo_equiv
      (f := Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞)
      (g := Diffeomorph.sumComm (𝓡 m) M.carrier ∞ M.carrier) h (Sum.inl _)
  have hc : IsClopen (Set.range (Sum.inr : M.carrier → M.carrier ⊕ M.carrier)) :=
    isClopen_range_inr
  obtain ⟨y, hy⟩ := hc.connectedComponent_subset ⟨_, rfl⟩ h'
  exact Sum.inr_ne_inl hy

end Published2.UnorientedBordism
