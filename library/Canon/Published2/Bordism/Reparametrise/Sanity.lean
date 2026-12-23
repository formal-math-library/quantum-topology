/-
Tests of the reparametrisation of the ends of a bordism.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Monoidal
import Canon.Bordism.PositivePoint
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.Bordism.TwoDim
import Canon.Published2.Bordism.Cylinder
import Canon.Published2.Bordism.Reparametrise

/-!
# Tests of `Canon.Published2.Bordism.Reparametrise`

Reparametrising an end composes its inclusion with the diffeomorphism and leaves the other end
alone.  In the bordism category it is the composition with the mapping cylinder of the
diffeomorphism.  The identity changes nothing and composites act one after the other.  The exchange
of two points changes the cylinder over them.
-/

namespace Published2.BordismReparametriseSanity

open CategoryTheory
open scoped Manifold ContDiff
open BordismB Published2.Bordism

variable {m : ℕ} {M M' M'' N N' N'' : ClosedOrientedManifold m}

/-- The reparametrisations are the relabellings of the library. -/
theorem reparam_eq (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) :
    reparamIn W f hf = W.relabelIn f hf ∧ reparamOut W g hg = W.relabelOut g hg :=
  ⟨rfl, rfl⟩

/-- Reparametrising the incoming end composes its inclusion with the diffeomorphism and leaves the
outgoing end alone. -/
theorem ends_reparamIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) (x : M'.carrier) (y : N.carrier) :
    (reparamIn W f hf).inEnd x = W.inEnd (f x) ∧ (reparamIn W f hf).outEnd y = W.outEnd y :=
  ⟨rfl, rfl⟩

/-- Reparametrising the outgoing end composes its inclusion with the inverse of the diffeomorphism
and leaves the incoming end alone. -/
theorem ends_reparamOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) (x : M.carrier) (y : N.carrier) :
    (reparamOut W g hg).inEnd x = W.inEnd x ∧ (reparamOut W g hg).outEnd (g y) = W.outEnd y :=
  ⟨rfl, congrArg W.outEnd (g.symm_apply_apply y)⟩

/-- Reparametrising the incoming end is composing with the mapping cylinder of the
diffeomorphism. -/
theorem mk_reparamIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) :
    Hom.mk (reparamIn W f hf) = (Hom.mk (mappingCylinder f hf)).comp (Hom.mk W) :=
  (Hom.mk_ofDiffeo_comp_mk f hf W).symm

/-- Reparametrising the outgoing end is composing with the mapping cylinder of the
diffeomorphism. -/
theorem mk_reparamOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) :
    Hom.mk (reparamOut W g hg) = (Hom.mk W).comp (Hom.mk (mappingCylinder g hg)) :=
  (Hom.mk_comp_mk_ofDiffeo g hg W).symm

/-- The mapping cylinder of a diffeomorphism is the cylinder with its outgoing end
reparametrised. -/
theorem reparamOut_cylinder (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hg : M.orientation.Preserves N.orientation g) :
    reparamOut (Published2.Bordism.cylinder M) g hg = mappingCylinder g hg :=
  rfl

/-- The identity diffeomorphisms of the ends of the disc change nothing. -/
theorem mk_reparam_refl_disc :
    Hom.mk (reparamIn disc (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)) =
        Hom.mk disc ∧
      Hom.mk (reparamOut disc (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)) =
        Hom.mk disc :=
  ⟨rfl, rfl⟩

/-- Two reparametrisations of the incoming end are one by the composite. -/
theorem reparamIn_reparamIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (f' : M''.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier)
    (hf' : M''.orientation.Preserves M'.orientation f')
    (h : M''.orientation.Preserves M.orientation (f'.trans f)) :
    reparamIn (reparamIn W f hf) f' hf' = reparamIn W (f'.trans f) h :=
  rfl

/-- Two reparametrisations of the outgoing end are one by the composite. -/
theorem reparamOut_reparamOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g)
    (g' : N'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N''.carrier)
    (hg' : N'.orientation.Preserves N''.orientation g')
    (h : N.orientation.Preserves N''.orientation (g.trans g')) :
    reparamOut (reparamOut W g hg) g' hg' = reparamOut W (g.trans g') h :=
  rfl

/-- The cylinder over two points with its outgoing end reparametrised by the exchange of the points
is not the cylinder: it joins different points. -/
theorem mk_reparamOut_sumComm_ne :
    Hom.mk (reparamOut (Published2.Bordism.cylinder (point.sum point))
      (ClosedOrientedManifold.sumComm point point)
      (ClosedOrientedManifold.preserves_sumComm point point)) ≠ 𝟙 (point.sum point) := by
  have : Nonempty point.carrier := ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩
  exact Hom.ofDiffeo_sumComm_ne_id point

end Published2.BordismReparametriseSanity
