import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId

/-!
# Changing the Lagrangian of a decorated surface

The Lagrangian of a surface enters cobordisms into it only through the weights of composites. So
a cobordism is also one into the surface with another Lagrangian and any weight, and a composite
stays one once the weights match.

## Main definitions

* `Canon.DecoratedSurface.withLagrangian`, `Canon.DecoratedCobordism.retypeOut`.

## Main results

* `Canon.DecoratedCobordism.IsComposite.exists_retypeOut`
* `Canon.DecoratedCobordism.IsComposite.retypeOut_of_pushLagrangian_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

/-- The decorated surface with another Lagrangian. -/
@[reducible]
def DecoratedSurface.withLagrangian (S : DecoratedSurface r)
    (L : Submodule ℝ (RealFirstCohomology S.surface.carrier))
    (hL : IsLagrangian S.surface.cupForm L) : DecoratedSurface r :=
  { S with lagrangian := L, isLagrangian := hL }

namespace DecoratedCobordism

variable {R S T U : DecoratedSurface r} (L : Submodule ℝ (RealFirstCohomology T.surface.carrier))
  (hL : IsLagrangian T.surface.cupForm L)

/-- The cobordism with another weight. -/
@[reducible]
def withWeight (M : DecoratedCobordism S T) (a : ℤ) : DecoratedCobordism S T :=
  { M with weight := a }

/-- A cobordism as one into the surface with another Lagrangian, of weight `a`. -/
@[reducible]
def retypeOut (M : DecoratedCobordism S T) (a : ℤ) :
    DecoratedCobordism S (T.withLagrangian L hL) where
  bordism := M.bordism
  weight := a
  graph := M.graph
  endEquiv := M.endEquiv
  isMarkedEnd := M.isMarkedEnd
  image_inter_boundary := M.image_inter_boundary
  omega := M.omega
  omega_inFace := M.omega_inFace
  omega_outFace := M.omega_outFace
  omega_meridian := M.omega_meridian
  admissible := M.admissible

variable {L hL}

/-- Diffeomorphic cobordisms stay so with another weight. -/
theorem IsDiffeomorphic.withWeight {M N : DecoratedCobordism S T} (h : M.IsDiffeomorphic N)
    (a : ℤ) : (M.withWeight a).IsDiffeomorphic (N.withWeight a) := by
  obtain ⟨-, φ, h⟩ := h
  exact ⟨rfl, φ, h⟩

/-- Diffeomorphic cobordisms stay so when retyped. -/
theorem IsDiffeomorphic.retypeOut {M N : DecoratedCobordism S T} (h : M.IsDiffeomorphic N)
    (a : ℤ) : (M.retypeOut L hL a).IsDiffeomorphic (N.retypeOut L hL a) := by
  obtain ⟨-, φ, h⟩ := h
  exact ⟨rfl, φ, h⟩

variable {M : DecoratedCobordism R S} {N : DecoratedCobordism S T} {K : DecoratedCobordism R T}

/-- A composite stays one when the last surface gets another Lagrangian, for some weight of the
first factor. -/
theorem IsComposite.exists_retypeOut (h : IsComposite M N K) (b c : ℤ) :
    ∃ a, IsComposite (M.withWeight a) (N.retypeOut L hL b) (K.retypeOut L hL c) := by
  obtain ⟨N₁, N₂, K₁, h₁, h₂, h₃, -, hg⟩ := h
  refine ⟨c - b + maslovIndex S.surface.cupForm (N₁.bordism.pushLagrangian R.lagrangian)
    S.lagrangian (N₂.bordism.pullLagrangian L), _, _, _, h₁.withWeight _, h₂.retypeOut b,
    h₃.retypeOut c, ?_, hg⟩
  show c = _
  ring

/-- If the first factor pushes the Lagrangian to that of the middle surface, the last surface may
get another Lagrangian while the weights add up. -/
theorem IsComposite.retypeOut_of_pushLagrangian_eq (h : IsComposite M N K)
    (hM : M.bordism.pushLagrangian R.lagrangian = S.lagrangian) (b : ℤ) :
    IsComposite M (N.retypeOut L hL b) (K.retypeOut L hL (M.weight + b)) := by
  obtain ⟨N₁, N₂, K₁, h₁, h₂, h₃, -, hg⟩ := h
  refine ⟨N₁, _, _, h₁, h₂.retypeOut b, h₃.retypeOut _, ?_, hg⟩
  obtain ⟨hw, φ, -, hin, hout, -⟩ := h₁
  show M.weight + b = N₁.weight + b - _
  rw [← Bordism.pushLagrangian_eq_of_homeomorph φ.toHomeomorph hin hout R.lagrangian, hM,
    maslovIndex_self (ClosedOrientedManifold.cupForm_isAlt _), sub_zero, hw]

end DecoratedCobordism

end Canon

end
