/-
Developments with renamed vertices.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Chain

/-!
# Developments with renamed vertices

An equivariant map of the vertices carries developments along and shifts back, and the holonomy
stays. Linking and faithfulness depend on the holonomy alone.

## Main definitions

* `SpineCalculus.Development.mapVertex`, `SpineCalculus.Shift.comap`

## Main results

* `SpineCalculus.Development.holonomy_mapVertex`
* `SpineCalculus.IsIndexLinked.congr`
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T T₁ : GluedTetrahedra M} {G P P' A : Type*} [Group G]
  [MulAction G P] [MulAction G P'] [AddCommGroup A] (f : P → P')
  (hf : ∀ (g : G) p, f (g • p) = g • f p)

/-- The development with the vertices renamed by an equivariant map. -/
def Development.mapVertex (D : Development T G P) : Development T G P' where
  vertex t a := f (D.vertex t a)
  deck := D.deck
  deck_neighbour := D.deck_neighbour
  vertex_neighbour t b a ha := by rw [← hf, D.vertex_neighbour t b a ha]

/-- A shift read at the images of the points. -/
def Shift.comap (ξ : Shift G P' A) : Shift G P A where
  shift g p := ξ.shift g (f p)
  shift_mul g g' p := by rw [hf, ξ.shift_mul]

/-- **Renaming the vertices keeps the holonomy.** -/
theorem Development.holonomy_mapVertex (D : Development T G P) (ξ : Shift G P' A) :
    (D.mapVertex f hf).holonomy ξ = D.holonomy (ξ.comap f hf) :=
  AddMonoidHom.ext fun _ => rfl

variable {ξ : Shift G P A} {ξ' : Shift G P' A} {D : Development T G P} {D' : Development T G P'}

/-- Faithfulness depends on the holonomy alone. -/
theorem Development.IsFaithful.congr (h : D.IsFaithful ξ)
    (e : D.holonomy ξ = D'.holonomy ξ') : D'.IsFaithful ξ' :=
  fun φ => e ▸ h φ

/-- Linking depends on the holonomies alone. -/
theorem IsIndexLinked.congr {D₁ : Development T₁ G P} {D₁' : Development T₁ G P'}
    (h : IsIndexLinked ξ D D₁) (e : D.holonomy ξ = D'.holonomy ξ')
    (e₁ : D₁.holonomy ξ = D₁'.holonomy ξ') : IsIndexLinked ξ' D' D₁' := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [e, e₁] at h2 h3
  exact ⟨h1, h2, h3⟩

end SpineCalculus

end
