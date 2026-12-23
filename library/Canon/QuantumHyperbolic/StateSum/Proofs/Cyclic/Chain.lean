/-
Charges along chains of H-moves.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Steps.Crushing
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Steps.Isotopy
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Steps.TwoThree
import Canon.Lemmas.SpineCalculus.QuasiRegular.Numberings

/-!
# Charges along chains of H-moves

Each isotopy and H-move passes charges for suitable vectors at the points. When the choice of
vectors and numbering on one H-triangulation does not matter, charges pass along chains of
H-moves for all vectors in general position.

## Main results

* `SpineCalculus.exists_isFullOn`: vectors in general position on an H-triangulation.
* `SpineCalculus.IsHStep.exists_passes`: one step.
* `SpineCalculus.passes_of_isHMoveConnected`: a chain.
-/

noncomputable section

open QuantumHyperbolic (corner edgePath)
open TuraevViro
open Equiv (Perm)
open scoped Manifold

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M]

/-- A path holonomy has vectors in general position on every H-triangulation. -/
theorem exists_isFullOn {L : Set M} (H : HTriangulation M L) (P : PathHolonomy M) :
    ∃ u : M → Fin 2 → ℂ, IsFullOn H P u := by
  obtain ⟨u, hu⟩ := P.exists_bracket_ne_zero
    (ι := H.tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2})
    (fun i => corner H.tri H.quasiRegular.1 i.1 i.2.1.1)
    (fun i => corner H.tri H.quasiRegular.1 i.1 i.2.1.2)
    (fun i => (cornerPoint_injective H.quasiRegular _).ne i.2.2)
    fun i => edgePath H.tri H.quasiRegular.1 i.1 i.2.1.1 i.2.1.2
  exact ⟨u, fun t a b hab => hu (t, ⟨(a, b), hab⟩)⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {L : Set M} {N : ℕ} [NeZero N] (P : PathHolonomy M)

/-- One step has vectors in general position on both sides that pass charges forward, for any
positive numberings. -/
theorem IsHStep.exists_passes (hN : Odd N) {X Y : Σ L' : Set M, HTriangulation M L'}
    (h : IsHStep L X Y) {π : X.2.tri.Tet → Perm (Fin 4)} {π' : Y.2.tri.Tet → Perm (Fin 4)}
    (hπ : X.2.tri.IsPositiveNumbering o π) (hπ' : Y.2.tri.IsPositiveNumbering o π') :
    ∃ u u', IsFullOn X.2 P u ∧ IsFullOn Y.2 P u' ∧
      (holonomyDecoration X.2 P u hπ).Passes N (holonomyDecoration Y.2 P u' hπ') := by
  rcases h.2 with hi | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩
  · obtain ⟨u', hu'⟩ := exists_isFullOn Y.2 P
    obtain ⟨u, hu, hp⟩ := hi.exists_passes_holonomy hN P hπ hπ' hu'
    exact ⟨u, u', hu, hu', hp⟩
  · obtain ⟨u, hu, hu', hp⟩ := m.exists_passes_holonomy (o := o) hN P
    exact ⟨u, u, hu, hu', (hp hπ hπ').1⟩
  · obtain ⟨u, hu, hu', hp⟩ := m.exists_passes_holonomy (o := o) hN P
    exact ⟨u, u, hu', hu, (hp hπ' hπ).2⟩
  · obtain ⟨u, u', hu, hu', hp, -⟩ := m.exists_passes P hN hπ hπ'
    exact ⟨u, u', hu, hu', hp⟩
  · obtain ⟨u, u', hu, hu', -, hp⟩ := m.exists_passes P hN hπ' hπ
    exact ⟨u', u, hu', hu, hp⟩
  · obtain ⟨u, u', hu, hu', hp, -⟩ := m.exists_passes P hN hπ hπ'
    exact ⟨u, u', hu, hu', hp⟩
  · obtain ⟨u, u', hu, hu', -, hp⟩ := m.exists_passes P hN hπ' hπ
    exact ⟨u', u, hu', hu, hp⟩

/-- **Charges along a chain of H-moves.** When on every H-triangulation charges pass between any
two positive numberings and vectors in general position, they pass along chains of H-moves. -/
theorem passes_of_isHMoveConnected (hN : Odd N)
    (hV : ∀ {L' : Set M} (H : HTriangulation M L') {π π' : H.tri.Tet → Perm (Fin 4)}
      (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H.tri.IsPositiveNumbering o π')
      {u u' : M → Fin 2 → ℂ}, IsFullOn H P u → IsFullOn H P u' →
        (holonomyDecoration H P u hπ).Passes N (holonomyDecoration H P u' hπ'))
    {L₁ L₂ : Set M} {H₁ : HTriangulation M L₁} {H₂ : HTriangulation M L₂}
    (h : IsHMoveConnected L H₁ H₂) {π₁ : H₁.tri.Tet → Perm (Fin 4)}
    (hπ₁ : H₁.tri.IsPositiveNumbering o π₁) {π₂ : H₂.tri.Tet → Perm (Fin 4)}
    (hπ₂ : H₂.tri.IsPositiveNumbering o π₂) {u₁ u₂ : M → Fin 2 → ℂ} (hu₁ : IsFullOn H₁ P u₁)
    (hu₂ : IsFullOn H₂ P u₂) :
    (holonomyDecoration H₁ P u₁ hπ₁).Passes N (holonomyDecoration H₂ P u₂ hπ₂) := by
  suffices key : ∀ Z : Σ L' : Set M, HTriangulation M L',
      Relation.ReflTransGen (IsHStep L) ⟨L₁, H₁⟩ Z →
        ∀ {π : Z.2.tri.Tet → Perm (Fin 4)} (hπ : Z.2.tri.IsPositiveNumbering o π)
          (u : M → Fin 2 → ℂ), IsFullOn Z.2 P u →
          (holonomyDecoration H₁ P u₁ hπ₁).Passes N (holonomyDecoration Z.2 P u hπ) from
    key ⟨L₂, H₂⟩ h.2 hπ₂ u₂ hu₂
  intro Z hZ
  induction hZ with
  | refl => exact fun hπ u hu => hV H₁ hπ₁ hπ hu₁ hu
  | @tail U Z _ hUZ ih =>
    intro π hπ u hu
    obtain ⟨πU, hπU⟩ := exists_isPositiveNumbering (o := o) U.2.quasiRegular
    obtain ⟨v, v', hv, hv', hp⟩ := IsHStep.exists_passes P hN hUZ hπU hπ
    exact ((ih hπU v hv).trans hp).trans (hV Z.2 hπ hπ hv' hu)

end SpineCalculus

end
