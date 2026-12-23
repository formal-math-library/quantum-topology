/-
Charges passing along renamings of decorated complexes.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Passes
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Renaming
import Canon.RelativeModular.Spherical.StateSum.Proofs.Steps.NumberedCells

/-!
# Charges along renamings

Charges pass along a renaming between decorated complexes with corresponding squared brackets.
In particular the complexes of one H-triangulation for two positive numberings pass charges to
each other.

## Main results

* `SpineCalculus.TetComplex.Renaming.passes`: along a renaming.
* `SpineCalculus.passes_of_numberings`: between two numberings.
-/

noncomputable section

open TuraevViro
open Equiv (Perm)
open scoped Manifold

namespace SpineCalculus

open Dilogarithm

namespace TetComplex.Renaming

variable {K K' : TetComplex} (R : Renaming K K') {N : ℕ} [NeZero N] {D : K.Decoration}
  {D' : K'.Decoration}

/-- Carried full decorations are full. -/
theorem isFull_decoration (hD : D.IsFull) : (R.decoration D).IsFull := fun e => by
  obtain ⟨e, rfl⟩ := R.edge.surjective e
  rw [R.sqBracket_decoration]
  exact hD e

/-- Charges pass along a renaming that carries the squared brackets. -/
theorem passes (hN : Odd N) (hD : D.IsFull)
    (h : ∀ e, D'.sqBracket (R.edge e) = D.sqBracket e) : D.Passes N D' := by
  intro ℓ ℓ' hℓ hℓ' c hc
  let rk : K.Vertex ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let rk' : K'.Vertex ↪ ℕ := R.vertex.symm.toEmbedding.trans rk
  have hr : D'.edgeRoot N = (R.decoration D).edgeRoot N := funext fun e => by
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    rw [Decoration.edgeRoot, Decoration.edgeRoot, h, R.sqBracket_decoration]
  refine ⟨R.charge c, R.isChargeMod_charge hc, ?_, fun V hV => ?_⟩
  rotate_left
  · obtain ⟨hV', hsum⟩ := R.liftedSum_eq N (rk := rk) (rk' := rk') (fun v => by simp [rk']) h hV c
    refine ⟨_, hV', (hV'.rootEq_liftedSum_listing hN (fun e => ?_) (K'.isListing_rankOrder rk') hℓ'
      (R.isChargeMod_charge hc)).trans ?_⟩
    · obtain ⟨e, rfl⟩ := R.edge.surjective e
      exact h e ▸ hD e
    · rw [hsum]
      exact hV.rootEq_liftedSum_listing hN hD hℓ (K.isListing_rankOrder rk) hc
  have h' := phaseEq_cyclicSum_listing hN (K'.isListing_rankOrder rk') hℓ'
    (Decoration.isRootSystem_edgeRoot (N := N) (R.isFull_decoration hD)) (R.isChargeMod_charge hc)
  have heq := R.decoratedSum_eq N (rk := rk) (rk' := rk') (fun v => by simp [rk']) D c
  unfold Decoration.decoratedSum at heq ⊢
  rw [hr]
  rw [heq] at h'
  exact h'.trans (phaseEq_cyclicSum_listing hN hℓ (K.isListing_rankOrder rk)
    (Decoration.isRootSystem_edgeRoot hD) hc)

end TetComplex.Renaming

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L : Set M} {H : HTriangulation M L}
  {π π' : H.tri.Tet → Perm (Fin 4)}

/-- Decorations with equal squared brackets on the complexes of one H-triangulation for two
positive numberings pass charges to each other. -/
theorem passes_of_numberings {N : ℕ} [NeZero N] (hN : Odd N)
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H.tri.IsPositiveNumbering o π')
    {D : (toTetComplex H hπ).Decoration} {D' : (toTetComplex H hπ').Decoration} (hD : D.IsFull)
    (h : ∀ e : H.tri.Edge, D'.sqBracket e = D.sqBracket e) : D.Passes N D' := by
  have hs : ∀ t, Perm.sign (π' t) = Perm.sign ((1 : H.tri.Tet → Perm (Fin 4)) t) *
      Perm.sign (π t) := fun t => by
    have h := sign_symm_mul_of_isPositiveNumbering H.quasiRegular hπ hπ' t
    have key : ∀ x y : ℤˣ, x * y = 1 → y = x := by decide
    rw [map_mul, Perm.sign_symm] at h
    simp [key _ _ h]
  let R := renamingOfCarried (Equiv.refl M) (Equiv.refl H.tri.Tet) 1
    (fun t p p' hp => by
      obtain rfl : p' = p := Subtype.ext (funext hp)
      rfl) hπ hπ' hs
    fun t s s' hs' => by
      obtain rfl : s' = s := Subtype.ext (hs'.trans Finset.image_id)
      rfl
  refine R.passes hN hD fun e => ?_
  obtain ⟨t, a, b, hab, rfl⟩ := (toTetComplex H hπ).exists_edge_eq e
  rw [← R.edge_eq t a b hab, ← h]
  refine congrArg D'.sqBracket ?_
  simp [R, renamingOfCarried, Equiv.Perm.mul_def]

end SpineCalculus

end
