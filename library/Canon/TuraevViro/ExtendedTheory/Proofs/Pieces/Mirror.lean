/-
Pieces read with their ends exchanged.
-/
import Canon.Bordism.Reverse
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport

/-!
# Pieces with exchanged ends

A diffeomorphism which preserves orientation and carries the outgoing end of one surface to the
incoming end of another and the incoming end to the outgoing one carries a piece to a piece with
exchanged ends: its surface closed by discs is relabelled, the letters of the two ends exchanged.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.exists_exchanged`: the piece.
-/

open Set Function BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

variable {M N M' N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A' : MarkedCurve M'} {B' : MarkedCurve N'} {f : BordismB M N} {f' : BordismB M' N'}

/-- The triangulation with full ends of the reversed surface. -/
def swapEnds (P : Piece A B f) :
    FullEndsTriangulation f.reverse B.triangulation A.triangulation where
  T := P.T
  isOfClass := P.isOfClass
  ι₀ := P.ι₁
  ι₁ := P.ι₀
  strictMono₀ := P.strictMono₁
  strictMono₁ := P.strictMono₀
  mem_iff₀ := P.mem_iff₁
  mem_iff₁ := P.mem_iff₀
  ne a b := (P.ne b a).symm
  notMem a b hab := P.notMem b a (Finset.pair_comm (P.ι₁ a) (P.ι₀ b) ▸ hab)
  apply₀ := P.apply₁
  apply₁ := P.apply₀

/-- **The piece with exchanged ends.** -/
theorem exists_exchanged (P : Piece A B f)
    (h : f.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ f'.carrier) (ho : f.orientation.Preserves f'.orientation h)
    {φ₀ : M'.carrier → N.carrier} {φ₁ : N'.carrier → M.carrier}
    (c₀ : MarkedCurve.Correspondence A' B φ₀) (c₁ : MarkedCurve.Correspondence B' A φ₁)
    (hin : ∀ x, h (f.outEnd (φ₀ x)) = f'.inEnd x) (hout : ∀ x, h (f.inEnd (φ₁ x)) = f'.outEnd x) :
    ∃ (P' : Piece A' B' f')
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices),
      IsRelabelling P.surface.closure P'.surface.closure τ
        ((Equiv.sumComm B.Letter A.Letter).trans (c₁.letters.sumCongr c₀.letters).symm) := by
  classical
  let F₀ := P.swapEnds
  let pos : Fin P.T.numVertices → ℕ :=
    extend (fun x => P.ι₀ (c₁.ends.e x)) (fun x => (x : ℕ))
      (extend (fun u => P.ι₁ (c₀.ends.e u))
        (fun u => B'.triangulation.numVertices + (u : ℕ)) fun _ => 0)
  have hj₁ : Injective fun x => P.ι₀ (c₁.ends.e x) :=
    P.strictMono₀.injective.comp c₁.ends.e.injective
  have hj₀ : Injective fun u => P.ι₁ (c₀.ends.e u) :=
    P.strictMono₁.injective.comp c₀.ends.e.injective
  have hpos₁ : ∀ x, pos (P.ι₀ (c₁.ends.e x)) = (x : ℕ) := fun x => hj₁.extend_apply _ _ x
  have hpos₀ : ∀ u, pos (P.ι₁ (c₀.ends.e u)) = B'.triangulation.numVertices + (u : ℕ) :=
    fun u => (extend_apply' _ _ _ fun ⟨x, hx⟩ => P.ne _ _ hx).trans (hj₀.extend_apply _ _ u)
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun x => toLex (pos x, x))
    fun a b hab => (Prod.ext_iff.1 (toLex.injective hab)).2
  have hlt : ∀ a b, pos a < pos b → σ a < σ b := fun a b hab =>
    hσ a b (Prod.Lex.lt_iff.2 (Or.inl hab))
  let F : FullEndsTriangulation f' A'.triangulation B'.triangulation :=
    F₀.transport h c₀.ends c₁.ends hin hout σ
      (fun a b hab => hlt _ _ (by
        show pos (P.ι₁ _) < pos (P.ι₁ _)
        rw [hpos₀, hpos₀]
        exact Nat.add_lt_add_left hab _))
      (fun a b hab => hlt _ _ (by
        show pos (P.ι₀ _) < pos (P.ι₀ _)
        rw [hpos₁, hpos₁]
        exact hab))
  let P' : Piece A' B' f' := ⟨F, fun u x => hlt _ _ (by
    show pos (P.ι₀ _) < pos (P.ι₁ _)
    rw [hpos₀, hpos₁]
    omega)⟩
  obtain ⟨S, hS, hST⟩ : ∃ S, S = P.surface ∧ S.triangulation = P.T :=
    ⟨_, rfl, P.surface_triangulation⟩
  rw [← hS]
  obtain ⟨K, sm, mk, hmk, D⟩ := S
  dsimp only at hST
  subst hST
  let T₀ : SurfaceTriangulation false f.bendIn (B.sum A.reverse).point := ⟨P.T, sm, mk, hmk, D⟩
  obtain ⟨τ, hτ, -⟩ := exists_isRelabelling_of_reindex T₀ P'.surface h ho (n := P.T.numVertices) σ
    ((Equiv.sumComm B.Letter A.Letter).trans (c₁.letters.sumCongr c₀.letters).symm)
    P'.surface_triangulation fun a => by
      rcases a with a | a
      · obtain ⟨j, rfl⟩ := c₀.letters.surjective a
        have hb : φ₀ (A'.point j) = B.point (c₀.letters j) :=
          eq_of_endIso c₀.ends (A'.simplex_mark j)
            ((congrArg (fun v => B.triangulation.simplex {v}) (c₀.mark_eq j)).symm.trans
              (B.simplex_mark _))
        show h (f.outCollar (⟨0, le_rfl⟩, B.point (c₀.letters j))) =
          f'.inCollar (⟨0, le_rfl⟩, A'.point (c₀.letters.symm (c₀.letters j)))
        rw [Equiv.symm_apply_apply, ← hb,
          ← halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
        exact hin _
      · obtain ⟨j, rfl⟩ := c₁.letters.surjective a
        have hb : φ₁ (B'.point j) = A.point (c₁.letters j) :=
          eq_of_endIso c₁.ends (B'.simplex_mark j)
            ((congrArg (fun v => A.triangulation.simplex {v}) (c₁.mark_eq j)).symm.trans
              (A.simplex_mark _))
        show h (f.inCollar (⟨0, le_rfl⟩, A.point (c₁.letters j))) =
          f'.outCollar (⟨0, le_rfl⟩, B'.point (c₁.letters.symm (c₁.letters j)))
        rw [Equiv.symm_apply_apply, ← hb,
          ← halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
        exact hout _
  exact ⟨P', τ, hτ⟩

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
