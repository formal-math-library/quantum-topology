/-
A piece with regrouped legs and the same numbering.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedDirections
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport

/-!
# Regrouped legs without renumbering

The vertices of three summands stand in the same order in both groupings.  So a piece keeps its
numbering when its legs are regrouped, and steps of paths keep their directions, also at the ends
on the circles.

## Main results

* `Piece.exists_regroupedLegs_strictMono`: **the regrouped piece.**
-/

open Set Function BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open Oriented Oriented.CobBicat
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- The regrouping keeps the order of all vertices. -/
theorem strictMono_sumAssoc {L M N : BordismB.ClosedOrientedManifold 1} (A : MarkedCurve L)
    (B : MarkedCurve M) (E : MarkedCurve N) :
    StrictMono (MarkedCurve.Correspondence.sumAssoc A B E).ends.e := by
  dsimp only [MarkedCurve.sum, MarkedCurve.Correspondence.sumAssoc]
  intro u w h
  rcases exists_inlV_or_inrV u with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases exists_inlV_or_inrV w with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rcases exists_inlV_or_inrV i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases exists_inlV_or_inrV j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · erw [EndIso.sumAssoc_e_inlV_inlV, EndIso.sumAssoc_e_inlV_inlV]
      exact strictMono_inlV (strictMono_inlV.lt_iff_lt.1 (strictMono_inlV.lt_iff_lt.1 h))
    · erw [EndIso.sumAssoc_e_inlV_inlV, EndIso.sumAssoc_e_inlV_inrV]
      exact inlV_lt_inrV _ _
    · exact absurd (strictMono_inlV.lt_iff_lt.1 h) (inlV_lt_inrV j i).asymm
    · erw [EndIso.sumAssoc_e_inlV_inrV, EndIso.sumAssoc_e_inlV_inrV]
      exact strictMono_inrV
        (strictMono_inlV (strictMono_inrV.lt_iff_lt.1 (strictMono_inlV.lt_iff_lt.1 h)))
  · rcases exists_inlV_or_inrV i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · erw [EndIso.sumAssoc_e_inlV_inlV, EndIso.sumAssoc_e_inrV]
      exact inlV_lt_inrV _ _
    · erw [EndIso.sumAssoc_e_inlV_inrV, EndIso.sumAssoc_e_inrV]
      exact strictMono_inrV (inlV_lt_inrV _ _)
  · exact absurd h (inlV_lt_inrV j i).asymm
  · erw [EndIso.sumAssoc_e_inrV, EndIso.sumAssoc_e_inrV]
    exact strictMono_inrV (strictMono_inrV (strictMono_inrV.lt_iff_lt.1 h))

/-- **A piece with regrouped legs and the same numbering.** -/
theorem Piece.exists_regroupedLegs_strictMono {A : MarkedCurve circle} {B : MarkedCurve circle}
    {W : BordismB (circle.sum (circle.sum circle)) circle} (P : Piece (A.sum (A.sum A)) B W) :
    ∃ (Q : Piece ((A.sum A).sum A) B
        (W.readIn (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))))
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices),
      StrictMono τ ∧
      IsRelabelling P.surface.closure Q.surface.closure τ
        ((Equiv.refl B.Letter).sumCongr (Equiv.sumAssoc A.Letter A.Letter A.Letter).symm) ∧
      (∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces) ∧
      ∀ (y : P.surface.triangulation.complex.stdRealization)
        (y' : Q.surface.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
        Q.surface.triangulation.toHomeomorph y' = P.surface.triangulation.toHomeomorph y := by
  classical
  let f' := W.readIn (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))
  obtain ⟨S, hS, hST⟩ : ∃ S, S = P.surface ∧ S.triangulation = P.T :=
    ⟨_, rfl, P.surface_triangulation⟩
  rw [← hS]
  obtain ⟨K, sm, mk, hmk, D⟩ := S
  dsimp only at hST
  subst hST
  let c₀ := MarkedCurve.Correspondence.sumAssoc A A A
  let c₁ := MarkedCurve.Correspondence.refl B
  let F := P.transport (W' := f') (Diffeomorph.refl _ W.carrier _) c₀.ends c₁.ends
    (fun x => rfl) (fun x => rfl) (Equiv.refl _)
    (fun a b hab => P.strictMono₀ (strictMono_sumAssoc A A A hab))
    (fun a b hab => P.strictMono₁ hab)
  let Q : Piece ((A.sum A).sum A) B f' := ⟨F, fun u x => P.out_lt_in _ _⟩
  let T₀ : SurfaceTriangulation false W.bendIn (B.sum (A.sum (A.sum A)).reverse).point :=
    ⟨P.T, sm, mk, hmk, D⟩
  obtain ⟨τ, hτ, hfaces, hpt⟩ := exists_isRelabelling_of_reindex T₀ Q.surface
    (Diffeomorph.refl _ W.carrier _) (Manifold.Orientation.Preserves.id _)
    (n := P.T.numVertices) (Equiv.refl _)
    ((Equiv.refl B.Letter).sumCongr (Equiv.sumAssoc A.Letter A.Letter A.Letter).symm)
    Q.surface_triangulation fun a => by
      rcases a with a | a | a | a <;> rfl
  refine ⟨Q, τ, ?_, hτ, hfaces, hpt⟩
  -- the two numberings have the same point at every number
  let u' : Fin P.T.numVertices → Fin Q.surface.triangulation.numVertices :=
    Fin.cast (congrArg TriangulationB.numVertices Q.surface_triangulation).symm
  have hmem : ∀ {Z : Type} [TopologicalSpace Z] (T : TriangulationB Z) (x : Fin T.numVertices),
      (Pi.single x 1 : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization := fun T x =>
    closedFace_subset_realization _ (T.singleton_mem x)
      ⟨single_mem_stdSimplex ℝ x, fun u hu => by simp_all⟩
  have hτ' : ∀ u, τ u = u' u := fun u => by
    have e₁ := hpt ⟨_, hmem P.T u⟩ ⟨_, hmem _ (τ u)⟩ fun x => by
      simp [Pi.single_apply, τ.injective.eq_iff]
    have e₂ : Q.surface.triangulation.toHomeomorph ⟨_, hmem _ (u' u)⟩ =
        P.T.toHomeomorph ⟨_, hmem P.T u⟩ := by
      have key : ∀ (T : TriangulationB W.carrier)
          (hT : T = (reindex P.T (Equiv.refl _)).mapHomeomorph (Homeomorph.refl _)),
          T.toHomeomorph ⟨_, hmem T (Fin.cast (congrArg TriangulationB.numVertices hT).symm u)⟩ =
            P.T.toHomeomorph ⟨_, hmem P.T u⟩ := by
        rintro _ rfl
        exact reindex_apply P.T (Equiv.refl _) _ _ fun v => rfl
      exact key _ Q.surface_triangulation
    by_contra hne
    have e := congrArg Subtype.val
      (Q.surface.triangulation.toHomeomorph.injective (e₁.trans e₂.symm))
    simpa [Ne.symm hne] using congrFun e (u' u)
  exact fun a b hab => by rw [hτ', hτ']; exact hab

end ShortProofs.TuraevViroExtended.Pieces

end
