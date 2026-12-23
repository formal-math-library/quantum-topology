/-
The two groupings of three pieces joined along two common curves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentDiffeo
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.PrismAssoc
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Surface
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport

/-!
# Associativity of pieces joined along curves

Three pieces joined by prisms over two curves, in the two groupings, have one triangulation moved
along any isomorphism of the composites that respects the three pieces and the two prisms; the
surfaces closed by discs are relabelled by the correspondence of the vertices.

## Main results

* `Piece.IsPrismPiece.exists_assoc`: the correspondence of the vertices.
-/

open Set Function BordismB DefectTQFT TuraevViro
open TuraevViro.Surfaces
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

variable {L₀ L₁ L₂ L₃ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L₀}
  {B : MarkedCurve L₁} {E : MarkedCurve L₂} {F : MarkedCurve L₃}
  {f : BordismB L₀ L₁} {g : BordismB L₁ L₂} {h : BordismB L₂ L₃} {fg : BordismB L₀ L₂}
  {gh : BordismB L₁ L₃} {k₁ k₂ : BordismB L₀ L₃}
  {P : Piece A B f} {Q : Piece B E g} {S : Piece E F h} {R₁₂ : Piece A E fg}
  {R₂₃ : Piece B F gh} {R₁ : Piece A F k₁} {R₂ : Piece A F k₂}
  {jP : f.carrier → fg.carrier} {jQ : g.carrier → fg.carrier}
  {jT : PrismSpace 1 L₁.carrier → fg.carrier}
  {gA : Fin P.T.numVertices → Fin R₁₂.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R₁₂.T.numVertices}
  {lQ : g.carrier → gh.carrier} {lS : h.carrier → gh.carrier}
  {lT : PrismSpace 1 L₂.carrier → gh.carrier}
  {hA : Fin Q.T.numVertices → Fin R₂₃.T.numVertices}
  {hR : Fin S.T.numVertices → Fin R₂₃.T.numVertices}
  {JP : fg.carrier → k₁.carrier} {JS : h.carrier → k₁.carrier}
  {JT : PrismSpace 1 L₂.carrier → k₁.carrier}
  {GA : Fin R₁₂.T.numVertices → Fin R₁.T.numVertices}
  {GR : Fin S.T.numVertices → Fin R₁.T.numVertices}
  {KP : f.carrier → k₂.carrier} {KQ : gh.carrier → k₂.carrier}
  {KT : PrismSpace 1 L₁.carrier → k₂.carrier}
  {HA : Fin P.T.numVertices → Fin R₂.T.numVertices}
  {HR : Fin R₂₃.T.numVertices → Fin R₂.T.numVertices}

/-- **The two nested configurations are one triangulation**, moved along the isomorphism. -/
theorem exists_assoc (h₁₂ : IsPrismPiece R₁₂ P Q jP jQ jT gA gR)
    (h₂₃ : IsPrismPiece R₂₃ Q S lQ lS lT hA hR) (h₁ : IsPrismPiece R₁ R₁₂ S JP JS JT GA GR)
    (h₂ : IsPrismPiece R₂ P R₂₃ KP KQ KT HA HR) (Φ : CollarDiffeo k₁ k₂)
    (hP : ∀ x, Φ (JP (jP x)) = KP x) (hQ : ∀ x, Φ (JP (jQ x)) = KQ (lQ x))
    (hS : ∀ x, Φ (JS x) = KQ (lS x)) (hT : ∀ x, Φ (JP (jT x)) = KT x)
    (hT' : ∀ x, Φ (JT x) = KQ (lT x)) :
    ∃ τ : Fin R₁.surface.triangulation.numVertices ≃ Fin R₂.surface.triangulation.numVertices,
      StrictMono τ ∧
      (∀ x, τ (R₁₂.surfaceMap R₁ GA (P.surfaceMap R₁₂ gA x)) = P.surfaceMap R₂ HA x) ∧
      (∀ x, τ (R₁₂.surfaceMap R₁ GA (Q.surfaceMap R₁₂ gR x)) =
        R₂₃.surfaceMap R₂ HR (Q.surfaceMap R₂₃ hA x)) ∧
      (∀ x, τ (S.surfaceMap R₁ GR x) = R₂₃.surfaceMap R₂ HR (S.surfaceMap R₂₃ hR x)) ∧
      IsRelabelling R₁.surface.closure R₂.surface.closure τ (Equiv.refl _) ∧
      (∀ s, s.image τ ∈ R₂.surface.triangulation.faces ↔ s ∈ R₁.surface.triangulation.faces) ∧
      ∀ (y : R₁.surface.triangulation.complex.stdRealization)
        (y' : R₂.surface.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin R₂.surface.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin R₁.surface.triangulation.numVertices → ℝ) u) →
        R₂.surface.triangulation.toHomeomorph y' =
          (bendInDiffeo Φ).toDiffeomorph (R₁.surface.triangulation.toHomeomorph y) := by
  classical
  obtain ⟨τ, hmono, eA, eQ, eS, hfaces, hpt⟩ :=
    ShortProofs.TuraevViro.IsPrismGlued.exists_nested_assoc h₁₂.isPrismGlued h₂₃.isPrismGlued
      h₁.isPrismGlued h₂.isPrismGlued h₁₂.outVertex_eq h₂₃.inVertex_eq Φ hP hQ hS hT hT'
  refine ⟨τ, hmono, eA, eQ, eS, ?_, hfaces, fun y y' hyy => ?_⟩
  · refine isRelabelling_of_iff (isTriangleOrder_positive R₁.surface.smooth)
      (isTriangleOrder_positive R₂.surface.smooth) τ (Equiv.refl _) (fun a b _ => ?_)
      (fun a b c => ?_) fun a => ?_
    · show ({τ a, τ b} : Finset _) ∈ R₂.surface.triangulation.faces ↔ _
      rw [show ({τ a, τ b} : Finset _) = ({a, b} : Finset _).image τ by
        rw [Finset.image_insert, Finset.image_singleton]]
      exact hfaces _
    · have hvec : (![τ a, τ b, τ c] : Fin 3 → _) = τ ∘ ![a, b, c] :=
        funext fun i => by fin_cases i <;> rfl
      have hlift : ∀ s : Fin 3 → Fin R₁.surface.triangulation.numVertices, Injective s →
          Finset.univ.image s ∈ R₁.surface.triangulation.faces →
          (R₂.surface.triangulation.IsPositiveOrdering (orientBy false k₂.bendIn.orientation)
              (τ ∘ s) ↔
            R₁.surface.triangulation.IsPositiveOrdering (orientBy false k₁.bendIn.orientation)
              s) :=
        fun s hs hmem => isPositiveOrderingOver_lift_iff τ.injective
          (fun t ht => (hfaces t).2 ht) hpt (π := id) (π₁ := id)
          (φ := (bendInDiffeo Φ).toDiffeomorph) (fun _ => rfl)
          (fun p _ => ⟨(bendInDiffeo Φ).toDiffeomorph.mdifferentiable (by simp) p,
            preserves_orientBy_surface (bendInDiffeo Φ) p⟩)
          Function.injective_id.injOn R₁.surface.smooth hs hmem
      show (![τ a, τ b, τ c] : Fin 3 → _) ∈ R₂.orderings ↔ ![a, b, c] ∈ R₁.orderings
      rw [hvec]
      constructor
      · intro hp
        obtain ⟨hinj, hmem, -⟩ := id hp
        exact (hlift _ hinj.of_comp ((hfaces _).1 (by rwa [Finset.image_image]))).1 hp
      · intro hp
        obtain ⟨hinj, hmem, -⟩ := id hp
        exact (hlift _ hinj hmem).2 hp
    · rcases a with j | j
      · show R₂.surface.marked (Sum.inl j) = τ (R₁.surface.marked (Sum.inl j))
        rw [R₁.marked_out, R₂.marked_out, h₂.outVertex_eq, h₂₃.outVertex_eq, h₁.outVertex_eq]
        exact (eS _).symm
      · exact ((R₂.marked_in j).trans (h₂.inVertex_eq _)).trans ((eA _).symm.trans
          (congrArg τ ((R₁.marked_in j).trans ((h₁.inVertex_eq _).trans
            (congrArg (R₁₂.surfaceMap R₁ GA) (h₁₂.inVertex_eq _)))).symm))
  · have hy : (stdSimplex.map τ ⟨y.1,
        R₁.surface.triangulation.complex.realization_subset_stdSimplex y.2⟩ :
          Fin R₂.surface.triangulation.numVertices → ℝ) = y'.1 := funext fun v => by
      obtain ⟨u, rfl⟩ := τ.surjective v
      exact (ShortProofs.TuraevViro.map_coordinate τ.injective _ u).trans (hyy u).symm
    exact (congrArg R₂.surface.triangulation.toHomeomorph (Subtype.ext hy.symm :
      y' = ⟨_, Set.mem_of_eq_of_mem hy y'.2⟩)).trans
        (hpt ⟨y.1, R₁.surface.triangulation.complex.realization_subset_stdSimplex y.2⟩ y.2
          (Set.mem_of_eq_of_mem hy y'.2))

end ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece
