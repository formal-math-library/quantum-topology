/-
Correspondences of structural sentences keep the order on each component.
-/
import Canon.Lemmas.Bordism.Oriented.TwoSideRelabel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedEnds
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StructuralPiece

/-!
# Correspondences which keep the order

A correspondence of marked curves is determined by its map.  Those of sentences of structure
symbols keep the order of the vertices on each component, as `Piece.lt_iff_of_monotone` wants of
the correspondences at the ends of a moved piece; a diffeomorphism over two of the ends carries
ends to ends.

## Main definitions

* `MarkedCurve.Correspondence.KeepsOrder`: the order is kept on each component.

## Main results

* `keepsOrder_of_structuralTight`: **correspondences of structural sentences keep the order.**
* `BordismB.IsOver.map_inEnd`, `BordismB.IsOver.map_outEnd`: the ends.
-/

open CategoryTheory CategoryTheory.Bicategory
open Set Function BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open BordismPresentation.Surfaces (circles)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.IsOver

variable {M N M' N' : ClosedOrientedManifold 1} {S : BordismB M N} {T : BordismB M' N'}
  {φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier} {ψ : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N'.carrier}
  {p : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T.carrier}

/-- A diffeomorphism over two of the ends carries the incoming end along the first. -/
theorem map_inEnd (h : BordismB.IsOver φ ψ p) (x : M.carrier) :
    p (S.inEnd x) = T.inEnd (φ x) := by
  obtain ⟨e, he, hi, -⟩ := h.2
  exact hi (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using he)

/-- A diffeomorphism over two of the ends carries the outgoing end along the second. -/
theorem map_outEnd (h : BordismB.IsOver φ ψ p) (y : N.carrier) :
    p (S.outEnd y) = T.outEnd (ψ y) := by
  obtain ⟨e, he, -, ho⟩ := h.2
  exact ho (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using he)

end BordismB.IsOver

namespace ShortProofs.TuraevViroExtended.Pieces

open ShortProofs.TuraevViro (eq_of_toHomeomorph_vertex)

namespace MarkedCurve.Correspondence

variable {M M' M'' N N' P : BordismB.ClosedOrientedManifold 1}

/-- A correspondence maps the point of a vertex to the point of its image. -/
theorem point_ends {A : MarkedCurve M} {A' : MarkedCurve M'} {φ : M'.carrier → M.carrier}
    (c : Correspondence A' A φ) (u : Fin A'.triangulation.numVertices) :
    φ (A'.triangulation.toHomeomorph (A'.triangulation.complex.vertex u)) =
      A.triangulation.toHomeomorph (A.triangulation.complex.vertex (c.ends.e u)) := by
  classical
  exact (c.ends.apply _ _ fun v => by simp [vertex_apply, c.ends.e.injective.eq_iff]).symm

/-- The vertices of a correspondence are determined by its map. -/
theorem ends_eq {A : MarkedCurve M} {A' : MarkedCurve M'} {φ φ' : M'.carrier → M.carrier}
    (c : Correspondence A' A φ) (c' : Correspondence A' A φ') (h : φ = φ') :
    c.ends.e = c'.ends.e :=
  Equiv.ext fun u => eq_of_toHomeomorph_vertex
    ((c.point_ends u).symm.trans ((congrFun h _).trans (c'.point_ends u)))

/-- The correspondence keeps the order of the vertices on each component. -/
def KeepsOrder {A : MarkedCurve M} {A' : MarkedCurve M'} {φ : M'.carrier → M.carrier}
    (c : Correspondence A' A φ) : Prop :=
  ∀ u w, A'.letter u = A'.letter w → u < w → c.ends.e u < c.ends.e w

theorem KeepsOrder.lt_iff {A : MarkedCurve M} {A' : MarkedCurve M'} {φ : M'.carrier → M.carrier}
    {c : Correspondence A' A φ} (h : c.KeepsOrder) {u w : Fin A'.triangulation.numVertices}
    (hl : A'.letter u = A'.letter w) : c.ends.e u < c.ends.e w ↔ u < w := by
  refine ⟨fun hlt => ?_, h u w hl⟩
  rcases lt_trichotomy u w with hu | hu | hu
  · exact hu
  · exact absurd (congrArg c.ends.e hu) hlt.ne
  · exact absurd (h w u hl.symm hu) hlt.asymm

theorem keepsOrder_refl (A : MarkedCurve M) : (Correspondence.refl A).KeepsOrder :=
  fun _ _ _ h => h

theorem KeepsOrder.trans {A : MarkedCurve M} {A' : MarkedCurve M'} {A'' : MarkedCurve M''}
    {φ : M'.carrier → M.carrier} {ψ : M''.carrier → M'.carrier} {a : Correspondence A'' A' ψ}
    {b : Correspondence A' A φ} (ha : a.KeepsOrder) (hb : b.KeepsOrder) :
    (a.trans b).KeepsOrder := fun u w hl h =>
  hb _ _ ((a.letter_eq u).trans ((congrArg a.letters hl).trans (a.letter_eq w).symm))
    (ha u w hl h)

theorem KeepsOrder.symm {A : MarkedCurve M} {A' : MarkedCurve M'} {φ : M'.carrier ≃ M.carrier}
    {a : Correspondence A' A φ} (ha : a.KeepsOrder) : a.symm.KeepsOrder := fun u w hl h => by
  show a.ends.e.symm u < a.ends.e.symm w
  have hl' : A'.letter (a.ends.e.symm u) = A'.letter (a.ends.e.symm w) :=
    a.letters.injective (by
      rw [← a.letter_eq, ← a.letter_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hl])
  rwa [← ha.lt_iff hl', Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem KeepsOrder.sum {A : MarkedCurve M} {A' : MarkedCurve M'} {B : MarkedCurve N}
    {B' : MarkedCurve N'} {φ : M'.carrier → M.carrier} {ψ : N'.carrier → N.carrier}
    {a : Correspondence A' A φ} {b : Correspondence B' B ψ} (ha : a.KeepsOrder)
    (hb : b.KeepsOrder) : (a.sum b).KeepsOrder := by
  dsimp only [KeepsOrder, MarkedCurve.sum, Correspondence.sum]
  intro u w hl h
  rcases exists_inlV_or_inrV u with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases exists_inlV_or_inrV w with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [sumCasesV_inlV, sumCasesV_inrV, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hl
  · erw [EndIso.sum_e_inlV, EndIso.sum_e_inlV]
    exact strictMono_inlV (ha i j hl (strictMono_inlV.lt_iff_lt.1 h))
  · erw [EndIso.sum_e_inrV, EndIso.sum_e_inrV]
    exact strictMono_inrV (hb i j hl (strictMono_inrV.lt_iff_lt.1 h))

theorem keepsOrder_sumAssoc (A : MarkedCurve M) (B : MarkedCurve N) (C : MarkedCurve P) :
    (Correspondence.sumAssoc A B C).KeepsOrder := by
  dsimp only [KeepsOrder, MarkedCurve.sum, Correspondence.sumAssoc]
  intro u w _ h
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

theorem keepsOrder_sumSwap (A : MarkedCurve M) (B : MarkedCurve N) :
    (Correspondence.sumSwap A B).KeepsOrder := by
  dsimp only [KeepsOrder, MarkedCurve.sum, Correspondence.sumSwap]
  intro u w hl h
  rcases exists_inlV_or_inrV u with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases exists_inlV_or_inrV w with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [sumCasesV_inlV, sumCasesV_inrV, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hl
  · erw [sumSwapEquiv_inlV, sumSwapEquiv_inlV]
    exact strictMono_inrV (strictMono_inlV.lt_iff_lt.1 h)
  · erw [sumSwapEquiv_inrV, sumSwapEquiv_inrV]
    exact strictMono_inlV (strictMono_inrV.lt_iff_lt.1 h)

theorem keepsOrder_emptySum (A : MarkedCurve M) : (Correspondence.emptySum A).KeepsOrder := by
  dsimp only [KeepsOrder, MarkedCurve.sum, Correspondence.emptySum]
  intro u w _ h
  rcases exists_inlV_or_inrV u with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact i.elim0
  rcases exists_inlV_or_inrV w with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact j.elim0
  erw [EndIso.emptySum_e_inrV, EndIso.emptySum_e_inrV]
  exact strictMono_inrV.lt_iff_lt.1 h

theorem keepsOrder_sumEmpty (A : MarkedCurve M) : (Correspondence.sumEmpty A).KeepsOrder := by
  dsimp only [KeepsOrder, MarkedCurve.sum, Correspondence.sumEmpty]
  intro u w _ h
  rcases exists_inlV_or_inrV u with ⟨i, rfl⟩ | ⟨i, rfl⟩
  swap
  · exact i.elim0
  rcases exists_inlV_or_inrV w with ⟨j, rfl⟩ | ⟨j, rfl⟩
  swap
  · exact j.elim0
  erw [EndIso.sumEmpty_e_inlV, EndIso.sumEmpty_e_inlV]
  exact strictMono_inlV.lt_iff_lt.1 h

end MarkedCurve.Correspondence

open MarkedCurve.Correspondence (KeepsOrder)

variable {A₀ : MarkedCurve circle}

/-- The correspondence of a structure symbol keeps the order. -/
theorem keepsOrder_symbolCorrespondence {a b : FreeMonoidalCategory PUnit.{1}}
    (x : BinaryWord₁.Symbol PUnit.{1} a b) :
    KeepsOrder (symbolCorrespondence (A₀ := A₀) x) := by
  cases x
  · exact MarkedCurve.Correspondence.keepsOrder_refl _
  · exact MarkedCurve.Correspondence.keepsOrder_sumAssoc _ _ _
  · exact MarkedCurve.Correspondence.keepsOrder_emptySum _
  · exact (MarkedCurve.Correspondence.keepsOrder_sumEmpty _).symm
  · exact MarkedCurve.Correspondence.keepsOrder_sumSwap _ _

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}

/-- The correspondence of a sentence of structure symbols keeps the order. -/
theorem keepsOrder_structuralCorrespondence : ∀ {a b : FreeMonoidalCategory PUnit.{1}}
    (s : BinarySentence G₁ a b) (h : IsStructural s),
    KeepsOrder (structuralCorrespondence (A₀ := A₀) s h)
  | _, _, .word (.gen _), h => False.elim h
  | _, _, .word (.sym x), _ => by cases x <;> exact keepsOrder_symbolCorrespondence _
  | _, _, .word (.symInv x), _ => by
    cases x <;> exact (keepsOrder_symbolCorrespondence _).symm
  | _, _, .comp f g, h =>
    (keepsOrder_structuralCorrespondence g h.2).trans (keepsOrder_structuralCorrespondence f h.1)
  | _, _, .tensor f g, h =>
    (keepsOrder_structuralCorrespondence f h.1).sum (keepsOrder_structuralCorrespondence g h.2)

/-- **A correspondence along the diffeomorphism of a sentence of structure symbols keeps the
order.** -/
theorem keepsOrder_of_structuralTight {a b : FreeMonoidalCategory PUnit.{1}}
    (s : BinarySentence G₁ a b) (h : IsStructural s)
    (c : MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b)
      (structuralTight (fun _ : PUnit.{1} => circle) s h).1) : KeepsOrder c := fun u w hl hlt => by
  rw [c.ends_eq (structuralCorrespondence s h) rfl]
  exact keepsOrder_structuralCorrespondence s h u w hl hlt

end ShortProofs.TuraevViroExtended.Pieces

end
