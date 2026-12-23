import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareComp
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumHom
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumUnit

/-!
# Squares from diffeomorphisms and disjoint union

Two diffeomorphisms of bordisms over diffeomorphisms of their ends give one of the disjoint
unions, and the square of that one is, along the identifications of disjoint unions of cylinders
with cylinders, the disjoint union of the two squares.

## Main definitions

* `Canon.Bordism.Iso.squareSum Φ Φ'`.
-/

open CategoryTheory
open scoped Manifold ContDiff
open Filter

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold CornerBordism

variable {d : ℕ} {X X' Y Y' U U' V V' : ClosedOrientedManifold d}
  (α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
  (hα : IsOrientationPreserving X.orientation Y.orientation α)
  (α' : U.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ V.carrier)
  (hα' : IsOrientationPreserving U.orientation V.orientation α')

/-- Moving the sources of two bordisms is moving the source of their disjoint union. -/
def precompSum (h : IsOrientationPreserving (X.disjointUnion U).orientation
      (Y.disjointUnion V).orientation (α.sumCongr α'))
    (g : Bordism Y Y') (g' : Bordism V V') :
    Iso ((g.precomp α hα).sum (g'.precomp α' hα')) ((g.sum g').precomp (α.sumCongr α') h) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) (g.carrier ⊕ g'.carrier) ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)
  outCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)

/-- Moving the targets of two bordisms is moving the target of their disjoint union. -/
def postcompSum (h : IsOrientationPreserving (X.disjointUnion U).orientation
      (Y.disjointUnion V).orientation (α.sumCongr α'))
    (f : Bordism X' X) (f' : Bordism U' U) :
    Iso ((f.postcomp α hα).sum (f'.postcomp α' hα')) ((f.sum f').postcomp (α.sumCongr α') h) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) (f.carrier ⊕ f'.carrier) ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)
  outCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)

/-- Absorbing two cylinders at the outgoing ends is absorbing the cylinder of the disjoint
union. -/
theorem sum_compCylinder (h : IsOrientationPreserving (X.disjointUnion U).orientation
      (Y.disjointUnion V).orientation (α.sumCongr α'))
    (f : Bordism X' X) (f' : Bordism U' U) :
    ((compCylinder f α hα).sum (compCylinder f' α' hα')).trans (postcompSum α hα α' hα' h f f') =
      ((sumCompSum f (Bordism.cylinder α hα) f' (Bordism.cylinder α' hα')).trans
        ((Iso.refl (f.sum f')).comp (cylinderSum α hα α' hα' h).symm)).trans
          (compCylinder (Z := Y.disjointUnion V) (f.sum f') (α.sumCongr α') h) := by
  refine Iso.ext fun z ↦ ?_
  have hz := congrArg (fun i ↦ i.toDiffeomorph z) (sum_rightUnit f f')
  exact hz

/-- The shifts of two diffeomorphisms onto cylinders are the shift of their disjoint union. -/
theorem sum_cylinderShift (h : IsOrientationPreserving (X.disjointUnion U).orientation
      (Y.disjointUnion V).orientation (α.sumCongr α'))
    (g : Bordism Y Y') (g' : Bordism V V') :
    ((sumCompSum X.idCylinder (g.precomp α hα) U.idCylinder (g'.precomp α' hα')).trans
        ((idCylinderSum X U).symm.comp (precompSum α hα α' hα' h g g'))).trans
          (cylinderShift (X₀ := X.disjointUnion U) (X := Y.disjointUnion V) (α.sumCongr α') h
            (g.sum g')) =
      (((cylinderShift α hα g).sum (cylinderShift α' hα' g')).trans
        (sumCompSum (Bordism.cylinder α hα) g (Bordism.cylinder α' hα') g')).trans
          ((cylinderSum α hα α' hα' h).symm.comp (Iso.refl (g.sum g'))) := by
  refine Iso.ext ?_
  rintro (z | z)
  · rcases (X.idCylinder.gluing (g.precomp α hα)).exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
      rfl
  · rcases (U.idCylinder.gluing (g'.precomp α' hα')).exists_inl_or_inr z with
      ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
      rfl

/-- Absorbing two cylinders at the incoming ends is absorbing the cylinder of the disjoint union,
as classes. -/
theorem sum_cylinderComp_hom (h : IsOrientationPreserving (X.disjointUnion U).orientation
      (Y.disjointUnion V).orientation (α.sumCongr α'))
    (g : Bordism Y Y') (g' : Bordism V V') :
    (sumCompSum (Bordism.cylinder α hα) g (Bordism.cylinder α' hα') g').toCategoryIso.hom ≫
        hcompHom (cylinderSum α hα α' hα' h).toCategoryIso.inv (𝟙 (g.sum g')) ≫
          (cylinderComp (X₀ := X.disjointUnion U) (X := Y.disjointUnion V) (α.sumCongr α') h
            (g.sum g')).toCategoryIso.hom =
      sumHom (cylinderComp α hα g).toCategoryIso.hom (cylinderComp α' hα' g').toCategoryIso.hom ≫
        (precompSum α hα α' hα' h g g').toCategoryIso.hom := by
  have e₁ := congrArg (fun i ↦ i.toCategoryIso.hom) (sum_cylinderShift α hα α' hα' h g g')
  have e₂ := congrArg (fun i ↦ i.toCategoryIso.hom)
    (sum_leftUnit (g.precomp α hα) (g'.precomp α' hα'))
  simp only [toCategoryIso_trans, ← hcompHom_toCategoryIso, ← sumHom_toCategoryIso,
    toCategoryIso_refl, Category.assoc] at e₁ e₂
  have hn := hcompHom_leftUnit (precompSum α hα α' hα' h g g').toCategoryIso.hom
  have hsplit : hcompHom (idCylinderSum X U).symm.toCategoryIso.hom
        (precompSum α hα α' hα' h g g').toCategoryIso.hom =
      hcompHom (idCylinderSum X U).symm.toCategoryIso.hom
          (𝟙 ((g.precomp α hα).sum (g'.precomp α' hα'))) ≫
        hcompHom (𝟙 (X.disjointUnion U).idCylinder)
          (precompSum α hα α' hα' h g g').toCategoryIso.hom := by
    rw [← hcompHom_comp, Category.comp_id, Category.id_comp]
  have hS : (cylinderShift (X₀ := X.disjointUnion U) (X := Y.disjointUnion V)
        (α.sumCongr α') h (g.sum g')).toCategoryIso.hom ≫
      (cylinderComp (X₀ := X.disjointUnion U) (X := Y.disjointUnion V)
        (α.sumCongr α') h (g.sum g')).toCategoryIso.hom =
        (leftUnit (Bordism.precomp (X₀ := X.disjointUnion U) (X := Y.disjointUnion V)
          (α.sumCongr α') h (g.sum g'))).toCategoryIso.hom := by
    rw [cylinderComp, toCategoryIso_trans]
    exact (cylinderShift (X₀ := X.disjointUnion U) (X := Y.disjointUnion V)
      (α.sumCongr α') h (g.sum g')).toCategoryIso.hom_inv_id_assoc _
  have hC : sumHom (cylinderShift α hα g).toCategoryIso.hom
        (cylinderShift α' hα' g').toCategoryIso.hom ≫
      sumHom (cylinderComp α hα g).toCategoryIso.hom (cylinderComp α' hα' g').toCategoryIso.hom =
        sumHom (leftUnit (g.precomp α hα)).toCategoryIso.hom
          (leftUnit (g'.precomp α' hα')).toCategoryIso.hom := by
    simp only [← sumHom_comp, cylinderComp, toCategoryIso_trans]
    exact congrArg₂ sumHom ((cylinderShift α hα g).toCategoryIso.hom_inv_id_assoc _)
      ((cylinderShift α' hα' g').toCategoryIso.hom_inv_id_assoc _)
  have : Epi (sumHom (cylinderShift α hα g).toCategoryIso.hom
      (cylinderShift α' hα' g').toCategoryIso.hom) := by
    rw [sumHom_toCategoryIso]
    infer_instance
  have hs : (cylinderSum α hα α' hα' h).symm.toCategoryIso.hom =
      (cylinderSum α hα α' hα' h).toCategoryIso.inv := rfl
  rw [hsplit, hs] at e₁
  rw [← cancel_epi (sumHom (cylinderShift α hα g).toCategoryIso.hom
      (cylinderShift α' hα' g').toCategoryIso.hom), ← reassoc_of% e₁, hS, reassoc_of% hC,
    hn, reassoc_of% e₂]

variable {α α'} {hα hα'} {β : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
  {hβ : IsOrientationPreserving X'.orientation Y'.orientation β}
  {β' : U'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ V'.carrier}
  {hβ' : IsOrientationPreserving U'.orientation V'.orientation β'}
  {f : Bordism X X'} {g : Bordism Y Y'} {f' : Bordism U U'} {g' : Bordism V V'}

/-- The disjoint union of two diffeomorphisms of bordisms over diffeomorphisms of their ends. -/
def squareSum (Φ : Iso (f.postcomp β hβ) (g.precomp α hα))
    (Φ' : Iso (f'.postcomp β' hβ') (g'.precomp α' hα'))
    (hαα' : IsOrientationPreserving (X.disjointUnion U).orientation
      (Y.disjointUnion V).orientation (α.sumCongr α'))
    (hββ' : IsOrientationPreserving (X'.disjointUnion U').orientation
      (Y'.disjointUnion V').orientation (β.sumCongr β')) :
    Iso ((f.sum f').postcomp (β.sumCongr β') hββ') ((g.sum g').precomp (α.sumCongr α') hαα') :=
  (postcompSum β hβ β' hβ' hββ' f f').symm.trans
    ((Φ.sum Φ').trans (precompSum α hα α' hα' hαα' g g'))

/-- The square of a disjoint union is the disjoint union of the squares, as classes. -/
theorem squareIso_squareSum (Φ : Iso (f.postcomp β hβ) (g.precomp α hα))
    (Φ' : Iso (f'.postcomp β' hβ') (g'.precomp α' hα'))
    (hαα' : IsOrientationPreserving (X.disjointUnion U).orientation
      (Y.disjointUnion V).orientation (α.sumCongr α'))
    (hββ' : IsOrientationPreserving (X'.disjointUnion U').orientation
      (Y'.disjointUnion V').orientation (β.sumCongr β')) :
    hcompHom (𝟙 (f.sum f')) (cylinderSum β hβ β' hβ' hββ').toCategoryIso.inv ≫
        (squareIso (squareSum Φ Φ' hαα' hββ')).hom =
      (sumCompSum f (Bordism.cylinder β hβ) f' (Bordism.cylinder β' hβ')).toCategoryIso.inv ≫
        sumHom (squareIso Φ).hom (squareIso Φ').hom ≫
          (sumCompSum (Bordism.cylinder α hα) g (Bordism.cylinder α' hα') g').toCategoryIso.hom ≫
            hcompHom (cylinderSum α hα α' hα' hαα').toCategoryIso.inv (𝟙 (g.sum g')) := by
  have hR := congrArg (fun i ↦ i.toCategoryIso.hom) (sum_compCylinder β hβ β' hβ' hββ' f f')
  simp only [toCategoryIso_trans, ← hcompHom_toCategoryIso, ← sumHom_toCategoryIso,
    toCategoryIso_refl, Category.assoc] at hR
  have hR' : hcompHom (𝟙 (f.sum f')) (cylinderSum β hβ β' hβ' hββ').toCategoryIso.inv ≫
      (compCylinder (Z := Y'.disjointUnion V') (f.sum f') (β.sumCongr β') hββ').toCategoryIso.hom =
    (sumCompSum f (Bordism.cylinder β hβ) f' (Bordism.cylinder β' hβ')).toCategoryIso.inv ≫
      sumHom (compCylinder f β hβ).toCategoryIso.hom (compCylinder f' β' hβ').toCategoryIso.hom ≫
        (postcompSum β hβ β' hβ' hββ' f f').toCategoryIso.hom := by
    rw [hR, Iso.inv_hom_id_assoc]
    rfl
  have hP : (postcompSum β hβ β' hβ' hββ' f f').toCategoryIso.hom ≫
      (postcompSum β hβ β' hβ' hββ' f f').symm.toCategoryIso.hom = 𝟙 _ :=
    (postcompSum β hβ β' hβ' hββ' f f').toCategoryIso.hom_inv_id
  have hL := sum_cylinderComp_hom α hα α' hα' hαα' g g'
  have hI : sumHom (cylinderComp α hα g).toCategoryIso.inv
        (cylinderComp α' hα' g').toCategoryIso.inv ≫
      sumHom (cylinderComp α hα g).toCategoryIso.hom (cylinderComp α' hα' g').toCategoryIso.hom =
        𝟙 _ := by
    rw [← sumHom_comp, Iso.inv_hom_id, Iso.inv_hom_id, sumHom_id]
  rw [← cancel_mono (cylinderComp (X₀ := X.disjointUnion U) (X := Y.disjointUnion V)
    (α.sumCongr α') hαα' (g.sum g')).toCategoryIso.hom]
  simp only [squareIso_hom, squareSum, toCategoryIso_trans, sumHom_comp, ← sumHom_toCategoryIso,
    Category.assoc]
  rw [hL, reassoc_of% hI, Iso.inv_hom_id, Category.comp_id, reassoc_of% hR', reassoc_of% hP]

end Canon.Bordism.Iso

end
